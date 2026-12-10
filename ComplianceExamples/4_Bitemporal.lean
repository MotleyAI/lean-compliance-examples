import ComplianceExamples.«3_Enforcement»

/-!
# Example 4: bitemporal state and out-of-order messages

Builds on `Enforcement`. Letters, revocations and customer-record (KYC) corrections arrive as
messages, often late, backdated, duplicated or out of order. Each message carries two times:

- **effective** (valid time): when it takes effect in the world, e.g. the date on a court order;
- **received** (transaction time): when we learned about it.

`requiredStatus log t v` answers: *according to what we knew on day `t`, what status should
the account have had on day `v`?* Fixing `t = v = today` drives operations; varying them
answers audit questions ("was the block on day 10 justified by what we knew then?").

Because everything is defined over the *set* of messages received by day `t`, we can prove:

- arrival order doesn't matter (`requiredStatus_perm`);
- redelivered duplicates don't matter (`requiredStatus_duplicate`);
- a decision on day `t` never depends on messages received later (`requiredStatus_ignores_later`).

The account itself has a current state (`Account`): the status the core banking system
enforces now. A reconciler compares it with `requiredStatus` and issues commands. It must run
on a clock as well as on message arrival: a letter can expire, or a revocation received
earlier can take effect, with no new message arriving.
-/

namespace Bitemporal

open Enforcement

/-- Days since an arbitrary epoch. -/
abbrev Day := Nat
abbrev LetterId := String
abbrev CustomerId := String

inductive Payload
  /-- An enforcement letter; it applies up to and including `expires`, if given. -/
  | letter (id : LetterId) (kind : LetterKind) (subject : Identity) (expires : Option Day)
  /-- Withdraws a letter from this message's effective day on. -/
  | revocation (letterId : LetterId)
  /-- A new version of a customer's identity record. -/
  | kycUpdate (customer : CustomerId) (record : Identity)
  deriving Repr, DecidableEq

structure Message where
  payload   : Payload
  /-- Valid time. -/
  effective : Day
  /-- Transaction time. -/
  received  : Day
  deriving Repr, DecidableEq

/-- We had received `m` by day `t`. -/
def Message.knownAt (m : Message) (t : Day) : Bool := decide (m.received ≤ t)

/-- On day `t` we knew of `m`, and it had taken effect by day `v`. -/
def Message.visible (m : Message) (t v : Day) : Bool :=
  m.knownAt t && decide (m.effective ≤ v)

/-! ## Bitemporal queries -/

/-- `m` withdraws letter `id` on day `v`, as known on day `t`. -/
def revokes (t v : Day) (id : LetterId) (m : Message) : Bool :=
  m.visible t v && match m.payload with
    | .revocation id' => id' == id
    | _ => false

/-- `m` is a letter that applies on day `v`, as known on day `t`. A revocation counts whether it
arrived before or after the letter. -/
def inForce (log : List Message) (t v : Day) (m : Message) : Bool :=
  m.visible t v && match m.payload with
    | .letter id _ _ expires =>
      expires.all (fun e => decide (v ≤ e)) && !log.any (revokes t v id)
    | _ => false

/-- `m` is a version of `cust`'s record that applies on day `v`, as known on day `t`. -/
def kycVisible (t v : Day) (cust : CustomerId) (m : Message) : Bool :=
  m.visible t v && match m.payload with
    | .kycUpdate c _ => c == cust
    | _ => false

/-- `m'` replaces `m`: it takes effect later, or on the same day but was received later
(a backdated correction). -/
def supersedes (m m' : Message) : Bool :=
  decide (m.effective < m'.effective) ||
    (decide (m.effective = m'.effective) && decide (m.received < m'.received))

/-- `m` is a current version of `cust`'s record on day `v`, as known on day `t`. If two versions
tie, both count, so the more severe outcome wins. -/
def currentKyc (log : List Message) (t v : Day) (cust : CustomerId) (m : Message) : Bool :=
  kycVisible t v cust m && !log.any (fun m' => kycVisible t v cust m' && supersedes m m')

/-- The action a letter message requires against a record message (example 3's rules). -/
def actionFor (letterMsg kycMsg : Message) : Action :=
  match letterMsg.payload, kycMsg.payload with
  | .letter _ kind subject _, .kycUpdate _ record => evaluate ⟨kind, subject⟩ record
  | _, _ => .doNothing

/-- Some letter in force requires action `a` against a current version of `cust`'s record. -/
def demands (log : List Message) (t v : Day) (cust : CustomerId) (a : Action) : Bool :=
  log.any fun l => inForce log t v l &&
    log.any fun k => currentKyc log t v cust k && actionFor l k == a

inductive Status
  | active
  | suspended
  | blocked
  deriving Repr, DecidableEq

/-- The status `cust`'s account should have on day `v`, as known on day `t`.
When several letters apply, the most severe action wins. -/
def requiredStatus (log : List Message) (t v : Day) (cust : CustomerId) : Status :=
  if demands log t v cust .block then .blocked
  else if demands log t v cust .suspend then .suspended
  else .active

/-! ## Order independence and no look-ahead -/

/-- Two logs contain the same messages among those received by day `t`. -/
def SameUpTo (t : Day) (log₁ log₂ : List Message) : Prop :=
  ∀ m : Message, m.knownAt t = true → (m ∈ log₁ ↔ m ∈ log₂)

theorem any_eq_of_sameUpTo {t : Day} {log₁ log₂ : List Message} (h : SameUpTo t log₁ log₂)
    {p : Message → Bool} (hp : ∀ m, p m = true → m.knownAt t = true) :
    log₁.any p = log₂.any p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨m, hm, hpm⟩
    exact ⟨m, (h m (hp m hpm)).mp hm, hpm⟩
  · rintro ⟨m, hm, hpm⟩
    exact ⟨m, (h m (hp m hpm)).mpr hm, hpm⟩

theorem knownAt_of_visible {m : Message} {t v : Day} (h : m.visible t v = true) :
    m.knownAt t = true := by
  simp only [Message.visible, Bool.and_eq_true] at h
  exact h.1

theorem knownAt_of_revokes {m : Message} {t v : Day} {id : LetterId}
    (h : revokes t v id m = true) : m.knownAt t = true := by
  simp only [revokes, Bool.and_eq_true] at h
  exact knownAt_of_visible h.1

theorem knownAt_of_inForce {log : List Message} {m : Message} {t v : Day}
    (h : inForce log t v m = true) : m.knownAt t = true := by
  simp only [inForce, Bool.and_eq_true] at h
  exact knownAt_of_visible h.1

theorem knownAt_of_kycVisible {m : Message} {t v : Day} {c : CustomerId}
    (h : kycVisible t v c m = true) : m.knownAt t = true := by
  simp only [kycVisible, Bool.and_eq_true] at h
  exact knownAt_of_visible h.1

theorem knownAt_of_currentKyc {log : List Message} {m : Message} {t v : Day} {c : CustomerId}
    (h : currentKyc log t v c m = true) : m.knownAt t = true := by
  simp only [currentKyc, Bool.and_eq_true] at h
  exact knownAt_of_kycVisible h.1

section congr

variable {t v : Day} {log₁ log₂ : List Message} (h : SameUpTo t log₁ log₂)
include h

theorem inForce_congr : inForce log₁ t v = inForce log₂ t v := by
  have key : ∀ id, log₁.any (revokes t v id) = log₂.any (revokes t v id) :=
    fun _ => any_eq_of_sameUpTo h fun _ hm => knownAt_of_revokes hm
  funext m
  simp only [inForce, key]

theorem currentKyc_congr (c : CustomerId) : currentKyc log₁ t v c = currentKyc log₂ t v c := by
  have key : ∀ m, log₁.any (fun m' => kycVisible t v c m' && supersedes m m') =
      log₂.any (fun m' => kycVisible t v c m' && supersedes m m') :=
    fun _ => any_eq_of_sameUpTo h fun _ hm => by
      simp only [Bool.and_eq_true] at hm
      exact knownAt_of_kycVisible hm.1
  funext m
  simp only [currentKyc, key]

theorem demands_congr (c : CustomerId) (a : Action) :
    demands log₁ t v c a = demands log₂ t v c a := by
  unfold demands
  rw [inForce_congr h, currentKyc_congr h]
  have inner : ∀ l, log₁.any (fun k => currentKyc log₂ t v c k && actionFor l k == a) =
      log₂.any (fun k => currentKyc log₂ t v c k && actionFor l k == a) :=
    fun _ => any_eq_of_sameUpTo h fun _ hk => by
      simp only [Bool.and_eq_true] at hk
      exact knownAt_of_currentKyc hk.1
  simp only [inner]
  exact any_eq_of_sameUpTo h fun _ hl => by
    simp only [Bool.and_eq_true] at hl
    exact knownAt_of_inForce hl.1

theorem requiredStatus_congr (c : CustomerId) :
    requiredStatus log₁ t v c = requiredStatus log₂ t v c := by
  simp only [requiredStatus, demands_congr h]

end congr

/-- Arrival order doesn't matter. -/
theorem requiredStatus_perm {log₁ log₂ : List Message} (hp : log₁.Perm log₂)
    (t v : Day) (c : CustomerId) : requiredStatus log₁ t v c = requiredStatus log₂ t v c :=
  requiredStatus_congr (fun _ _ => hp.mem_iff) c

/-- A redelivered message changes nothing. -/
theorem requiredStatus_duplicate {log : List Message} {m : Message} (hm : m ∈ log)
    (t v : Day) (c : CustomerId) : requiredStatus (m :: log) t v c = requiredStatus log t v c :=
  requiredStatus_congr (fun x _ => by
    simp only [List.mem_cons]
    exact ⟨fun | .inl hx => hx ▸ hm | .inr hx => hx, .inr⟩) c

/-- What we knew on day `t` depends only on messages received by day `t`. -/
theorem requiredStatus_ignores_later (log : List Message) (t v : Day) (c : CustomerId) :
    requiredStatus log t v c = requiredStatus (log.filter (·.knownAt t)) t v c :=
  requiredStatus_congr (fun m hm => by simp [List.mem_filter, hm]) c

/-- A known revocation disables its letter, whichever arrived first. -/
theorem revoked_not_inForce {log : List Message} {r l : Message} {t v : Day}
    {id : LetterId} {kind : LetterKind} {subject : Identity} {expires : Option Day}
    (hr : r ∈ log) (hrev : revokes t v id r = true)
    (hl : l.payload = .letter id kind subject expires) : inForce log t v l = false := by
  have : log.any (revokes t v id) = true := List.any_eq_true.mpr ⟨r, hr, hrev⟩
  simp [inForce, hl, this]

/-! ## Current account state and reconciliation -/

/-- What the core banking system enforces now. -/
structure Account where
  customer : CustomerId
  status   : Status
  deriving Repr, DecidableEq

inductive Command
  | noChange
  | setStatus (s : Status)
  deriving Repr, DecidableEq

/-- Bring the account in line with what we know today about today. -/
def reconcile (log : List Message) (today : Day) (acc : Account) : Command :=
  let target := requiredStatus log today today acc.customer
  if acc.status = target then .noChange else .setStatus target

def Account.apply (acc : Account) : Command → Account
  | .noChange    => acc
  | .setStatus s => { acc with status := s }

/-- After one reconciliation the account has the required status. -/
theorem reconcile_converges (log : List Message) (today : Day) (acc : Account) :
    (acc.apply (reconcile log today acc)).status =
      requiredStatus log today today acc.customer := by
  simp only [reconcile]
  split <;> simp_all [Account.apply]

/-- Reconcile once per day and record each status change. Passing the full log is safe:
by `requiredStatus_ignores_later`, day `d` only sees messages received by day `d`. -/
def simulate (log : List Message) (acc : Account) : List Day → List (Day × Status)
  | [] => []
  | d :: ds =>
    match reconcile log d acc with
    | .noChange    => simulate log acc ds
    | .setStatus s => (d, s) :: simulate log (acc.apply (.setStatus s)) ds

/-- Days where the status required by what we knew then differs from what we know on day `now`:
`(day, then, in hindsight)`. -/
def hindsightGaps (log : List Message) (now : Day) (c : CustomerId) (days : List Day) :
    List (Day × Status × Status) :=
  days.filterMap fun d =>
    let atTheTime := requiredStatus log d d c
    let inHindsight := requiredStatus log now d c
    if atTheTime = inHindsight then none else some (d, atTheTime, inHindsight)

/-! ## Scenario

| received | effective | message                                                             |
|---------:|----------:|---------------------------------------------------------------------|
|        0 |         0 | KYC record for C-1001, date of birth 1980-04-12                      |
|       10 |        10 | L-7 sanctions: name + date of birth match → probable → suspend       |
|       14 |        12 | L-9 asset freeze by account number, delivered two days late → block |
|       20 |         0 | KYC correction: date of birth was mis-keyed, really 1980-04-21      |
|       22 |        25 | L-9 revoked from day 25                                             |
|       30 |        28 | L-11 revoked from day 28 — before L-11 itself arrives               |
|       31 |        27 | L-11 asset freeze by passport                                       |
|       40 |        40 | L-15 asset freeze by account number, expires after day 45           |

The correction on day 20 turns L-7 into a namesake (conflicting date of birth), so in hindsight
the suspension on day 10 was not needed, though it was right given what we knew then.
-/

def customer : CustomerId := "C-1001"

def ivanAsKeyed : Identity :=
  { fullName := "IVAN PETROV", dateOfBirth := "1980-04-12",
    passport := "P1234567", accountNumber := "40-1001" }

def ivanCorrected : Identity := { ivanAsKeyed with dateOfBirth := "1980-04-21" }

def scenario : List Message := [
  ⟨.kycUpdate customer ivanAsKeyed, 0, 0⟩,
  ⟨.letter "L-7" .sanctions
      { fullName := "IVAN PETROV", dateOfBirth := "1980-04-12" } none, 10, 10⟩,
  ⟨.letter "L-9" .assetFreeze { accountNumber := "40-1001" } none, 12, 14⟩,
  ⟨.kycUpdate customer ivanCorrected, 0, 20⟩,
  ⟨.revocation "L-9", 25, 22⟩,
  ⟨.revocation "L-11", 28, 30⟩,
  ⟨.letter "L-11" .assetFreeze { passport := "P1234567" } none, 27, 31⟩,
  ⟨.letter "L-15" .assetFreeze { accountNumber := "40-1001" } (some 45), 40, 40⟩
]

def days : List Day := List.range 51

-- Operations: the status changes a daily reconciler makes. Day 46 has no message;
-- the change comes from L-15 expiring.
#guard simulate scenario ⟨customer, .active⟩ days ==
  [(10, .suspended), (14, .blocked), (25, .active), (40, .blocked), (46, .active)]

-- Audit: on day 10 we had to suspend; knowing what we know on day 50, we didn't need to.
#guard requiredStatus scenario 10 10 customer == .suspended
#guard requiredStatus scenario 50 10 customer == .active

-- L-9 applied from day 12 but reached us on day 14.
#guard requiredStatus scenario 13 12 customer == .suspended
#guard requiredStatus scenario 14 12 customer == .blocked

-- L-11 applied on day 27 only. When it arrived on day 31 there was nothing left to do.
#guard requiredStatus scenario 31 27 customer == .blocked
#guard requiredStatus scenario 31 31 customer == .active

#guard hindsightGaps scenario 50 customer days ==
  [(10, .suspended, .active), (11, .suspended, .active),
   (12, .suspended, .blocked), (13, .suspended, .blocked),
   (27, .active, .blocked)]

-- Reversed arrival order and duplicated delivery give the same answers (proven in general above).
#guard days.all fun d =>
  requiredStatus scenario.reverse d d customer == requiredStatus scenario d d customer &&
  requiredStatus (scenario ++ scenario) d d customer == requiredStatus scenario d d customer

end Bitemporal
