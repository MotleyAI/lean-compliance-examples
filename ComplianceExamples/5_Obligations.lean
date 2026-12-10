import ComplianceExamples.«4_Bitemporal»

/-!
# Example 5: obligations, deadlines and prohibitions

Example 4 computes the status an account *should have*. Compliance also involves duties to
*act* by a deadline, and things you must *not* do. Duties can be met on time, met late,
or missed. Some arise only because another duty was missed (contrary-to-duty obligations).

Rules (illustrative, not from any real regulation):

- **Acknowledge** every letter within 2 days of receiving it.
- **Report** every restriction to the authority within 1 day of applying it. A report filed
  before the restriction doesn't count: the order of events matters.
- **Report a gap** (contrary-to-duty): if the account was ever less restricted than it should
  have been, report it within 5 days of finding out. This duty exists only because the duty to
  restrict was not met, often through no fault of ours (a letter that arrived late).
- **Don't tip off** the customer: no customer notification while the account is restricted.
- **Don't loosen early**: never loosen a restriction the rules still required that day, as known
  that day. A revocation received later, even one backdated, does not excuse it.

Our own action log differs from the incoming message log: we write it, so it is in order and
each entry's day is both when it happened and when we recorded it.

Obligations are derived from what we know on day `t`, so they inherit example 4's bitemporal
behaviour. A backdated message can make an obligation disappear: the duty to report a gap goes
away if a correction shows there was no gap. Once an obligation is missed, though, no later
action makes it on time (`Obligation.overdue_stable`).
-/

namespace Obligations

open Enforcement Bitemporal

/-! ## What we did -/

inductive Deed
  | acknowledge (letterId : LetterId)
  | setStatus (customer : CustomerId) (status : Status)
  | reportRestriction (customer : CustomerId)
  /-- Report that the account was under-restricted on days `fromDay` to `toDay`. -/
  | reportGap (customer : CustomerId) (fromDay toDay : Day)
  | notifyCustomer (customer : CustomerId)
  deriving Repr, DecidableEq

structure Done where
  deed : Deed
  day  : Day
  deriving Repr, DecidableEq

def severity : Status → Nat
  | .active    => 0
  | .suspended => 1
  | .blocked   => 2

/-- The status we had applied to `c`'s account on day `v`. -/
def actualStatus (acts : List Done) (c : CustomerId) (v : Day) : Status :=
  acts.foldl (init := .active) fun s a =>
    match a.deed with
    | .setStatus c' s' => if c' == c && decide (a.day ≤ v) then s' else s
    | _ => s

/-! ## Obligations and their status -/

inductive Duty
  | acknowledge (letterId : LetterId)
  | reportRestriction (customer : CustomerId) (appliedOn : Day)
  | reportGap (customer : CustomerId) (gapDay : Day)
  deriving Repr, DecidableEq

def Duty.fulfilledBy : Duty → Deed → Bool
  | .acknowledge id, .acknowledge id' => id' == id
  | .reportRestriction c _, .reportRestriction c' => c' == c
  | .reportGap c v, .reportGap c' a b => c' == c && decide (a ≤ v) && decide (v ≤ b)
  | _, _ => false

structure Obligation where
  duty     : Duty
  arises   : Day
  deadline : Day
  deriving Repr, DecidableEq

inductive ObStatus
  | pending
  | metOnTime
  | metLate
  | overdue
  deriving Repr, DecidableEq

/-- `a` counts towards `o` as of day `t`: the right deed, done after `o` arose and by day `t`. -/
def counts (o : Obligation) (t : Day) (a : Done) : Bool :=
  o.duty.fulfilledBy a.deed && decide (o.arises ≤ a.day) && decide (a.day ≤ t)

def Obligation.status (o : Obligation) (acts : List Done) (t : Day) : ObStatus :=
  if acts.any (fun a => counts o t a && decide (a.day ≤ o.deadline)) then .metOnTime
  else if acts.any (counts o t) then .metLate
  else if t ≤ o.deadline then .pending
  else .overdue

/-- Once met on time, always met on time. -/
theorem Obligation.metOnTime_stable {o : Obligation} {acts : List Done} {t t' : Day}
    (h : o.status acts t = .metOnTime) (ht : t ≤ t') : o.status acts t' = .metOnTime := by
  unfold Obligation.status at h ⊢
  have hon : acts.any (fun a => counts o t' a && decide (a.day ≤ o.deadline)) = true := by
    by_cases h1 : acts.any (fun a => counts o t a && decide (a.day ≤ o.deadline)) = true
    · simp only [List.any_eq_true, Bool.and_eq_true, counts, decide_eq_true_eq] at h1 ⊢
      obtain ⟨a, ha, ⟨⟨hf, har⟩, hat⟩, hdl⟩ := h1
      exact ⟨a, ha, ⟨⟨hf, har⟩, Nat.le_trans hat ht⟩, hdl⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      · split at h <;> cases h
  simp [hon]

/-- Once overdue, never on time and never pending again: at best met late. -/
theorem Obligation.overdue_stable {o : Obligation} {acts : List Done} {t t' : Day}
    (h : o.status acts t = .overdue) (ht : t ≤ t') :
    o.status acts t' = .overdue ∨ o.status acts t' = .metLate := by
  unfold Obligation.status at h ⊢
  by_cases h1 : acts.any (fun a => counts o t a && decide (a.day ≤ o.deadline)) = true
  · simp [h1] at h
  by_cases h2 : acts.any (counts o t) = true
  · simp [h1, h2] at h
  by_cases h3 : t ≤ o.deadline
  · simp [h1, h2, h3] at h
  have hon : acts.any (fun a => counts o t' a && decide (a.day ≤ o.deadline)) = false := by
    apply Bool.eq_false_iff.mpr
    intro hx
    apply h1
    simp only [List.any_eq_true, Bool.and_eq_true, counts, decide_eq_true_eq] at hx ⊢
    obtain ⟨a, ha, ⟨⟨hf, har⟩, _⟩, hdl⟩ := hx
    exact ⟨a, ha, ⟨⟨hf, har⟩, Nat.le_trans hdl (Nat.le_of_lt (Nat.lt_of_not_le h3))⟩, hdl⟩
  have hpend : ¬ t' ≤ o.deadline := fun h' => h3 (Nat.le_trans ht h')
  simp only [hon, hpend, Bool.false_eq_true, ↓reduceIte]
  split <;> simp

/-! ## Which obligations exist, as known on day `t` -/

def ackDays : Nat := 2
def restrictionReportDays : Nat := 1
def gapReportDays : Nat := 5

/-- Acknowledge each letter received by day `t`. -/
def ackObligations (log : List Message) (t : Day) : List Obligation :=
  (log.filterMap fun m =>
    match m.payload with
    | .letter id _ _ _ =>
      if m.knownAt t then some ⟨.acknowledge id, m.received, m.received + ackDays⟩ else none
    | _ => none).eraseDups

/-- Report each restriction we applied to `c` by day `t`. -/
def restrictionObligations (acts : List Done) (c : CustomerId) (t : Day) : List Obligation :=
  acts.filterMap fun a =>
    match a.deed with
    | .setStatus c' s =>
      if c' == c && s != .active && decide (a.day ≤ t) then
        some ⟨.reportRestriction c a.day, a.day, a.day + restrictionReportDays⟩
      else none
    | _ => none

/-- As known on day `t`, `c`'s account was less restricted on day `v` than the rules required. -/
def underRestricted (log : List Message) (acts : List Done) (c : CustomerId) (t v : Day) : Bool :=
  decide (severity (actualStatus acts c v) < severity (requiredStatus log t v c))

/-- The first day, from `v` to `t`, on which we knew day `v` was under-restricted. -/
def gapDiscovered (log : List Message) (acts : List Done) (c : CustomerId) (t v : Day) :
    Option Day :=
  (List.range' v (t + 1 - v)).find? fun t' => underRestricted log acts c t' v

/-- Contrary-to-duty: report each day that, as known on day `t`, was under-restricted. -/
def gapObligations (log : List Message) (acts : List Done) (c : CustomerId) (t : Day) :
    List Obligation :=
  (List.range (t + 1)).filterMap fun v =>
    if underRestricted log acts c t v then
      (gapDiscovered log acts c t v).map fun d => ⟨.reportGap c v, d, d + gapReportDays⟩
    else none

def obligations (log : List Message) (acts : List Done) (c : CustomerId) (t : Day) :
    List Obligation :=
  ackObligations log t ++ restrictionObligations acts c t ++ gapObligations log acts c t

/-- Every obligation known on day `t`, with its status on day `t`. -/
def report (log : List Message) (acts : List Done) (c : CustomerId) (t : Day) :
    List (Duty × ObStatus) :=
  (obligations log acts c t).map fun o => (o.duty, o.status acts t)

/-! ## Prohibitions -/

/-- `a` notifies `c` while their account is restricted. -/
def tipsOff (acts : List Done) (c : CustomerId) (a : Done) : Bool :=
  match a.deed with
  | .notifyCustomer c' => c' == c && actualStatus acts c a.day != .active
  | _ => false

def tippingOff (acts : List Done) (c : CustomerId) (t : Day) : List Done :=
  acts.filter fun a => decide (a.day ≤ t) && tipsOff acts c a

/-- A breach of a prohibition is permanent. -/
theorem tippingOff_permanent {acts : List Done} {c : CustomerId} {t t' : Day} {a : Done}
    (h : a ∈ tippingOff acts c t) (ht : t ≤ t') : a ∈ tippingOff acts c t' := by
  simp only [tippingOff, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨h.1, Nat.le_trans h.2.1 ht, h.2.2⟩

/-- `a` loosens `c`'s restriction below what the rules required on that day, as known that day. -/
def loosensEarly (log : List Message) (c : CustomerId) (a : Done) : Bool :=
  match a.deed with
  | .setStatus c' s =>
    c' == c && decide (severity s < severity (requiredStatus log a.day a.day c))
  | _ => false

/-- Judged by what we knew on the day: messages received later can't change the verdict. -/
theorem loosensEarly_ignores_later {log₁ log₂ : List Message} {c : CustomerId} {a : Done}
    (h : SameUpTo a.day log₁ log₂) : loosensEarly log₁ c a = loosensEarly log₂ c a := by
  unfold loosensEarly
  cases a.deed <;> simp [requiredStatus_congr h c]

/-- In particular, a revocation received later, even one backdated to before the lift,
does not excuse an early lift. -/
theorem loosensEarly_not_excused {log later : List Message} {c : CustomerId} {a : Done}
    (hlater : ∀ m ∈ later, a.day < m.received) :
    loosensEarly (log ++ later) c a = loosensEarly log c a := by
  apply loosensEarly_ignores_later
  intro m hm
  simp only [Message.knownAt, decide_eq_true_eq] at hm
  simp only [List.mem_append, or_iff_left_iff_imp]
  intro hl
  exact absurd hm (Nat.not_le.mpr (hlater m hl))

/-! ## Scenario

Example 4's messages, plus what the bank did. On day 14 the account was blocked under L-9,
which had applied since day 12, so days 12–13 were under-restricted: a gap to report by day 19.
L-11 applied on day 27 only but arrived on day 31: another gap, never reported.
-/

def acts : List Done := [
  ⟨.setStatus customer .suspended, 10⟩,
  ⟨.acknowledge "L-7", 11⟩,
  ⟨.reportRestriction customer, 11⟩,
  ⟨.setStatus customer .blocked, 14⟩,
  ⟨.reportRestriction customer, 15⟩,
  ⟨.acknowledge "L-9", 17⟩,                -- one day late
  ⟨.reportGap customer 12 13, 19⟩,          -- contrary-to-duty report, on time
  ⟨.setStatus customer .active, 25⟩,
  ⟨.acknowledge "L-11", 31⟩,                -- gap on day 27 never reported
  ⟨.setStatus customer .blocked, 40⟩,       -- restriction never reported
  ⟨.acknowledge "L-15", 40⟩,
  ⟨.notifyCustomer customer, 41⟩,           -- tipping off
  ⟨.setStatus customer .active, 46⟩
]

-- Our action log matches what example 4's daily reconciler did.
#guard [10, 14, 25, 40, 46].all fun d =>
  actualStatus acts customer d == (simulate scenario ⟨customer, .active⟩ days).foldl
    (fun s (d', s') => if d' ≤ d then s' else s) .active

#guard report scenario acts customer 50 == [
  (.acknowledge "L-7", .metOnTime),
  (.acknowledge "L-9", .metLate),
  (.acknowledge "L-11", .metOnTime),
  (.acknowledge "L-15", .metOnTime),
  (.reportRestriction customer 10, .metOnTime),
  (.reportRestriction customer 14, .metOnTime),
  (.reportRestriction customer 40, .overdue),
  (.reportGap customer 12, .metOnTime),
  (.reportGap customer 13, .metOnTime),
  (.reportGap customer 27, .overdue)
]

-- Snapshots over time: L-9's acknowledgement was pending on day 16 and met late on day 17.
#guard (report scenario acts customer 16).lookup (.acknowledge "L-9") == some .pending
#guard (report scenario acts customer 17).lookup (.acknowledge "L-9") == some .metLate

-- The gap on days 12–13 only became known on day 14, when L-9 arrived.
#guard (report scenario acts customer 13).lookup (.reportGap customer 12) == none
#guard (report scenario acts customer 14).lookup (.reportGap customer 12) == some .pending

#guard tippingOff acts customer 50 == [⟨.notifyCustomer customer, 41⟩]

-- Lifting L-9's block on day 23: the revocation was known but only effective from day 25.
def earlyLift : Done := ⟨.setStatus customer .active, 23⟩
#guard loosensEarly scenario customer earlyLift
#guard !loosensEarly scenario customer ⟨.setStatus customer .active, 25⟩

-- A revocation dated before the early lift but received after it still doesn't excuse it.
#guard loosensEarly (scenario ++ [⟨.revocation "L-9", 20, 30⟩]) customer earlyLift

-- Day 33: a correction says L-11 was issued in error, revoking it from day 27.
-- This backdated message does discharge the open gap obligation for day 27.
def withErratum : List Message := scenario ++ [⟨.revocation "L-11", 27, 33⟩]
#guard (report withErratum acts customer 32).lookup (.reportGap customer 27) == some .pending
#guard (report withErratum acts customer 34).lookup (.reportGap customer 27) == none

end Obligations
