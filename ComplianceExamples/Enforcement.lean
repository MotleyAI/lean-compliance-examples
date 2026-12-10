/-!
# Example 2: enforcement letters

A letter (asset freeze, sanctions designation or information request) names a subject.
We decide whether a customer record is that subject, then whether to block the account,
suspend it, or do nothing. The rules are illustrative, not taken from any real regulation.

**Identity rules**, in priority order:
1. A conflicting national ID, passport or date of birth rules the customer out.
   (A conflicting account number does not: one person can hold several accounts.)
2. Otherwise, an agreeing national ID, passport or account number confirms the match.
3. Otherwise, agreeing name and date of birth make a probable match.
4. Otherwise, an agreeing name with the date of birth missing on either side is a possible match.
5. Anything else is no match.

**Action rules**:
- An information request never restricts the account (it is answered separately).
- Freeze or sanctions: confirmed → block; probable → suspend pending review.
- A possible match suspends under sanctions (strict liability), but not under a freeze.
- No match → do nothing.

The LLM's job is to turn the letter into a `Letter` value with normalized fields. Everything
from there on is computed by `evaluate`, which is proven equal to the rules below.
-/

namespace Enforcement

/-! ## Identities and field comparison -/

/-- Identifying details, from a letter or a customer record. Strings are pre-normalized
(upper case, ISO 8601 dates). -/
structure Identity where
  fullName      : Option String := none
  dateOfBirth   : Option String := none
  nationalId    : Option String := none
  passport      : Option String := none
  accountNumber : Option String := none
  deriving Repr, DecidableEq

/-- How one field compares; `unknown` when either side lacks it. -/
inductive FieldCmp
  | agree
  | conflict
  | unknown
  deriving Repr, DecidableEq

def compareField : Option String → Option String → FieldCmp
  | some x, some y => if x = y then .agree else .conflict
  | _, _ => .unknown

structure Comparison where
  name          : FieldCmp
  dob           : FieldCmp
  nationalId    : FieldCmp
  passport      : FieldCmp
  accountNumber : FieldCmp
  deriving Repr, DecidableEq

def compare (subject customer : Identity) : Comparison where
  name          := compareField subject.fullName customer.fullName
  dob           := compareField subject.dateOfBirth customer.dateOfBirth
  nationalId    := compareField subject.nationalId customer.nationalId
  passport      := compareField subject.passport customer.passport
  accountNumber := compareField subject.accountNumber customer.accountNumber

namespace Comparison

/-- Some strong identifier agrees. -/
def strongAgree (c : Comparison) : Bool :=
  c.nationalId == .agree || c.passport == .agree || c.accountNumber == .agree

/-- Something that identifies a person conflicts: these are different people. -/
def hardConflict (c : Comparison) : Bool :=
  c.nationalId == .conflict || c.passport == .conflict || c.dob == .conflict

end Comparison

/-! ## Identity matching: specification -/

inductive MatchLevel
  | confirmed
  | probable
  | possible
  | noMatch
  deriving Repr, DecidableEq

/-- Each constructor is one rule; the side conditions encode the priority order. -/
inductive IdentityMatch : Comparison → MatchLevel → Prop
  | ruledOut {c : Comparison} :
      c.hardConflict = true → IdentityMatch c .noMatch
  | confirmed {c : Comparison} :
      c.hardConflict = false → c.strongAgree = true → IdentityMatch c .confirmed
  | probable {c : Comparison} :
      c.hardConflict = false → c.strongAgree = false →
      c.name = .agree → c.dob = .agree → IdentityMatch c .probable
  | possible {c : Comparison} :
      c.hardConflict = false → c.strongAgree = false →
      c.name = .agree → c.dob = .unknown → IdentityMatch c .possible
  | nameDiffers {c : Comparison} :
      c.hardConflict = false → c.strongAgree = false →
      c.name ≠ .agree → IdentityMatch c .noMatch

/-! ## Identity matching: evaluator -/

def matchLevel (c : Comparison) : MatchLevel :=
  if c.hardConflict then .noMatch
  else if c.strongAgree then .confirmed
  else match c.name, c.dob with
    | .agree, .agree   => .probable
    | .agree, .unknown => .possible
    | _, _             => .noMatch

theorem IdentityMatch.eq_matchLevel {c : Comparison} {m : MatchLevel}
    (h : IdentityMatch c m) : matchLevel c = m := by
  cases h with
  | ruledOut hh => simp [matchLevel, hh]
  | confirmed hh hs => simp [matchLevel, hh, hs]
  | probable hh hs hn hd => simp [matchLevel, hh, hs, hn, hd]
  | possible hh hs hn hd => simp [matchLevel, hh, hs, hn, hd]
  | nameDiffers hh hs hn =>
    simp only [matchLevel, hh, hs, Bool.false_eq_true, ↓reduceIte]
    cases hc : c.name <;> cases c.dob <;> simp_all

theorem identityMatch_matchLevel (c : Comparison) : IdentityMatch c (matchLevel c) := by
  unfold matchLevel
  cases hh : c.hardConflict
  · cases hs : c.strongAgree
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hn : c.name <;> cases hd : c.dob
      all_goals first
        | exact .probable hh hs hn hd
        | exact .possible hh hs hn hd
        | (simp [Comparison.hardConflict, hd] at hh; done)
        | exact .nameDiffers hh hs (by simp [hn])
    · simpa using IdentityMatch.confirmed hh hs
  · simpa using IdentityMatch.ruledOut hh

theorem identityMatch_iff {c : Comparison} {m : MatchLevel} :
    IdentityMatch c m ↔ matchLevel c = m :=
  ⟨IdentityMatch.eq_matchLevel, fun h => h ▸ identityMatch_matchLevel c⟩

/-! ## Actions: specification -/

inductive LetterKind
  | assetFreeze
  | sanctions
  | informationRequest
  deriving Repr, DecidableEq

inductive Action
  | block
  | suspend
  | doNothing
  deriving Repr, DecidableEq

/-- Whether this kind of letter restricts accounts at all. -/
def LetterKind.restrictive : LetterKind → Bool
  | .assetFreeze | .sanctions => true
  | .informationRequest => false

inductive Decision : LetterKind → MatchLevel → Action → Prop
  | blockConfirmed {k : LetterKind} :
      k.restrictive = true → Decision k .confirmed .block
  | suspendProbable {k : LetterKind} :
      k.restrictive = true → Decision k .probable .suspend
  | suspendPossibleSanctions : Decision .sanctions .possible .suspend
  | ignorePossibleFreeze : Decision .assetFreeze .possible .doNothing
  | ignoreNoMatch {k : LetterKind} : Decision k .noMatch .doNothing
  | ignoreInformationRequest {m : MatchLevel} : Decision .informationRequest m .doNothing

/-! ## Actions: evaluator -/

def decideAction : LetterKind → MatchLevel → Action
  | .informationRequest, _ => .doNothing
  | _, .noMatch            => .doNothing
  | _, .confirmed          => .block
  | _, .probable           => .suspend
  | .sanctions, .possible  => .suspend
  | .assetFreeze, .possible => .doNothing

theorem decision_iff {k : LetterKind} {m : MatchLevel} {a : Action} :
    Decision k m a ↔ decideAction k m = a := by
  constructor
  · intro h
    cases h <;> (try cases k) <;> simp_all [decideAction, LetterKind.restrictive]
  · intro h
    subst h
    cases k <;> cases m
    all_goals first
      | exact .blockConfirmed rfl
      | exact .suspendProbable rfl
      | exact .suspendPossibleSanctions
      | exact .ignorePossibleFreeze
      | exact .ignoreNoMatch
      | exact .ignoreInformationRequest

/-! ## Putting it together -/

/-- A letter as extracted from the source document. -/
structure Letter where
  kind    : LetterKind
  subject : Identity
  deriving Repr, DecidableEq

/-- The rules require action `a` on this customer's account. -/
def Required (letter : Letter) (customer : Identity) (a : Action) : Prop :=
  ∃ m, IdentityMatch (compare letter.subject customer) m ∧ Decision letter.kind m a

def evaluate (letter : Letter) (customer : Identity) : Action :=
  decideAction letter.kind (matchLevel (compare letter.subject customer))

theorem required_iff {l : Letter} {c : Identity} {a : Action} :
    Required l c a ↔ evaluate l c = a := by
  constructor
  · rintro ⟨m, hm, hd⟩
    rw [evaluate, identityMatch_iff.mp hm]
    exact decision_iff.mp hd
  · intro h
    exact ⟨_, identityMatch_matchLevel _, decision_iff.mpr h⟩

/-! ## Properties of the rule set -/

/-- The actions are alternative outcomes for one account; the rules require at most one. -/
theorem required_unique {l : Letter} {c : Identity} {a₁ a₂ : Action}
    (h₁ : Required l c a₁) (h₂ : Required l c a₂) : a₁ = a₂ :=
  (required_iff.mp h₁).symm.trans (required_iff.mp h₂)

/-- Two actions that can't both be carried out. Here any two different outcomes conflict.
Where actions add up instead (in `Basic`, a breach requires both notifying and logging),
only some pairs would. -/
def Action.Conflicts (a b : Action) : Prop := a ≠ b

/-- Consistency: the rules never require two conflicting actions. -/
theorem required_consistent {l : Letter} {c : Identity} {a b : Action}
    (hab : a.Conflicts b) : ¬ (Required l c a ∧ Required l c b) := by
  rintro ⟨ha, hb⟩
  exact hab (required_unique ha hb)

/-- Coverage: every letter and customer gets some action, so with `required_unique`, exactly one. -/
theorem required_total (l : Letter) (c : Identity) : ∃ a, Required l c a :=
  ⟨_, required_iff.mpr rfl⟩

theorem matchLevel_eq_confirmed {c : Comparison} :
    matchLevel c = .confirmed ↔ c.hardConflict = false ∧ c.strongAgree = true := by
  unfold matchLevel
  cases c.hardConflict <;> cases c.strongAgree <;> simp
  cases c.name <;> cases c.dob <;> simp

theorem decideAction_eq_block {k : LetterKind} {m : MatchLevel} :
    decideAction k m = .block ↔ k.restrictive = true ∧ m = .confirmed := by
  cases k <;> cases m <;> simp [decideAction, LetterKind.restrictive]

/-- Name and date of birth alone never block an account. -/
theorem block_needs_strong_identifier {l : Letter} {c : Identity}
    (h : evaluate l c = .block) : (compare l.subject c).strongAgree = true :=
  (matchLevel_eq_confirmed.mp (decideAction_eq_block.mp h).2).2

/-- A customer with a conflicting national ID, passport or date of birth is never touched. -/
theorem hardConflict_does_nothing {l : Letter} {c : Identity}
    (h : (compare l.subject c).hardConflict = true) : evaluate l c = .doNothing := by
  cases hk : l.kind <;> simp [evaluate, matchLevel, h, hk, decideAction]

/-- Information requests never restrict an account. -/
theorem informationRequest_does_nothing {l : Letter} {c : Identity}
    (h : l.kind = .informationRequest) : evaluate l c = .doNothing := by
  simp [evaluate, h, decideAction]

def Action.severity : Action → Nat
  | .doNothing => 0
  | .suspend   => 1
  | .block     => 2

/-- Sanctions are never treated more leniently than an asset freeze on the same subject. -/
theorem freeze_no_stricter_than_sanctions (s c : Identity) :
    (evaluate ⟨.assetFreeze, s⟩ c).severity ≤ (evaluate ⟨.sanctions, s⟩ c).severity := by
  simp only [evaluate]
  cases matchLevel (compare s c) <;> decide

/-! ## Examples -/

/-- Customer record from KYC. -/
def ivan : Identity :=
  { fullName := "IVAN PETROV", dateOfBirth := "1980-04-12",
    passport := "P1234567", accountNumber := "40-1001" }

-- Passport agrees: confirmed → block.
#guard evaluate ⟨.sanctions, { fullName := "IVAN PETROV", passport := "P1234567" }⟩ ivan
  == .block

-- Account number agrees, name spelled differently: still confirmed.
#guard evaluate ⟨.assetFreeze, { fullName := "IWAN PETROW", accountNumber := "40-1001" }⟩ ivan
  == .block

-- Name and date of birth only: probable → suspend.
#guard evaluate ⟨.assetFreeze, { fullName := "IVAN PETROV", dateOfBirth := "1980-04-12" }⟩ ivan
  == .suspend

-- Name only: a freeze does nothing, sanctions suspend.
#guard evaluate ⟨.assetFreeze, { fullName := "IVAN PETROV" }⟩ ivan == .doNothing
#guard evaluate ⟨.sanctions, { fullName := "IVAN PETROV" }⟩ ivan == .suspend

/-- A namesake: name and date of birth agree but the passport conflicts. -/
def namesake : Identity :=
  { fullName := "IVAN PETROV", dateOfBirth := "1980-04-12", passport := "P7654321" }

#guard evaluate ⟨.sanctions, namesake⟩ ivan == .doNothing

-- Full match on an information request: nothing happens to the account.
#guard evaluate ⟨.informationRequest, ivan⟩ ivan == .doNothing

end Enforcement
