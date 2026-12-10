/-!
# Example 1: breach notification

Rule (illustrative): *"Notify the regulator after a breach, unless the data was encrypted.
Log every breach internally."*

The pattern used throughout this repository:

1. **Specification** — the rules as an inductive relation, one constructor per rule.
   A bad rule set cannot make the logic inconsistent (compare `2_AxiomPitfall.lean`).
2. **Evaluator** — a plain function that computes the answer.
3. **Equivalence** — a theorem, proven once, that the evaluator agrees with the specification.
4. **Properties of the rule set** — theorems checked before any input arrives.

At runtime only the evaluator runs. No proof search is needed per query.
-/

namespace Basic

/-- Facts extracted from an incident report. -/
structure Facts where
  breach    : Bool
  encrypted : Bool
  deriving Repr, DecidableEq

inductive Action
  | notifyRegulator
  | logInternally
  deriving Repr, DecidableEq

/-! ## Specification -/

/-- One constructor per rule. -/
inductive Required : Facts → Action → Prop
  | notify (f : Facts) :
      f.breach = true → f.encrypted = false → Required f .notifyRegulator
  | log (f : Facts) :
      f.breach = true → Required f .logInternally

/-! ## Properties of the rule set -/

/-- The encryption exception really overrides the notification rule. -/
theorem encrypted_never_notifies (f : Facts) (h : f.encrypted = true) :
    ¬ Required f .notifyRegulator := by
  intro hr
  cases hr with
  | notify _ he => simp_all

/-- Without a breach, nothing is required. -/
theorem no_breach_nothing_required (f : Facts) (h : f.breach = false) (a : Action) :
    ¬ Required f a := by
  intro hr
  cases hr <;> simp_all

/-! ## Evaluator -/

def required (f : Facts) : Action → Bool
  | .notifyRegulator => f.breach && !f.encrypted
  | .logInternally   => f.breach

/-- The evaluator agrees with the specification. -/
theorem required_iff (f : Facts) (a : Action) :
    required f a = true ↔ Required f a := by
  constructor
  · intro h
    cases a with
    | notifyRegulator =>
      simp [required] at h
      exact .notify f h.1 h.2
    | logInternally => exact .log f (by simpa [required] using h)
  · intro h
    cases h with
    | notify hb he => simp [required, hb, he]
    | log hb => simp [required, hb]

/-! ## Partial information

Extraction often leaves facts unknown. The evaluator then answers in three ways, and for an
undetermined case names the questions that would settle it.
-/

/-- Facts where any field may be unknown (`none`). -/
structure PartialFacts where
  breach    : Option Bool
  encrypted : Option Bool
  deriving Repr, DecidableEq

/-- `f` is one way the unknowns in `p` could turn out. -/
def PartialFacts.Completes (p : PartialFacts) (f : Facts) : Prop :=
  (∀ b, p.breach = some b → f.breach = b) ∧ (∀ e, p.encrypted = some e → f.encrypted = e)

inductive Question
  | wasThereABreach
  | wasDataEncrypted
  deriving Repr, DecidableEq

inductive Verdict
  | required
  | notRequired
  | undetermined (ask : List Question)
  deriving Repr, DecidableEq

def assess (p : PartialFacts) : Action → Verdict
  | .logInternally =>
    match p.breach with
    | some true  => .required
    | some false => .notRequired
    | none       => .undetermined [.wasThereABreach]
  | .notifyRegulator =>
    match p.breach, p.encrypted with
    | some false, _          => .notRequired
    | _,          some true  => .notRequired
    | some true,  some false => .required
    | none,       some false => .undetermined [.wasThereABreach]
    | some true,  none       => .undetermined [.wasDataEncrypted]
    | none,       none       => .undetermined [.wasThereABreach, .wasDataEncrypted]

/-- A definite verdict holds however the unknowns turn out. -/
theorem assess_sound (p : PartialFacts) (a : Action) (f : Facts) (hf : p.Completes f) :
    (assess p a = .required → Required f a) ∧
    (assess p a = .notRequired → ¬ Required f a) := by
  obtain ⟨hb, he⟩ := hf
  rw [← required_iff]
  obtain ⟨pb, pe⟩ := p
  cases a <;> rcases pb with _ | _ | _ <;> rcases pe with _ | _ | _ <;>
    simp_all [assess, required]

/-! ## Examples -/

#guard required ⟨true, false⟩ .notifyRegulator
#guard !required ⟨true, true⟩ .notifyRegulator
#guard required ⟨true, true⟩ .logInternally
#guard assess ⟨some true, none⟩ .notifyRegulator == .undetermined [.wasDataEncrypted]
#guard assess ⟨none, some true⟩ .notifyRegulator == .notRequired

end Basic
