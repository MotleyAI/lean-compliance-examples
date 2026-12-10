/-!
# Example 2: why not write the rules as `axiom`s

Two rules taken from different sections of the same document, each reasonable on its own,
plus one extracted fact. Together they are inconsistent, so Lean proves anything — here,
that the account must be closed, which no rule mentions. Nothing warns you.

`1_Basic.lean` avoids this by making the rules constructors of an inductive relation:
a contradictory rule set then just relates some facts to several actions, which a theorem
about the rule set can detect.

`#print axioms must_close_account` lists every axiom a result depends on. In the other
examples it shows only Lean's standard axioms.
-/

namespace AxiomPitfall

axiom Incident : Type
axiom Breach : Incident → Prop
axiom Encrypted : Incident → Prop
axiom MustNotify : Incident → Prop
axiom MustCloseAccount : Incident → Prop

/-- Section 2: every breach is notified. -/
axiom general_rule : ∀ i, Breach i → MustNotify i
/-- Section 7: encrypted data is exempt. -/
axiom exempt_rule : ∀ i, Encrypted i → ¬ MustNotify i

/-- Extracted fact: an encrypted breach happened. -/
axiom incident : Incident
axiom incident_breach : Breach incident
axiom incident_encrypted : Encrypted incident

theorem rules_inconsistent : False :=
  exempt_rule incident incident_encrypted (general_rule incident incident_breach)

/-- Any conclusion at all now follows. -/
theorem must_close_account : MustCloseAccount incident :=
  rules_inconsistent.elim

end AxiomPitfall
