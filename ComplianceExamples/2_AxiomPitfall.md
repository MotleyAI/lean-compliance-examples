# Example 2: why rules aren't axioms (`2_AxiomPitfall.lean`)

## What this example shows

The other examples write rules as inductive relations. This file shows what goes wrong with the obvious
alternative, writing each rule as an `axiom` (a statement Lean accepts without proof).

Two reasonable rules are declared as axioms: "a breach requires notifying the regulator" and "encrypted data
never requires notification". Then an incident that is both a breach and encrypted is declared. The two rules now
contradict each other. Lean doesn't notice when they are declared. It then proves `False`, and from that
proves that the account must be closed, a conclusion no rule mentions. Every step of the proof is valid; the
assumptions are at fault.

An inductive relation assumes nothing: it only lists the ways a conclusion can be proved. A bad rule set
written that way gives wrong answers, which the property theorems can catch, but it can't make every statement
provable. `#print axioms` shows whether a theorem relies on any assumption of your own.

## Walkthrough

This walks through [`2_AxiomPitfall.lean`](2_AxiomPitfall.lean). It continues the numbering of
[`1_Basic.md`](1_Basic.md) and explains only what is new. A bracketed number refers to the explanation with that
number:

| Numbers | File |
| --- | --- |
| [1]–[37] | [`1_Basic.md`](1_Basic.md) |
| [38]–[42] | this file |
| [43]–[73] | [`3_Enforcement.md`](3_Enforcement.md) |
| [74]–[96] | [`4_Bitemporal.md`](4_Bitemporal.md) |
| [97]–[113] | [`5_Obligations.md`](5_Obligations.md) |

The module comment [1] and namespace [2] work as in `1_Basic.lean`.

### Undefined types and statements (lines 18–22)

```lean
axiom Incident : Type
axiom Breach : Incident → Prop
axiom Encrypted : Incident → Prop
axiom MustNotify : Incident → Prop
axiom MustCloseAccount : Incident → Prop
```

**[38] `axiom name : type`.** Declares that something of that type exists, without defining it.
- `axiom Incident : Type` says "there is a type called `Incident`." Unlike a `structure` [3] or an
  `inductive` [5], nothing says what an incident contains.
- `axiom Breach : Incident → Prop` says "for each incident there is a statement `Breach i`" [7]. Nothing says
  when that statement is true. Compare `Required` [7], whose constructors [8] list exactly how it can be
  proved.

### Rules and facts as axioms (lines 24–32)

```lean
axiom general_rule : ∀ i, Breach i → MustNotify i
axiom exempt_rule : ∀ i, Encrypted i → ¬ MustNotify i

axiom incident : Incident
axiom incident_breach : Breach incident
axiom incident_encrypted : Encrypted incident
```

**[39] Axioms that state rules.** When the type of an axiom is a statement, the axiom *assumes* that statement
is true. Lean accepts it without proof.
- `general_rule` reads "for every incident `i`, if `i` is a breach, the regulator must be notified." The
  `∀ i,` form was introduced in [26].
- `exempt_rule` reads "for every incident, if it is encrypted, notification is not required." `¬` is
  from [11].
- The last three lines assume one incident exists, and that it is both a breach and encrypted.

Each rule is reasonable on its own. Together they make a contradiction, and Lean has no way to notice that at
the time they are declared.

### Deriving the contradiction (lines 34–35)

```lean
theorem rules_inconsistent : False :=
  exempt_rule incident incident_encrypted (general_rule incident incident_breach)
```

**[40] A proof written as a term.** There is no `by` here, so this is not a tactic proof [10]. The proof is a
single expression, built by applying rules like functions, as in [22]:
- A `∀ i, …` statement works like a function that takes an `i`. A `P → Q` statement works like a function
  that takes a proof of `P` and returns a proof of `Q`.
- `general_rule incident incident_breach` gives `general_rule` the incident and a proof that it is a breach.
  The result is a proof of `MustNotify incident`.
- `exempt_rule incident incident_encrypted` gives a proof of `¬ MustNotify incident`, which is
  `MustNotify incident → False` [11].
- Applying that to the proof of `MustNotify incident` returns a proof of `False`.

So the theorem says the assumptions themselves are contradictory.

### Proving anything (lines 37–39)

```lean
theorem must_close_account : MustCloseAccount incident :=
  rules_inconsistent.elim
```

**[41] `False.elim`.** From a proof of `False`, `False.elim` proves any statement at all. The dot syntax from
[27] lets you write `rules_inconsistent.elim` for `False.elim rules_inconsistent`. Here it proves that the
account must be closed, which no rule mentions. Lean gives no warning: every step is valid; only the
assumptions are at fault.

That is why `1_Basic.lean` writes its rules as an inductive relation instead [9]. Its constructors define what
counts as a proof of `Required`, but assume nothing. A bad rule set can then give wrong answers, but it can't
make `False` provable.

### Checking which axioms a result uses

**[42] `#print axioms`.** The module comment mentions this command. It isn't in the file, but you can run it
in the editor or a scratch file. It lists every axiom a theorem depends on, however indirectly. Output for
this file and for two theorems from the other examples:

```
'AxiomPitfall.must_close_account' depends on axioms: [AxiomPitfall.Breach,
 AxiomPitfall.Encrypted,
 AxiomPitfall.Incident,
 AxiomPitfall.MustCloseAccount,
 AxiomPitfall.MustNotify,
 AxiomPitfall.exempt_rule,
 AxiomPitfall.general_rule,
 AxiomPitfall.incident,
 AxiomPitfall.incident_breach,
 AxiomPitfall.incident_encrypted]
'Basic.assess_sound' depends on axioms: [propext, Quot.sound]
'Bitemporal.requiredStatus_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`propext`, `Quot.sound` and `Classical.choice` are Lean's three standard axioms, which ordinary mathematics in
Lean relies on. If one of your own axioms appears in this list, the result depends on something you assumed
rather than proved.
