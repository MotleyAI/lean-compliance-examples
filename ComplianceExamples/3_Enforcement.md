# Example 3: enforcement letters (`3_Enforcement.lean`)

## What this example adds

A bank receives a letter (asset freeze, sanctions designation, or information request) naming a subject. It must
decide whether a customer is that subject, and if so, whether to block the account, suspend it, or do nothing.
At runtime, the LLM's only job is to turn the letter into a `Letter` value with normalized fields. Everything
after that is computed.

**How.** The decision has two stages. Each uses the four steps from `Basic` (specification, evaluator,
equivalence, properties):

1. **Identity.** Each identifying field (name, date of birth, national ID, passport, account number) of the
   subject and the customer is compared as *agree*, *conflict* or *unknown* (missing on either side). Rules in
   priority order turn this into a match level:
   - a conflicting national ID, passport or date of birth rules the customer out;
   - otherwise, an agreeing national ID, passport or account number confirms the match;
   - otherwise, agreeing name and date of birth make a probable match;
   - otherwise, an agreeing name with the date of birth missing is a possible match;
   - anything else is no match.
2. **Action.** The letter kind and the match level give the action. Freeze or sanctions: confirmed → block,
   probable → suspend. A possible match suspends under sanctions but not under a freeze. No match, or an
   information request → do nothing.

`evaluate` runs the two stages in sequence. `required_iff` proves it agrees with the combined rules.

**What's new compared with `Basic`.**

- **Priorities.** Each rule restates, as side conditions, that no higher-priority rule applies. So no two rules
  apply to the same case. Exceptions with priorities are common in regulations.
- **Consistency and coverage** of the whole rule set. Block, suspend and do nothing are alternative outcomes for
  one account, so any two different ones conflict (`Action.Conflicts`). The rules never require two conflicting
  actions (`required_consistent`), and always require some action (`required_total`), so exactly one. This is
  not true of every rule set: in `Basic`, a breach requires both notifying and logging, which don't conflict.
- **Safety properties**, proven for every letter and customer:
  - name and date of birth alone never block an account (`block_needs_strong_identifier`);
  - a customer with a conflicting national ID, passport or date of birth is never touched
    (`hardConflict_does_nothing`);
  - information requests never restrict an account (`informationRequest_does_nothing`);
  - sanctions are never treated more leniently than a freeze on the same subject
    (`freeze_no_stricter_than_sanctions`).

## Walkthrough

This walks through [`3_Enforcement.lean`](3_Enforcement.lean). It continues the numbering of the earlier
walkthroughs and explains only what is new. A bracketed number refers to the explanation with that number:

| Numbers | File |
| --- | --- |
| [1]–[37] | [`1_Basic.md`](1_Basic.md) |
| [38]–[42] | [`2_AxiomPitfall.md`](2_AxiomPitfall.md) |
| [43]–[73] | this file |
| [74]–[96] | [`4_Bitemporal.md`](4_Bitemporal.md) |
| [97]–[113] | [`5_Obligations.md`](5_Obligations.md) |

Proof states shown are Lean's real output.

### Identities and field comparison (lines 28–76)

```lean
structure Identity where
  fullName      : Option String := none
  dateOfBirth   : Option String := none
  ...
  deriving Repr, DecidableEq
```

**[43] Default field values.** `:= none` gives a field a default value. When you build an `Identity` with the
`{ … }` notation [73], any field you leave out gets its default. A letter that names only a passport can then
be written `{ passport := "P1234567" }`. `String` is text; `Option` is from [25].

`FieldCmp` is an enumeration [5].

```lean
def compareField : Option String → Option String → FieldCmp
  | some x, some y => if x = y then .agree else .conflict
  | _, _ => .unknown
```

**[44] Matching on several arguments, and binding variables.** Like [16], but this function's arguments have
no names, so each `|` line matches both of them at once, as `match` does in [30].
- `some x, some y` matches only when both sides are known. It also *names* the values inside, `x` and `y`, for
  use on the right of `=>`.
- `_, _` catches everything else: at least one side is `none`.

**[45] `if … then … else …`.** Picks one of two values.
- The condition can be a `Bool`, as in `if c.hardConflict then` (line 106), or a statement such as `x = y`.
- For a statement, Lean must be able to *decide* it. Equality of `String`s can be decided, much as
  `deriving DecidableEq` [4] makes it decidable for your own types.
- `else if` chains several tests, checked in order (line 106).

```lean
def compare (subject customer : Identity) : Comparison where
  name          := compareField subject.fullName customer.fullName
  ...
```

**[46] `def … where` for a structure value.** Defines a value of a structure type [3] by giving each field
with `:=`. `(subject customer : Identity)` declares two arguments of the same type at once.

```lean
namespace Comparison

def strongAgree (c : Comparison) : Bool :=
  c.nationalId == .agree || c.passport == .agree || c.accountNumber == .agree
...
end Comparison
```

**[47] A namespace inside the file.** Defining `strongAgree` inside `namespace Comparison` names it
`Comparison.strongAgree`. As in [27], that allows `c.strongAgree` for any `c : Comparison`. This is the same
effect as writing the dotted name out, just shorter when there are several such functions. Namespaces nest: the
full name is `Enforcement.Comparison.strongAgree` [2].

**[48] `||`.** Boolean "or". `==` is from [37].

### Identity matching: specification (lines 78–101)

```lean
inductive IdentityMatch : Comparison → MatchLevel → Prop
  | ruledOut {c : Comparison} :
      c.hardConflict = true → IdentityMatch c .noMatch
  | confirmed {c : Comparison} :
      c.hardConflict = false → c.strongAgree = true → IdentityMatch c .confirmed
  ...
  | nameDiffers {c : Comparison} :
      c.hardConflict = false → c.strongAgree = false →
      c.name ≠ .agree → IdentityMatch c .noMatch
```

Built like `Required` [7]–[9], with five rules.

**[49] Implicit arguments `{…}`.** Curly braces mark an argument Lean fills in by itself. In `Basic`, the rule
was used as `.notify f h.1 h.2` [22], with `f` passed explicitly. Here you write `.confirmed hh hs`, and Lean
works out `c` from the types of `hh` and `hs`. Theorems use the same notation (e.g. `{c : Comparison}` on
line 113).

**[50] `≠`.** `a ≠ b` means `¬ (a = b)` [11].

**How priority is expressed.** Each rule repeats the conditions that higher-priority rules must *not* meet.
`confirmed` requires `hardConflict = false`, so a hard conflict always wins. `probable` also requires
`strongAgree = false`, and so on. No two rules can apply to the same comparison, which is what makes the
evaluator below agree with them.

### Identity matching: evaluator and equivalence (lines 103–140)

`matchLevel` uses `if`/`else if` [45] and a two-value `match` [30].

The equivalence is proved in two halves, then combined. First, every result the rules allow is the one the
evaluator computes:

```lean
theorem IdentityMatch.eq_matchLevel {c : Comparison} {m : MatchLevel}
    (h : IdentityMatch c m) : matchLevel c = m := by
  cases h with
  | ruledOut hh => simp [matchLevel, hh]
  ...
  | nameDiffers hh hs hn =>
    simp only [matchLevel, hh, hs, Bool.false_eq_true, ↓reduceIte]
    cases hc : c.name <;> cases c.dob <;> simp_all
```

Most cases are `cases … with` [12] followed by `simp` with hypotheses [24].

**[51] `simp only […]`.** Plain `simp` uses a large built-in set of rewrite rules plus the ones you list.
`simp only` uses just the ones you list. That makes the step predictable and shows exactly what it relies on.
Two of the listed items are not definitions:
- `Bool.false_eq_true` is a library lemma: `(false = true)` is the same as `False`.
- `↓reduceIte` is a built-in simplification that replaces `if True then a else b` with `a`, and
  `if False then a else b` with `b`. The `↓` tells `simp` to try it before simplifying inside the `if`.

**[52] `cases h : expr`.** Splits on the value of an *expression*, not just a variable, and records which
value applies in a hypothesis named `h`. `cases hc : c.name` gives three cases with `hc : c.name = .agree`,
`hc : c.name = .conflict` and `hc : c.name = .unknown`. Without a name, as in `cases c.dob`, the value is
still split, but no hypothesis is kept.

Second, the rules allow the evaluator's result:

```lean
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
```

**[53] `unfold name`.** Replaces the function's name in the goal with its definition, so later steps can see
inside it:

```
⊢ IdentityMatch c
    (if c.hardConflict = true then MatchLevel.noMatch
    else
      if c.strongAgree = true then MatchLevel.confirmed
      else
        match c.name, c.dob with
        | FieldCmp.agree, FieldCmp.agree => MatchLevel.probable
        | FieldCmp.agree, FieldCmp.unknown => MatchLevel.possible
        | x, x_1 => MatchLevel.noMatch)
```

`cases hh : c.hardConflict` [52] then splits into `false` and `true`, and the bullets [19] handle each. In the
`false`/`false` branch, `cases hn : c.name <;> cases hd : c.dob` produces 3 × 3 = 9 goals, one per pair of
field values, such as:

```
case false.false.agree.unknown
hh : c.hardConflict = false
hs : c.strongAgree = false
hn : c.name = FieldCmp.agree
hd : c.dob = FieldCmp.unknown
⊢ IdentityMatch c
    (match FieldCmp.agree, FieldCmp.unknown with
    | FieldCmp.agree, FieldCmp.agree => MatchLevel.probable
    | FieldCmp.agree, FieldCmp.unknown => MatchLevel.possible
    | x, x_1 => MatchLevel.noMatch)
```

**[54] `all_goals first | … | …`.**
- `all_goals t` runs `t` on every open goal. Unlike `<;>` [15], it isn't tied to the goals of one tactic.
- `first | t1 | t2 | …` tries each tactic in turn and keeps the first one that works.
- Together they try each rule on each of the 9 goals.
- The third option, `(simp … at hh; done)`, covers a date-of-birth conflict. There `hh : c.hardConflict = false`
  is impossible, because `hardConflict` includes `dob == .conflict`. `simp` turns `hh` into `False`, which
  closes the goal. The parentheses group two tactics, and `;` runs them in sequence. `done` fails if any goal
  is left, so this option counts only when it really finishes the case.

**[55] Lean accepts a proof whose type matches after computing.** In the goal above, the `match` is still
written out. `exact .possible hh hs hn hd` proves `IdentityMatch c .possible`. Lean accepts it, because it
evaluates `match FieldCmp.agree, FieldCmp.unknown with …` to `.possible` while checking the types. The same
happens whenever a definition can be computed on concrete values.

The `by simp [hn]` in the last option builds a proof of `c.name ≠ .agree` in place [23].

The remaining two bullets use `simpa using` [23] with a constructed proof instead of a hypothesis. `simpa`
simplifies the goal's `if false = true then …` and closes it with the term.

```lean
theorem identityMatch_iff {c : Comparison} {m : MatchLevel} :
    IdentityMatch c m ↔ matchLevel c = m :=
  ⟨IdentityMatch.eq_matchLevel, fun h => h ▸ identityMatch_matchLevel c⟩
```

A term-mode proof [40]:

**[56] `⟨…⟩` for statements.** The anonymous constructor [36] works for any type with a single constructor.
That includes three kinds of statement:
- `A ↔ B`: `⟨proof of A → B, proof of B → A⟩`
- `A ∧ B`: `⟨proof of A, proof of B⟩`
- `∃ x, P x`: `⟨the value x, proof of P x⟩` [64]

Nested ones can be flattened: `⟨a, b, c⟩` means `⟨a, ⟨b, c⟩⟩`.

**[57] `fun x => …`.** An unnamed function. Here `fun h => …` takes a proof `h : matchLevel c = m` and
returns a proof of `IdentityMatch c m`, so it proves the `←` direction.

**[58] `h ▸ e`.** Uses the equation `h` to rewrite the type of `e`. `identityMatch_matchLevel c` proves
`IdentityMatch c (matchLevel c)`, and `h` says `matchLevel c = m`, so `h ▸ …` proves `IdentityMatch c m`. This is
the term-mode counterpart of `rw` [32].

### Actions: specification and evaluator (lines 142–195)

```lean
def LetterKind.restrictive : LetterKind → Bool
  | .assetFreeze | .sanctions => true
  | .informationRequest => false
```

**[59] Or-patterns.** `| .assetFreeze | .sanctions => true` gives two patterns one shared result.

```lean
inductive Decision : LetterKind → MatchLevel → Action → Prop
  | blockConfirmed {k : LetterKind} :
      k.restrictive = true → Decision k .confirmed .block
  ...
  | suspendPossibleSanctions : Decision .sanctions .possible .suspend
  | ignorePossibleFreeze : Decision .assetFreeze .possible .doNothing
  ...
```

**[60] Rules without conditions.** `suspendPossibleSanctions` has no arguments and no `→`. It is an
unconditional fact: under sanctions, a possible match means suspend. A rule can also fix some arguments
(`.sanctions`, `.possible`) while leaving others open with `{…}` [49], as `ignoreNoMatch` does for `k`.

`decideAction` is pattern matching on two arguments [44]. Its rows overlap, so the order matters [30]: the
information-request row comes first and wins.

```lean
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
      ...
```

**[61] `try t`.** Runs `t`, and if it fails, carries on as if nothing happened. After `cases h`, some rules
(such as `blockConfirmed`) leave the letter kind `k` open, so `cases k` splits it into three. Other rules (such
as `suspendPossibleSanctions`) have already fixed it, so `k` is no longer a variable and `cases k` fails. `try`
lets one `<;>` chain [15] handle both. The parentheses keep `try` applied to `cases k` only.

**[62] `subst h`.** `h : decideAction k m = a` says the variable `a` equals an expression. `subst h` replaces
`a` everywhere with that expression and drops `h`:

```
⊢ Decision k m (decideAction k m)
```

`cases k <;> cases m` then gives 3 × 4 = 12 concrete goals, and `all_goals first` [54] tries each rule on each.

**[63] `rfl`.** Proves `x = x`. Because of [55], it also proves any equation whose two sides compute to the
same value, e.g. `LetterKind.restrictive .sanctions = true`. That's the argument `.blockConfirmed rfl` needs.

### Putting it together (lines 197–219)

```lean
def Required (letter : Letter) (customer : Identity) (a : Action) : Prop :=
  ∃ m, IdentityMatch (compare letter.subject customer) m ∧ Decision letter.kind m a
```

**[64] `∃`.** "There exists". This reads: "there is a match level `m` such that the identity rules give `m`, and
the action rules turn `m` into `a`." Here `Required` is a `def` returning a statement [26], built from the two
inductive relations, not a new `inductive`.

```lean
theorem required_iff {l : Letter} {c : Identity} {a : Action} :
    Required l c a ↔ evaluate l c = a := by
  constructor
  · rintro ⟨m, hm, hd⟩
    rw [evaluate, identityMatch_iff.mp hm]
    exact decision_iff.mp hd
  · intro h
    exact ⟨_, identityMatch_matchLevel _, decision_iff.mpr h⟩
```

**[65] `rintro ⟨…⟩`.** `intro` [11] and `obtain` [31] in one step. Here it takes the `∃` apart, naming the
match level `m`, and splits the `∧` into `hm` and `hd`.

**[66] `.mp` and `.mpr`.** For a proof of `A ↔ B`, `.mp` is the `A → B` direction and `.mpr` is the `B → A`
direction. Each works like a function [40]. `identityMatch_iff.mp hm` turns `hm : IdentityMatch … m` into
`matchLevel … = m`.

**[67] `rw` with a definition and with a hypothesis.** `rw [evaluate, …]` first unfolds `evaluate` (giving a name
to `rw` unfolds it once), then rewrites with the equation `matchLevel … = m`, much as in [32]. The goal becomes
`decideAction l.kind m = a`, which is exactly what `decision_iff.mp hd` proves.

**[68] `_` in a term.** A placeholder for Lean to fill in. In `⟨_, identityMatch_matchLevel _, …⟩`, Lean infers
that the match level must be `matchLevel (compare l.subject c)`, and what to pass to `identityMatch_matchLevel`.

### Properties of the rule set (lines 221–277)

```lean
theorem required_unique {l : Letter} {c : Identity} {a₁ a₂ : Action}
    (h₁ : Required l c a₁) (h₂ : Required l c a₂) : a₁ = a₂ :=
  (required_iff.mp h₁).symm.trans (required_iff.mp h₂)
```

Names can carry subscripts such as `a₁` (typed `a\1` in the editor).

**[69] `.symm` and `.trans`.** For equations, `h.symm` turns `x = y` into `y = x`, and `h.trans h'` chains
`x = y` and `y = z` into `x = z`. Here `required_iff.mp h₁ : evaluate l c = a₁` is flipped to
`a₁ = evaluate l c`, then chained with `evaluate l c = a₂` to give `a₁ = a₂`. The rules require at most one
action, because the evaluator returns only one.

```lean
def Action.Conflicts (a b : Action) : Prop := a ≠ b

theorem required_consistent {l : Letter} {c : Identity} {a b : Action}
    (hab : a.Conflicts b) : ¬ (Required l c a ∧ Required l c b) := by
  rintro ⟨ha, hb⟩
  exact hab (required_unique ha hb)
```

`Conflicts` is a `def` returning a statement [26], written `a.Conflicts b` by [27]. It states consistency in its
general form: the rules never require two actions that can't both be carried out. Which pairs conflict depends on
the domain. Here the actions are alternative outcomes for one account, so any two different ones conflict (`≠`,
[50]), and consistency follows from `required_unique`. With actions that add up, such as notifying and logging in
`Basic`, `Conflicts` would list only the incompatible pairs.

In the proof, `rintro ⟨ha, hb⟩` [65] assumes both are required, leaving the goal `False` [11]. `hab : a ≠ b` is
`a = b → False` [50], so applying it to `required_unique ha hb : a = b` [40] closes the goal. Lean looks inside the
definition of `Conflicts` to see that `hab` is a function [55].

`required_total` proves the `∃` with `⟨_, required_iff.mpr rfl⟩`, using [56], [68], [66] and [63]: the
witness is whatever `evaluate` returns.

```lean
theorem matchLevel_eq_confirmed {c : Comparison} :
    matchLevel c = .confirmed ↔ c.hardConflict = false ∧ c.strongAgree = true := by
  unfold matchLevel
  cases c.hardConflict <;> cases c.strongAgree <;> simp
  cases c.name <;> cases c.dob <;> simp
```

**[70] Tactics after a `<;>` chain run on what is left.** The first chain splits into 4 cases and runs `simp` on
each. `simp` finishes three of them but only simplifies the fourth, without failing. That leftover goal is what
the second line works on:

```
case false.false
⊢ ¬(match c.name, c.dob with
      | FieldCmp.agree, FieldCmp.agree => MatchLevel.probable
      | FieldCmp.agree, FieldCmp.unknown => MatchLevel.possible
      | x, x_1 => MatchLevel.noMatch) =
      MatchLevel.confirmed
```

`block_needs_strong_identifier` is a term-mode chain [40] of `.mp` [66] and `.2` [22]. Its hypothesis
`h : evaluate l c = .block` is passed where `decideAction … = .block` is expected, which Lean accepts by [55].
`hardConflict_does_nothing` uses `cases hk : l.kind` [52].

```lean
def Action.severity : Action → Nat
  | .doNothing => 0
  | .suspend   => 1
  | .block     => 2

theorem freeze_no_stricter_than_sanctions (s c : Identity) :
    (evaluate ⟨.assetFreeze, s⟩ c).severity ≤ (evaluate ⟨.sanctions, s⟩ c).severity := by
  simp only [evaluate]
  cases matchLevel (compare s c) <;> decide
```

**[71] `Nat` and `≤`.** `Nat` is the natural numbers 0, 1, 2, …. `≤` and `<` compare them, and comparisons can
be decided.

**[72] The `decide` tactic.** Proves a statement that can be decided, by running the decision procedure on it.
After `cases`, each goal is fully concrete, e.g. the severities for a `.possible` match under freeze and under
sanctions. `decide` computes `0 ≤ 1` and finishes. It only works when no unknown variables are left.

The theorem holds for *every* subject and customer: `cases` on the computed match level covers all four
levels, so the specific identities don't matter.

### Examples (lines 279–311)

```lean
def ivan : Identity :=
  { fullName := "IVAN PETROV", dateOfBirth := "1980-04-12",
    passport := "P1234567", accountNumber := "40-1001" }

#guard evaluate ⟨.sanctions, { fullName := "IVAN PETROV", passport := "P1234567" }⟩ ivan
  == .block
```

**[73] `{ field := value, … }` and automatic `some`.** Builds a structure by naming fields, in any order. Fields
left out take their defaults [43], so `ivan` has no national ID. The fields have type `Option String`, but plain
strings are written: Lean converts a value to `some value` automatically when an `Option` is expected.

The `#guard` lines [35] build `Letter`s with `⟨kind, subject⟩` [36]. A `#guard` can run over several lines.
