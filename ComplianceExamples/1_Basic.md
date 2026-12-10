# Example 1: breach notification (`1_Basic.lean`)

## What this example shows

The rule: *"Notify the regulator after a breach, unless the data was encrypted. Log every breach internally."*

**The pattern every example follows.**

1. **Specification**: `Required`, an inductive relation with one constructor per rule. The encryption exception
   is a side condition on the notification rule.
2. **Evaluator**: `required`, a plain function returning `true` or `false`. This is the only thing that runs.
3. **Equivalence**: `required_iff` proves the function returns `true` exactly when the rules require the
   action.
4. **Properties**: theorems about the rule set, checked before any input arrives. Here: encrypted data never
   requires notification (`encrypted_never_notifies`), and without a breach nothing is required
   (`no_breach_nothing_required`).

**Incomplete facts.** The extraction step may not know whether there was a breach, or whether the data was
encrypted. `PartialFacts` allows each fact to be unknown. `assess` then answers *required*, *not required*, or
*undetermined* along with the questions that would settle it. `assess_sound` proves that a definite answer is
correct however the unknowns turn out. For example, known encryption settles notification even if it's unknown
whether there was a breach.

**Tests.** `#guard` lines check concrete answers. They run during `lake build`, which fails if an answer changes.

## Walkthrough

This walks through [`1_Basic.lean`](1_Basic.lean) from top to bottom. Each Lean construct is explained the first
time it appears and given a number in brackets, e.g. **[7]**. Later uses refer back to that number instead of
explaining it again.

This is the first of five walkthroughs. The others explain only what is new in each file, and continue the
numbering:

| Numbers | File |
| --- | --- |
| [1]–[37] | this file |
| [38]–[42] | [`2_AxiomPitfall.md`](2_AxiomPitfall.md) |
| [43]–[73] | [`3_Enforcement.md`](3_Enforcement.md) |
| [74]–[96] | [`4_Bitemporal.md`](4_Bitemporal.md) |
| [97]–[113] | [`5_Obligations.md`](5_Obligations.md) |

Proof states shown below (the lines above and below `⊢`) are Lean's real output, printed with
`trace_state`. Lines above `⊢` are what you have; the line after `⊢` is what is left to prove.

### Contents

| Lines | Part | Constructs introduced |
| --- | --- | --- |
| 1–18 | [File header](#file-header-lines-118) | [1]–[2] |
| 20–29 | [Facts and actions](#facts-and-actions-lines-2029) | [3]–[6] |
| 31–38 | [The rules: `Required`](#the-rules-required-lines-3138) | [7]–[9] |
| 40–53 | [Properties of the rules](#properties-of-the-rules-lines-4053) | [10]–[15] |
| 55–59 | [The evaluator: `required`](#the-evaluator-required-lines-5559) | [16]–[17] |
| 61–74 | [Evaluator equals rules: `required_iff`](#evaluator-equals-rules-required_iff-lines-6174) | [18]–[24] |
| 76–101 | [Partial information: types](#partial-information-types-lines-76101) | [25]–[28] |
| 103–116 | [The three-way evaluator: `assess`](#the-three-way-evaluator-assess-lines-103116) | [29]–[30] |
| 118–126 | [Soundness: `assess_sound`](#soundness-assess_sound-lines-118126) | [31]–[34] |
| 128–136 | [Examples](#examples-lines-128136) | [35]–[37] |

---

### File header (lines 1–18)

```lean
/-!
# Example 1: breach notification
...
-/

namespace Basic
```

**[1] Comments.** `/-! … -/` is a module comment, documentation for the whole file, written in Markdown.
`/-- … -/` (used further down) is a doc comment: it attaches to the declaration right after it and shows when
you hover that name in the editor. A plain `--` comment runs to the end of the line.

The module comment states the pattern every file in this repo follows: rules as an inductive relation, a plain
evaluator function, a theorem that the two agree, and theorems about the rule set.

**[2] `namespace Basic` … `end Basic`.** Everything between these lines gets the prefix `Basic.`, so
`Facts` is really `Basic.Facts`. That keeps names from clashing with the other example files, which define
their own `Facts`. `end Basic` on the last line closes the namespace.

### Facts and actions (lines 20–29)

```lean
structure Facts where
  breach    : Bool
  encrypted : Bool
  deriving Repr, DecidableEq

inductive Action
  | notifyRegulator
  | logInternally
  deriving Repr, DecidableEq
```

**[3] `structure … where`.** A record type with named fields. A `Facts` value holds two `Bool`s
(`true`/`false`). You read a field with a dot: `f.breach`. Lean prints a `Facts` value as
`{ breach := true, encrypted := false }`, and you can write it more briefly as `⟨true, false⟩` (see [36]).

**[4] `deriving Repr, DecidableEq`.** Asks Lean to generate standard code for the type:
- `Repr` lets Lean print values, e.g. in `#eval` output.
- `DecidableEq` gives an algorithm that decides whether two values are equal. That makes `==` available
  (used in [37]) and lets tactics such as `decide` settle equalities between values.

**[5] `inductive` as an enumeration.** `Action` has exactly two values, `notifyRegulator` and `logInternally`.
Each `|` line is a *constructor*, a way to make a value of the type. Here the constructors take no arguments, so
this is like an enum in other languages. Two facts about constructors matter later:
- different constructors are never equal (`notifyRegulator ≠ logInternally`);
- the list is complete: every `Action` is one of the two.

**[6] Dot shorthand `.notifyRegulator`.** The full name is `Action.notifyRegulator`. When Lean already knows the
expected type is `Action`, the leading dot is enough.

### The rules: `Required` (lines 31–38)

```lean
inductive Required : Facts → Action → Prop
  | notify (f : Facts) :
      f.breach = true → f.encrypted = false → Required f .notifyRegulator
  | log (f : Facts) :
      f.breach = true → Required f .logInternally
```

**[7] An inductive *statement*.** This is the same `inductive` keyword as [5], used for something else.
- `Required : Facts → Action → Prop` gives its type: it takes a `Facts`, then an `Action`, and produces a
  `Prop`. So `Required f a` is a statement, read "under facts `f`, action `a` is required."
- `Prop` is the type of statements. A *proof* of a statement is a value of that type. Building a value of type
  `Required f a` is the same thing as proving `Required f a`.
- Arguments are written with spaces, not parentheses: `Required f a`, not `Required(f, a)`.

**[8] Constructors as rules.** Each constructor is one rule.
- `notify (f : Facts) :` names the rule and says it applies to any facts `f`.
- `f.breach = true → f.encrypted = false → Required f .notifyRegulator` reads "if there was a breach, and if
  the data was not encrypted, then notifying the regulator is required." Chained arrows `A → B → C` are
  Lean's normal way to write "A and B imply C".
- So `Required.notify` works like a function. Give it the facts, a proof of `f.breach = true` and a proof of
  `f.encrypted = false`, and it returns a proof of `Required f .notifyRegulator`. That is how [22] uses it.
- `log` is the second rule: a breach requires internal logging.

**[9] The list is closed.** As with [5], these two constructors are the *only* ways to prove `Required`. That
is what makes the next two theorems possible: they show something is *not* required by checking that no rule
applies. Rules written as `axiom`s have no such list (see `2_AxiomPitfall.lean`).

### Properties of the rules (lines 40–53)

#### `encrypted_never_notifies`

```lean
theorem encrypted_never_notifies (f : Facts) (h : f.encrypted = true) :
    ¬ Required f .notifyRegulator := by
  intro hr
  cases hr with
  | notify _ he => simp_all
```

**[10] `theorem name (assumptions) : statement := by …`.**
- The parenthesised parts are assumptions: `f` is any facts, `h` is a proof that the data was encrypted.
- After the colon comes the claim: `¬ Required f .notifyRegulator`, "notifying the regulator is not
  required." `¬` means "not".
- `:= by` starts a *tactic proof*. Each line is a command that changes the current goal, until nothing is left
  to prove.

**[11] `¬` and `intro`.** In Lean, `¬ P` is defined as `P → False`: "if P held, we would have a
contradiction." `intro hr` assumes `P` and calls that assumption `hr`. The goal becomes `False`:

```
f  : Facts
h  : f.encrypted = true
hr : Required f Action.notifyRegulator
⊢ False
```

**[12] `cases hr with | rule names => …`.** Asks which rule built the proof `hr`, and opens one case per
rule that could have.
- `log` only ever produces `Required f .logInternally`. That can't equal `.notifyRegulator` (different
  constructors, [5]), so Lean drops that case by itself.
- Only `notify` remains. `| notify _ he =>` names what that rule needed: `_` leaves the breach proof unnamed
  (it isn't used), and `he` is the proof of `f.encrypted = false`. The rule's `f` gets no name, because Lean
  matches it with the `f` we already have.

```
case notify
f  : Facts
h  : f.encrypted = true
_  : f.breach = true
he : f.encrypted = false
⊢ False
```

**[13] `simp_all`.** Simplifies every hypothesis and the goal, using each hypothesis to rewrite the others.
`h` and `he` together give `true = false`, which simplifies to `False`, and that closes the goal.

In words: "Suppose notification were required. The only rule that requires it needs unencrypted data. The data
was encrypted. Contradiction."

#### `no_breach_nothing_required`

```lean
theorem no_breach_nothing_required (f : Facts) (h : f.breach = false) (a : Action) :
    ¬ Required f a := by
  intro hr
  cases hr <;> simp_all
```

This time the action `a` is arbitrary. The claim is that without a breach, *no* action is required.

- `intro hr` as in [11].
- `cases hr` as in [12], but this time neither case is dropped, because `a` could be either action.

**[14] `cases` without `with`.** Without names, Lean labels the new hypotheses `a✝`. The `✝` marks names you
can't type in later tactics. That's fine here, because `simp_all` doesn't need names:

```
case notify
f : Facts
h : f.breach = false
a✝¹ : f.breach = true
a✝ : f.encrypted = false
⊢ False

case log
f : Facts
h : f.breach = false
a✝ : f.breach = true
⊢ False
```

**[15] `t1 <;> t2`.** Runs `t2` on *every* goal that `t1` produces. Here `simp_all` closes both cases,
because each contains both `f.breach = false` and `f.breach = true`.

### The evaluator: `required` (lines 55–59)

```lean
def required (f : Facts) : Action → Bool
  | .notifyRegulator => f.breach && !f.encrypted
  | .logInternally   => f.breach
```

**[16] `def` with pattern matching.** `def` defines a function.
- `required (f : Facts) : Action → Bool` takes facts `f`, then an `Action`, and returns a `Bool`.
- The action argument has no name. Instead, the `|` lines match on it directly, one line per constructor
  ([5]). Lean checks that every constructor is covered.
- Lower-case `required` is a computation that returns `true` or `false`. Upper-case `Required` ([7]) is a
  statement that needs a proof. `required_iff` below connects them.

**[17] `&&` and `!`.** Boolean "and" and "not". `f.breach && !f.encrypted` is `true` exactly when there was a
breach and the data was not encrypted.

### Evaluator equals rules: `required_iff` (lines 61–74)

```lean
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
```

**[18] `↔` and `constructor`.** `A ↔ B` means "A if and only if B". `constructor` splits it into two goals:
`A → B` (Lean labels it `mp`) and `B → A` (`mpr`).

**[19] `·` (focus dot).** Each `·` starts the proof of one goal. The indented lines under it work only on that
goal, which must be finished before the next `·`.

**Direction 1: if the evaluator says `true`, a rule applies.**

**[20] `cases` on a value.** `cases a with` works like [12], but splits an ordinary value instead of a proof:
one case for each `Action`. Each case can contain several tactic lines, indented under its `=>`.

**[21] `simp [defs] at h`.** Simplifies hypothesis `h` (not the goal), unfolding the definitions listed in
brackets. In the `notifyRegulator` case:

```
-- before
h : required f Action.notifyRegulator = true
⊢ Required f Action.notifyRegulator
-- after `simp [required] at h`
h : f.breach = true ∧ f.encrypted = false
⊢ Required f Action.notifyRegulator
```

`simp` unfolded `required` and turned `(b && !e) = true` into the statement `b = true ∧ e = false`.
`∧` means "and".

**[22] `exact` and building a proof directly.** `exact t` closes the goal with the proof `t`.
`.notify f h.1 h.2` applies the rule from [8] like a function, using dot shorthand [6]. `h.1` and `h.2` are
the left and right halves of the `∧` in `h`.

**[23] `by` inside a term, and `simpa … using h`.** In the `logInternally` case, the second argument of
`.log` is a small proof written in place with `(by …)`. `simpa [required] using h` simplifies both `h` and the
needed statement, then closes it with `h`. Here it turns `required f .logInternally = true` into
`f.breach = true`.

**Direction 2: if a rule applies, the evaluator says `true`.**
`cases h with` as in [12], once per rule. Here neither case can be dropped, because `a` is unknown.

**[24] `simp` with hypotheses.** `simp [required, hb, he]` unfolds `required` and also uses `hb` and `he` as
rewrite rules: `hb : f.breach = true` replaces `f.breach` with `true`. The goal then computes to
`true = true`, and `simp` closes it.

### Partial information: types (lines 76–101)

```lean
structure PartialFacts where
  breach    : Option Bool
  encrypted : Option Bool
  deriving Repr, DecidableEq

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
```

`PartialFacts` is a structure [3] with derived instances [4]. `Question` is an enumeration [5].

**[25] `Option`.** `Option Bool` has three possible values: `none` (unknown), `some true` and `some false`.
That's how a fact the extraction step couldn't determine is represented.

**[26] A `def` that returns a `Prop`.** `Completes` returns a statement, not a value. It defines a phrase for
use in theorems: "`f` is one way the unknowns in `p` could turn out." It's the `∧` ([21]) of two parts.
- `∀ b, p.breach = some b → f.breach = b` reads "for every `b`: if `p` knows the breach value to be `b`, then
  `f` has that same value." When `p.breach` is `none`, the condition never holds, so `f.breach` can be
  anything.
- The second part says the same for `encrypted`.

**[27] Dotted names and `p.Completes f`.** Naming it `PartialFacts.Completes` puts it in the `PartialFacts`
namespace. Then for any `p : PartialFacts`, you can write `p.Completes f` instead of
`PartialFacts.Completes p f`. This is the same dot syntax as field access [3].

**[28] Constructors that carry data.** `Verdict` is mostly an enumeration, but `undetermined` takes an
argument: the list of questions that would settle the case. So `.undetermined [.wasDataEncrypted]` is one
`Verdict` value. Square brackets write a `List`, here of `Question`s using dot shorthand [6].

### The three-way evaluator: `assess` (lines 103–116)

```lean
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
```

The outer `|` lines match on the action, as in [16].

**[29] `match … with`.** Pattern matching on any value, inside a definition. `match p.breach with` checks
which of the three `Option Bool` values [25] it is.

**[30] Matching several values at once, and `_`.** `match p.breach, p.encrypted with` matches a pair. Each row
lists one pattern per value. `_` matches anything.
- Rows are tried top to bottom, and the first match wins. So `some false, _` handles every no-breach case
  before later rows are tried.
- The first two rows give `notRequired` as soon as *either* known fact rules notification out, even if the
  other fact is unknown.
- Lean rejects the definition if some combination isn't covered by any row.

### Soundness: `assess_sound` (lines 118–126)

```lean
theorem assess_sound (p : PartialFacts) (a : Action) (f : Facts) (hf : p.Completes f) :
    (assess p a = .required → Required f a) ∧
    (assess p a = .notRequired → ¬ Required f a) := by
  obtain ⟨hb, he⟩ := hf
  rw [← required_iff]
  obtain ⟨pb, pe⟩ := p
  cases a <;> rcases pb with _ | _ | _ <;> rcases pe with _ | _ | _ <;>
    simp_all [assess, required]
```

The statement says: take any partial facts `p` and any full facts `f` that fill in its unknowns ([26], [27]).
If `assess` says `required`, the rules really require the action. If it says `notRequired`, the rules really
don't. A definite answer can't be overturned by however the unknowns turn out. (`undetermined` makes no
claim.)

**[31] `obtain ⟨a, b⟩ := h`.** Splits `h` into its parts. `hf : p.Completes f` unfolds to an `∧` ([26]), so
this yields its two halves:

```
hb : ∀ (b : Bool), p.breach = some b → f.breach = b
he : ∀ (e : Bool), p.encrypted = some e → f.encrypted = e
⊢ (assess p a = Verdict.required → Required f a) ∧ (assess p a = Verdict.notRequired → ¬Required f a)
```

**[32] `rw [← thm]`.** `rw` rewrites the goal using an equation or `↔`. `required_iff` says
`required f a = true ↔ Required f a`. The `←` means "use it right to left": replace `Required f a` with
`required f a = true`:

```
⊢ (assess p a = Verdict.required → required f a = true) ∧
    (assess p a = Verdict.notRequired → ¬required f a = true)
```

This is why `required_iff` exists. The goal no longer mentions proofs of `Required`, only `Bool`
computations, and `simp` can work those out.

**[33] `obtain` on a structure.** `obtain ⟨pb, pe⟩ := p` is [31] applied to a structure value. It splits `p`
into its two fields, so `p` becomes `{ breach := pb, encrypted := pe }` everywhere. Now each field can be
split on its own.

**[34] `rcases x with _ | _ | _`.** `rcases` is a more flexible `cases`. `|` separates the cases. For an
`Option Bool`, three alternatives give `none`, `some false` and `some true`: the second constructor `some`
holds a `Bool`, and the remaining alternatives split that too.

**The last two lines together.** The `<;>` chain ([15]) splits the action (2 cases, [20]), then `pb`
(3 cases), then `pe` (3 cases), giving 2 × 3 × 3 = 18 concrete goals. On each one, `simp_all [assess, required]`
([13], [21]) computes `assess` and `required` for that combination and uses `hb` and `he` to fill in the known
parts of `f`. This is proof by checking every case, which works because each fact has only three possible
values.

### Examples (lines 128–136)

```lean
#guard required ⟨true, false⟩ .notifyRegulator
#guard !required ⟨true, true⟩ .notifyRegulator
#guard required ⟨true, true⟩ .logInternally
#guard assess ⟨some true, none⟩ .notifyRegulator == .undetermined [.wasDataEncrypted]
#guard assess ⟨none, some true⟩ .notifyRegulator == .notRequired

end Basic
```

**[35] `#guard`.** Evaluates a `Bool` while the file builds. If it comes out `false`, the build fails. That
makes these lines regression tests: `lake build` checks the theorems and these answers together.

**[36] `⟨…⟩` anonymous constructor.** Builds a structure [3] from its field values in declaration order.
`⟨true, false⟩` is `{ breach := true, encrypted := false }`. The expected type (`Facts` or `PartialFacts`)
comes from the function being called.

**[37] `==`.** Boolean equality: it returns a `Bool`, where `=` gives a statement ([7]). It's available
because the types derive `DecidableEq` ([4]).

The second line negates with `!` ([17]): with encrypted data, `required` must return `false` for notification.
The last line checks [30]: a known encryption fact settles notification even when the breach fact is unknown.

`end Basic` closes the namespace from [2].
