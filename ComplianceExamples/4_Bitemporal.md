# Example 4: messages over time (`4_Bitemporal.lean`)

## What this example adds

`Enforcement` checks one letter against one customer record. In practice, letters, revocations of letters and
corrections to customer records (KYC updates) arrive as messages over time: late, backdated, duplicated or out
of order. This example keeps `Enforcement`'s rules unchanged and adds time.

**Two times per message.**
- `effective` (valid time): when it takes effect in the world, e.g. the date on a court order.
- `received` (transaction time): when we learned about it.

**The question.** `requiredStatus log t v c` answers: *based on what we knew on day `t`, what status (active,
suspended, blocked) should customer `c`'s account have had on day `v`?* It uses only messages received by day `t`
and effective by day `v`:
- letters that haven't expired and haven't been revoked (a revocation counts whether it arrived before or after
  its letter);
- the latest version of the customer's record (a backdated correction replaces the version it corrects).

It runs `Enforcement`'s `evaluate` for each such letter against the record, and the most severe action wins.
Setting `t = v = today` drives operations. Varying them answers audit questions: was the suspension on day 10
justified by what we knew then (`t = v = 10`)? Was it needed, given what we know now (`t = 50`, `v = 10`)?

**Proven for every possible message log.**
- Arrival order doesn't matter (`requiredStatus_perm`).
- A duplicate delivery changes nothing (`requiredStatus_duplicate`).
- No look-ahead: the answer for day `t` uses only messages received by day `t` (`requiredStatus_ignores_later`).

All three follow from one theorem, `requiredStatus_congr`: two logs with the same messages received by day `t`
give the same answers for day `t`.

**The account.** `Account` holds the status the banking system enforces now. `reconcile` compares it with
`requiredStatus` for today and issues a command. `reconcile_converges` proves one step brings the account in line.
The reconciler must also run daily, not only when a message arrives: a letter can expire, or an already-received
revocation can take effect, with no new message.

**Scenario.** Eight messages for one customer: a letter delivered late, a backdated record correction that turns
an earlier match into a namesake, a revocation that arrives before its letter, and a letter that expires. The
`#guard`s check the reconciler's status changes and the audit queries. `hindsightGaps` lists the days where the
status required by what we knew then differs from what we now know was required.

## Walkthrough

This walks through [`4_Bitemporal.lean`](4_Bitemporal.lean). It continues the numbering of the earlier
walkthroughs and explains only what is new. A bracketed number refers to the explanation with that number:

| Numbers | File |
| --- | --- |
| [1]–[37] | [`1_Basic.md`](1_Basic.md) |
| [38]–[42] | [`2_AxiomPitfall.md`](2_AxiomPitfall.md) |
| [43]–[73] | [`3_Enforcement.md`](3_Enforcement.md) |
| [74]–[96] | this file |
| [97]–[113] | [`5_Obligations.md`](5_Obligations.md) |

Unlike the earlier files, this one has no inductive specification of its own. Proof states shown are Lean's
real output.

### Setup (lines 1–35)

```lean
import ComplianceExamples.«3_Enforcement»
...
namespace Bitemporal

open Enforcement
```

**[74] `import`.** Makes another file's definitions available. It must come before anything else in the file.
`ComplianceExamples.«3_Enforcement»` refers to the file `ComplianceExamples/3_Enforcement.lean`. A name can't
start with a digit, so the `«…»` quotes are needed around `3_Enforcement`. The earlier files needed no imports,
because everything they used is built into Lean.

**[75] `open`.** Lets you use names from a namespace [2] without its prefix: `evaluate` instead of
`Enforcement.evaluate`, `Action` instead of `Enforcement.Action`.

```lean
abbrev Day := Nat
abbrev LetterId := String
abbrev CustomerId := String
```

**[76] `abbrev`.** Gives an existing type a second name. A `Day` is just a `Nat` [71], so all the number
operations work on it. The name documents what the number means. It doesn't create a new type: Lean won't stop
you passing a `LetterId` where a `CustomerId` is expected.

### Messages (lines 37–59)

`Payload` is an inductive type whose constructors carry data [28], several fields each. `Message` is a
structure [3]. Doc comments [1] can sit on individual constructors and fields.

```lean
def Message.knownAt (m : Message) (t : Day) : Bool := decide (m.received ≤ t)

def Message.visible (m : Message) (t v : Day) : Bool :=
  m.knownAt t && decide (m.effective ≤ v)
```

**[77] `decide` as a function.** `m.received ≤ t` is a statement, but `knownAt` must return a `Bool`.
`decide (…)` converts a statement that can be decided [45] into `true` or `false`. This is the same idea as the
`decide` tactic [72], used here to compute a value rather than to prove something.

### Bitemporal queries (lines 61–116)

```lean
def revokes (t v : Day) (id : LetterId) (m : Message) : Bool :=
  m.visible t v && match m.payload with
    | .revocation id' => id' == id
    | _ => false
```

A `match` [29] can be part of a larger expression, here the right side of `&&`. The pattern
`.revocation id'` names the constructor's field [44]. The `'` is part of the name (`id'` is read "id prime").

```lean
def inForce (log : List Message) (t v : Day) (m : Message) : Bool :=
  m.visible t v && match m.payload with
    | .letter id _ _ expires =>
      expires.all (fun e => decide (v ≤ e)) && !log.any (revokes t v id)
    | _ => false
```

**[78] `List.any`, `List.all` and `Option.all`.** These take a test (a function returning `Bool`) and apply it
to the elements:
- `log.any p` is `true` if *some* element of `log` passes `p`.
- `days.all p` (line 334) is `true` if *every* element passes.
- For an `Option` [25], `expires.all p` is `true` if there is no value (`none`) or the value passes `p`. So a
  letter with no expiry date is in force on every day.

**[79] Partial application.** `revokes` takes four arguments. `revokes t v id` supplies only three, which gives a
function still waiting for the message `m`. That function is exactly the test `log.any` needs.

`log.any fun l => …` (line 102) passes an unnamed function [57] as the last argument without parentheses.

`requiredStatus` uses an `if`/`else if` chain [45], so the most severe action wins.

### Order independence and no look-ahead (lines 118–223)

```lean
def SameUpTo (t : Day) (log₁ log₂ : List Message) : Prop :=
  ∀ m : Message, m.knownAt t = true → (m ∈ log₁ ↔ m ∈ log₂)
```

**[80] `∈` and typed `∀`.** `m ∈ log` means "`m` is an element of the list `log`". `∀ m : Message,` is `∀`
[26] with the type written out. The statement says that any message received by day `t` is in one log exactly
when it is in the other. Messages received later can differ.

The goal of this section is `requiredStatus_congr`: logs that agree up to day `t` give the same
`requiredStatus` for day `t`. Arrival order, duplicates and look-ahead are then special cases.

#### The key lemma

```lean
theorem any_eq_of_sameUpTo {t : Day} {log₁ log₂ : List Message} (h : SameUpTo t log₁ log₂)
    {p : Message → Bool} (hp : ∀ m, p m = true → m.knownAt t = true) :
    log₁.any p = log₂.any p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨m, hm, hpm⟩
    exact ⟨m, (h m (hp m hpm)).mp hm, hpm⟩
  · ...
```

It says: if a test `p` only ever passes messages received by day `t` (`hp`), then `any p` gives the same answer
on both logs. The test itself is an argument, `{p : Message → Bool}`, so the lemma works for every such test.

**[81] `apply`.** `apply e` works backwards from the goal. If `e` proves "A implies the goal", `apply e`
replaces the goal with A. `Bool.eq_iff_iff` says `a = b ↔ (a = true ↔ b = true)`, so applying its `.mpr` [66]
turns an equation between two `Bool`s into an `↔`:

```
⊢ log₁.any p = true ↔ log₂.any p = true
```

**[82] Library lemmas.** Lean's standard library has many small facts, with names describing what they say.
They can be passed to `simp` and `rw` like hypotheses [24]. The ones used in this file:

| Lemma | Says |
| --- | --- |
| `List.any_eq_true` | `l.any p = true ↔ ∃ x, x ∈ l ∧ p x = true` |
| `Bool.and_eq_true` | `(a && b) = true` is the same as `a = true ∧ b = true` |
| `List.mem_cons` | `a ∈ b :: l ↔ a = b ∨ a ∈ l` |
| `List.mem_filter` | `x ∈ l.filter p ↔ x ∈ l ∧ p x = true` |
| `List.Perm.mem_iff` | a reordered list has the same elements |

After `simp only [List.any_eq_true]` [51]:

```
⊢ (∃ x, x ∈ log₁ ∧ p x = true) ↔ ∃ x, x ∈ log₂ ∧ p x = true
```

Each direction then takes the witness apart with `rintro` [65] and rebuilds it for the other log with `⟨…⟩` [56].
`h m (hp m hpm)` applies `h` like a function [40]: given the message and a proof that it was received by day `t`,
it returns `m ∈ log₁ ↔ m ∈ log₂`.

The `knownAt_of_…` lemmas that follow (lines 135–158) all show that a message passing one of the tests was
received by day `t`. They use only tools explained above: `simp only … at h` [21], [51] and `exact h.1` [22].

#### Lifting the lemma to `requiredStatus`

```lean
section congr

variable {t v : Day} {log₁ log₂ : List Message} (h : SameUpTo t log₁ log₂)
include h

theorem inForce_congr : inForce log₁ t v = inForce log₂ t v := by
  have key : ∀ id, log₁.any (revokes t v id) = log₂.any (revokes t v id) :=
    fun _ => any_eq_of_sameUpTo h fun _ hm => knownAt_of_revokes hm
  funext m
  simp only [inForce, key]
...
end congr
```

**[83] `section`, `variable` and `include`.**
- `variable` declares arguments once, and Lean adds them to each theorem in the section that uses them. So
  `inForce_congr` really takes `t`, `v`, `log₁`, `log₂` and `h`, though its statement doesn't list them.
- Lean adds a variable automatically only when the *statement* mentions it. `h` is used only inside the proofs,
  so `include h` tells Lean to add it everywhere anyway.
- `section congr` … `end congr` limits these declarations to the theorems in between. Unlike a namespace [2], a
  section doesn't change any names.

**[84] `have`.** Proves an intermediate fact inside a proof and gives it a name, here `key`. Its proof is a
term [40]: an unnamed function [57] that takes any `id` and applies the key lemma. `_` in `fun _ =>` is an
argument that isn't used. `have` without a name (line 222) calls the fact `this`.

**[85] `funext`.** `inForce log₁ t v` is still missing its message argument [79], so the goal says two
*functions* are equal. `funext m` reduces that to "they give the same result for any message `m`":

```
key : ∀ (id : LetterId), log₁.any (revokes t v id) = log₂.any (revokes t v id)
m : Message
⊢ inForce log₁ t v m = inForce log₂ t v m
```

`simp only [inForce, key]` then unfolds `inForce` and rewrites the revocation check with `key`. Both sides become
the same.

`currentKyc_congr` and `demands_congr` repeat this pattern. `demands_congr` rewrites with the two earlier
results (`rw [inForce_congr h, currentKyc_congr h]`, [32]) and handles each of its two nested `any`s with the key
lemma. Inside the section, those results take `h` as an argument.

**[86] What a section variable becomes outside.** After `end congr`, each theorem lists the variables it was
given. The output of `#check @requiredStatus_congr` shows them:

```
@requiredStatus_congr : ∀ {t v : Day} {log₁ log₂ : List Message},
  SameUpTo t log₁ log₂ → ∀ (c : CustomerId), requiredStatus log₁ t v c = requiredStatus log₂ t v c
```

The curly-brace variables are implicit [49]. `h` is an explicit argument, followed by the theorem's own `c`.
(`@` in `#check @name` shows implicit arguments too.)

#### The three consequences

```lean
theorem requiredStatus_perm {log₁ log₂ : List Message} (hp : log₁.Perm log₂)
    (t v : Day) (c : CustomerId) : requiredStatus log₁ t v c = requiredStatus log₂ t v c :=
  requiredStatus_congr (fun _ _ => hp.mem_iff) c
```

**[87] `List.Perm`.** `log₁.Perm log₂` says one list is a reordering of the other. `hp.mem_iff` (by [27]) says
they have the same elements. That gives `SameUpTo` for every day, so the `knownAt` premise is ignored (`_`).

```lean
theorem requiredStatus_duplicate {log : List Message} {m : Message} (hm : m ∈ log)
    (t v : Day) (c : CustomerId) : requiredStatus (m :: log) t v c = requiredStatus log t v c :=
  requiredStatus_congr (fun x _ => by
    simp only [List.mem_cons]
    exact ⟨fun | .inl hx => hx ▸ hm | .inr hx => hx, .inr⟩) c
```

**[88] `::`, `∨`, and a `fun` that matches.**
- `m :: log` is the list `log` with `m` added at the front.
- `A ∨ B` means "A or B". A proof of it is either `.inl a` (a proof of `A`) or `.inr b` (a proof of `B`).
- After `simp only [List.mem_cons]` [82], the goal is `x = m ∨ x ∈ log ↔ x ∈ log`. It's proved with
  `⟨…, …⟩` [56]:
  - Left to right, `fun | .inl hx => … | .inr hx => …` is a function that matches on its argument [29]. If
    `x = m`, it rewrites `hm` with that equation [58]; if `x ∈ log`, it returns it unchanged.
  - Right to left, `.inr` is used as a function: from `x ∈ log`, it builds `x = m ∨ x ∈ log`.

```lean
theorem requiredStatus_ignores_later (log : List Message) (t v : Day) (c : CustomerId) :
    requiredStatus log t v c = requiredStatus (log.filter (·.knownAt t)) t v c :=
  requiredStatus_congr (fun m hm => by simp [List.mem_filter, hm]) c
```

**[89] `List.filter` and `(·.f)`.** `log.filter p` keeps the elements that pass `p`. `(·.knownAt t)` is short for
`fun m => m.knownAt t`: the `·` marks where the argument goes. So the theorem compares the full log with only the
messages received by day `t`, and finds no difference.

`revoked_not_inForce` uses an unnamed `have` [84] and `List.any_eq_true` [82].

### Current account state and reconciliation (lines 225–270)

`Account` is a structure [3]. `Command.setStatus` carries data [28].

```lean
def reconcile (log : List Message) (today : Day) (acc : Account) : Command :=
  let target := requiredStatus log today today acc.customer
  if acc.status = target then .noChange else .setStatus target

def Account.apply (acc : Account) : Command → Account
  | .noChange    => acc
  | .setStatus s => { acc with status := s }
```

**[90] `let`.** `let x := e` names a value for use in the rest of the expression.

**[91] `{ s with field := value }`.** A copy of the structure `s` with some fields changed. Here it's the same
account with a new status. Line 295 uses it the same way to correct one field of an identity record.

```lean
theorem reconcile_converges (log : List Message) (today : Day) (acc : Account) :
    (acc.apply (reconcile log today acc)).status =
      requiredStatus log today today acc.customer := by
  simp only [reconcile]
  split <;> simp_all [Account.apply]
```

**[92] `split`.** When the goal contains an `if`, `split` makes one case where the condition holds and one where
it doesn't, and records which in a hypothesis:

```
case isTrue
h✝ : acc.status = requiredStatus log today today acc.customer
⊢ (acc.apply Command.noChange).status = requiredStatus log today today acc.customer

case isFalse
h✝ : ¬acc.status = requiredStatus log today today acc.customer
⊢ (acc.apply (Command.setStatus (requiredStatus log today today acc.customer))).status =
    requiredStatus log today today acc.customer
```

It also works on `match`. `simp_all` [13] closes both cases. The `h✝` name is explained in [14].

```lean
def simulate (log : List Message) (acc : Account) : List Day → List (Day × Status)
  | [] => []
  | d :: ds =>
    match reconcile log d acc with
    | .noChange    => simulate log acc ds
    | .setStatus s => (d, s) :: simulate log (acc.apply (.setStatus s)) ds
```

**[93] A recursive function.** `simulate` calls itself. A list is either empty, `[]`, or a first element followed
by the rest, `d :: ds` [88], and the function matches on which. Each recursive call is on the shorter list `ds`.
Lean checks this, so it knows `simulate` always finishes. A definition that might loop forever is rejected.

**[94] Pairs and `×`.** `Day × Status` is the type of pairs of a day and a status, and `(d, s)` is one such pair.
`Day × Status × Status` (line 266) is a triple.

```lean
def hindsightGaps (log : List Message) (now : Day) (c : CustomerId) (days : List Day) :
    List (Day × Status × Status) :=
  days.filterMap fun d =>
    let atTheTime := requiredStatus log d d c
    let inHindsight := requiredStatus log now d c
    if atTheTime = inHindsight then none else some (d, atTheTime, inHindsight)
```

**[95] `List.filterMap`.** Applies a function returning an `Option` [25] to each element. It keeps the `some`
results, unwrapped, and drops the `none`s. Here that keeps only days where the two answers differ.

### Scenario (lines 272–338)

The table in the comment above the scenario is Markdown, as module comments allow [1]. The scenario is a list
literal of `Message`s written with `⟨…⟩` [36], where the payload applies a constructor to its fields [28].

**[96] More list operations.** Used in the `#guard`s [35]:
- `List.range 51` is `[0, 1, …, 50]`.
- `scenario.reverse` reverses the order.
- `scenario ++ scenario` joins two lists, so every message is delivered twice.

The last `#guard` spot-checks the three consequences above on the scenario. The theorems already prove them for
every possible log.
