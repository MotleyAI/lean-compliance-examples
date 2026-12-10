# Example 5: obligations, deadlines and prohibitions (`5_Obligations.lean`)

## What this example adds

`Bitemporal` computes the status an account *should have*. Compliance also requires *doing* certain things by a
deadline, and *not doing* others. This example adds both, on top of `Bitemporal`'s messages.

**Our own action log.** `acts` records what the bank did and on which day: acknowledge a letter, set an account
status, file a report, notify the customer. Unlike incoming messages, we write it ourselves, so it is in order and
has a single time per entry. `actualStatus` replays it to get the status actually applied on any day.

**Obligations.** An obligation is a duty, the day it arose, and a deadline. As of day `t`, it is *pending*, *met
on time*, *met late* or *overdue*. Only a deed done after the obligation arose counts, so a report filed before
the restriction it reports doesn't count. Which obligations exist is derived from what we knew on day `t`:
- acknowledge each letter within 2 days of receiving it;
- report each restriction we applied within 1 day;
- **report a gap** (a contrary-to-duty obligation): if the account was less restricted on some day than the rules
  required, report it within 5 days of finding out. This duty exists only because the duty to restrict wasn't
  met, often through no fault of ours, e.g. a letter that arrived late.

Because obligations are derived from `requiredStatus`, they behave bitemporally too: a backdated correction can
remove an obligation, e.g. by showing there was no gap after all.

**Prohibitions.**
- **Tipping off**: notifying the customer while their account is restricted.
- **Loosening early**: lifting a restriction below what the rules required that day, as known that day.

**Proven.**
- Once met on time, always met on time (`Obligation.metOnTime_stable`). Once overdue, never on time again: at best
  met late (`Obligation.overdue_stable`).
- A tipping-off breach is permanent (`tippingOff_permanent`).
- Whether a lift was early depends only on what was known that day (`loosensEarly_ignores_later`). So a revocation
  received later, even one backdated to before the lift, can't excuse it (`loosensEarly_not_excused`).

**Scenario.** `Bitemporal`'s messages plus the bank's actions. `report` lists every obligation with its status
on a given day. The `#guard`s check a late acknowledgement, an unreported restriction, a gap reported on time, a
gap never reported, a tipping-off, an early lift, and a backdated correction that removes an open gap obligation.

## Walkthrough

This walks through [`5_Obligations.lean`](5_Obligations.lean). It continues the numbering of the earlier
walkthroughs and explains only what is new. A bracketed number refers to the explanation with that number:

| Numbers | File |
| --- | --- |
| [1]–[37] | [`1_Basic.md`](1_Basic.md) |
| [38]–[42] | [`2_AxiomPitfall.md`](2_AxiomPitfall.md) |
| [43]–[73] | [`3_Enforcement.md`](3_Enforcement.md) |
| [74]–[96] | [`4_Bitemporal.md`](4_Bitemporal.md) |
| [97]–[113] | this file |

The file imports `Bitemporal` [74] and opens both earlier namespaces at once (`open Enforcement Bitemporal`,
[75]). Most of the new material is in the proofs about deadlines. Proof states shown are Lean's real output.

### What we did (lines 35–61)

`Deed` and `Duty` are inductive types with data-carrying constructors [28]. `Done` and `Obligation` are
structures [3]. `severity` is like `Action.severity` [71].

```lean
def actualStatus (acts : List Done) (c : CustomerId) (v : Day) : Status :=
  acts.foldl (init := .active) fun s a =>
    match a.deed with
    | .setStatus c' s' => if c' == c && decide (a.day ≤ v) then s' else s
    | _ => s
```

**[97] `List.foldl` and named arguments.** `foldl` walks through a list from left to right, carrying a running
value.
- `(init := .active)` sets the starting value. This syntax passes an argument by its name, in any position.
- The function `fun s a => …` takes the running value `s` and the next element `a`, and returns the new running
  value.

Here the running value is the account status. Each `setStatus` for this customer, done by day `v`, replaces it;
every other deed leaves it as it is. The result is the status in effect on day `v`.

### Obligations and their status (lines 63–135)

`Duty.fulfilledBy` matches two arguments at once [44], with a catch-all row [30]. `Obligation.status` is an
`if`/`else if` chain [45] whose last test, `t ≤ o.deadline`, is a statement Lean can decide.

#### Met on time stays met on time

```lean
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
```

The plan: show that a deed counting as on time by day `t` still counts by the later day `t'` (`hon`). Then the
first `if` in `status` picks `.metOnTime`.

**[98] `at h ⊢`.** A tactic can work on several places at once. `⊢` stands for the goal. `unfold … at h ⊢` [53]
unfolds `status` in the hypothesis `h` and in the goal.

`have hon : … := by` [84] proves the intermediate fact with its own tactic block.

**[99] `by_cases h1 : P`.** Splits the proof in two: one case with `h1 : P` and one with `h1 : ¬P`. Unlike
`cases` [12], it works for any statement Lean can decide, not just a value of an inductive type.

**[100] Library lemmas, continued.** Added to the table in [82]:

| Lemma | Says |
| --- | --- |
| `decide_eq_true_eq` | `decide P = true` [77] is the same as `P` |
| `Nat.le_trans` | `a ≤ b → b ≤ c → a ≤ c` |
| `Nat.le_of_lt` | `a < b → a ≤ b` |
| `Nat.lt_of_not_le` | `¬ a ≤ b → b < a` |
| `Nat.not_le` | `¬ a ≤ b ↔ b < a` |
| `Bool.eq_false_iff` | `b = false ↔ b ≠ true` |
| `or_iff_left_iff_imp` | `(a ∨ b ↔ a) ↔ (b → a)` |
| `absurd` | from a proof of `a` and a proof of `¬a`, anything follows (compare [41]) |

**[101] Nested patterns follow the statement's shape.** In the `P` case, the `simp only` turns `h1` into:

```
h1 : ∃ x, x ∈ acts ∧ ((o.duty.fulfilledBy x.deed = true ∧ o.arises ≤ x.day) ∧ x.day ≤ t) ∧ x.day ≤ o.deadline
```

`obtain ⟨a, ha, ⟨⟨hf, har⟩, hat⟩, hdl⟩ := h1` [31] mirrors those brackets. It names the deed `a` and each part of
its proof. The `exact` [22] rebuilds the same shape for day `t'`. Only `hat : a.day ≤ t` changes: it becomes
`Nat.le_trans hat ht : a.day ≤ t'` [100].

**[102] `split at h`.** Like `split` [92], but for an `if` inside a hypothesis. In the `¬P` case, the first
`if` has been removed and `h` still contains the rest:

```
h : (if acts.any (counts o t) = true then ObStatus.metLate
    else if t ≤ o.deadline then ObStatus.pending else ObStatus.overdue) =
    ObStatus.metOnTime
```

`split at h` gives one case with `h : ObStatus.metLate = ObStatus.metOnTime`, and one where `h` is still an
`if`. The second `split at h` splits that `if` too.

**[103] `cases` on an impossible equation.** `h : ObStatus.metLate = ObStatus.metOnTime` can't be true, because
different constructors are never equal [5]. `cases h` looks for ways the equation could hold, finds none, and
closes the goal. In words: if the status was not met on time by any deed, it couldn't have been `.metOnTime`, so
this case doesn't happen.

#### Overdue never becomes on time

```lean
theorem Obligation.overdue_stable … :
    o.status acts t' = .overdue ∨ o.status acts t' = .metLate := by
  unfold Obligation.status at h ⊢
  by_cases h1 : acts.any (fun a => counts o t a && decide (a.day ≤ o.deadline)) = true
  · simp [h1] at h
  by_cases h2 : acts.any (counts o t) = true
  · simp [h1, h2] at h
  by_cases h3 : t ≤ o.deadline
  · simp [h1, h2, h3] at h
  have hon : … = false := by
    apply Bool.eq_false_iff.mpr
    intro hx
    apply h1
    …
  have hpend : ¬ t' ≤ o.deadline := fun h' => h3 (Nat.le_trans ht h')
  simp only [hon, hpend, Bool.false_eq_true, ↓reduceIte]
  split <;> simp
```

The conclusion uses `∨` [88].

**[104] Ruling out cases one at a time.** Each `by_cases` [99] is followed by a single bullet [19] that closes the
`P` case. Each closes because `h` becomes an impossible equation such as `.metOnTime = .overdue`, which `simp`
turns into `False`. The lines after the bullet continue in the `¬P` case. After three such steps, the proof knows
that on day `t` no deed counted at all and the deadline had passed (`h3 : ¬ t ≤ o.deadline`).

**[105] Proving a `Bool` is `false`, and `apply` with a negation.**
- `apply Bool.eq_false_iff.mpr` [81], [100] turns `… = false` into `… ≠ true`, which is `… = true → False` [50],
  [11].
- `intro hx` assumes it is `true` and leaves the goal `False`.
- `h1 : ¬ P` is `P → False`, so `apply h1` replaces the goal `False` with `P`.

So to show nothing counts on time by `t'`, the proof shows that anything counting on time by `t'` would already
have counted by `t`. That contradicts `h1`. The arithmetic step is
`Nat.le_trans hdl (Nat.le_of_lt (Nat.lt_of_not_le h3))` [100]: the deed was done by the deadline, and the deadline
is before `t`.

`hpend` proves a negation [11] with a function [57]: from `t' ≤ deadline` and `t ≤ t'`, it would follow that
`t ≤ deadline`, contradicting `h3`. With `hon` and `hpend`, only the last two branches of `status` remain, and
`split <;> simp` [92] shows they are `.metLate` or `.overdue`.

### Which obligations exist (lines 137–185)

`ackDays`, `restrictionReportDays` and `gapReportDays` are plain named numbers.

```lean
def ackObligations (log : List Message) (t : Day) : List Obligation :=
  (log.filterMap fun m =>
    match m.payload with
    | .letter id _ _ _ =>
      if m.knownAt t then some ⟨.acknowledge id, m.received, m.received + ackDays⟩ else none
    | _ => none).eraseDups
```

`filterMap` [95] turns each letter received by day `t` into an obligation.

**[106] `List.eraseDups`.** Removes repeated elements, keeping the first of each. A letter delivered twice then
creates one obligation, not two.

**[107] `!=`.** Boolean "not equal", the opposite of `==` [37]. Used in `s != .active` (line 156).

```lean
def gapDiscovered (log : List Message) (acts : List Done) (c : CustomerId) (t v : Day) :
    Option Day :=
  (List.range' v (t + 1 - v)).find? fun t' => underRestricted log acts c t' v
```

**[108] `List.range'`, `Nat` subtraction and `find?`.**
- `List.range' start n` is the `n` numbers from `start` on: `List.range' 3 4 = [3, 4, 5, 6]`. Here it lists the
  days `v` to `t`.
- Subtraction on `Nat` never goes below 0: `3 - 5 = 0`. When `v > t`, the list is empty.
- `l.find? p` returns the first element that passes `p`, as `some x`, or `none` if there is none. A `?` at the
  end of a function name usually means it returns an `Option` [25].

**[109] `map` on an `Option` and on a `List`.** `map f` applies `f` to what's inside:
- `(gapDiscovered …).map fun d => ⟨…⟩` (line 175) turns `some d` into `some` obligation and leaves `none` as
  `none`.
- `(obligations …).map fun o => (o.duty, o.status acts t)` (line 185) turns each obligation into a pair [94].

`obligations` joins three lists with `++` [96].

### Prohibitions (lines 187–227)

`tippingOff` uses `filter` [89]. `tippingOff_permanent` uses `at h ⊢` [98] and builds its result from parts of
`h`. Projections can be chained: `h.2.1` is the first part of the second part [22].

`loosensEarly_ignores_later` splits on the deed with `cases a.deed` [52] and uses `requiredStatus_congr` from
`Bitemporal` [86].

```lean
theorem loosensEarly_not_excused {log later : List Message} {c : CustomerId} {a : Done}
    (hlater : ∀ m ∈ later, a.day < m.received) :
    loosensEarly (log ++ later) c a = loosensEarly log c a := by
  apply loosensEarly_ignores_later
  intro m hm
  simp only [Message.knownAt, decide_eq_true_eq] at hm
  simp only [List.mem_append, or_iff_left_iff_imp]
  intro hl
  exact absurd hm (Nat.not_le.mpr (hlater m hl))
```

**[110] `∀ x ∈ l, …`.** Short for `∀ x, x ∈ l → …`. Here: every message in `later` was received after the day of
the deed.

**[111] `intro` sees through definitions.** After `apply` [81], the goal is
`SameUpTo a.day (log ++ later) log`. That doesn't look like a `∀`, but `SameUpTo` is defined as one [80], and
`intro m hm` unfolds it automatically. After the two `simp only` steps:

```
hm : m.received ≤ a.day
⊢ m ∈ later → m ∈ log
```

So the remaining goal is: a message received by the day of the deed and found in `later` must also be in `log`.
That can't happen, because everything in `later` arrived after that day. `absurd` [100] closes it from `hm`
and its negation.

### Scenario (lines 229–294)

End-of-line `--` comments [1] annotate the action log.

```lean
#guard [10, 14, 25, 40, 46].all fun d =>
  actualStatus acts customer d == (simulate scenario ⟨customer, .active⟩ days).foldl
    (fun s (d', s') => if d' ≤ d then s' else s) .active
```

**[112] A pattern in a `fun` argument.** `fun s (d', s') => …` takes two arguments. The second is a pair [94],
split into its parts on the spot. Here `foldl` [97] gets its starting value `.active` as an ordinary last
argument instead of by name.

```lean
#guard (report scenario acts customer 16).lookup (.acknowledge "L-9") == some .pending
```

**[113] `List.lookup`.** For a list of pairs, `l.lookup k` returns the second part of the first pair whose first
part is `k`, as an `Option` [25]. `report` returns `(duty, status)` pairs, so this reads one duty's status on a
given day, or `none` if that duty didn't exist yet.
