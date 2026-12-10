# Lean compliance examples

Small, fully checked examples of encoding compliance and operations rules in Lean 4, for a
workflow where:

1. an LLM (with human review) turns a compliance document into Lean rules, once;
2. at runtime, an LLM turns messy inputs (letters, tickets, emails) into typed facts;
3. Lean-verified code decides which actions the rules require.

Lean only checks step 3. Whether the rules match the document and whether the facts match the
input are outside what Lean can check, so those need review and provenance. The examples
show what the checked part can guarantee.

## The pattern

Every example follows the same four steps:

1. **Specification**: the rules as an inductive relation, one constructor per rule. Exceptions
   and priorities are explicit side conditions.
2. **Evaluator**: a plain function computing the answer. It is the only thing that runs at runtime;
   no proof search per query.
3. **Equivalence**: a theorem, proven once, that the evaluator agrees with the specification.
4. **Properties of the rule set**: consistency (never two conflicting actions, such as block and do
   nothing; actions that add up, such as notify and log, can be required together), coverage where the
   actions are alternative outcomes (always exactly one), and
   [domain-specific safety properties](#domain-specific-safety-properties), all checked before any
   input arrives.

Rules are not written as `axiom`s: an inconsistent rule set would then let Lean prove anything.
`2_AxiomPitfall.lean` demonstrates this ([`2_AxiomPitfall.md`](ComplianceExamples/2_AxiomPitfall.md)).

### Domain-specific safety properties

These are theorems that state, in business terms, something the rules must always guarantee, such as
"name and date of birth alone never block an account". Each is proven for every possible input.

**Why they're needed.** The equivalence theorem proves that the evaluator matches the specification, but
not that the specification is right. If the LLM mistranslated a rule, the evaluator computes the wrong rule
faithfully. Consistency and coverage are generic: they catch contradictions and gaps, but not a rule that
is coherent and simply wrong. Domain properties are written separately from the rules, from what the
document is meant to achieve, and are checked against them. A mistranslated rule is likely to break one,
and then `lake build` fails before any real input arrives.

**Examples in this repo:**

| Theorem | Guarantees |
|---|---|
| `encrypted_never_notifies` (`Basic`) | The encryption exception really overrides the notification rule. |
| `block_needs_strong_identifier` (`Enforcement`) | Name and date of birth alone never block an account. |
| `hardConflict_does_nothing` (`Enforcement`) | A namesake with a conflicting passport, national ID or date of birth is never touched. |
| `informationRequest_does_nothing` (`Enforcement`) | An information request never restricts an account. |
| `freeze_no_stricter_than_sanctions` (`Enforcement`) | Sanctions are never handled more leniently than an asset freeze on the same subject. |
| `requiredStatus_ignores_later` (`Bitemporal`) | A decision on day `t` never uses information received after `t`. |
| `overdue_stable`, `tippingOff_permanent` (`Obligations`) | A missed deadline or a breach can't later be undone. |
| `loosensEarly_not_excused` (`Obligations`) | A later revocation, even a backdated one, can't excuse lifting a restriction early. |

**Why "safety".** In software verification, a safety property says that something bad never happens:
never block on a name alone, never use future information. A few of the theorems above are of other
kinds. `freeze_no_stricter_than_sanctions` is monotonicity (a stricter letter never gives a more lenient
action), and the stability theorems say that something can't change later.

**Where human review pays off.** Each property is a short claim that a compliance expert can check
against the source document without reading Lean. That is far easier than checking every rule line by
line. The limit is that the properties catch only the errors someone thought to guard against: they
narrow the space of undetected translation errors but don't close it.

## Examples

Each Lean file has a companion guide (the **Guide** column below). It starts with what the example adds and
how, in plain terms. Then it walks through the Lean code line by line, explaining each Lean construct the
first time it appears, so no prior Lean knowledge is needed. Read the guides in table order, starting with
[`1_Basic.md`](ComplianceExamples/1_Basic.md): each one explains only what is new.

| File | Guide | What it shows |
|---|---|---|
| [`1_Basic.lean`](ComplianceExamples/1_Basic.lean) | [`1_Basic.md`](ComplianceExamples/1_Basic.md) | Breach notification with an encryption exception. The four steps in their simplest form, plus three-valued answers (required / not required / undetermined, with the questions that would settle it) proven sound for partial facts. |
| [`2_AxiomPitfall.lean`](ComplianceExamples/2_AxiomPitfall.lean) | [`2_AxiomPitfall.md`](ComplianceExamples/2_AxiomPitfall.md) | Two reasonable rules written as axioms contradict each other, and Lean then proves an unrelated conclusion. |
| [`3_Enforcement.lean`](ComplianceExamples/3_Enforcement.lean) | [`3_Enforcement.md`](ComplianceExamples/3_Enforcement.md) | Does a customer match the subject of an enforcement letter (asset freeze, sanctions, information request)? If so, block, suspend or do nothing. Prioritized identity rules (a conflicting passport or date of birth overrides agreeing names), proofs of consistency and coverage, and properties such as "name and date of birth alone never block" and "sanctions are never treated more leniently than a freeze". |
| [`4_Bitemporal.lean`](ComplianceExamples/4_Bitemporal.lean) | [`4_Bitemporal.md`](ComplianceExamples/4_Bitemporal.md) | Builds on `Enforcement`. Letters, revocations and backdated KYC corrections arrive as messages with a valid time and a transaction time, often late or out of order. Proves that the result doesn't depend on arrival order or duplicate delivery, and that a decision on day `t` never uses messages received after `t`. Models the account's current status and a reconciler, and runs a scenario with audit queries ("what did we know then vs. what do we know now"). |
| [`5_Obligations.lean`](ComplianceExamples/5_Obligations.lean) | [`5_Obligations.md`](ComplianceExamples/5_Obligations.md) | Builds on `Bitemporal`. Duties with deadlines (acknowledge letters, report restrictions, where a report filed before the restriction doesn't count), a contrary-to-duty obligation (report any period the account was under-restricted, e.g. because a letter arrived late), and prohibitions (tipping off the customer; lifting a restriction the rules still required that day). Proves that a missed deadline can never become met on time, that a prohibition breach is permanent, and that a later backdated revocation can't excuse an early lift. Shows a backdated correction discharging an open obligation. |

The rules are invented for illustration and are not taken from any real regulation.

## Building

```sh
lake build
```

The build is the test suite: every theorem is checked, and the `#guard` lines evaluate the
scenarios and fail the build if any answer changes.

## Deploying

[`deploying/`](deploying/README.md) shows how to call the evaluators in production. It has two
runnable patterns: a compiled executable speaking JSON over stdio, and an in-process shared library
called through ctypes. Both come with Python clients and tests. It also covers verified Rust via
Aeneas.

## Related work

- [Catala](https://catala-lang.org/): a language for legislation built around exceptions with priorities.
- [s(CASP)](https://github.com/SWI-Prolog/sCASP): goal-directed answer set programming that gives a justification for each answer.
- [L4](https://github.com/legalese/l4-ide) and [Logical English](https://logicalcontracts.com/logical-english/): languages for encoding legal rules as logic.
- [HumanLean](https://humanlean.ai/) ([paper](https://www.sri.inf.ethz.ch/publications/yuhao26humanlean), ETH Zurich): AI agents that formalize mathematical papers in Lean so that each formal statement can be checked against the claim it came from. That is the same review problem as checking Lean rules against a compliance document.
