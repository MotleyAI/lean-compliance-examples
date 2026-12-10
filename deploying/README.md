# Deploying the rules

How to run the evaluators from the examples (`evaluate`, `requiredStatus`, `report`) in production,
from Python or Rust. This folder is a separate Lake package that depends on the examples by path
and shares their dependency checkouts.

Lean compiles to C and from there to native code, so the evaluators run as ordinary compiled
functions with no proof search at runtime. Lean has no official Python bindings. The Python
packages that do exist (LeanDojo, PyPantograph, lean-interact) drive the Lean elaborator for
theorem proving; they are not meant for calling compiled functions. There is also no Lean-to-Rust
compiler. The established routes are:

| Target | Route | Use it when | Example here |
|---|---|---|---|
| [Python](#python-compiled-lean-behind-a-json-interface) | [Executable, JSON over stdio](#executable-json-over-stdio) | Default; also works from any other language | `Main.lean`, `SubprocessClient` |
| [Python](#python-compiled-lean-behind-a-json-interface) | [Shared library, C shim, ctypes](#shared-library-c-shim-ctypes) | You need in-process calls (latency, no child process) | `ffi/`, `FfiClient` |
| [Rust](#rust-verified-with-aeneas) | Rust code proven equal to the Lean evaluator | The deployed code has to be Rust | none yet |

## Python: compiled Lean behind a JSON interface

Both Python routes run the code Lean compiles from the examples, and both call the same Lean
function, `ComplianceDeploy.handle : String → String`
([`ComplianceDeploy/Api.lean`](ComplianceDeploy/Api.lean)). It takes a JSON request and returns a
JSON reply. The routes differ only in how the string gets there: through a pipe to a separate
process, or through a function call in the same process. So the JSON interface and the Python
models below apply to both. The JSON layer is the only hand-written code between the caller and
the verified evaluators.

### The JSON interface

[`ComplianceDeploy/Json.lean`](ComplianceDeploy/Json.lean) derives `ToJson`/`FromJson` for the rule
types, without touching the example files. The derived encoding:

- a structure is an object with one key per field: `{"kind": "sanctions", "subject": {...}}`;
- a constructor without arguments is a string: `"assetFreeze"`, `"block"`;
- a constructor with arguments is a one-key object: `{"revocation": {"letterId": "L-9"}}`;
- an `Option` structure field may be omitted or `null`, but an `Option` constructor argument
  must be present (`"expires": null`);
- a `Nat` is a JSON number; negative numbers are rejected.

A request is an object with an `"op"` key plus the arguments; the reply is `{"ok": result}` or
`{"error": message}`. Bad input gives an error reply, never a crash.

| `op` | Arguments | Result | Lean function |
|---|---|---|---|
| `evaluate` | `letter`, `customer` | an action: `"block"`, `"suspend"`, `"doNothing"` | `Enforcement.evaluate` |
| `requiredStatus` | `log`, `knownOn` (transaction day), `day` (valid day), `customer` | a status: `"active"`, `"suspended"`, `"blocked"` | `Bitemporal.requiredStatus` |
| `report` | `log`, `acts`, `customer`, `day` | a list of `{"duty": ..., "status": ...}` | `Obligations.report` |

```json
{"op": "evaluate", "letter": {"kind": "sanctions", "subject": {"passport": "P1234567"}},
 "customer": {"fullName": "IVAN PETROV", "passport": "P1234567"}}
→ {"ok": "block"}

{"op": "requiredStatus", "knownOn": 10, "day": 10, "customer": "C-1001", "log": [
  {"payload": {"kycUpdate": {"customer": "C-1001", "record": {"fullName": "IVAN PETROV"}}},
   "effective": 0, "received": 0},
  {"payload": {"letter": {"id": "L-7", "kind": "sanctions",
                          "subject": {"fullName": "IVAN PETROV"}, "expires": null}},
   "effective": 10, "received": 10}]}
→ {"ok": "suspended"}

{"op": "report", "customer": "C-1001", "day": 3, "log": [
  {"payload": {"letter": {"id": "L-1", "kind": "informationRequest", "subject": {},
                          "expires": null}}, "effective": 0, "received": 0}],
 "acts": [{"deed": {"acknowledge": {"letterId": "L-1"}}, "day": 1}]}
→ {"ok": [{"duty": {"acknowledge": {"letterId": "L-1"}}, "status": "metOnTime"}]}
```

### Python models

[`python/compliance_deploy/models.py`](python/compliance_deploy/models.py) mirrors the types as
Pydantic models. Field names are snake_case in Python and camelCase on the wire. A constructor
without arguments is an enum member. A constructor with arguments is a wrapper model whose single
field is named after the constructor. Each Lean inductive is a union of its wrappers. Invalid data
is rejected before it is sent, and Lean checks it again on arrival.

```python
from compliance_deploy.models import (
    Identity, KycUpdateArgs, KycUpdatePayload, Letter, LetterArgs, LetterKind, LetterPayload,
    Message,
)

ivan = Identity(full_name="IVAN PETROV", passport="P1234567")
letter = Letter(kind=LetterKind.SANCTIONS, subject=Identity(passport="P1234567"))

# Bitemporal.Payload.letter "L-7" .sanctions {...} none, effective day 10, received day 10
log = [
    Message(payload=KycUpdatePayload(kyc_update=KycUpdateArgs(customer="C-1001", record=ivan)),
            effective=0, received=0),
    Message(payload=LetterPayload(letter=LetterArgs(id="L-7", kind=LetterKind.SANCTIONS,
                                                    subject=Identity(full_name="IVAN PETROV"))),
            effective=10, received=10),
]
```

[`python/tests/scenario.py`](python/tests/scenario.py) builds the full scenarios of examples 4 and 5
this way, including the actions log (`Done`, `Deed`) used by `report`.

Both clients below take these models and return them: `evaluate`, `required_status` and `report`
correspond to the three `op`s.

### Executable, JSON over stdio

[`Main.lean`](Main.lean) is a `lean_exe` that reads one JSON request per line on stdin and writes one
reply per line on stdout. A caller starts it once and keeps it running, the same model as Lean's
REPL and language server: a long-lived process speaking JSON over stdio.

```bash
cd deploying
lake build compliance-server
echo '{"op":"evaluate","letter":{"kind":"assetFreeze","subject":{"fullName":"A"}},"customer":{"fullName":"A"}}' \
  | .lake/build/bin/compliance-server
# {"ok":"doNothing"}
```

```python
from pathlib import Path

from compliance_deploy import SubprocessClient

with SubprocessClient(Path(".lake/build/bin/compliance-server")) as rules:
    print(rules.evaluate(letter, ivan))                   # Action.BLOCK
    print(rules.required_status(log, 10, 10, "C-1001"))   # Status.SUSPENDED
```

(`letter`, `ivan` and `log` are from the [Python models](#python-models) example.)

**Shipping it.** The binary is about 120 MB because it statically links the `Lean` package for
`Lean.Json`. It needs no Lean installation at runtime: copy `.lake/build/bin/compliance-server` into
the image. Its only dependency is glibc 2.17 or later on x86-64 Linux, so it runs on any mainstream
distribution but not on musl-based images such as Alpine. Build on the same architecture you deploy
to.

**Concurrency and failure.** `SubprocessClient` serializes calls with a lock, so for parallelism run
several processes. If the process dies, every later call raises `ComplianceError` with its exit code,
and the client does not restart it. A long-running service should catch that and start a new
client. The same binary can sit behind an HTTP server or a queue worker in any language.

**Pros:** no FFI, no shared runtime state; a crash can't take down the caller; any language can
call it.

**Cons:** a child process to manage, plus a pipe round trip and JSON parsing per call. Measured on a
laptop: about 11 µs per small `evaluate` request, including Pydantic serialization, and about 50 µs
for `requiredStatus` over example 4's eight-message log.

### Shared library, C shim, ctypes

Lean's officially supported "reverse FFI": mark a function `@[export some_c_name]`, build the library
as a shared object, initialize the Lean runtime once, then call it from C. Here `handle` is exported
as `compliance_handle`.

```bash
cd deploying
ffi/build.sh    # prints the path of ffi/build/libcompliance.so
```

The script builds Lake's `shared` facet for this package and for the examples, then links them with
[`ffi/shim.c`](ffi/shim.c) into `ffi/build/libcompliance.so`. It also copies `libleanshared.so` from
the toolchain, so `ffi/build/` contains four libraries:

| File | Contents |
|---|---|
| `libcompliance.so` | the shim; this is what Python loads |
| `libcompliance__deploy_ComplianceDeploy.so` | `handle` and the JSON layer |
| `libcompliance__examples_ComplianceExamples.so` | the rules from the examples |
| `libleanshared.so` | the Lean runtime and standard library (about 240 MB) |

The shim is needed because ctypes can't call `lean.h`'s `static inline` helpers (`lean_string_cstr`,
`lean_dec_ref`, `lean_io_result_is_ok`). It exposes a plain C API instead:

```c
int   compliance_init(void);                     // once per process
char* compliance_handle_json(const char* json);  // free with compliance_free
void  compliance_free(char*);
```

`compliance_init` calls `lean_initialize()` (rather than `lean_initialize_runtime_module()`, because the
code imports the `Lean` package), then runs the module initializer that Lake generates
(`initialize_compliance__deploy_ComplianceDeploy`), then `lean_io_mark_end_initialization()`. Threads
other than the one that initialized must call `lean_initialize_thread()` first; the shim does this
on the first call from each thread.

```python
from pathlib import Path

from compliance_deploy import FfiClient

rules = FfiClient(Path("ffi/build/libcompliance.so"))
print(rules.evaluate(letter, ivan))                   # Action.BLOCK
print(rules.required_status(log, 10, 10, "C-1001"))   # Status.SUSPENDED
```

`FfiClient` is safe to share between threads, and every instance in a process uses the same
runtime.

Keeping the exported signature `String → String` (JSON in and out) is deliberate. Exporting
functions over the rule types directly would mean building and reading Lean objects in C: every
structure, `Option` and `List` is a reference-counted `lean_object*`, enums are `uint8_t`, and `Nat`
may be a big number. Getting reference counts wrong there corrupts memory silently.

**Shipping it.** `libcompliance.so` is linked with an rpath of `$ORIGIN`, so it finds the other
three in its own directory. Copy the folder as a whole and keep the four files together. Moving
`libcompliance.so` on its own breaks loading. The glibc requirement is the same as for the
executable: 2.17 or later, x86-64 Linux, no musl.

**Pros:** in-process, no child process. A small request takes about 2 µs inside the library and
7 µs including Pydantic.

**Cons:** the Lean runtime lives in your process, and only once per process; a native crash takes the
caller down; the generated symbol names (`initialize_<package>_<module>`) change with package and
module names.

### Tests

Requires elan (the Lean toolchain is picked up from `lean-toolchain`), a C compiler and
[uv](https://docs.astral.sh/uv/).

```bash
cd deploying/python
uv run pytest
```

This builds the Lean package, the executable and the shared library. The Lean build runs
[`DeployTests.lean`](DeployTests.lean), which checks that every type round-trips through JSON and
that `handle` gives the same answers as calling the evaluators directly on every day of the example
scenarios. pytest then runs the examples' checks through both clients
([`tests/test_rules.py`](python/tests/test_rules.py)), along with error handling, a dead server
process and concurrent calls ([`tests/test_errors.py`](python/tests/test_errors.py)).

## Rust: verified with Aeneas

Nothing in the Python section applies here: there is no JSON layer and no compiled Lean at runtime.
There is no Lean backend that emits Rust. The established route runs the other way:
[Aeneas](https://github.com/AeneasVerif/aeneas) translates Rust into Lean, where you prove it correct.

1. Write the evaluator in (safe) Rust: enums for `LetterKind`, `Action`, `MatchLevel`; structs for
   `Identity`, `Comparison`; `fn evaluate(letter: &Letter, customer: &Identity) -> Action`.
2. Charon extracts the crate's MIR to an `.llbc` file; Aeneas turns it into pure Lean definitions
   (`Result`-valued, with explicit overflow checks).
3. In Lean, prove the translation equal to the existing evaluator, for example
   `∀ l c, rust.evaluate l c = ok (Enforcement.evaluate (toSpec l) (toSpec c))`, where `toSpec`
   maps the translated types to the example's types.
4. All the theorems about `Enforcement.evaluate` (consistency, coverage, "name and date of birth
   alone never block") then hold for the Rust code. The trusted base is Charon, Aeneas and
   `rustc`, not a hand-written translator.

Microsoft uses Aeneas this way to verify its SymCrypt Rust code against Lean specifications.
Things to know before starting:

- It supports a subset of Rust: structs, enums, `Option`, `Box`, `Vec` and slices, machine integers,
  loops, and borrows. Iterator chains (`filter_map`, `any`) are best written as loops or need
  Aeneas models. Support for `String` is limited, so IDs are usually passed as `Vec<u8>` or as
  integers.
- `Nat` becomes `u64`/`usize`, so the proofs carry no-overflow conditions. Lean's `Nat` subtraction
  stops at zero (`t + 1 - v` in example 5), so the Rust side needs `saturating_sub` or an explicit
  guard.
- The Aeneas Lean library pins its own Lean and Mathlib versions. The proof project has to use
  those, which can differ from the ones this repository uses.
- Installing it needs Nix, or OCaml/opam for Aeneas plus a pinned Rust nightly for Charon.

There is no runnable example of this route here yet, because it needs that toolchain installed.

## What is and isn't verified

The theorems are about the Lean definitions, as checked by the kernel.

- **Python routes:** the code that runs is what Lean's compiler produced from those definitions,
  together with runtime primitives (`String`, `Nat` arithmetic, JSON parsing) implemented in C.
  Neither the compiler nor these primitives are formally verified. They are, however, what every
  compiled Lean program (including Lean itself) relies on. The `#guard` checks in the examples and
  in `DeployTests.lean` run the same compiled code and compare it with expected answers.
- **Rust route:** the code that runs is the Rust you wrote, and the proof covers it directly. The
  trusted base is Charon, Aeneas and `rustc` instead of Lean's compiler.

Either way, the JSON or Rust boundary only guarantees that the evaluator gets well-typed input.
Whether the input matches the source document is still the job of review and provenance, as
described in the [main README](../README.md).
