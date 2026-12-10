import ComplianceDeploy.Json

/-!
# JSON-in, JSON-out entry point

One request is one JSON object with an `"op"` key; the other keys are the arguments.
The reply is `{"ok": result}` or `{"error": message}`.

| `op`             | arguments                          | result                        |
|------------------|------------------------------------|-------------------------------|
| `evaluate`       | `letter`, `customer`               | an `Action`                   |
| `requiredStatus` | `log`, `knownOn`, `day`, `customer`| a `Status`                    |
| `report`         | `log`, `acts`, `customer`, `day`   | a list of `{duty, status}`    |

`handle` is both what the executable runs per line and what the shared library exports.
-/

namespace ComplianceDeploy

open Lean Enforcement Bitemporal Obligations

structure EvaluateArgs where
  letter   : Letter
  customer : Identity
  deriving FromJson

structure RequiredStatusArgs where
  log      : List Message
  /-- Transaction time: what we knew on this day. -/
  knownOn  : Day
  /-- Valid time: the day the status is for. -/
  day      : Day
  customer : CustomerId
  deriving FromJson

structure ReportArgs where
  log      : List Message
  acts     : List Done
  customer : CustomerId
  day      : Day
  deriving FromJson

structure ReportLine where
  duty   : Duty
  status : ObStatus
  deriving ToJson, FromJson, DecidableEq

def run (req : Json) : Except String Json := do
  match ← req.getObjValAs? String "op" with
  | "evaluate" =>
    let a : EvaluateArgs ← fromJson? req
    return toJson (evaluate a.letter a.customer)
  | "requiredStatus" =>
    let a : RequiredStatusArgs ← fromJson? req
    return toJson (requiredStatus a.log a.knownOn a.day a.customer)
  | "report" =>
    let a : ReportArgs ← fromJson? req
    return toJson ((report a.log a.acts a.customer a.day).map fun (d, s) => ReportLine.mk d s)
  | op => throw s!"unknown op: {op}"

@[export compliance_handle]
def handle (input : String) : String :=
  let reply := match Json.parse input >>= run with
    | .ok r    => Json.mkObj [("ok", r)]
    | .error e => Json.mkObj [("error", toJson e)]
  reply.compress

end ComplianceDeploy
