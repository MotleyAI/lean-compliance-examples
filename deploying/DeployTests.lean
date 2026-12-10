import ComplianceDeploy

/-! Build-time checks that the JSON layer gives the same answers as calling the rules directly. -/

namespace DeployTests

open Lean ComplianceDeploy Enforcement Bitemporal Obligations

def roundTrips {α : Type} [ToJson α] [FromJson α] [DecidableEq α] (a : α) : Bool :=
  match fromJson? (toJson a) with
  | .ok b    => decide (a = b)
  | .error _ => false

#guard roundTrips Bitemporal.scenario
#guard roundTrips Obligations.acts
#guard roundTrips ((report scenario acts customer 50).map fun (d, s) => ReportLine.mk d s)

/-- Send `req` through `handle` and decode the `ok` field. -/
def call (α : Type) [FromJson α] (req : List (String × Json)) : Option α :=
  (do fromJson? (← (← Json.parse (handle (Json.mkObj req).compress)).getObjVal? "ok")).toOption

/-- The `error` field of the reply to a raw request string. -/
def callError (raw : String) : Option String :=
  (do (← Json.parse (handle raw)).getObjValAs? String "error").toOption

-- `evaluate`: the cases from example 3.
#guard call Action [("op", "evaluate"),
    ("letter", toJson (⟨.sanctions, { fullName := "IVAN PETROV", passport := "P1234567" }⟩ : Letter)),
    ("customer", toJson ivan)] == some .block
#guard call Action [("op", "evaluate"),
    ("letter", toJson (⟨.assetFreeze, { fullName := "IVAN PETROV" }⟩ : Letter)),
    ("customer", toJson ivan)] == some .doNothing
#guard call Action [("op", "evaluate"),
    ("letter", toJson (⟨.sanctions, namesake⟩ : Letter)), ("customer", toJson ivan)] == some .doNothing

-- `requiredStatus`: agrees with the direct call on every day of example 4's scenario,
-- both as known at the time and in hindsight.
#guard days.all fun d => [d, 50].all fun t =>
  call Status [("op", "requiredStatus"), ("log", toJson scenario), ("knownOn", toJson t),
    ("day", toJson d), ("customer", toJson customer)] == some (requiredStatus scenario t d customer)

-- `report`: agrees with the direct call on every day of example 5's scenario.
#guard days.all fun d =>
  call (List ReportLine) [("op", "report"), ("log", toJson scenario), ("acts", toJson acts),
    ("customer", toJson customer), ("day", toJson d)] ==
  some ((report scenario acts customer d).map fun (duty, s) => ReportLine.mk duty s)

-- Bad input gives an error reply, not a crash.
#guard (callError "not json").isSome
#guard callError "{\"op\": \"launch\"}" == some "unknown op: launch"
#guard (callError "{\"op\": \"evaluate\", \"letter\": {\"kind\": \"bogus\", \"subject\": {}}, \"customer\": {}}").isSome
#guard (callError "{\"op\": \"requiredStatus\", \"log\": [], \"knownOn\": -1, \"day\": 0, \"customer\": \"C\"}").isSome

end DeployTests
