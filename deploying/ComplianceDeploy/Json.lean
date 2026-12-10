import Lean.Data.Json
import ComplianceExamples

/-!
# JSON encodings of the rule types

Derived, so they follow the Lean definitions automatically:

- a structure is an object with one key per field; `none` fields may be omitted or `null`;
- a constructor without arguments is a string: `"assetFreeze"`;
- a constructor with arguments is a one-key object: `{"revocation": {"letterId": "L-9"}}`.
-/

open Lean

deriving instance ToJson, FromJson for Enforcement.Identity
deriving instance ToJson, FromJson for Enforcement.LetterKind
deriving instance ToJson, FromJson for Enforcement.Letter
deriving instance ToJson, FromJson for Enforcement.Action
deriving instance ToJson, FromJson for Bitemporal.Payload
deriving instance ToJson, FromJson for Bitemporal.Message
deriving instance ToJson, FromJson for Bitemporal.Status
deriving instance ToJson, FromJson for Obligations.Deed
deriving instance ToJson, FromJson for Obligations.Done
deriving instance ToJson, FromJson for Obligations.Duty
deriving instance ToJson, FromJson for Obligations.ObStatus
