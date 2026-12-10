"""Pydantic mirrors of the Lean types, matching their derived JSON encoding.

Lean encodes a constructor without arguments as a string, and one with arguments as a
one-key object, e.g. `{"revocation": {"letterId": "L-9"}}`; each such constructor is a
wrapper model here, and the Lean inductive is a union of them.
"""

from enum import Enum
from typing import Literal

from pydantic import BaseModel, ConfigDict, Field
from pydantic.alias_generators import to_camel

Day = int


class Model(BaseModel):
    model_config = ConfigDict(
        alias_generator=to_camel, populate_by_name=True, extra="forbid", frozen=True
    )


# Example 3: enforcement letters


class Identity(Model):
    full_name: str | None = None
    date_of_birth: str | None = None
    national_id: str | None = None
    passport: str | None = None
    account_number: str | None = None


class LetterKind(str, Enum):
    ASSET_FREEZE = "assetFreeze"
    SANCTIONS = "sanctions"
    INFORMATION_REQUEST = "informationRequest"


class Action(str, Enum):
    BLOCK = "block"
    SUSPEND = "suspend"
    DO_NOTHING = "doNothing"


class Letter(Model):
    kind: LetterKind
    subject: Identity


# Example 4: messages


class LetterArgs(Model):
    id: str
    kind: LetterKind
    subject: Identity
    expires: Day | None = None


class RevocationArgs(Model):
    letter_id: str


class KycUpdateArgs(Model):
    customer: str
    record: Identity


class LetterPayload(Model):
    letter: LetterArgs


class RevocationPayload(Model):
    revocation: RevocationArgs


class KycUpdatePayload(Model):
    kyc_update: KycUpdateArgs


Payload = LetterPayload | RevocationPayload | KycUpdatePayload


class Message(Model):
    payload: Payload
    effective: Day = Field(ge=0)
    received: Day = Field(ge=0)


class Status(str, Enum):
    ACTIVE = "active"
    SUSPENDED = "suspended"
    BLOCKED = "blocked"


# Example 5: what we did, and obligations


class AcknowledgeArgs(Model):
    letter_id: str


class CustomerArgs(Model):
    customer: str


class SetStatusArgs(Model):
    customer: str
    status: Status


class ReportGapDeedArgs(Model):
    customer: str
    from_day: Day
    to_day: Day


class AcknowledgeDeed(Model):
    acknowledge: AcknowledgeArgs


class SetStatusDeed(Model):
    set_status: SetStatusArgs


class ReportRestrictionDeed(Model):
    report_restriction: CustomerArgs


class ReportGapDeed(Model):
    report_gap: ReportGapDeedArgs


class NotifyCustomerDeed(Model):
    notify_customer: CustomerArgs


Deed = AcknowledgeDeed | SetStatusDeed | ReportRestrictionDeed | ReportGapDeed | NotifyCustomerDeed


class Done(Model):
    deed: Deed
    day: Day = Field(ge=0)


class ReportRestrictionDutyArgs(Model):
    customer: str
    applied_on: Day


class ReportGapDutyArgs(Model):
    customer: str
    gap_day: Day


class AcknowledgeDuty(Model):
    acknowledge: AcknowledgeArgs


class ReportRestrictionDuty(Model):
    report_restriction: ReportRestrictionDutyArgs


class ReportGapDuty(Model):
    report_gap: ReportGapDutyArgs


Duty = AcknowledgeDuty | ReportRestrictionDuty | ReportGapDuty


class ObStatus(str, Enum):
    PENDING = "pending"
    MET_ON_TIME = "metOnTime"
    MET_LATE = "metLate"
    OVERDUE = "overdue"


class ReportLine(Model):
    duty: Duty
    status: ObStatus


# Requests, mirroring ComplianceDeploy/Api.lean


class EvaluateRequest(Model):
    op: Literal["evaluate"] = "evaluate"
    letter: Letter
    customer: Identity


class RequiredStatusRequest(Model):
    op: Literal["requiredStatus"] = "requiredStatus"
    log: list[Message]
    known_on: Day = Field(ge=0)
    day: Day = Field(ge=0)
    customer: str


class ReportRequest(Model):
    op: Literal["report"] = "report"
    log: list[Message]
    acts: list[Done]
    customer: str
    day: Day = Field(ge=0)


Request = EvaluateRequest | RequiredStatusRequest | ReportRequest
