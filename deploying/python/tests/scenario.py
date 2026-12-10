"""The scenarios from examples 3–5, as Python models."""

from compliance_deploy.models import (
    AcknowledgeArgs,
    AcknowledgeDeed,
    CustomerArgs,
    Done,
    Identity,
    KycUpdateArgs,
    KycUpdatePayload,
    LetterArgs,
    LetterKind,
    LetterPayload,
    Message,
    NotifyCustomerDeed,
    ReportGapDeed,
    ReportGapDeedArgs,
    ReportRestrictionDeed,
    RevocationArgs,
    RevocationPayload,
    SetStatusArgs,
    SetStatusDeed,
    Status,
)

CUSTOMER = "C-1001"

IVAN = Identity(
    full_name="IVAN PETROV",
    date_of_birth="1980-04-12",
    passport="P1234567",
    account_number="40-1001",
)
IVAN_CORRECTED = IVAN.model_copy(update={"date_of_birth": "1980-04-21"})
NAMESAKE = Identity(full_name="IVAN PETROV", date_of_birth="1980-04-12", passport="P7654321")


def letter(id: str, kind: LetterKind, subject: Identity, effective: int, received: int,
           expires: int | None = None) -> Message:
    args = LetterArgs(id=id, kind=kind, subject=subject, expires=expires)
    return Message(payload=LetterPayload(letter=args), effective=effective, received=received)


def revocation(letter_id: str, effective: int, received: int) -> Message:
    payload = RevocationPayload(revocation=RevocationArgs(letter_id=letter_id))
    return Message(payload=payload, effective=effective, received=received)


def kyc(record: Identity, effective: int, received: int) -> Message:
    payload = KycUpdatePayload(kyc_update=KycUpdateArgs(customer=CUSTOMER, record=record))
    return Message(payload=payload, effective=effective, received=received)


SCENARIO = [
    kyc(IVAN, 0, 0),
    letter("L-7", LetterKind.SANCTIONS,
           Identity(full_name="IVAN PETROV", date_of_birth="1980-04-12"), 10, 10),
    letter("L-9", LetterKind.ASSET_FREEZE, Identity(account_number="40-1001"), 12, 14),
    kyc(IVAN_CORRECTED, 0, 20),
    revocation("L-9", 25, 22),
    revocation("L-11", 28, 30),
    letter("L-11", LetterKind.ASSET_FREEZE, Identity(passport="P1234567"), 27, 31),
    letter("L-15", LetterKind.ASSET_FREEZE, Identity(account_number="40-1001"), 40, 40,
           expires=45),
]


def set_status(status: Status, day: int) -> Done:
    return Done(deed=SetStatusDeed(set_status=SetStatusArgs(customer=CUSTOMER, status=status)),
                day=day)


def acknowledge(letter_id: str, day: int) -> Done:
    return Done(deed=AcknowledgeDeed(acknowledge=AcknowledgeArgs(letter_id=letter_id)), day=day)


def report_restriction(day: int) -> Done:
    return Done(deed=ReportRestrictionDeed(report_restriction=CustomerArgs(customer=CUSTOMER)),
                day=day)


ACTS = [
    set_status(Status.SUSPENDED, 10),
    acknowledge("L-7", 11),
    report_restriction(11),
    set_status(Status.BLOCKED, 14),
    report_restriction(15),
    acknowledge("L-9", 17),
    Done(deed=ReportGapDeed(report_gap=ReportGapDeedArgs(customer=CUSTOMER, from_day=12,
                                                         to_day=13)), day=19),
    set_status(Status.ACTIVE, 25),
    acknowledge("L-11", 31),
    set_status(Status.BLOCKED, 40),
    acknowledge("L-15", 40),
    Done(deed=NotifyCustomerDeed(notify_customer=CustomerArgs(customer=CUSTOMER)), day=41),
    set_status(Status.ACTIVE, 46),
]
