"""The examples' `#guard` checks, run through each client."""

from concurrent.futures import ThreadPoolExecutor

import pytest

from compliance_deploy import ComplianceClient
from compliance_deploy.models import (
    AcknowledgeArgs,
    AcknowledgeDuty,
    Action,
    Identity,
    Letter,
    LetterKind,
    ObStatus,
    ReportGapDuty,
    ReportGapDutyArgs,
    ReportRestrictionDuty,
    ReportRestrictionDutyArgs,
    Status,
)
from tests.scenario import ACTS, CUSTOMER, IVAN, NAMESAKE, SCENARIO


@pytest.mark.parametrize(
    ("kind", "subject", "expected"),
    [
        (LetterKind.SANCTIONS, Identity(full_name="IVAN PETROV", passport="P1234567"),
         Action.BLOCK),
        (LetterKind.ASSET_FREEZE, Identity(full_name="IWAN PETROW", account_number="40-1001"),
         Action.BLOCK),
        (LetterKind.ASSET_FREEZE, Identity(full_name="IVAN PETROV", date_of_birth="1980-04-12"),
         Action.SUSPEND),
        (LetterKind.ASSET_FREEZE, Identity(full_name="IVAN PETROV"), Action.DO_NOTHING),
        (LetterKind.SANCTIONS, Identity(full_name="IVAN PETROV"), Action.SUSPEND),
        (LetterKind.SANCTIONS, NAMESAKE, Action.DO_NOTHING),
        (LetterKind.INFORMATION_REQUEST, IVAN, Action.DO_NOTHING),
    ],
)
def test_evaluate(client: ComplianceClient, kind: LetterKind, subject: Identity,
                  expected: Action) -> None:
    assert client.evaluate(Letter(kind=kind, subject=subject), IVAN) == expected


@pytest.mark.parametrize(
    ("known_on", "day", "expected"),
    [
        (10, 10, Status.SUSPENDED),  # what we had to do on day 10 ...
        (50, 10, Status.ACTIVE),     # ... and what we know now
        (13, 12, Status.SUSPENDED),  # L-9 applied from day 12 but arrived on day 14
        (14, 12, Status.BLOCKED),
        (31, 27, Status.BLOCKED),    # L-11 applied on day 27 only
        (31, 31, Status.ACTIVE),
    ],
)
def test_required_status(client: ComplianceClient, known_on: int, day: int,
                         expected: Status) -> None:
    assert client.required_status(SCENARIO, known_on, day, CUSTOMER) == expected


def test_required_status_ignores_arrival_order(client: ComplianceClient) -> None:
    for d in range(51):
        expected = client.required_status(SCENARIO, d, d, CUSTOMER)
        assert client.required_status(SCENARIO[::-1], d, d, CUSTOMER) == expected
        assert client.required_status(SCENARIO + SCENARIO, d, d, CUSTOMER) == expected


def ack(letter_id: str) -> AcknowledgeDuty:
    return AcknowledgeDuty(acknowledge=AcknowledgeArgs(letter_id=letter_id))


def restriction(applied_on: int) -> ReportRestrictionDuty:
    args = ReportRestrictionDutyArgs(customer=CUSTOMER, applied_on=applied_on)
    return ReportRestrictionDuty(report_restriction=args)


def gap(day: int) -> ReportGapDuty:
    return ReportGapDuty(report_gap=ReportGapDutyArgs(customer=CUSTOMER, gap_day=day))


def test_report(client: ComplianceClient) -> None:
    lines = client.report(SCENARIO, ACTS, CUSTOMER, 50)
    assert [(line.duty, line.status) for line in lines] == [
        (ack("L-7"), ObStatus.MET_ON_TIME),
        (ack("L-9"), ObStatus.MET_LATE),
        (ack("L-11"), ObStatus.MET_ON_TIME),
        (ack("L-15"), ObStatus.MET_ON_TIME),
        (restriction(10), ObStatus.MET_ON_TIME),
        (restriction(14), ObStatus.MET_ON_TIME),
        (restriction(40), ObStatus.OVERDUE),
        (gap(12), ObStatus.MET_ON_TIME),
        (gap(13), ObStatus.MET_ON_TIME),
        (gap(27), ObStatus.OVERDUE),
    ]


def test_report_snapshots(client: ComplianceClient) -> None:
    def status_of(duty: object, day: int) -> ObStatus | None:
        lines = client.report(SCENARIO, ACTS, CUSTOMER, day)
        return next((line.status for line in lines if line.duty == duty), None)

    assert status_of(ack("L-9"), 16) == ObStatus.PENDING
    assert status_of(ack("L-9"), 17) == ObStatus.MET_LATE
    assert status_of(gap(12), 13) is None  # not known until L-9 arrived on day 14
    assert status_of(gap(12), 14) == ObStatus.PENDING


def test_concurrent_calls(client: ComplianceClient) -> None:
    def work(day: int) -> Status:
        return client.required_status(SCENARIO, day, day, CUSTOMER)

    expected = [work(d) for d in range(51)]
    with ThreadPoolExecutor(max_workers=8) as pool:
        assert list(pool.map(work, range(51))) == expected
