import json
from pathlib import Path

import pytest
from pydantic import ValidationError

from compliance_deploy import ComplianceClient, ComplianceError, SubprocessClient
from compliance_deploy.models import Identity, Letter, LetterKind, Message, RevocationArgs

from tests.scenario import IVAN


def error_of(client: ComplianceClient, raw: str) -> str:
    return json.loads(client.call_raw(raw))["error"]


def test_malformed_json(client: ComplianceClient) -> None:
    assert error_of(client, "not json")


def test_unknown_op(client: ComplianceClient) -> None:
    assert error_of(client, '{"op": "launch"}') == "unknown op: launch"


def test_bad_enum_value(client: ComplianceClient) -> None:
    raw = '{"op": "evaluate", "letter": {"kind": "bogus", "subject": {}}, "customer": {}}'
    assert "kind" in error_of(client, raw)


def test_negative_day_rejected_by_lean(client: ComplianceClient) -> None:
    raw = '{"op": "requiredStatus", "log": [], "knownOn": -1, "day": 0, "customer": "C"}'
    assert error_of(client, raw)


def test_server_keeps_working_after_errors(client: ComplianceClient) -> None:
    error_of(client, "not json")
    letter = Letter(kind=LetterKind.SANCTIONS, subject=IVAN)
    assert client.evaluate(letter, IVAN).value == "block"


def test_call_raises_on_error_reply(client: ComplianceClient) -> None:
    class FailingClient(ComplianceClient):
        def call_raw(self, request: str) -> str:
            return client.call_raw('{"op": "launch"}')

    with pytest.raises(ComplianceError, match="unknown op"):
        FailingClient().evaluate(Letter(kind=LetterKind.SANCTIONS, subject=IVAN), IVAN)


def test_dead_server_raises_compliance_error(server_executable: Path) -> None:
    client = SubprocessClient(server_executable)
    client._proc.kill()
    client._proc.wait()
    for _ in range(2):  # first call hits the broken pipe, later ones too
        with pytest.raises(ComplianceError, match="server exited"):
            client.evaluate(Letter(kind=LetterKind.SANCTIONS, subject=IVAN), IVAN)
    client.close()


def test_python_models_validate_before_sending() -> None:
    with pytest.raises(ValidationError):
        Message.model_validate(
            {"payload": {"revocation": {"letterId": "L-1"}}, "effective": -1, "received": 0}
        )
    with pytest.raises(ValidationError):
        Identity.model_validate({"fullName": "A", "shoeSize": 42})


def test_json_matches_lean_encoding() -> None:
    msg = Message.model_validate(
        {"payload": {"revocation": {"letterId": "L-1"}}, "effective": 3, "received": 4}
    )
    assert msg.payload.revocation == RevocationArgs(letter_id="L-1")  # type: ignore[union-attr]
    assert json.loads(msg.model_dump_json(by_alias=True)) == {
        "payload": {"revocation": {"letterId": "L-1"}}, "effective": 3, "received": 4
    }
