import subprocess
from collections.abc import Iterator
from pathlib import Path

import pytest

from compliance_deploy import ComplianceClient, FfiClient, SubprocessClient

DEPLOYING = Path(__file__).resolve().parents[2]


@pytest.fixture(scope="session")
def server_executable() -> Path:
    # Also builds DeployTests, so the Lean-side checks run first.
    subprocess.run(["lake", "build"], cwd=DEPLOYING, check=True)
    return DEPLOYING / ".lake" / "build" / "bin" / "compliance-server"


@pytest.fixture(scope="session")
def ffi_library() -> Path:
    subprocess.run([str(DEPLOYING / "ffi" / "build.sh")], cwd=DEPLOYING, check=True)
    return DEPLOYING / "ffi" / "build" / "libcompliance.so"


@pytest.fixture(scope="session", params=["subprocess", "ffi"])
def client(request: pytest.FixtureRequest) -> Iterator[ComplianceClient]:
    if request.param == "subprocess":
        with SubprocessClient(request.getfixturevalue("server_executable")) as c:
            yield c
    else:
        yield FfiClient(request.getfixturevalue("ffi_library"))
