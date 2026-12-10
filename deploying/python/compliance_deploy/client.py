"""Clients for the compiled Lean rules: a subprocess speaking JSON lines, or in-process via ctypes."""

import ctypes
import json
import subprocess
import threading
from abc import ABC, abstractmethod
from pathlib import Path
from typing import IO, Any

from pydantic import TypeAdapter

from compliance_deploy.models import (
    Action,
    Done,
    EvaluateRequest,
    Identity,
    Letter,
    Message,
    ReportLine,
    ReportRequest,
    Request,
    RequiredStatusRequest,
    Status,
)

_report_lines = TypeAdapter(list[ReportLine])


class ComplianceError(RuntimeError):
    """The Lean side rejected the request."""


class ComplianceClient(ABC):
    @abstractmethod
    def call_raw(self, request: str) -> str:
        """Send one JSON request, return the JSON reply."""

    def call(self, request: Request) -> Any:
        reply = json.loads(self.call_raw(request.model_dump_json(by_alias=True)))
        if "error" in reply:
            raise ComplianceError(reply["error"])
        return reply["ok"]

    def evaluate(self, letter: Letter, customer: Identity) -> Action:
        return Action(self.call(EvaluateRequest(letter=letter, customer=customer)))

    def required_status(
        self, log: list[Message], known_on: int, day: int, customer: str
    ) -> Status:
        req = RequiredStatusRequest(log=log, known_on=known_on, day=day, customer=customer)
        return Status(self.call(req))

    def report(
        self, log: list[Message], acts: list[Done], customer: str, day: int
    ) -> list[ReportLine]:
        req = ReportRequest(log=log, acts=acts, customer=customer, day=day)
        return _report_lines.validate_python(self.call(req))


class SubprocessClient(ComplianceClient):
    """Runs the `compliance-server` executable and talks to it over stdin/stdout."""

    def __init__(self, executable: Path):
        self._proc = subprocess.Popen(
            [str(executable)],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            text=True,
            encoding="utf-8",
            bufsize=1,
        )
        assert self._proc.stdin is not None and self._proc.stdout is not None
        self._stdin: IO[str] = self._proc.stdin
        self._stdout: IO[str] = self._proc.stdout
        self._lock = threading.Lock()

    def call_raw(self, request: str) -> str:
        if "\n" in request:
            raise ValueError("requests must be a single line")
        with self._lock:
            try:
                self._stdin.write(request + "\n")
                self._stdin.flush()
            except BrokenPipeError:
                reply = ""
            else:
                reply = self._stdout.readline()
        if not reply:
            raise ComplianceError(f"server exited with code {self._proc.wait(timeout=10)}")
        return reply

    def close(self) -> None:
        try:
            self._stdin.close()
        except BrokenPipeError:
            pass  # server already gone; the unflushed request is moot
        self._proc.wait(timeout=10)

    def __enter__(self) -> "SubprocessClient":
        return self

    def __exit__(self, *_exc: object) -> None:
        self.close()


class FfiClient(ComplianceClient):
    """Loads `libcompliance.so` (built by `ffi/build.sh`) into this process.

    The Lean runtime can be initialized only once per process, so all instances share it.
    """

    _shared: ctypes.CDLL | None = None
    _init_lock = threading.Lock()

    def __init__(self, library: Path):
        with FfiClient._init_lock:
            if FfiClient._shared is None:
                lib = ctypes.CDLL(str(library))
                lib.compliance_init.restype = ctypes.c_int
                lib.compliance_handle_json.argtypes = [ctypes.c_char_p]
                lib.compliance_handle_json.restype = ctypes.c_void_p
                lib.compliance_free.argtypes = [ctypes.c_void_p]
                if lib.compliance_init() != 0:
                    raise ComplianceError("Lean module initialization failed")
                FfiClient._shared = lib
            self._lib: ctypes.CDLL = FfiClient._shared

    def call_raw(self, request: str) -> str:
        ptr = self._lib.compliance_handle_json(request.encode("utf-8"))
        if not ptr:
            raise ComplianceError("library not initialized")
        try:
            return ctypes.string_at(ptr).decode("utf-8")
        finally:
            self._lib.compliance_free(ptr)
