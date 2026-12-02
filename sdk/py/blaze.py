"""Blaze canonical zero-dependency Python 3.11+ frontend (`sdk/py/blaze.py`).

Mirrors `crates/blaze-api` 1-to-1 with immutable `@dataclass(frozen=True, slots=True)`
Algebraic Data Types (zero aliases, illegal combinations unrepresentable) and deterministic
compact JSON serialization (sorted keys, byte-for-byte identical to
`blaze_api::encode_request_json`).

Example:
    >>> from blaze import Blaze, Jit, TargetPackage
    >>> b = Blaze(cwd=".")
    >>> res = b.build(mode=Jit(eager=False), target=TargetPackage("hello"))
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess
from typing import Any, Literal

__all__ = [
    "DEFAULT_WHY_LIMIT",
    "Jit",
    "ExperimentalAot",
    "CompileMode",
    "TargetWorkspace",
    "TargetPackage",
    "TargetBin",
    "TargetTest",
    "Target",
    "SafetyPolicy",
    "DebugOpts",
    "WhySummary",
    "WhyTop",
    "WhyWasted",
    "WhyTarget",
    "WhyQuery",
    "CheckRequest",
    "BuildRequest",
    "RunRequest",
    "TestRequest",
    "WhyRequest",
    "Request",
    "DiagnosticSeverity",
    "Diagnostic",
    "CommandStats",
    "ResponseError",
    "OkResponse",
    "ErrResponse",
    "Response",
    "BlazeRpcError",
    "decode_response_json",
    "Blaze",
]

DEFAULT_WHY_LIMIT: int = 20
_U32_MAX: int = 0xFFFF_FFFF


def _canonical_json(obj: Mapping[str, Any]) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def _check_bool(val: Any, path: str) -> bool:
    if not isinstance(val, bool):
        raise TypeError(f"{path}: expected bool, found {type(val).__name__}")
    return val


def _check_str(val: Any, path: str) -> str:
    if not isinstance(val, str):
        raise TypeError(f"{path}: expected text, found {type(val).__name__}")
    return val


def _check_opt_str(val: Any, path: str) -> str | None:
    if val is None:
        return None
    return _check_str(val, path)


def _check_u32(val: Any, path: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int) or val < 0 or val > _U32_MAX:
        raise ValueError(f"{path}: out of range for u32")
    return val


def _check_str_tuple(val: Sequence[str], path: str) -> tuple[str, ...]:
    if isinstance(val, (str, bytes)) or not isinstance(val, Sequence):
        raise TypeError(f"{path}: expected sequence of str")
    out: list[str] = []
    for i, item in enumerate(val):
        out.append(_check_str(item, f"{path}[{i}]"))
    return tuple(out)


# ---------------------------------------------------------------------------
# CompileMode ADT
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class Jit:
    """Primary path: lazy JIT + PGO (`eager=False`) or parallel eager JIT (`eager=True`)."""

    eager: bool = False

    def __post_init__(self) -> None:
        _check_bool(self.eager, "mode.eager")

    def to_dict(self) -> dict[str, Any]:
        return {"eager": self.eager, "kind": "jit"}

    def to_json(self) -> str:
        return _canonical_json(self.to_dict())


@dataclass(frozen=True, slots=True)
class ExperimentalAot:
    """Standalone Mach-O/ELF export via ThinLTO + native link; stubs always refused."""

    opt_all: bool = False

    def __post_init__(self) -> None:
        _check_bool(self.opt_all, "mode.opt_all")

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "experimental_aot", "opt_all": self.opt_all}

    def to_json(self) -> str:
        return _canonical_json(self.to_dict())


CompileMode = Jit | ExperimentalAot


# ---------------------------------------------------------------------------
# Target ADT
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class TargetWorkspace:
    """All members in the workspace."""

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "workspace"}

    def to_json(self) -> str:
        return _canonical_json(self.to_dict())


@dataclass(frozen=True, slots=True)
class TargetPackage:
    """A single named package in the workspace."""

    name: str

    def __post_init__(self) -> None:
        _check_str(self.name, "target.name")

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "package", "name": self.name}

    def to_json(self) -> str:
        return _canonical_json(self.to_dict())


@dataclass(frozen=True, slots=True)
class TargetBin:
    """A named binary target, optionally scoped to a package."""

    name: str
    package: str | None = None

    def __post_init__(self) -> None:
        _check_str(self.name, "target.name")
        _check_opt_str(self.package, "target.package")

    def to_dict(self) -> dict[str, Any]:
        d: dict[str, Any] = {"kind": "bin", "name": self.name}
        if self.package is not None:
            d["package"] = self.package
        return d

    def to_json(self) -> str:
        return _canonical_json(self.to_dict())


@dataclass(frozen=True, slots=True)
class TargetTest:
    """Test target, optionally scoped to a package and/or substring filter."""

    package: str | None = None
    filter: str | None = None

    def __post_init__(self) -> None:
        _check_opt_str(self.package, "target.package")
        _check_opt_str(self.filter, "target.filter")

    def to_dict(self) -> dict[str, Any]:
        d: dict[str, Any] = {"kind": "test"}
        if self.package is not None:
            d["package"] = self.package
        if self.filter is not None:
            d["filter"] = self.filter
        return d

    def to_json(self) -> str:
        return _canonical_json(self.to_dict())


Target = TargetWorkspace | TargetPackage | TargetBin | TargetTest


# ---------------------------------------------------------------------------
# SafetyPolicy & DebugOpts
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class SafetyPolicy:
    """Unsafe allowlist policy. Default is strict: zero `unsafe` allowed."""

    allow_unsafe_scripts: tuple[str, ...] = ()
    allow_all_unsafe: bool = False

    def __post_init__(self) -> None:
        scripts = _check_str_tuple(self.allow_unsafe_scripts, "safety.allow_unsafe_scripts")
        object.__setattr__(self, "allow_unsafe_scripts", scripts)
        _check_bool(self.allow_all_unsafe, "safety.allow_all_unsafe")

    def to_dict(self) -> dict[str, Any]:
        return {
            "allow_all_unsafe": self.allow_all_unsafe,
            "allow_unsafe_scripts": list(self.allow_unsafe_scripts),
        }

    def to_json(self) -> str:
        return _canonical_json(self.to_dict())


@dataclass(frozen=True, slots=True)
class DebugOpts:
    """Diagnostic and instrumentation switches."""

    stats: bool = False
    causal_parquet: bool = False
    plain: bool = False

    def __post_init__(self) -> None:
        _check_bool(self.stats, "debug.stats")
        _check_bool(self.causal_parquet, "debug.causal_parquet")
        _check_bool(self.plain, "debug.plain")

    def to_dict(self) -> dict[str, Any]:
        return {
            "causal_parquet": self.causal_parquet,
            "plain": self.plain,
            "stats": self.stats,
        }

    def to_json(self) -> str:
        return _canonical_json(self.to_dict())


# ---------------------------------------------------------------------------
# WhyQuery ADT
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class WhySummary:
    """Compact causal provenance summary."""

    limit: int = DEFAULT_WHY_LIMIT

    def __post_init__(self) -> None:
        _check_u32(self.limit, "query.limit")

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "summary", "limit": self.limit}

    def to_json(self) -> str:
        return _canonical_json(self.to_dict())


@dataclass(frozen=True, slots=True)
class WhyTop:
    """Top causal roots by subtree CPU & fanout."""

    limit: int = DEFAULT_WHY_LIMIT

    def __post_init__(self) -> None:
        _check_u32(self.limit, "query.limit")

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "top", "limit": self.limit}

    def to_json(self) -> str:
        return _canonical_json(self.to_dict())


@dataclass(frozen=True, slots=True)
class WhyWasted:
    """Per-stage wasted work and overbroad cells."""

    limit: int = DEFAULT_WHY_LIMIT

    def __post_init__(self) -> None:
        _check_u32(self.limit, "query.limit")

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "wasted", "limit": self.limit}

    def to_json(self) -> str:
        return _canonical_json(self.to_dict())


@dataclass(frozen=True, slots=True)
class WhyTarget:
    """Shortest causal path and root attribution for `<file[::item]>`."""

    target: str

    def __post_init__(self) -> None:
        _check_str(self.target, "query.target")

    def to_dict(self) -> dict[str, Any]:
        return {"kind": "target", "target": self.target}

    def to_json(self) -> str:
        return _canonical_json(self.to_dict())


WhyQuery = WhySummary | WhyTop | WhyWasted | WhyTarget


# ---------------------------------------------------------------------------
# Request ADT
# ---------------------------------------------------------------------------


def _check_target(val: Any) -> Target:
    if not isinstance(val, (TargetWorkspace, TargetPackage, TargetBin, TargetTest)):
        raise TypeError(f"target: expected Target ADT, found {type(val).__name__}")
    return val


def _check_mode(val: Any) -> CompileMode:
    if not isinstance(val, (Jit, ExperimentalAot)):
        raise TypeError(f"mode: expected CompileMode (Jit | ExperimentalAot), found {type(val).__name__}")
    return val


def _check_safety(val: Any) -> SafetyPolicy:
    if not isinstance(val, SafetyPolicy):
        raise TypeError(f"safety: expected SafetyPolicy, found {type(val).__name__}")
    return val


def _check_debug(val: Any) -> DebugOpts:
    if not isinstance(val, DebugOpts):
        raise TypeError(f"debug: expected DebugOpts, found {type(val).__name__}")
    return val


def _check_why_query(val: Any) -> WhyQuery:
    if not isinstance(val, (WhySummary, WhyTop, WhyWasted, WhyTarget)):
        raise TypeError(f"query: expected WhyQuery ADT, found {type(val).__name__}")
    return val


@dataclass(frozen=True, slots=True)
class CheckRequest:
    target: Target = TargetWorkspace()
    safety: SafetyPolicy = SafetyPolicy()
    debug: DebugOpts = DebugOpts()

    def __post_init__(self) -> None:
        _check_target(self.target)
        _check_safety(self.safety)
        _check_debug(self.debug)

    def to_dict(self) -> dict[str, Any]:
        return {
            "cmd": "check",
            "debug": self.debug.to_dict(),
            "safety": self.safety.to_dict(),
            "target": self.target.to_dict(),
        }

    def to_json(self) -> str:
        return _canonical_json(self.to_dict())


@dataclass(frozen=True, slots=True)
class BuildRequest:
    """Build request. `mode` is strictly REQUIRED (no implicit default)."""

    mode: CompileMode
    target: Target = TargetWorkspace()
    out: str | None = None
    safety: SafetyPolicy = SafetyPolicy()
    debug: DebugOpts = DebugOpts()

    def __post_init__(self) -> None:
        _check_mode(self.mode)
        _check_target(self.target)
        _check_opt_str(self.out, "out")
        _check_safety(self.safety)
        _check_debug(self.debug)

    def to_dict(self) -> dict[str, Any]:
        d: dict[str, Any] = {
            "cmd": "build",
            "debug": self.debug.to_dict(),
            "mode": self.mode.to_dict(),
            "safety": self.safety.to_dict(),
            "target": self.target.to_dict(),
        }
        if self.out is not None:
            d["out"] = self.out
        return d

    def to_json(self) -> str:
        return _canonical_json(self.to_dict())


@dataclass(frozen=True, slots=True)
class RunRequest:
    target: Target = TargetWorkspace()
    args: tuple[str, ...] = ()
    safety: SafetyPolicy = SafetyPolicy()
    debug: DebugOpts = DebugOpts()

    def __post_init__(self) -> None:
        _check_target(self.target)
        args = _check_str_tuple(self.args, "args")
        object.__setattr__(self, "args", args)
        _check_safety(self.safety)
        _check_debug(self.debug)

    def to_dict(self) -> dict[str, Any]:
        return {
            "args": list(self.args),
            "cmd": "run",
            "debug": self.debug.to_dict(),
            "safety": self.safety.to_dict(),
            "target": self.target.to_dict(),
        }

    def to_json(self) -> str:
        return _canonical_json(self.to_dict())


@dataclass(frozen=True, slots=True)
class TestRequest:
    target: Target = TargetWorkspace()
    safety: SafetyPolicy = SafetyPolicy()
    debug: DebugOpts = DebugOpts()

    def __post_init__(self) -> None:
        _check_target(self.target)
        _check_safety(self.safety)
        _check_debug(self.debug)

    def to_dict(self) -> dict[str, Any]:
        return {
            "cmd": "test",
            "debug": self.debug.to_dict(),
            "safety": self.safety.to_dict(),
            "target": self.target.to_dict(),
        }

    def to_json(self) -> str:
        return _canonical_json(self.to_dict())


@dataclass(frozen=True, slots=True)
class WhyRequest:
    query: WhyQuery

    def __post_init__(self) -> None:
        _check_why_query(self.query)

    def to_dict(self) -> dict[str, Any]:
        return {
            "cmd": "why",
            "query": self.query.to_dict(),
        }

    def to_json(self) -> str:
        return _canonical_json(self.to_dict())


Request = CheckRequest | BuildRequest | RunRequest | TestRequest | WhyRequest


# ---------------------------------------------------------------------------
# Response ADT
# ---------------------------------------------------------------------------

DiagnosticSeverity = Literal["error", "warning", "note", "help"]


@dataclass(frozen=True, slots=True)
class Diagnostic:
    severity: DiagnosticSeverity
    message: str
    code: str | None = None
    file: str | None = None
    line: int | None = None
    column: int | None = None


@dataclass(frozen=True, slots=True)
class CommandStats:
    wall_ms: int
    tasks_total: int
    tasks_cached: int
    tasks_executed: int
    peak_rss_bytes: int | None = None


@dataclass(frozen=True, slots=True)
class ResponseError:
    code: str
    message: str
    path: str | None = None


@dataclass(frozen=True, slots=True)
class OkResponse:
    exit_code: int
    diagnostics: tuple[Diagnostic, ...] = ()
    artifact: str | None = None
    stdout: str | None = None
    stderr: str | None = None
    tab: str | None = None
    stats: CommandStats | None = None


@dataclass(frozen=True, slots=True)
class ErrResponse:
    error: ResponseError
    diagnostics: tuple[Diagnostic, ...] = ()


Response = OkResponse | ErrResponse


class BlazeRpcError(RuntimeError):
    """Raised when `blaze rpc` fails to start or emits malformed response JSON."""

    def __init__(
        self,
        message: str,
        *,
        exit_code: int | None = None,
        stdout: str = "",
        stderr: str = "",
    ) -> None:
        super().__init__(message)
        self.exit_code = exit_code
        self.stdout = stdout
        self.stderr = stderr


def _parse_diagnostic(raw: Any, index: int) -> Diagnostic:
    if not isinstance(raw, dict):
        raise BlazeRpcError(f"diagnostics[{index}]: expected object")
    sev = raw.get("severity")
    if sev not in ("error", "warning", "note", "help"):
        raise BlazeRpcError(f"diagnostics[{index}].severity: invalid severity {sev!r}")
    msg = raw.get("message")
    if not isinstance(msg, str):
        raise BlazeRpcError(f"diagnostics[{index}].message: expected str")
    return Diagnostic(
        severity=sev,
        message=msg,
        code=raw.get("code"),
        file=raw.get("file"),
        line=raw.get("line"),
        column=raw.get("column"),
    )


def _parse_stats(raw: Any) -> CommandStats | None:
    if raw is None:
        return None
    if not isinstance(raw, dict):
        raise BlazeRpcError("stats: expected object")
    return CommandStats(
        wall_ms=int(raw["wall_ms"]),
        tasks_total=int(raw["tasks_total"]),
        tasks_cached=int(raw["tasks_cached"]),
        tasks_executed=int(raw["tasks_executed"]),
        peak_rss_bytes=int(raw["peak_rss_bytes"]) if raw.get("peak_rss_bytes") is not None else None,
    )


def decode_response_json(raw: str) -> Response:
    """Decode a canonical JSON response emitted by `blaze rpc`."""
    try:
        data = json.loads(raw)
    except json.JSONDecodeError as exc:
        raise BlazeRpcError(f"blaze rpc returned invalid JSON: {exc}", stdout=raw) from exc

    if not isinstance(data, dict):
        raise BlazeRpcError("blaze rpc response must be a JSON object", stdout=raw)

    raw_diags = data.get("diagnostics", [])
    if not isinstance(raw_diags, list):
        raise BlazeRpcError("diagnostics: expected list", stdout=raw)
    diags = tuple(_parse_diagnostic(item, i) for i, item in enumerate(raw_diags))

    status = data.get("status")
    if status == "ok":
        exit_code = data.get("exit_code")
        if isinstance(exit_code, bool) or not isinstance(exit_code, int):
            raise BlazeRpcError("exit_code: expected int", stdout=raw)
        return OkResponse(
            exit_code=exit_code,
            diagnostics=diags,
            artifact=data.get("artifact"),
            stdout=data.get("stdout"),
            stderr=data.get("stderr"),
            tab=data.get("tab"),
            stats=_parse_stats(data.get("stats")),
        )
    if status == "error":
        err_obj = data.get("error")
        if not isinstance(err_obj, dict):
            raise BlazeRpcError("error: expected object", stdout=raw)
        code = err_obj.get("code")
        message = err_obj.get("message")
        if not isinstance(code, str) or not isinstance(message, str):
            raise BlazeRpcError("error: expected string `code` and `message`", stdout=raw)
        return ErrResponse(
            error=ResponseError(code=code, message=message, path=err_obj.get("path")),
            diagnostics=diags,
        )

    raise BlazeRpcError(
        f"blaze rpc response has invalid status {status!r}; expected 'ok' or 'error'",
        stdout=raw,
    )


# ---------------------------------------------------------------------------
# Blaze Client
# ---------------------------------------------------------------------------


class Blaze:
    """Typed zero-dependency client for `blaze rpc`."""

    __slots__ = ("bin", "cwd", "env", "timeout")

    def __init__(
        self,
        bin: str | Path = "blaze",
        cwd: str | Path | None = None,
        *,
        env: Mapping[str, str] | None = None,
        timeout: float | None = None,
    ) -> None:
        self.bin: str = os.fspath(bin)
        self.cwd: str | None = os.fspath(cwd) if cwd is not None else None
        self.env: dict[str, str] | None = dict(env) if env is not None else None
        self.timeout: float | None = timeout

    def rpc(self, req: Request) -> Response:
        """Send a canonical `Request` to `blaze rpc` over stdin and decode the `Response`."""
        if not isinstance(req, (CheckRequest, BuildRequest, RunRequest, TestRequest, WhyRequest)):
            raise TypeError(f"req: expected Request ADT, found {type(req).__name__}")
        payload = req.to_json()
        proc_env: dict[str, str] | None = None
        if self.env is not None:
            proc_env = {**os.environ, **self.env}

        try:
            proc = subprocess.run(
                [self.bin, "rpc"],
                input=payload,
                text=True,
                capture_output=True,
                cwd=self.cwd,
                env=proc_env,
                timeout=self.timeout,
                check=False,
            )
        except OSError as exc:
            raise BlazeRpcError(f"failed to spawn {self.bin!r} rpc: {exc}") from exc

        stdout = proc.stdout.strip()
        if not stdout:
            detail = f": {proc.stderr.strip()}" if proc.stderr.strip() else ""
            raise BlazeRpcError(
                f"blaze rpc produced empty stdout (exit code {proc.returncode}){detail}",
                exit_code=proc.returncode,
                stdout=proc.stdout,
                stderr=proc.stderr,
            )

        try:
            return decode_response_json(stdout)
        except BlazeRpcError as exc:
            raise BlazeRpcError(
                str(exc),
                exit_code=proc.returncode,
                stdout=proc.stdout,
                stderr=proc.stderr,
            ) from exc

    def check(
        self,
        target: Target = TargetWorkspace(),
        *,
        safety: SafetyPolicy = SafetyPolicy(),
        debug: DebugOpts = DebugOpts(),
    ) -> Response:
        return self.rpc(CheckRequest(target=target, safety=safety, debug=debug))

    def build(
        self,
        mode: CompileMode,
        *,
        target: Target = TargetWorkspace(),
        out: str | None = None,
        safety: SafetyPolicy = SafetyPolicy(),
        debug: DebugOpts = DebugOpts(),
    ) -> Response:
        return self.rpc(
            BuildRequest(target=target, mode=mode, out=out, safety=safety, debug=debug)
        )

    def run(
        self,
        target: Target = TargetWorkspace(),
        *,
        args: Sequence[str] = (),
        safety: SafetyPolicy = SafetyPolicy(),
        debug: DebugOpts = DebugOpts(),
    ) -> Response:
        return self.rpc(
            RunRequest(target=target, args=tuple(args), safety=safety, debug=debug)
        )

    def test(
        self,
        target: Target = TargetWorkspace(),
        *,
        safety: SafetyPolicy = SafetyPolicy(),
        debug: DebugOpts = DebugOpts(),
    ) -> Response:
        return self.rpc(TestRequest(target=target, safety=safety, debug=debug))

    def why(self, query: WhyQuery = WhySummary()) -> Response:
        return self.rpc(WhyRequest(query=query))
