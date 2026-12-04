#!/usr/bin/env python3
"""DAG task queue CLI for agents/tasks.json (stdlib-only, <15ms, atomic writes)."""

from __future__ import annotations

import argparse
from collections import deque
import json
import os
from pathlib import Path
import re
import sys
import tempfile
from typing import Any

VALID_STATUSES = ("pending", "in_progress", "staged", "done", "blocked")
STATUS_ORDER = ("in_progress", "staged", "pending", "blocked", "done")
REQUIRED_FIELDS = ("id", "title", "status", "priority", "deps", "touches")
OPTIONAL_FIELDS = ("owner", "branch", "commit", "pr", "notes")
ALL_FIELDS = REQUIRED_FIELDS + OPTIONAL_FIELDS
ALLOWED_FIELD_SET = frozenset(ALL_FIELDS)
ID_RE = re.compile(r"^[a-z0-9][a-z0-9-]*$")


class DagError(Exception):
    """Raised when agents/tasks.json violates schema or DAG invariants."""


def default_tasks_path() -> Path:
    return Path(__file__).resolve().parent.parent / "agents" / "tasks.json"


def _is_int(value: Any) -> bool:
    return isinstance(value, int) and not isinstance(value, bool)


def _norm_path(path: str) -> str:
    cleaned = path.strip()
    while cleaned.startswith("./"):
        cleaned = cleaned[2:]
    return cleaned


def _prefix_matches(prefix: str, target: str) -> bool:
    if prefix.endswith("*"):
        return target.startswith(prefix[:-1])
    if prefix.endswith("/"):
        return target.startswith(prefix) or target == prefix[:-1]
    if prefix.endswith("_"):
        return target.startswith(prefix)
    return target.startswith(prefix + "/")


def paths_conflict(a: str, b: str) -> bool:
    na = _norm_path(a)
    nb = _norm_path(b)
    if na == "*" or nb == "*":
        return True
    if na == nb:
        return True
    return _prefix_matches(na, nb) or _prefix_matches(nb, na)


def tasks_conflict(task_a: dict[str, Any], task_b: dict[str, Any]) -> bool:
    touches_a = task_a.get("touches", [])
    touches_b = task_b.get("touches", [])
    if "*" in touches_a or "*" in touches_b:
        return True
    for pa in touches_a:
        for pb in touches_b:
            if paths_conflict(pa, pb):
                return True
    return False


def _find_cycle(remaining: set[str], deps_map: dict[str, list[str]]) -> list[str]:
    """Return an explicit directed cycle [a, b, ..., a] among remaining nodes."""
    # Walk dependency edges (u -> dep) restricted to remaining nodes.
    state: dict[str, int] = {}  # 0=unvisited, 1=visiting, 2=done
    stack: list[str] = []
    pos: dict[str, int] = {}

    def dfs(node: str) -> list[str] | None:
        state[node] = 1
        pos[node] = len(stack)
        stack.append(node)
        for nxt in sorted(deps_map.get(node, ())):
            if nxt not in remaining:
                continue
            st = state.get(nxt, 0)
            if st == 1:
                return stack[pos[nxt] :] + [nxt]
            if st == 0:
                found = dfs(nxt)
                if found is not None:
                    return found
        stack.pop()
        pos.pop(node, None)
        state[node] = 2
        return None

    for start in sorted(remaining):
        if state.get(start, 0) == 0:
            found = dfs(start)
            if found is not None:
                return found
    return sorted(remaining)


def validate_data(data: Any) -> list[str]:
    """Validate schema, unique IDs, deps, and Kahn topological acyclicity.

    Returns topological order of task IDs on success; raises DagError on failure.
    """
    if not isinstance(data, dict):
        raise DagError("top-level JSON value must be an object")

    unknown_top = sorted(set(data.keys()) - {"version", "tasks"})
    if unknown_top:
        raise DagError(f"unknown top-level field(s): {', '.join(unknown_top)}")

    version = data.get("version")
    if not _is_int(version) or version != 1:
        raise DagError(f"unsupported or missing version: {version!r} (expected 1)")

    tasks = data.get("tasks")
    if not isinstance(tasks, list):
        raise DagError("'tasks' must be a list")

    by_id: dict[str, dict[str, Any]] = {}
    for idx, task in enumerate(tasks):
        if not isinstance(task, dict):
            raise DagError(f"tasks[{idx}] must be an object")

        unknown = sorted(set(task.keys()) - ALLOWED_FIELD_SET)
        if unknown:
            tid_hint = task.get("id", f"index {idx}")
            raise DagError(f"task {tid_hint!r} has unknown field(s): {', '.join(unknown)}")

        missing = [f for f in REQUIRED_FIELDS if f not in task]
        if missing:
            tid_hint = task.get("id", f"index {idx}")
            raise DagError(f"task {tid_hint!r} is missing required field(s): {', '.join(missing)}")

        tid = task["id"]
        if not isinstance(tid, str) or not ID_RE.match(tid):
            raise DagError(f"tasks[{idx}].id must be non-empty kebab-case, got {tid!r}")
        if tid in by_id:
            raise DagError(f"duplicate task id: {tid!r}")

        title = task["title"]
        if not isinstance(title, str) or not title.strip():
            raise DagError(f"task {tid!r}: 'title' must be a non-empty string")

        status = task["status"]
        if status not in VALID_STATUSES:
            raise DagError(
                f"task {tid!r}: invalid status {status!r} (expected one of {', '.join(VALID_STATUSES)})"
            )

        priority = task["priority"]
        if not _is_int(priority) or priority < 0:
            raise DagError(f"task {tid!r}: 'priority' must be a non-negative integer, got {priority!r}")

        deps = task["deps"]
        if not isinstance(deps, list) or not all(isinstance(d, str) and d for d in deps):
            raise DagError(f"task {tid!r}: 'deps' must be a list of non-empty strings")
        if len(set(deps)) != len(deps):
            raise DagError(f"task {tid!r}: 'deps' contains duplicate entries")

        touches = task["touches"]
        if not isinstance(touches, list) or not all(isinstance(p, str) and p.strip() for p in touches):
            raise DagError(f"task {tid!r}: 'touches' must be a list of non-empty path strings")

        for str_field in ("owner", "branch", "commit", "notes"):
            if str_field in task and task[str_field] is not None:
                val = task[str_field]
                if not isinstance(val, str):
                    raise DagError(f"task {tid!r}: '{str_field}' must be a string")
                if str_field != "notes" and not val.strip():
                    raise DagError(f"task {tid!r}: '{str_field}' must not be empty")

        if "pr" in task and task["pr"] is not None:
            pr_val = task["pr"]
            if not _is_int(pr_val) or pr_val < 0:
                raise DagError(f"task {tid!r}: 'pr' must be a non-negative integer, got {pr_val!r}")

        by_id[tid] = task

    # Validate dep references & build Kahn in-degree graph (dep -> dependent).
    in_degree: dict[str, int] = {tid: 0 for tid in by_id}
    dependents: dict[str, list[str]] = {tid: [] for tid in by_id}
    deps_map: dict[str, list[str]] = {}

    for tid, task in by_id.items():
        deps_map[tid] = list(task["deps"])
        for dep in task["deps"]:
            if dep == tid:
                raise DagError(f"cycle detected (self-dependency): {tid} -> {tid}")
            if dep not in by_id:
                raise DagError(f"task {tid!r} has dangling dependency {dep!r}")
            in_degree[tid] += 1
            dependents[dep].append(tid)

    # Kahn topological sort.
    queue: deque[str] = deque(sorted(tid for tid, deg in in_degree.items() if deg == 0))
    topo: list[str] = []
    while queue:
        node = queue.popleft()
        topo.append(node)
        newly_zero: list[str] = []
        for nxt in dependents[node]:
            in_degree[nxt] -= 1
            if in_degree[nxt] == 0:
                newly_zero.append(nxt)
        for nxt in sorted(newly_zero):
            queue.append(nxt)

    if len(topo) != len(by_id):
        remaining = {tid for tid, deg in in_degree.items() if deg > 0}
        cycle = _find_cycle(remaining, deps_map)
        raise DagError(f"cycle detected in task DAG: {' -> '.join(cycle)}")

    return topo


def canonicalize_task(task: dict[str, Any]) -> dict[str, Any]:
    out: dict[str, Any] = {
        "id": task["id"],
        "title": task["title"],
        "status": task["status"],
        "priority": task["priority"],
        "deps": sorted(dict.fromkeys(task["deps"])),
        "touches": sorted(dict.fromkeys(_norm_path(p) for p in task["touches"])),
    }
    for key in OPTIONAL_FIELDS:
        val = task.get(key)
        if val is None:
            continue
        if isinstance(val, str) and val == "":
            continue
        out[key] = val
    return out


def canonicalize_data(data: dict[str, Any]) -> dict[str, Any]:
    tasks = [canonicalize_task(t) for t in data["tasks"]]
    tasks.sort(key=lambda t: t["id"])
    return {"version": 1, "tasks": tasks}


def load_tasks(path: Path) -> dict[str, Any]:
    try:
        raw = path.read_text(encoding="utf-8")
    except FileNotFoundError as exc:
        raise DagError(f"task file not found: {path}") from exc
    except OSError as exc:
        raise DagError(f"cannot read task file {path}: {exc}") from exc
    try:
        data = json.loads(raw)
    except json.JSONDecodeError as exc:
        raise DagError(f"invalid JSON in {path}: {exc}") from exc
    validate_data(data)
    return data


def save_tasks_atomic(path: Path, data: dict[str, Any]) -> dict[str, Any]:
    canon = canonicalize_data(data)
    validate_data(canon)
    payload = json.dumps(canon, indent=2, ensure_ascii=False) + "\n"
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(
        dir=str(path.parent),
        prefix=f".{path.name}.",
        suffix=".tmp",
    )
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(payload)
            fh.flush()
            os.fsync(fh.fileno())
        os.replace(tmp_name, path)
    except BaseException:
        try:
            os.unlink(tmp_name)
        except OSError:
            pass
        raise
    return canon


def compute_ready(
    tasks: list[dict[str, Any]],
    *,
    include_staged_deps: bool = False,
) -> dict[str, Any]:
    satisfied = {"done", "staged"} if include_staged_deps else {"done"}
    by_id = {t["id"]: t for t in tasks}
    in_progress = sorted(
        (t for t in tasks if t["status"] == "in_progress"),
        key=lambda t: (t["priority"], t["id"]),
    )

    ready_candidates = [
        t
        for t in tasks
        if t["status"] == "pending"
        and all(by_id[d]["status"] in satisfied for d in t["deps"])
    ]
    ready_candidates.sort(key=lambda t: (t["priority"], t["id"]))

    parallel_wave: list[dict[str, Any]] = []
    deferred: list[dict[str, Any]] = []

    for cand in ready_candidates:
        conflicts: list[str] = []
        for active in in_progress:
            if tasks_conflict(cand, active):
                conflicts.append(active["id"])
        for chosen in parallel_wave:
            if tasks_conflict(cand, chosen):
                conflicts.append(chosen["id"])
        if conflicts:
            deferred.append({"task": cand, "conflicts_with": conflicts})
        else:
            parallel_wave.append(cand)

    return {
        "include_staged_deps": include_staged_deps,
        "ready": ready_candidates,
        "parallel_wave": parallel_wave,
        "deferred_by_conflict": deferred,
        "in_progress": in_progress,
    }


def _parse_csv(raw: str | None) -> list[str]:
    if not raw:
        return []
    return [part.strip() for part in raw.split(",") if part.strip()]


def _print_json(obj: Any) -> None:
    print(json.dumps(obj, indent=2, ensure_ascii=False))


def _format_task_line(task: dict[str, Any], *, extra: str = "") -> str:
    parts = [f"P{task['priority']}", task["id"]]
    meta: list[str] = []
    if task.get("owner"):
        meta.append(f"owner={task['owner']}")
    if task.get("branch"):
        meta.append(f"branch={task['branch']}")
    if task.get("commit"):
        meta.append(f"commit={task['commit'][:10]}")
    if task.get("pr") is not None:
        meta.append(f"pr=#{task['pr']}")
    meta_str = f" ({', '.join(meta)})" if meta else ""
    suffix = f" [{extra}]" if extra else ""
    return f"  - [{parts[0]}] {parts[1]}{meta_str}: {task['title']}{suffix}"


def cmd_check(args: argparse.Namespace, path: Path) -> int:
    data = load_tasks(path)
    topo = validate_data(data)
    counts = {st: 0 for st in VALID_STATUSES}
    for t in data["tasks"]:
        counts[t["status"]] += 1
    result = {
        "ok": True,
        "file": str(path),
        "task_count": len(data["tasks"]),
        "counts": counts,
        "topological_order": topo,
    }
    if args.json:
        _print_json(result)
    else:
        summary = ", ".join(f"{st}={counts[st]}" for st in STATUS_ORDER if counts[st] > 0)
        print(f"OK: {len(data['tasks'])} tasks, acyclic DAG ({summary})")
    return 0


def cmd_ready(args: argparse.Namespace, path: Path) -> int:
    data = load_tasks(path)
    info = compute_ready(data["tasks"], include_staged_deps=args.include_staged_deps)
    if args.json:
        _print_json(
            {
                "include_staged_deps": info["include_staged_deps"],
                "ready": info["ready"],
                "parallel_wave": info["parallel_wave"],
                "deferred_by_conflict": info["deferred_by_conflict"],
            }
        )
        return 0

    mode = "done|staged deps" if args.include_staged_deps else "done deps"
    print(f"Ready tasks ({mode}): {len(info['ready'])} total, {len(info['parallel_wave'])} in maximal disjoint wave")
    if info["parallel_wave"]:
        print("Parallel wave (mutually file-disjoint & clear of in_progress):")
        for task in info["parallel_wave"]:
            touches = ", ".join(task["touches"]) if task["touches"] else "(none)"
            print(_format_task_line(task, extra=f"touches: {touches}"))
    else:
        print("Parallel wave: (none)")

    if info["deferred_by_conflict"]:
        print("Deferred by touches conflict:")
        for item in info["deferred_by_conflict"]:
            conflicts = ", ".join(item["conflicts_with"])
            print(_format_task_line(item["task"], extra=f"conflicts with: {conflicts}"))
    return 0


def cmd_pop(args: argparse.Namespace, path: Path) -> int:
    if args.max is not None and args.max < 0:
        raise DagError(f"--max must be >= 0, got {args.max}")
    data = load_tasks(path)
    info = compute_ready(data["tasks"], include_staged_deps=args.include_staged_deps)
    wave = info["parallel_wave"]
    chosen = wave if args.max is None else wave[: args.max]

    by_id = {t["id"]: t for t in data["tasks"]}
    popped: list[dict[str, Any]] = []
    for item in chosen:
        task = by_id[item["id"]]
        task["status"] = "in_progress"
        if args.owner:
            task["owner"] = args.owner
        if args.branch:
            task["branch"] = args.branch
        popped.append(task)

    canon = save_tasks_atomic(path, data)
    canon_by_id = {t["id"]: t for t in canon["tasks"]}
    popped_canon = [canon_by_id[t["id"]] for t in popped]

    if args.json:
        _print_json({"popped": popped_canon, "count": len(popped_canon)})
        return 0

    if not popped_canon:
        print("Popped 0 tasks (no file-disjoint ready tasks available).")
    else:
        print(f"Popped {len(popped_canon)} task(s) -> in_progress:")
        for task in popped_canon:
            print(_format_task_line(task))
    return 0


def cmd_add(args: argparse.Namespace, path: Path) -> int:
    data = load_tasks(path)
    task: dict[str, Any] = {
        "id": args.id,
        "title": args.title,
        "status": args.status,
        "priority": args.priority,
        "deps": _parse_csv(args.deps),
        "touches": _parse_csv(args.touches),
    }
    if args.owner:
        task["owner"] = args.owner
    if args.branch:
        task["branch"] = args.branch
    if args.commit:
        task["commit"] = args.commit
    if args.pr is not None:
        task["pr"] = args.pr
    if args.notes:
        task["notes"] = args.notes

    data["tasks"].append(task)
    canon = save_tasks_atomic(path, data)
    added = next(t for t in canon["tasks"] if t["id"] == args.id)

    if args.json:
        _print_json({"added": added})
    else:
        print("Added task:")
        print(_format_task_line(added))
    return 0


def cmd_stage(args: argparse.Namespace, path: Path) -> int:
    data = load_tasks(path)
    by_id = {t["id"]: t for t in data["tasks"]}
    if args.id not in by_id:
        raise DagError(f"unknown task id: {args.id!r}")

    before_ready_staged = {
        t["id"] for t in compute_ready(data["tasks"], include_staged_deps=True)["ready"]
    }

    task = by_id[args.id]
    task["status"] = "staged"
    task["branch"] = args.branch
    task["commit"] = args.commit
    if args.notes is not None:
        task["notes"] = args.notes

    canon = save_tasks_atomic(path, data)
    after_info = compute_ready(canon["tasks"], include_staged_deps=True)
    newly_unlocked = [
        t for t in after_info["ready"] if t["id"] not in before_ready_staged
    ]
    staged_task = next(t for t in canon["tasks"] if t["id"] == args.id)

    if args.json:
        _print_json(
            {
                "staged": staged_task,
                "newly_unlocked_with_staged_deps": newly_unlocked,
                "parallel_wave_with_staged_deps": after_info["parallel_wave"],
            }
        )
        return 0

    print("Staged task:")
    print(_format_task_line(staged_task))
    if newly_unlocked:
        print("Newly unlocked (with --include-staged-deps):")
        for item in newly_unlocked:
            print(_format_task_line(item))
    else:
        print("Newly unlocked (with --include-staged-deps): (none)")
    return 0


def cmd_done(args: argparse.Namespace, path: Path) -> int:
    data = load_tasks(path)
    by_id = {t["id"]: t for t in data["tasks"]}
    if args.id not in by_id:
        raise DagError(f"unknown task id: {args.id!r}")

    before_ready = {t["id"] for t in compute_ready(data["tasks"], include_staged_deps=False)["ready"]}

    task = by_id[args.id]
    task["status"] = "done"
    if args.pr is not None:
        task["pr"] = args.pr
    if args.commit is not None:
        task["commit"] = args.commit
    if args.notes is not None:
        task["notes"] = args.notes

    canon = save_tasks_atomic(path, data)
    after_info = compute_ready(canon["tasks"], include_staged_deps=False)
    newly_unlocked = [t for t in after_info["ready"] if t["id"] not in before_ready]
    done_task = next(t for t in canon["tasks"] if t["id"] == args.id)

    if args.json:
        _print_json(
            {
                "done": done_task,
                "newly_unlocked": newly_unlocked,
                "parallel_wave": after_info["parallel_wave"],
            }
        )
        return 0

    print("Completed task:")
    print(_format_task_line(done_task))
    if newly_unlocked:
        print("Kahn forward-wake (newly unlocked ready tasks):")
        for item in newly_unlocked:
            print(_format_task_line(item))
    else:
        print("Kahn forward-wake (newly unlocked ready tasks): (none)")
    return 0


def cmd_status(args: argparse.Namespace, path: Path) -> int:
    data = load_tasks(path)
    tasks = data["tasks"]
    by_id = {t["id"]: t for t in tasks}
    grouped: dict[str, list[dict[str, Any]]] = {st: [] for st in STATUS_ORDER}
    for t in tasks:
        grouped[t["status"]].append(t)
    for st in STATUS_ORDER:
        grouped[st].sort(key=lambda t: (t["priority"], t["id"]))

    ready_strict = compute_ready(tasks, include_staged_deps=False)
    ready_staged = compute_ready(tasks, include_staged_deps=True)

    if args.json:
        _print_json(
            {
                "file": str(path),
                "total": len(tasks),
                "counts": {st: len(grouped[st]) for st in STATUS_ORDER},
                "by_status": grouped,
                "ready": ready_strict["ready"],
                "parallel_wave": ready_strict["parallel_wave"],
                "deferred_by_conflict": ready_strict["deferred_by_conflict"],
                "parallel_wave_with_staged_deps": ready_staged["parallel_wave"],
            }
        )
        return 0

    header_counts = " | ".join(f"{st}: {len(grouped[st])}" for st in STATUS_ORDER)
    print(f"DAG Task Queue ({len(tasks)} total) — {header_counts}")
    for st in STATUS_ORDER:
        items = grouped[st]
        if not items:
            continue
        print(f"\n{st.upper()} ({len(items)}):")
        for task in items:
            extra = ""
            if st == "pending" and task["deps"]:
                unmet = [d for d in task["deps"] if by_id[d]["status"] != "done"]
                if unmet:
                    extra = f"waiting on: {', '.join(unmet)}"
                else:
                    extra = "READY"
            print(_format_task_line(task, extra=extra))

    print(f"\nNEXT READY WAVE (done deps): {len(ready_strict['parallel_wave'])} task(s)")
    for task in ready_strict["parallel_wave"]:
        print(_format_task_line(task))
    if not ready_strict["parallel_wave"] and ready_staged["parallel_wave"]:
        print(
            f"NEXT READY WAVE (with --include-staged-deps): {len(ready_staged['parallel_wave'])} task(s)"
        )
        for task in ready_staged["parallel_wave"]:
            print(_format_task_line(task))
    return 0


def build_parser() -> argparse.ArgumentParser:
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument(
        "--file",
        default=argparse.SUPPRESS,
        help="Path to tasks.json (default: <repo>/agents/tasks.json)",
    )
    common.add_argument(
        "--json",
        action="store_true",
        default=argparse.SUPPRESS,
        help="Emit structured JSON output",
    )

    parser = argparse.ArgumentParser(
        prog="tasks.py",
        description="Manage the agent DAG task queue in agents/tasks.json.",
        parents=[common],
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_check = sub.add_parser("check", parents=[common], help="Validate schema, deps, and acyclicity")
    p_check.set_defaults(func=cmd_check)

    p_ready = sub.add_parser("ready", parents=[common], help="List ready tasks and maximal disjoint parallel wave")
    p_ready.add_argument("--include-staged-deps", action="store_true", help="Treat staged deps as satisfied")
    p_ready.set_defaults(func=cmd_ready)

    p_pop = sub.add_parser("pop", parents=[common], help="Atomically claim up to N file-disjoint ready tasks")
    p_pop.add_argument("--max", type=int, default=None, help="Maximum number of tasks to pop")
    p_pop.add_argument("--owner", default=None, help="Owner agent/lane id")
    p_pop.add_argument("--branch", default=None, help="Branch name for popped task(s)")
    p_pop.add_argument("--include-staged-deps", action="store_true", help="Treat staged deps as satisfied")
    p_pop.set_defaults(func=cmd_pop)

    p_add = sub.add_parser("add", parents=[common], help="Add a task and validate the DAG")
    p_add.add_argument("--id", required=True, help="Unique kebab-case task id")
    p_add.add_argument("--title", required=True, help="Short imperative task title")
    p_add.add_argument("--priority", type=int, default=1, help="Priority (0=P0 highest, default 1)")
    p_add.add_argument("--deps", default="", help="Comma-separated dependency task IDs")
    p_add.add_argument("--touches", default="", help="Comma-separated path prefixes touched")
    p_add.add_argument("--status", default="pending", choices=VALID_STATUSES, help="Initial status (default pending)")
    p_add.add_argument("--owner", default=None, help="Optional owner id")
    p_add.add_argument("--branch", default=None, help="Optional branch name")
    p_add.add_argument("--commit", default=None, help="Optional commit SHA")
    p_add.add_argument("--pr", type=int, default=None, help="Optional PR number")
    p_add.add_argument("--notes", default=None, help="Optional concise notes")
    p_add.set_defaults(func=cmd_add)

    p_stage = sub.add_parser("stage", parents=[common], help="Mark a task staged with branch+commit")
    p_stage.add_argument("--id", required=True, help="Task id to stage")
    p_stage.add_argument("--branch", required=True, help="Git branch name")
    p_stage.add_argument("--commit", required=True, help="Git commit SHA")
    p_stage.add_argument("--notes", default=None, help="Optional updated notes")
    p_stage.set_defaults(func=cmd_stage)

    p_done = sub.add_parser("done", parents=[common], help="Mark a task done and forward-wake dependents")
    p_done.add_argument("--id", required=True, help="Task id to mark done")
    p_done.add_argument("--pr", type=int, default=None, help="Merged PR number")
    p_done.add_argument("--commit", default=None, help="Optional merged commit SHA")
    p_done.add_argument("--notes", default=None, help="Optional updated notes")
    p_done.set_defaults(func=cmd_done)

    p_status = sub.add_parser("status", parents=[common], help="Show queue summary and next ready wave")
    p_status.set_defaults(func=cmd_status)

    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    if not hasattr(args, "json"):
        args.json = False
    raw_file = getattr(args, "file", None)
    path = Path(raw_file) if raw_file else default_tasks_path()
    try:
        return args.func(args, path)
    except DagError as exc:
        if args.json:
            _print_json({"ok": False, "error": str(exc)})
        else:
            print(f"error: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
