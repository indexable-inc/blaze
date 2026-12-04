#!/usr/bin/env python3
"""Unit tests for tools/tasks.py (DAG validation, Kahn wake, touches conflict exclusion, CLI round-trip)."""

from __future__ import annotations

import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout

sys.path.insert(0, str(Path(__file__).resolve().parent))
import tasks as tasks_mod


def _make_task(
    tid: str,
    *,
    title: str | None = None,
    status: str = "pending",
    priority: int = 1,
    deps: list[str] | None = None,
    touches: list[str] | None = None,
    **extra,
) -> dict:
    obj = {
        "id": tid,
        "title": title or f"Task {tid}",
        "status": status,
        "priority": priority,
        "deps": deps if deps is not None else [],
        "touches": touches if touches is not None else [f"crates/{tid}/"],
    }
    obj.update(extra)
    return obj


def _run_cli(argv: list[str]) -> tuple[int, str, str]:
    out = io.StringIO()
    err = io.StringIO()
    with redirect_stdout(out), redirect_stderr(err):
        rc = tasks_mod.main(argv)
    return rc, out.getvalue(), err.getvalue()


class TestTasksDag(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.tasks_file = Path(self._tmp.name) / "tasks.json"

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def _write(self, task_list: list[dict]) -> None:
        tasks_mod.save_tasks_atomic(self.tasks_file, {"version": 1, "tasks": task_list})

    def test_cycle_detection_reports_exact_cycle(self) -> None:
        data = {
            "version": 1,
            "tasks": [
                _make_task("alpha", deps=["gamma"]),
                _make_task("beta", deps=["alpha"]),
                _make_task("gamma", deps=["beta"]),
                _make_task("root", deps=[]),
            ],
        }
        with self.assertRaises(tasks_mod.DagError) as ctx:
            tasks_mod.validate_data(data)
        msg = str(ctx.exception)
        self.assertIn("cycle detected", msg)
        self.assertIn("alpha", msg)
        self.assertIn("beta", msg)
        self.assertIn("gamma", msg)

    def test_self_dependency_cycle_rejected(self) -> None:
        data = {"version": 1, "tasks": [_make_task("self-loop", deps=["self-loop"])]}
        with self.assertRaises(tasks_mod.DagError) as ctx:
            tasks_mod.validate_data(data)
        self.assertIn("self-loop -> self-loop", str(ctx.exception))

    def test_dangling_dependency_rejected(self) -> None:
        data = {"version": 1, "tasks": [_make_task("child", deps=["does-not-exist"])]}
        with self.assertRaises(tasks_mod.DagError) as ctx:
            tasks_mod.validate_data(data)
        self.assertIn("dangling dependency", str(ctx.exception))
        self.assertIn("does-not-exist", str(ctx.exception))

    def test_duplicate_id_and_unknown_field_rejected(self) -> None:
        dup = {"version": 1, "tasks": [_make_task("dup"), _make_task("dup")]}
        with self.assertRaises(tasks_mod.DagError):
            tasks_mod.validate_data(dup)

        bad_field = _make_task("ok")
        bad_field["bogus"] = 123
        with self.assertRaises(tasks_mod.DagError):
            tasks_mod.validate_data({"version": 1, "tasks": [bad_field]})

    def test_paths_conflict_prefix_star_and_boundaries(self) -> None:
        self.assertTrue(tasks_mod.paths_conflict("*", "crates/foo/src/lib.rs"))
        self.assertTrue(tasks_mod.paths_conflict("crates/blaze-cli/", "crates/blaze-cli/src/main.rs"))
        self.assertTrue(tasks_mod.paths_conflict("crates/blaze-cli/src/engine_", "crates/blaze-cli/src/engine_start.rs"))
        self.assertTrue(tasks_mod.paths_conflict("crates/blaze-cli/src/", "crates/blaze-cli/src/engine_"))
        self.assertFalse(tasks_mod.paths_conflict("scripts/", "scripts-release/"))
        self.assertFalse(tasks_mod.paths_conflict("crates/blaze-cli", "crates/blaze-cli-spec/src/lib.rs"))
        self.assertFalse(tasks_mod.paths_conflict("crates/a.rs", "crates/a.rs.bak"))

    def test_touches_conflict_exclusion_between_popped_and_in_progress(self) -> None:
        self._write(
            [
                _make_task(
                    "active-worker",
                    status="in_progress",
                    priority=0,
                    touches=["crates/blaze-cli/src/build/"],
                    owner="agent-1",
                ),
                _make_task(
                    "blocked-by-active",
                    priority=0,
                    touches=["crates/blaze-cli/src/build/lto.rs"],
                ),
                _make_task(
                    "win-a",
                    priority=0,
                    touches=["crates/blaze-fetch/src/"],
                ),
                _make_task(
                    "conflict-with-win-a",
                    priority=1,
                    touches=["crates/blaze-fetch/src/remote_cas.rs"],
                ),
                _make_task(
                    "win-b",
                    priority=1,
                    touches=["crates/blaze-emit/src/"],
                ),
                _make_task(
                    "star-barrier",
                    priority=2,
                    touches=["*"],
                ),
            ]
        )

        rc, out, err = _run_cli(["--file", str(self.tasks_file), "ready", "--json"])
        self.assertEqual(rc, 0, err)
        payload = json.loads(out)
        wave_ids = [t["id"] for t in payload["parallel_wave"]]
        self.assertEqual(wave_ids, ["win-a", "win-b"])

        deferred = {item["task"]["id"]: item["conflicts_with"] for item in payload["deferred_by_conflict"]}
        self.assertEqual(deferred["blocked-by-active"], ["active-worker"])
        self.assertEqual(deferred["conflict-with-win-a"], ["win-a"])
        self.assertIn("active-worker", deferred["star-barrier"])

        # Popping should only claim win-a and win-b, never conflicting tasks.
        rc, out, err = _run_cli(
            ["--file", str(self.tasks_file), "pop", "--owner", "wave-1", "--json"]
        )
        self.assertEqual(rc, 0, err)
        popped = json.loads(out)["popped"]
        self.assertEqual([t["id"] for t in popped], ["win-a", "win-b"])
        for t in popped:
            self.assertEqual(t["status"], "in_progress")
            self.assertEqual(t["owner"], "wave-1")

        # Second pop immediately yields 0 because remaining ready tasks conflict with active ones.
        rc, out, err = _run_cli(["--file", str(self.tasks_file), "pop", "--json"])
        self.assertEqual(rc, 0, err)
        self.assertEqual(json.loads(out)["count"], 0)

    def test_kahn_forward_wake_and_full_cli_round_trip(self) -> None:
        self._write([_make_task("step-1", priority=0, touches=["crates/a/"])])

        # Add step-2 depending on step-1 and step-3 depending on step-2.
        rc, out, err = _run_cli(
            [
                "--file",
                str(self.tasks_file),
                "add",
                "--id",
                "step-2",
                "--title",
                "Wire B after A",
                "--priority",
                "0",
                "--deps",
                "step-1",
                "--touches",
                "crates/b/",
                "--notes",
                "depends on step-1",
                "--json",
            ]
        )
        self.assertEqual(rc, 0, err)
        self.assertEqual(json.loads(out)["added"]["id"], "step-2")

        rc, out, err = _run_cli(
            [
                "--file",
                str(self.tasks_file),
                "add",
                "--id",
                "step-3",
                "--title",
                "Wire C after B",
                "--priority",
                "1",
                "--deps",
                "step-2",
                "--touches",
                "crates/c/",
                "--json",
            ]
        )
        self.assertEqual(rc, 0, err)

        # Pop step-1 -> in_progress.
        rc, out, err = _run_cli(
            ["--file", str(self.tasks_file), "pop", "--max", "1", "--owner", "lane-1", "--branch", "feat/step-1", "--json"]
        )
        self.assertEqual(rc, 0, err)
        popped = json.loads(out)["popped"]
        self.assertEqual([t["id"] for t in popped], ["step-1"])
        self.assertEqual(popped[0]["branch"], "feat/step-1")

        # Stage step-1 -> unlocks step-2 with --include-staged-deps, not strict done deps.
        rc, out, err = _run_cli(
            [
                "--file",
                str(self.tasks_file),
                "stage",
                "--id",
                "step-1",
                "--branch",
                "feat/step-1",
                "--commit",
                "abc1234567",
                "--notes",
                "unit tests green",
                "--json",
            ]
        )
        self.assertEqual(rc, 0, err)
        staged_payload = json.loads(out)
        self.assertEqual(staged_payload["staged"]["status"], "staged")
        self.assertEqual(
            [t["id"] for t in staged_payload["newly_unlocked_with_staged_deps"]],
            ["step-2"],
        )

        # Strict ready is empty while step-1 is only staged.
        rc, out, err = _run_cli(["--file", str(self.tasks_file), "ready", "--json"])
        self.assertEqual(rc, 0, err)
        self.assertEqual(json.loads(out)["ready"], [])

        # Ready with --include-staged-deps includes step-2.
        rc, out, err = _run_cli(
            ["--file", str(self.tasks_file), "ready", "--include-staged-deps", "--json"]
        )
        self.assertEqual(rc, 0, err)
        self.assertEqual([t["id"] for t in json.loads(out)["parallel_wave"]], ["step-2"])

        # Mark step-1 done -> Kahn forward-wakes step-2 (and NOT step-3 yet).
        rc, out, err = _run_cli(
            ["--file", str(self.tasks_file), "done", "--id", "step-1", "--pr", "3055", "--json"]
        )
        self.assertEqual(rc, 0, err)
        done_payload = json.loads(out)
        self.assertEqual(done_payload["done"]["status"], "done")
        self.assertEqual(done_payload["done"]["pr"], 3055)
        self.assertEqual([t["id"] for t in done_payload["newly_unlocked"]], ["step-2"])

        # Check & status succeed on the resulting file.
        rc, out, err = _run_cli(["--file", str(self.tasks_file), "check", "--json"])
        self.assertEqual(rc, 0, err)
        self.assertTrue(json.loads(out)["ok"])

        rc, out, err = _run_cli(["--file", str(self.tasks_file), "status", "--json"])
        self.assertEqual(rc, 0, err)
        status_payload = json.loads(out)
        self.assertEqual(status_payload["counts"]["done"], 1)
        self.assertEqual(status_payload["counts"]["pending"], 2)
        self.assertEqual([t["id"] for t in status_payload["parallel_wave"]], ["step-2"])

    def test_add_cycle_rejected_without_mutating_file(self) -> None:
        self._write([_make_task("base")])
        before = self.tasks_file.read_text(encoding="utf-8")
        rc, out, err = _run_cli(
            [
                "add",
                "--file",
                str(self.tasks_file),
                "--id",
                "bad-self",
                "--title",
                "Self cycle",
                "--deps",
                "bad-self",
            ]
        )
        self.assertEqual(rc, 1)
        self.assertIn("cycle detected", err)
        self.assertEqual(self.tasks_file.read_text(encoding="utf-8"), before)

    def test_repo_live_tasks_json_is_valid_and_canonical(self) -> None:
        live = tasks_mod.default_tasks_path()
        data = tasks_mod.load_tasks(live)
        canon = tasks_mod.canonicalize_data(data)
        self.assertEqual(
            live.read_text(encoding="utf-8"),
            json.dumps(canon, indent=2, ensure_ascii=False) + "\n",
            "agents/tasks.json must be stored in canonical sorted JSON format",
        )


if __name__ == "__main__":
    unittest.main()
