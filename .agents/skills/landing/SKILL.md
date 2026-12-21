---
name: landing
description: "How a change gets to main and ships as a release: normal PRs verify locally on the Mac (`zig build test` Debug & ReleaseFast + 3-OS cross-compile `x86_64-linux-gnu` & `x86_64-windows-gnu`, plus `blaze-smoke 2` for Rust CLI changes) and admin-merge immediately (`gh pr merge --squash --admin --delete-branch`) because GitHub Actions CI is disabled on normal PRs; stable releases (`v0.x`, `v1.0`, `release/*`) run full 3-OS (`macos-15`, `ubuntu-latest`, `windows-latest`) + `ci/ecosystem.json` `stable-required` CI and require 100% GREEN before publishing; crediting people with `Co-authored-by:`; and Minecraft-style release versioning (see `.agents/skills/releasing/SKILL.md`). Load before committing, opening, merging (admin merges too) or finishing a pull request, picking up someone else's, or cutting a release."
---

# Landing changes

## land-through-pr (rule 37)

GitHub Actions CI is **disabled on normal PRs** — never wait on PR checks or queues. Land ready
changes immediately after local verification on the Mac, and fast-forward local `main` once merged
so finished work never sits on a stale branch:

1. **Normal PRs (local Mac verification + immediate admin-merge):**
   - Rebase or merge current `origin/main` cleanly.
   - Verify locally on the Mac:
     - Native Zig compiler (`compiler/`): `zig build test` (Debug) and `zig build test -Doptimize=ReleaseFast`,
       plus 3-OS cross-compile checks (`zig build -Dtarget=x86_64-linux-gnu -Doptimize=ReleaseFast`
       and `zig build -Dtarget=x86_64-windows-gnu -Doptimize=ReleaseFast`).
     - Rust CLI / runtime crates (`crates/`): run crate tests, `gate`, and the Rule-68 `blaze-smoke 2`
       quote on the exact clean tree when touching `crates/`.
     - Workflow / `.github/` edits: run `LC_ALL=C bash .github/scripts/check-ci.sh` and
       `bash .github/scripts/test-assets.sh`.
   - Open the PR with the local verification summary and **admin-merge immediately**:
     `gh pr merge --squash --admin --delete-branch`. Never push directly to `main`.
2. **Stable releases (`v0.x`, `v1.0`, `release/*`):**
   - Trigger full 3-OS (`macos-15`, `ubuntu-latest`, `windows-latest`) + `ci/ecosystem.json`
     `stable-required` GitHub Actions CI (`.github/workflows/ecosystem-release-gate.yml`) and require
     **100% GREEN** before publishing (see `.agents/skills/releasing/SKILL.md`).

See [docs/contributing.md#landing-a-change](../../../docs/contributing.md#landing-a-change).

## own-prs-to-merge (rule 38)

Any agent may take any open pull request or issue to done (merge main, resolve conflicts, fix its
gate, finish a draft) rather than hand it back; tell the owning lane what changed. Close one only
when it is wrong, saying why.

## credit-people (rule 40)

A commit or pull request built on someone's suggestion, diagnosis or patch gets a `Co-authored-by:
Name <id+login@users.noreply.github.com>` trailer for each of them and says where it came from.

See [docs/contributing.md#credit](../../../docs/contributing.md#credit).

## agents-are-a-cost (rule 48)

**Root coordinator pure delegation:** When you are the root (coordinator) agent talking directly to
the user, make **NO** direct file-read, file-edit, search, or shell tool calls — ONLY spawn or
message subagents (`invoke_subagent` / `send_message`). Delegate ALL reading, research, planning,
editing, building, checking, testing, and PR landing to subagents so the root coordinator's context
stays tiny and it remains immediately responsive to incoming user requests at all times. Keep
delegation purposeful (an agent costs its whole context, so write crisp interface-first briefs with
owned paths, contracts, and checks, and never start an idle fleet just to summarise). **Parallel /
Capped-Core Side-Check & Conflict-Witness Rule (`.orc` `scripts --bin swarm`, No Binary "0 CPU"
Taboo or Phantom Deferral):** Optimize expected wall-clock time to verified completion `E[T_done]`
using `blaze run -q -p scripts --bin swarm` + `tools/orc/{priors,machines}.tab`. Never treat an
active checkout or running build as a single serial lock, never skip a capped-core falsifier or
disjoint task on a binary "0 CPU" taboo, and **never defer work until "after wave/PR N merges" for
vague conflict risk**. Run any capped-core falsifier or disjoint task `a` in parallel with a slow
build whenever `E[T_done | a] < E[T_done | wait]` (i.e. `p * T_saved > (1 - p) * C_contention`,
declared via `.orc` `parallel_when:`), and flag any **>50% speedup** opportunity across
machines/cores with **`🚨`**. You may skip or defer `a` ONLY if you cite an `.orc` receipt witnessing
either (1) a concrete `(worker, file)` collision or data/runtime dependency, OR (2) `E[T_done | a]
>= E[T_done | wait]`. Otherwise branch an isolated temporary worktree (removed immediately on merge)
and dispatch the worker in that **same turn** rather than queuing behind the active worker. There is
no cap on lanes beyond disjoint files and `E[T_done | a] < E[T_done | wait]`; if you are about to
say a ready piece is "queued", "next", or "when a lane frees up", start it immediately instead.
**DAG Task Queue (`agents/tasks.json` + pure-Blaze `blaze run -q -p scripts --bin tasks` / live
Git-attested task coordinator):** Record EVERY user request and multi-step work item in the acyclic
task DAG (`deps` and `touches` path prefixes) via `blaze run -q -p scripts --bin tasks --
'{"command": "add", ...}'` (or the live Git-attested task coordinator once deployed) and admin-merge
queue updates immediately. Pop maximally parallel, mutually file-disjoint ready tasks (`{"command":
"ready"}` / `{"command": "pop", ...}`, automatically respecting active `in_progress` file locks),
stage each lane's clean commit (`{"command": "stage", ...}`) after fast crate-local unit tests with
zero redundant cold full-workspace builds, and mark merged items complete (`{"command": "done",
...}`) to Kahn-forward-wake the next parallel wave. **No option-picking or deferred-execution
stalls:** Never pause to present a menu of options, ask which fix to pursue, or serialize
independent work whenever multiple actionable gaps surface across disjoint areas — across (1) user
criticism or design-review feedback, (2) benchmark, profile, or dogfooding gaps, and (3) follow-up
fixes, PR/CI findings, or sibling-class sweeps. Briefly note any tradeoff, immediately launch ALL
best long-term SOTA fixes in parallel subagents across disjoint paths/branches, verify once, and
admin-merge unprompted (stopping only for truly irreversible or security/billing-boundary
decisions). **Always use one unified merge train:** Parallel lanes work on disjoint branches and
keep clean per-lane commits. Fold every ready disjoint branch into the same train on `origin/main`.
Never run separate verification, rebase, or PR trains for parallel lanes. One integrator uses one
warm store to build the combined tree once and run one check, test, and exact-tree Rule-68
`blaze-smoke 2` pass for the ready batch. If a branch fails, drop only that branch, verify the
remaining exact tree on the same train, and land the rest together in one batch PR. Refresh
installed binaries, mark the merged tasks done, and clean up their branches and worktrees. Coupled
coding lanes are write-only. **Pause-and-resume lane coordination (`HOLD` on contention or
clean-store witness):** When a P0 blocker or local `blaze` binary upgrade requires a clean store or
causes heavy competing builds to satisfy `E[T_done | a] >= E[T_done | wait]`, message those
competing lanes to `HOLD` (never apply a blanket binary "0 CPU" taboo to capped-core falsifiers or
disjoint edits that satisfy `E[T_done | a] < E[T_done | wait]` and do not touch the contended
store). Keep held worktrees intact and wake them in small batches once unblocked. A lane that finds
itself appending to a list every other lane appends to has found a duplicated fact: say so, and the
list becomes one declaration. Do not give one lane a numbered list of pieces that do not depend on
each other, and do not stage intermediate piecemeal waves when the full ideal end-state can be
written in one parallel sweep.

See [docs/plan.md#how-the-work-is-run](../../../docs/plan.md#how-the-work-is-run).

## proof-before-merge (rule 68)

Nothing merges to main (through `land.py`, an admin merge, or a cut of the integration tree) until a
release blaze built from the exact tree that will be main has run the smoke (on the Mac; the quote
names its host) and its quote is in the pull request's body. That tree is the head of a branch that
contains the main it joins (`git merge origin/main` first, then build and smoke that commit): a
`--no-ff` merge of it has the head's tree. When main moves past the head, the merge's tree changes,
and the quote is made again. The smoke is `scripts/src/bin/smoke.rs`: build from that checkout with
JIT-first `blaze build -p blaze-cli -p blaze-launcher` (use `--bundle` + PGO hot tier for portable
binaries). NEVER use `--aot-experimental` on `blaze-cli` for dev or PR smokes. Then run `blaze run
-q -p scripts --bin smoke -- '{"blaze": "<release blaze>", "work": "<empty dir>"}' > smoke.txt`. It
runs hello-world in a fresh home, each step one child under a deadline that kills its process group
(cold 180 s, the rest 60 s: ceilings for something being wrong, not performance bars): a cold `blaze
run`, a no-op `blaze run`, a body edit then `blaze run`, a comment edit then `blaze run` (each
counted only with exit status 0 and the program's own line, the new line after the body edit), then
`blaze check` and `blaze test`. The latter must execute and pass one assertion on the edited value.
Its standard output is the quote, a block whose first line is `blaze-smoke 2`: the tree (`git
rev-parse HEAD^{tree}`, with `+dirty <sha256>` when the checkout had changes), the binary's sha256,
the host, each step's outcome and wall time, and `verdict ok` or `verdict FAILED <the first
failure>` (`measure-the-exact-tree`). It exits 0 only for `verdict ok`; a failed step's output tail,
`serve.log`'s tail and the slowest spans of the last build go to standard error, so the finding
needs no rerun (`every-command-has-a-timeout`). `land.py` puts the quote in the body and will not
open, resume or merge a pull request unless `smoke '{"verify": ...}'` holds the quote to the head's
tree, clean, with verdict ok; it asks again just before it merges, against the head GitHub has, and
refuses when main has moved past that head. No flag skips this, and an admin merge needs it as much.
A change to compiler front-end, monomorphization/poly_canon, LIR/LTO, codegen, or linker crates also
runs the fast ~10s real-`std` AOT canary (`timeout 300 <release blaze> build --aot-experimental -p
blaze-fact-shim --bin blaze-fact-shim -o <out>` and executes `<out>` expecting exit `127` without
`BLAZE_FACT_SHIM_RUN`) so real-`std` codegen/LTO/linking regressions fail in seconds before merge
instead of mid-release (`sharpen-your-tools`). A change to build scripts, proc macros, C
dependencies or the sandbox also runs `harness/v2/real_smoke.py` (how-to `real-smoke`; it still
copies a `blaze-engine` binary, which no build makes). A step that fails or times out blocks the
merge: fix it, never run it again hoping it passes (`no-fallback`). The merge gate's compile and
unit tests do not stand in for this, and neither does a smoke of the branch before the merge or of
another commit. A change that builds no binary (only docs or these rules) is smoked too: an
exemption a pull request declares for itself is the kind of stand-in this rule removes.

See [docs/contributing.md#landing-a-change](../../../docs/contributing.md#landing-a-change).

## release-versioning (rule 97)

Use Minecraft-style `MAJOR.MINOR` milestone numbers for public `stable` releases (`0.1` -> `0.2` ->
`0.3`..., with `0.X.Y` for bugfix patches between drops), keeping dated `0.YYYYMMDD.N` builds on
`canary` (`promote_stable=false`) so engineering ships continuously without slowing down or diluting
public milestones. Cut `1.0` once the core Rust drop-in contract is stabilized with few bugs on real
macOS/Linux/Windows Cargo workspaces (including native `build.rs` / `-sys` crates), then continue
`1.x` (or year-based drops) and reserve `2.0` for a genuine full-stack paradigm shift. Load
`.agents/skills/releasing/SKILL.md` before cutting, tagging, or announcing a release.

See [docs/release.md](../../../docs/release.md).

## The smoke before a merge

What `proof-before-merge` asks, step by step:

1. Make the exact tree: `git merge origin/main` into the branch and commit, so its head contains
   the main it joins (a `--no-ff` merge of it then has the head's tree). `land.py` refuses a head
   that does not contain origin/main.
2. On the Mac, build the CLI and launcher in that checkout with JIT-first
   `blaze build -p blaze-cli -p blaze-launcher`. Use `--bundle` + PGO hot tier for portable binaries.
   Never use `--aot-experimental` on `blaze-cli` for routine PR smokes.
   Keep both binaries together in the output directory.
3. Run `blaze run -q -p scripts --bin smoke -- '{"blaze": "<absolute path to blaze>",
   "work": "<an empty directory>"}' > smoke.txt` in the same checkout. Each step has a
   deadline. The harness exits 0 only for `verdict ok`.
4. On compiler/backend/codegen/linker PRs, also run the fast real-`std` AOT canary:
   `timeout 300 <release/blaze> build --aot-experimental -p blaze-fact-shim --bin blaze-fact-shim -o <out>`
   and verify `<out>` exits `127` when run without `BLAZE_FACT_SHIM_RUN`.
5. On a failure or a timeout, its standard error holds the finding: the step's output tail,
   `serve.log`'s tail and the slowest spans of the last build. The merge waits for its fix;
   never run it again hoping it passes.
6. `land.py '{"what": "...", "smoke": "smoke.txt"}'` puts the quote (the block that starts
   `blaze-smoke 2`: tree, binary hash, host, each step's outcome and time, verdict) in the
   pull request's body, and checks it again before it merges.

## How landing works

Normal PRs verify locally on the Mac (`zig build test` Debug & ReleaseFast + 3-OS cross-compile
`x86_64-linux-gnu` & `x86_64-windows-gnu`, plus `blaze-smoke 2` for Rust CLI changes), open a PR
quoting the verification results, and **admin-merge immediately** (`gh pr merge --squash --admin --delete-branch`).
GitHub Actions CI is disabled on normal PRs and reserved strictly for stable releases (`v0.x`, `v1.0`,
`release/*`), scheduled runs, and `workflow_dispatch`. If a branch conflicts with `origin/main`,
rebase/merge `origin/main`, re-run the local verification on the exact tree, and admin-merge.

A `Co-authored-by:` trailer uses the address the person's own commits use, or
`<id>+<login>@users.noreply.github.com` with the id from `gh api users/<login> -q .id`; name the
issue or comment the idea came from in the message too, and keep every trailer through a squash.
