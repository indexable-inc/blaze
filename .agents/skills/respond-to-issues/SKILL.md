---
name: respond-to-issues
description: "Triage, deduplicate, prioritize (P0-P3), and respond to GitHub issues and pull requests on indexable-inc/blaze: transparent AI disclosure, verification against origin/main and the latest release (flagging stale builds or already-fixed bugs with exact PR/commit citations), clean duplicate handling, and consistent community/escalation links (Blaze Discord, @andrewgazelka on X/Twitter, and andrew@ix.dev). Load before replying to, labeling, prioritizing, deduplicating, or triaging any GitHub issue or external PR."
---

# Responding to GitHub Issues and PRs

Every response to a reporter or contributor must be **honest, verified against live `origin/main` and the latest release, concise, and actionable**.

## 1. Verify Live State Before Replying

Never rely on memory or an older checkout. Before writing any triage comment:

1. **Sync `origin/main` and inspect releases:**
   ```sh
   timeout 30 git fetch origin main
   timeout 30 gh release list --repo indexable-inc/blaze --limit 5
   ```
   Check `.github/blaze-cli-version` and recent commits (`git log origin/main -n 20 --oneline`) relevant to the subsystem named in the report.
2. **Check the reporter's build age:**
   - Compare the reporter's `blaze --version` (or report date) against the latest GitHub release and `origin/main`.
   - If the report comes from a multi-day-old or pre-fix build, flag that clearly and give the upgrade command:
     ```sh
     # macOS / Linux
     curl -fsSL https://ix.dev/blaze | sh                         # latest stable release
     curl -fsSL https://ix.dev/blaze | sh -s -- --channel canary  # daily bleeding-edge build
     ```
     ```powershell
     # Windows (PowerShell)
     irm https://ix.dev/blaze/install.ps1 | iex
     ```
     Ask them to verify with `blaze --version` and re-test if the issue persists.
3. **Cite exact evidence when fixed or confirmed:**
   - **Already fixed on `origin/main`:** cite the exact PR (`#<pr>`) and commit SHA (`<sha>`), and note whether it is already in the latest release tag (`v...`) or landing in the next release / `canary`.
   - **Confirmed open on `origin/main`:** point to the exact crate/file/mechanism involved (or the specific missing piece) without inventing repros or test runs you did not execute.
   - **Needs more info:** ask for the smallest concrete artifact needed (`blaze --version`, target OS/arch, failing command + full error output, or minimal repro).

## 2. Deduplicate Cleanly

Search open and recently closed issues before replying:

```sh
timeout 30 gh issue list --repo indexable-inc/blaze --state all --search "<keywords>" --limit 20
```

- **Exact duplicate:**
  - Cross-link the canonical issue (`Duplicate of #<id>`).
  - Apply the `duplicate` label and close the duplicate issue cleanly.
  - Explicitly invite the reporter to reopen or comment if their repro is distinct (different target, flags, crate, or error).
- **Related but distinct:**
  - Cross-link the related issue(s) (`Related to #<id>`) and explain in one line how this report differs. Do not close.

## 3. Prioritize (`P0`–`P3`)

Assign a single clear priority based on user impact:

| Priority | Criteria |
| --- | --- |
| **`P0`** | Silent miscompilation or wrong runtime result, store/data corruption, sandbox/security escape, or broken install/release on a primary target (`macOS arm64`, `Linux arm64/x86_64`, `Windows x86_64/arm64`). |
| **`P1`** | Compile failure, crash/ICE/panic, hang, or major regression blocking `blaze check` / `build` / `run` / `test` on a real crate or workspace. |
| **`P2`** | Incremental or runtime performance regression, missing secondary feature, misleading diagnostic, or edge case with a clean workaround. |
| **`P3`** | Ergonomics, polish, nice-to-have feature request, or minor documentation improvement. |

Apply matching repo labels when present (`timeout 30 gh label list --repo indexable-inc/blaze`).

## 4. Transparent Disclosure and Response Structure

1. **Always disclose AI-assisted triage transparently** in every comment (e.g., *"Note: This triage response was drafted with AI assistance and verified against `origin/main`."*).
2. **Lead with the concrete finding:**
   - Status (`confirmed open`, `fixed on main in #<pr> (<sha>)`, `likely stale build`, `duplicate of #<id>`, or `needs repro`) and priority (`P0`–`P3`).
   - Exact technical summary, upgrade command (when relevant), and clear next step.
3. **End every response with the copy-paste Contact Badges footer** (matching `README.md`'s flat `shields.io` badge style so Discord, X, and email are immediately visible and clickable):

   ```markdown
   ---
   [![Discord](https://img.shields.io/badge/discord-join-1f2430?style=flat&logo=discord&logoColor=white&labelColor=0d1117)](https://discord.gg/KWnzdyJpZ3) [![X @andrewgazelka](https://img.shields.io/badge/@andrewgazelka-1f2430?style=flat&logo=x&logoColor=white&labelColor=0d1117)](https://x.com/andrewgazelka) [![Email andrew@ix.dev](https://img.shields.io/badge/email-andrew%40ix.dev-1f2430?style=flat&labelColor=0d1117)](mailto:andrew@ix.dev)
   ```

   Always use the canonical Discord invite `https://discord.gg/KWnzdyJpZ3` — never older invite codes.

## 5. External PRs and Review Threads

Apply the same rules when triaging external PRs:

- Disclose AI-assisted review transparently.
- Verify claims and diffs against `origin/main` (including whether the change follows `AGENTS.md` rules such as no `cargo`/`rustc`, `#![no_std]`/`bstd`, and no silent fallbacks).
- Never merge or close an external contributor's PR unilaterally without clear technical justification and maintainer alignment.
- Close with the copy-paste Contact Badges footer above so contributors always have an immediately visible human path on Discord, X, and email.
