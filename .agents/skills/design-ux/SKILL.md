---
name: design-ux
description: "CLI, TUI, and HTML/web design & UX standards for blaze: prominent copy-paste-ready FixBox callouts, Pen::code/Pen::inline_rich (zero raw backticks in colored TTY), semantic contrast & risk badges, aligned snippet stacking & cascade folding, pure machine views (Form::Lines, View::Agent, View::Json), blaze-screen zero-flash (< 150 ms RUN_QUIET_MS) synchronized EL-only live TUIs with scrollback-preserving exit, and zero-framework HTML5/CSS/JS views. Load before designing or editing any CLI diagnostic, blaze-report frame, blaze-screen TUI/progress view, HTML projection, site/ page, or interactive dashboard."
---

# Design & UX Standards (CLI, TUI, Web)

Every human-facing surface in blaze obeys one discipline: **instant clarity for eyes, zero noise for pipes and agents, and zero ad-hoc drawing code**. Native macOS Flecs UI lives in the `flecs-ui` skill; this skill governs CLI diagnostics (`blaze-report`), live terminal views (`blaze-screen`), and HTML projections and sites.

## 1. Visual Hierarchy & Action Emphasis (CLI / `blaze-report`)

- **Lead with the fix, never bury it:** Put the primary copy-pasteable remedy in a prominent rounded emerald/teal **`frame::fix_box`** (`FixBox` + `FixOption` → `draw::fix_callout` in `crates/blaze-report/src/frame/{mod.rs, draw.rs}`), with crisp ASCII fallback when `!caps.unicode`. Never hide the command a user needs in dim trailing prose at the bottom of an error.
  - On narrow terminals, `draw::fix_callout` measures the wrapped rows with `frame::text::styled_rows`. Keep both borders aligned. Split only tokens wider than the available row, and keep commands intact in `Form::Lines`. Below five columns omit the frame.
- **Test-parse every rendered fix against the real parser:** Never guess CLI flag spellings or `Cargo.toml` TOML schema in diagnostic strings. Derive syntax from canonical helpers (e.g. `UnsafeBlockedTarget::toml_kind()` matching `blaze-manifest`) and add a unit test that feeds the rendered snippet straight into the real CLI/manifest parser.
- **No raw markdown backticks in colored TTY output:** In `crates/blaze-report/src/frame/text.rs`, use **`Pen::code`** for standalone identifiers/keywords and **`Pen::inline_rich`** for prose containing `` `code` `` spans. When `caps.colour != Colour::None`, paired backticks are stripped and the token is rendered in bold/contrast style; only when `caps.colour == Colour::None` are literal backticks preserved to delimit code in plain text.
- **Semantic badges & three-tier contrast:**
  - **Loud (bold / severity colour):** diagnostic headline, primary subject name, primary span, copy-pasteable commands, and genuine risk badges (e.g. bold amber/red `[247 unsafe sites · 117 native FFI]`).
  - **Normal ink:** code identifiers/keywords on the span line, file paths, crate names.
  - **Quiet (dim):** calm informational/safe pills (e.g. muted `[45 unsafe sites · memory-only, 0 FFI]`), line numbers, gutters, punctuation, version metadata, counts, and secondary hints.
  - Severity colour appears only where it means something (red = error/native FFI risk, yellow/amber = warning/external work, cyan/teal = note/file hint, emerald = fix callout/pass). Never rainbow-colour syntax roles.
- **Tight vertical rhythm & cascade folding:**
  - Stack multi-site inline code excerpts via **`draw::snippet`** sharing one computed `min_gutter` so vertical rails (`│`) align cleanly with no repeated headlines or dangling empty footers.
  - Fold redundant downstream/cascaded errors behind a single quiet dim summary line (e.g. `  blocked · 1 crate, 543 items skipped (--each to list)`), keeping the root cause and `fix` box above the fold.
- **Machine views stay 100% pure:** `Form::Lines`, `View::Agent`, and `View::Json` (`crates/blaze-report/src/frame/plain.rs`, `unsafe_blocked_agent`, `unsafe_blocked_json`) emit zero ANSI escapes and zero Unicode box-drawing chrome. Every new structured diagnostic must ship paired `Form::Frames`, `Form::Lines`, `View::Agent`, and `View::Json` outputs verified by tests asserting `!out.contains('\x1b') && !out.contains('╭') && !out.contains('│')`.

## 2. Interactive Terminal & Live TUI (`blaze-screen`)

- **Zero flash on fast runs (`< 150 ms`):** Gate inline status behind **`RUN_QUIET_MS`** (`150 ms` in `crates/blaze-screen/src/run_line.rs`) and full-screen alt-screen dashboards behind **`ALT_SCREEN_QUIET_MS`** (`200 ms`). Warm runs under the threshold add 0 ms and draw zero chrome.
  - For GitHub runs use `RunStatus::remote` and `remote_phase`. Show a single temporary line only for fetch or build work. Erase at `Step::Started` and keep cached runs and pipes silent.
- **Scrollback-preserving exit:** Normal CLI commands (`check`, `build`, `run`, `test`) must never leave alt-screen amnesia or mangled partial lines behind. Collapse temporary status blocks or split panes on exit (`StatusFrame::Erase`, `StatusFrame::EraseLines`, `StatusFrame::LeaveAltScreen`, plus `LEAVE_ALT_EMERGENCY` for panic/signal hooks) cleanly back to pure stdout/stderr + one closing summary line (`frame::closing`; omitted for `blaze run` when the user program ran, because the program's output is the output).
- **Zero interference when piped or in CI:** Probe capabilities once at the CLI edge into **`blaze_screen::Caps`** via `caps::live` / `caps::alt_screen` / `caps::unicode` (`crates/blaze-screen/src/caps.rs`). Off a TTY, or under `CI`, `TF_BUILD`, `TERM=dumb`, or `BLAZE_UI=plain`, use `Caps::PIPE` and `Unwatched` for pure byte-for-byte passthrough.
- **Transparency over silence:** Any operation exceeding `RUN_QUIET_MS` shows live phase, active workers, or JIT resolution (`Step::Activity`, `Step::Progress`, `Step::Dashboard`, with `WorkKind` separating external `build.rs`/`fetch`/`proc-macro` waits from Blaze's own compiler work) — never a frozen black box. Version/build banners show short git SHA and human-readable binary age (e.g. `blaze 30dd99f8 (2m ago)`) so users immediately know which binary they are running.
- **Synchronized, flicker-free rendering:** Wrap every redraw in DEC synchronized updates (`\x1b[?2026h`…`\x1b[?2026l`) with autowrap disabled (`\x1b[?7l`…`\x1b[?7h`), clamp every row strictly to `cols - 1` display columns via `blaze_unicode`, and clear only with EL (`\x1b[K` / `\x1b[2K`) in `crates/blaze-screen/src/{encode.rs, dashboard.rs}` — **never** full-screen clear (`\x1b[2J`).

For static review, bypass difftastic's Blaze syntax parser and locate the status and width regression tests from the repository root.

```sh
git diff --no-ext-diff -- crates/blaze-report/src/frame crates/blaze-screen/src/run_line.rs crates/blaze-cli/src/run_line.rs
rg -n '^\s*fn (remote_\w+|fix_rows_\w+|command_messages_\w+)\(\)' crates/blaze-screen/src/run_line.rs crates/blaze-report/src/frame/tests.rs
```

## 3. Web / HTML Projections & Dashboards

- **Zero-framework, self-contained HTML5/CSS/JS:** Projection readers and semantic diff viewers emit one standalone HTML document with inline semantic CSS tokens (`:root` variables) and tiny vanilla JS — zero React/bundler/CDN runtime dependencies, pure `#![no_std]` sans-IO generation.
- **Apple / Linear / DHH typography & whitespace:** System UI sans (`-apple-system, BlinkMacSystemFont, "Inter", sans-serif`) for prose/chrome, `ui-monospace` for code/digests, calm dark-first contrast steps, crisp hairline borders, and generous breathing room (`line-height: 1.5`, card padding, restrained max reading width).
- **Interactive clarity over inline syntax noise:**
  - Clickable semantic jump anchors (`#item-<hex16>`) for callers, callees, trait impls, type refs, and blast-radius items.
  - Rich hover/expandable popovers (`<details>` / hover cards) holding heavy metadata (full Rust signature, `EffectSet`, hidden lifetimes/allocators, `where` bounds, digests) instead of cluttering the primary code view.
  - Instant zero-latency mode toggles (`Ruby ↔ Full Rust`) both per-item and document-wide.
  - Crisp pill badges with unambiguous semantic colour (`PASS` green, `FAIL` red, `WARN`/`PARTIAL` amber).

## 4. DRY Reusable Primitives First (Rule 30)

- **Never hand-roll ANSI escapes or `eprintln!` boxes per command:** `crates/blaze-report/src/frame/text.rs` (`Pen`) and `crates/blaze-screen/src/{encode.rs, dashboard.rs}` are the only places terminal escapes belong.
- **Build purely-borrowed, `#![no_std]` sans-IO widgets:** When a command needs a new diagnostic layout, callout, badge, or live progress widget, add or extend a shared primitive in `blaze-report` or `blaze-screen` taking borrowed slices (`&'a str`, `&'a [T]`, zero stored allocators) and explicit `Caps`, then call it from the command edge and test all output modes (`Caps::RICH`, `Caps::ANSI`, `Caps::FRAMES`, `Caps::LINES`, `View::Agent`, `View::Json`).
