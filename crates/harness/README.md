# harness

The harness daemon and CLI (`harness`) and its native macOS app (`harness-native`, Metal and AppKit
on den's flecs stack, libghostty for terminal state). Imported with its history from the standalone
`indexable-inc/harness` repository on 2026-11-03.

Every `harness*` crate here is a member of blaze's one workspace (the root `Cargo.toml` lists each; one
`Cargo.lock` and `blaze.lock` at the root; docs/v2/plan/decisions.json D223, 2026-11-27). Build it with the
current blaze, on the Mac, from the repository root:

    blaze build --release -p harness -p harness-native -p harness-video

The app is macOS (and iOS) only: off Apple targets harness-vt, harness-native-model,
harness-native-render and harness-native are empty crates, and the `harness`, `harness-browser`,
`harness-video` and `harness-native` binaries are stubs that say so, so the workspace's check and tests
on Linux pass over them. `vendor/` (the hyperion crates and cef-dll-sys) are path dependencies, not
members, as the root's `vendor/` forks are.

Install the existing release build as a regular macOS app (Finder, Spotlight and Dock):

    uv run --frozen crates/harness/scripts/cef.py '{"op": "install"}'

This installs `/Applications/blaze.app` with the blaze icon, GUI, daemon, Bun, kernel dependencies and
the already-bundled `Harness Browser.app`. It preserves running sessions. Build the binaries and
bundle the browser first; `target_dir`, `profile` and `destination` can select another build or
`~/Applications/blaze.app`. The installer verifies the app's ad-hoc signature before replacing
an existing harness installation. Agent CLIs use the tool PATH captured at installation.

## Map

| Path | What |
| --- | --- |
| `harness/` | the daemon and CLI |
| `harness-proto/` | the one schema the daemon, every client and the chat logs speak: deterministic CBOR, frames, messages, chat events, the log format and its migration |
| `harness-vt/` | terminal state through libghostty-vt (built by zig) |
| `harness-ghostty-config/` | reads the user's Ghostty config |
| `harness-native/` | the macOS app, a library with a thin binary: `scene/*.flecs` (tokens, views, keys), fonts, icons, Metal shaders; `harness_native::scene::world()` is the scene every host loads (the app, its tests, harness-video) |
| `harness-native-render/` | the renderer the app and harness-video share: Metal (Slang shaders), text, vector marks, the paint pass |
| `harness-native/` | the macOS app: `scene/*.flecs` (tokens, views, keys), fonts, icons, Metal shaders |
| `harness-native-render/` | the renderer the app and harness-video share: Metal (shaders in Slang and in Rust), text, vector marks, the paint pass |
| `harness-native-blaze/` | blaze's fire wordmark, live (drop in, catch, burn to embers), and its synthesised soundtrack (from indexable-inc/anim) |
| `harness-learn/` | Learn, the app's home, as sans-IO state machines: a course of short lessons (told one idea, asked it back), each question's spaced memory, the walk through a lesson or a review, and what the tutor agent is asked; the app's side is `harness-native/src/app/learn.rs` and `scene/widgets/learn.flecs` |
| `harness-video/` | videos from flecs scenes loaded into the app's own scene (its tokens, prims and `hn.*` widgets), a timeline of `Cue`s as data (blaze's launch video: `scene/launch.flecs`) |
| `harness-native-*` | the app's layers: model, flecs glue, ECS, UI layout/motion/draw/input/text and their `-api` crates, prims (`harness-native-ui-prims/scene/`), scroll physics |
| `vendor/` | the hyperion-* crates over flecs (flecs itself is the indexable-inc/flecs fork, pinned by rev in `vendor/hyperion-flecs-c/Cargo.toml`; `vendor/SOURCE.md`) |
| `scripts/zig` | fetches the pinned zig through Nix |
| `scripts/harness` | builds (with blaze) and runs the `harness` binary from this checkout |
| `mcp/` | the Bun/TypeScript kernel the daemon runs: one API (`mcp/src/kernel.ts`) behind an MCP adapter (`mcp/src/mcp.ts`) and its own socket (`mcp/src/serve.ts`); `bun install` and `bun test` in `mcp/`; `mcp/scripts/cell.ts` runs cells from a shell |
| `mcp/skills/` | harness's skills: one topic's instructions each (`<name>.md` with `name` and `description` front matter); the agent's note carries only their index, `await skill('name')` in ts loads one (`harness/src/skills.rs`, `mcp/src/skills.ts`) |
| `harness/src/system_note/` | the always-on part of every agent's note, one file per topic (`harness/src/profiles.rs`) |

## Skills

Every agent's note starts with the goal-understanding policy: recover the root objective, concrete constraints and
success criteria, and ranked priorities from context; use the existing `ask()` UI for material gaps and challenge
misaligned proxy metrics with evidence. Every question addressed to the person, including casual questions,
uses `await ask(...)` rather than a question in plain chat text. Clear small requests stay autonomous.

An agent's system note carries what every turn needs (`harness/src/system_note/`) and ends with an index of skills,
one line each (name and description), generated from the skill files at each launch. The full text of a skill loads
on demand: `await skill('github')` in ts returns it and the person sees a quiet "Read skill github" step; `skills()`
lists them. Skills come from `mcp/skills/` (harness's own), `$HARNESS_HOME/skills` (the user's) and the session's git
root's `.agents/skills` and `.claude/skills` (the project's), a later source overriding an earlier one by name. A
skill is `<name>.md` or `<name>/SKILL.md`, the Claude Code and Codex format; a broken one stops the launch with an
error naming its file. The daemon passes the list to the kernel as `HARNESS_SKILLS`, so the index and what `skill()`
serves are one list, for claude, codex and cursor alike. A topic only some tasks need goes in a skill, not the note.

The daemon finds the TypeScript kernel at `$HARNESS_ROOT/src/mcp.ts`, by default `crates/harness/mcp`
in the checkout it was built from. UI work: the `flecs-ui` skill (`.agents/skills/flecs-ui`).

For offscreen visual checks, `HARNESS_NATIVE_SHOT_CALLS=<file.json>` schedules live native world calls:
`[{"at": 0.8, "call": {"op": "emotion", "device": "/private/tmp/shot/harnessd.sock", "session": 1,
"emotion": "focused", "reason": "Checking the design"}}]`. Use a private `HARNESS_HOME` and shot fixture;
calls are never journaled. The input is bounded to 1 MiB, 128 calls, and times within the shot duration.

## Protocol and chat logs

One versioned schema, `harness-proto` (its `SCHEMA`, now 1), covers the daemon socket and every chat
log. There is no JSON path. Its encoding is deterministic CBOR (ciborium plus a canonicalizing pass:
map keys sorted by encoded bytes, shortest integers and floats, definite lengths, integral floats
written as integers), so Rust and the kernel write the same bytes for the same value.

- Socket frames are `[type u8][len u32 BE][payload]`. `T_CBOR` (6) carries a message: `Up` from a
  client, `Down` from the daemon. `T_EVENT` (7) carries a chat event. `T_DATA` (2) carries raw
  terminal bytes. Any other type is refused by name.
- Every connection opens with the client's `Up::Hello { schema }`. The daemon answers with
  `Down::Hello { schema, pid }`, or with an error naming both versions, and then closes.
- A chat's log is `objects/<id>/chat`: the magic `harness-chat/1\n`, then the `T_EVENT` frames the
  socket carried, appended. Attaching replays those frames as they are, so the history is the same
  bytes as the live feed. A torn last frame (a crash mid-append) is cut off at open and reported as
  an error event.
- An NDJSON log from before schema 1 is converted once, at daemon start: write `chat.migrating`,
  fsync it, rename it over `chat`, fsync the directory, then set `meta.chat_log` in SQLite. The steps
  come from `harness_proto::migrate::plan`, a sans-IO plan. Its test crashes at every step and checks
  that every event survives exactly once, and planted bugs (a missing sync, marking first, trusting
  the mark) must each fail it.
- `harness log <id|s<n>|path>` prints a log as one JSON event per line. Bad records and a torn tail
  go to stderr.
- The kernel mirrors the types once, in `mcp/src/cbor.ts` and `mcp/src/wire.ts`.
  `mcp/src/wire.test.ts` round-trips the crate's `fixtures/` byte for byte. The kernel's `sql`
  decodes the logs into the `chat`, `chats` and `messages` views.
