---
status: current
summary: "Harness crate replacements, remaining callers, native build requirements and verification order."
---
# Harness dependencies

The harness manifests name **34 of the original 52 outside crates**.
This counts each registry name once across all targets, tests and vendor builds.
The transitive count has not been recomputed.

Choices are **1** remove an unused dependency, **2** use an existing Blaze package,
**3** implement the used part locally and **4** take over licensed source.
For open rows the number is the proposed route. Keep the current caller until
its replacement preserves the listed behavior.

## Daemon and CLI

| Crate | Choice and state | Caller and behavior |
| --- | --- | --- |
| ratatui | 3 migrated | [Session tree](harness/src/client.rs) uses [terminal-list](/packages/terminal-list/src/lib.rs) for navigation, multiline scrolling, styles and grapheme clipping. It redraws changed rows. ANSI sequences differ. Compare allocation of header and footer space below six rows. [Unicode sources](/packages/terminal-list/SOURCES.md) |
| crossterm | 2 migrated | [TTY](harness/src/client/tty.rs) uses Blaze terminal modes and window dimensions. Alternate screen and cursor control use ANSI. The existing tput fallback still needs the system program and now rejects dimensions above 65535. Terminal errors can read differently. |
| parquet | 3 migrated | [Archives](harness/src/archive.rs) use a [flat writer](/packages/parquet/src/lib.rs) with the same five fields and nullable timestamps. One PLAIN page per column per group, no dictionary or statistics, Blaze Zstandard default effort. Bytes, memory, file size and scan speed may differ. |
| rusqlite | 2 open | [Daemon](harness/src/db.rs) shares a connection and queries JSON. [Chat index](harness-chat-library/src/index.rs) needs FTS5 ranking, snippets, triggers, transactions and database image tests. The Blaze driver binds connections to one thread and lacks this combination. Both paths still need compiled SQLite C. |
| portable-pty | 2 open | [Session launch](harness/src/daemon.rs) needs a controlling terminal, reset signals and isolated file descriptors in one safe spawn. [Blaze PTYs](/packages/sys/src/tty.rs) can switch to blocking mode. [Process spawn](/packages/core/src/process/spawn.rs) lacks the controlling-terminal operation. Preserve writer EOF, signal status and shutdown behavior. |
| tokio | 2 partial | [Entry](harness/src/main.rs) and [frame](harness/src/frame_io.rs) and daemon tests use explicit runtimes. Startup errors propagate instead of panicking. Split Unix sockets, lagged broadcasts, watch, cancellation, process waits, timers, signals and select/join macros still need Tokio. |
| tiktoken-rs | 3 migrated | [Context accounting](harness/src/chat/context.rs) counts ordinary o200k text with [local merges](/packages/bpe/src/lib.rs), Unicode 16 categories and the licensed vocabulary. Scratch usage changes. |

## Native app and renderer

| Crate | Choice and state | Caller and behavior |
| --- | --- | --- |
| icu_segmenter, icu_properties | 1 removed in app, 2 open in renderer | [Shaping](harness-native-render/src/text/shaper.rs) needs dictionary line breaks, extended UTF-16 grapheme boundaries, script names, line classes, categories and emoji presentation. Blaze Unicode lacks the complete set. |
| ratex-types, ratex-font, ratex-parser, ratex-layout | 4 open | [Math](harness-native-render/src/math.rs) uses TeX parsing, style, glyph mapping, rules and outline placement. The parser and lexer still require generated tables, serde and error derives, normalization and multiple regex engines. |
| png | 2 migrated | [Screenshots](harness-native/src/shot.rs) and [picture sheets](harness-native-render/src/paint.rs) use Blaze image. Sheets accept palette, packed grayscale, transparency and Adam7. They cap encoded input at 160 MiB, pixels at 16 Mi and decoder storage at 208 MiB. |
| pulldown-cmark | 4 migrated | [File view](harness-native/src/app/browser/fileview.rs) uses [CommonMark](/packages/commonmark/README.md) with byte ranges for cited list items, raw HTML, tables, task lists, strikethrough and front matter. The scalar parser keeps upstream std allocation. |
| bytemuck | 1 removed in app, 2 migrated in Kip and renderer | [Vertex](harness-native-kip/src/model.rs) and [Metal records](harness-native-render/src/pack.rs) use Blaze field and padding checks and initialized byte views. Font dependencies still pull bytemuck in. |
| inventory | 3 migrated | [Layout and migration records](harness-native-flecs/src/migrate.rs) use a [typed registry](/packages/registry/src/lib.rs) populated before main. Initializer sections cover Apple, Linux and Windows. Other targets need a section definition. |
| syn, quote, proc-macro2 | 2 blocked | Both [Flecs derives](harness-native-flecs-derive/src/lib.rs) require [per-type registration and source metadata](#flecs-reflection). |
| unicode-bidi | 1 removed in app, 4 migrated in renderer | [UTF-16 resolver](/packages/bidi/src/lib.rs) retains Unicode 16 tables, paragraph levels, isolate handling and upstream vector allocation. The renderer reorders runs after line wrapping. |
| dispatch2 | 3 migrated | [Main queue](harness-native/src/main_queue.rs) and [Metal slots](harness-native-render/src/gpu.rs) use [libdispatch bindings](/packages/dispatch/src/lib.rs). A permit retains the gate through completion. Creation failure returns a renderer error. Apple bindings still bring dispatch2 transitively. |
| libc | 1 removed in renderer, 2 partial | [Daemon](harness/src/daemon.rs) and [browser](harness-browser/src/parent.rs) use Blaze system calls. The app still needs peer identity, session creation, local time and task memory on iOS as well as macOS. The corresponding Blaze APIs are macOS-only on Apple. |
| tree-sitter, tree-sitter-highlight, tree-sitter-bash, tree-sitter-rust, tree-sitter-typescript, tree-sitter-javascript, tree-sitter-python, tree-sitter-json | 3 migrated | [Highlighting](harness-native-render/src/highlight.rs) uses [line states and language tables](/packages/highlight/src/lib.rs). TSX shares TypeScript rules. Lexical classification can differ from query captures for nested expressions, embedded languages and ambiguous names. |
| harfrust, read-fonts | 1 removed in app, 4 open in renderer | [Text](harness-native-render/src/text.rs) and [shaping](harness-native-render/src/text/shaper.rs) use glyph names, coverage, variation, script plans and advances. The font stack still relies on layout derives and lifetime-checked table caches. |

## Browser and Apple frameworks

**cef** (4 open) is still required. [The daemon](harness/src/browser.rs) starts
[harness-browser](harness-browser/README.md), which runs Chromium for DevTools,
search, Gmail, hidden pages, live chat cards and browser panes. The renderer
receives offscreen surfaces over Mach. There is no external-browser fallback.
The macOS arm64 framework is a finished download. **cc** (2 open) builds its
[C++ loader](vendor/cef-dll-sys/build.rs) from the downloaded distribution.
A local binding alone replaces neither requirement.

Choice 2 awaits the other worker's Apple bindings. Left unchanged in the
[app](harness-native/Cargo.toml), [renderer](harness-native-render/Cargo.toml),
[browser](harness-browser/Cargo.toml) and [video](harness-video/Cargo.toml) are
block2, objc2, objc2-app-kit, objc2-ui-kit, objc2-foundation, objc2-core-foundation,
objc2-metal, objc2-quartz-core, objc2-core-text, objc2-core-graphics,
objc2-io-surface, objc2-av-foundation, objc2-avf-audio, objc2-core-audio-types,
objc2-core-media, objc2-core-video and objc2-video-toolbox.

## Compile first

1. Start with blaze-own, blaze-sys and blaze-zstd, then blaze-parquet and
   blaze-bpe. Read empty, all-null, long UTF-8 and multiple-group archives with an
   independent reader before relying on compaction. Compare counts against the
   pinned tokenizer on contractions, repeated text, non-Latin scripts and emoji.
2. Compile blaze-terminal-list and the macOS harness. Exercise resize, narrow
   screens, selection changes, redirected stdin, PTY restoration, child signals,
   login-shell lookup and async shutdown. Linux skips the macOS binary bodies.
3. Compile blaze-registry and Flecs, then the model's enum recipe and golden tests.
   Check registration before main on each loader. Compile blaze-bidi,
   blaze-commonmark, blaze-dispatch and Kip before the renderer and app.
4. Compare mixed-direction text, cited Markdown, decoded screenshots and shader
   layouts. Exercise main-queue wakeups and out-of-order Metal completions on Apple.
   Check the CEF sandbox and parent-exit watch with the pinned browser bundle.

## Flecs reflection

The missing primitive is opt-in compile-time generation of items from a declaration,
with access to the original type spelling, attributes and source location.

```rust
type Id = u32;
#[derive(Component)]
#[den(version = 2)]
struct Row {
    #[den(renamed_from = "key")]
    id: Id,
}
```

A field walk can recover the offset of `id`. The [lock](harness-native-flecs-derive/src/golden.rs)
also records the spelling `Id`, matches the old name `key`, checks version 2
and registers a static for this module and type before any value exists.
Both derives emit these items. Component also emits the world name and package.
[Member loops](/compiler/src/rust/extensions.md) cannot supply these inputs
or register items. They also reject explicit discriminants such as
`#[repr(u8)] enum Mode { On = 4 }`, whose numeric tag must reach the lock.

## Checking highlighting alone

Run `blaze test packages/highlight` for the language samples, user rules and
incremental edits. To check the renderer boundary without building the Apple
dependencies, copy `harness-native-render/src/highlight.rs` unchanged to
`harness-native-render/highlight-tests/src/lib.rs` in a temporary package
with this manifest. Blaze requires the source inside the package root.
Run `blaze test packages/harness/harness-native-render/highlight-tests` from
the repository root. This exercises the UTF-16 and theme cache tests only.

```toml
[package]
name = "harness-highlight-tests"
version = "0.1.0"
edition.workspace = true
publish = false

[dependencies]
blaze-highlight = { path = "../../../highlight" }
```
