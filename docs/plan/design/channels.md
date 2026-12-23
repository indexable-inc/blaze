---
status: plan
summary: "Typed local channels with ordered sends, live queries and independent reader acknowledgments."
date: 2026-12-23
phase: partial
built: [crates/blaze-channel, crates/blaze-rows/src/channel.rs, compiler/src/cli/cell.zig]
---
# Channels

## Today

[API and examples](../../../crates/blaze-channel/README.md). The native compiler
ran a sender and a later reader in separate Mac test processes. A
[Source](../../../crates/blaze-rows/src/channel.rs) runs the existing
[query planner](quoted-code.md) on decoded rows. A watch replays history
then follows new rows by polling with bounded backoff. No daemon runs.
Named readers use a callback that acknowledges each success automatically.

Eval needs a compiler rebuilt with the new embedded crates. The prebuilt
binary reported ``error: cannot find `channel` here`` at cell:1:1. The new
packaging and grants remain unverified.

## Type discovery

A send fixes the owned row type. Both `send("a")` and `send(&text)` for a
String use the existing String encoding. A read can get its type from the
result annotation. For a cell with neither clue, `channel_shape` reads frame
zero without creating a channel. `row_type` parses that shape into a type
and the struct declarations it uses, up to 64 levels deep. Cell insertion
remains separate.

Older tuple shapes retain their trailing comma. A record such as
`Build{target:String,failed:bool}` keeps its ordered fields. `Option<T>`
uses a bool followed by the value when present. `Vec<T>` uses a u64 length
and consecutive values. An element that encodes no bytes gets one zero byte
so the payload bounds the number of elements.

`channels()` lists schema files in name order and probes the last row for
each. Writers can advance between probes, so counts need not describe the
same instant.

## Publication

[Frames](../../../crates/blaze-channel/src/frame.rs) contain a little-endian
u32 payload length, u64 number, payload and u32 FNV-1a over all preceding
bytes. An incomplete prefix is a torn tail. Reject any damaged published
frame. The directory holds three kinds of keys, with names hex-encoded.

- Channel name alone holds frame 0 with UTF-8 type name and shape.
- Channel, hyphen and decimal number hold an immutable row.
- Channel, underscore and reader name hold the last handled number with
  empty payload. Absence means zero.

[Disk](../../../crates/blaze-channel/src/storage.rs) locks a permanent file,
compares the expected old bytes, writes a fresh staging file and renames it.
Process death releases the lock. Before rename the next publisher overwrites
any staging bytes. After rename the whole frame is visible even if the
publisher died before returning. Readers never lock to scan or handle rows.
The default promise covers process crashes only. Sync requests file sync
before rename and directory sync afterwards, subject to filesystem guarantees.

A writer probes powers of two and bisects to find the last row. Only the
first absent number can win publication. Each failed comparison proves a
competing writer filled that number. Thus no gaps arise and the winning
renames define one order. A reader compares its old cursor on acknowledgment.
A lost comparison means another handler already advanced it. Handlers must
tolerate repeated side effects.

## Evidence and limits

[Simulation](../../../crates/blaze-channel/src/tests.rs) cuts schema, row and
cursor writes at each byte and after rename. It enumerates two sends and
two attempts by each of two readers, and injects competing publication and
late completion. It trusts lock exclusion and atomic rename. Concurrent OS
process stress and power cuts remain untested.

The platform std adapter follows blaze-rows. Adding blaze-std stopped native
checking with `not checked: blaze stopped at this item (GapLinearProjection)`
at crates/blaze-core/src/world/threads.rs:389. Importing blaze-data alone
in the disk probe gave `15 blocked by flow: borrowed_content`
and `1 blocked by flow: GapNonCopyRepeat` in
the native test build. A derive still needs to generate shape and both codec
directions from the same ordered fields.
