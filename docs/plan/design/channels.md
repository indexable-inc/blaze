---
status: plan
summary: "Infer channel types in cells and derive codecs from the same fields."
date: 2026-12-23
phase: partial
built: [packages/channel, packages/rows/src/channel.rs, compiler/src/cli/cell.zig]
---
# Channels

## Today

The [channel API](../../../packages/channel/README.md) needs a derive and
automatic type discovery in cells. Verify the embedded packages and grants
with a sender and a reader in separate sessions.

## Type discovery

When neither a send nor a result annotation fixes the row type, read the
schema without creating the channel. Insert the reconstructed type and
its struct declarations in the cell. Diagnose a missing schema at the read.

Generate the shape, encoder and decoder from one ordered field list. Check
that a derived row can read a channel written with the equivalent hand-written
codec, including nested records and elements that encode no bytes.

## Publication

Exercise concurrent publishers in separate processes. Simulate power loss
at each file and directory sync, separately from process death. A named
reader may repeat an effect if it dies before acknowledging the row.
