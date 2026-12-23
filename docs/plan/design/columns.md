---
status: plan
summary: "Read compressed record fields in place and reserve block compression for cold storage and transfer."
date: 2026-11-15
phase: partial
built: [packages/columns/src/enc, packages/format-core]
---
# Columns read in place

## Today

See `packages/columns/src/enc` and `packages/format-core`.

Add a column field to the [record format](../../../packages/format-core/src/lib.rs).
Include the eight padding bytes in the field length. Open its integer or
string view during deep validation so a verified record needs no second
check. Store frequently scanned fields separately.

Use [column encodings](../../../packages/columns/src/enc/mod.rs) for random
access. A block compressor would copy a whole block to read one value.
Reserve it for transfer and cold segments that can be decompressed once
when restored to the page cache.
