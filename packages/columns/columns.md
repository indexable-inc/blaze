# Columns read in place

## Today

Add a column field to the [record format](/packages/format-core/src/lib.rs).
Include the eight padding bytes in the field length. Open its integer or
string view during deep validation so a verified record needs no second
check. Store frequently scanned fields separately.

Use [column encodings](src/enc/mod.rs) for random
access. A block compressor would copy a whole block to read one value.
Reserve it for transfer and cold segments that can be decompressed once
when restored to the page cache.
