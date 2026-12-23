# Columns read in place

Store each [encoded column](src/enc/mod.bl) as a `Slice<u8>` in a
[record](/packages/format-core/src/lib.bl). Include the encoder's padding.
Give the schema a version and the meaning and encoding of each field.
Open the record, then use one [RowCount](src/enc/record.bl) per group of
equal-length fields. Store a nullable field's validity alongside its values
as `Codes<2>`, with one for present. Use `Codes<N>` for dense variant tags
below N. Keep the returned views. The record checks references,
the views check offsets and codes, and the group checks lengths. Check domain
rules such as UTF-8 before publishing the group. A digest alone proves none of these.

Use `IntPolicy::RECORD` and `IntView::open_record`. A lookup reads a packed
value or searches run starts. String lookup borrows bytes or expands just
one row into caller scratch. Front coding reads prefix lengths and copies
only the pieces of the requested key. Reserve sequential deltas and whole
block compression for streams or cold data.

## Storage inventory

The last column lists what a migration still needs. Live writers can seal
a batch before storing it. Protocols keep their required bytes at the boundary.

| Package or module | Bytes kept | Outside reader | Gap or boundary |
|---|---|---|---|
| format-core, columns, lir/persist | records, arrays, function tables | no | already records |
| archive, comptime/types | relative object graphs | no | use Rel, Slice, Text and checked tags |
| column-codec | first-use codes, delta streams | no | use Dict and packed integers |
| frame, flat, logical_table | query buffers, address-free values, logical rows | no | in memory only |
| cbor, comptime/wire, session/wire, format/wire_codec | tagged values and messages | protocol peers | preserve wire contracts, split private variants into tags and payloads |
| storage, block/wal, vfs/block_fs, runtime/bl/wal | snapshots, pages, write logs | no | fixed page budgets, generations and crash recovery |
| db | SQL rows, catalog, B+tree indexes | no | nullable cells, sortable keys and page updates |
| kv, kv/cache | files, blobs, memoized answers | no | raw bytes fit, keep key checks and durable replacement |
| trace, telemetry, profile-rpc | live ring, reports and profile snapshots | RPC clients | seal ring slots, preserve live framing |
| replay_trace, runtime/hosting, machine/durable | capability answers and suspension journals | host and runner | sequence, input identity and append recovery |
| sim/board, sim/kept, check/path, snapshot, view/recordings | test progress, choices and expected text | runner or people | shared mutable pages and editable fixtures |
| harness-proto/log, harness/db, harness/archive, harness-chat-library | chat frames, transcripts and search | socket peers, Parquet and SQLite readers | torn tails, cold compaction and FTS |
| vt/snapshot | terminal streams and mode bits | VT peers for streams | store private flags separately |
| git/slab, git/vfs, git/worktree, git/wal, bgit/status_driver | object and ref indexes, overlays, directory cache | no | sorted lookup and transactional updates |
| bfind/index, search/signals, cli/cache, cli-spec/codec | postings, votes, completions and specs | no | keyed ranges and source stamps |
| /packages/sandbox/src/inode_record.bl, core/journal, runtime/fs/journal | executable cache and change cursors | OS supplies identifiers | validate file and volume identity |
| syntax/image, syntax-tree/flat/image, ids/extent | parse tables and ranges | compiler | versioned layouts and index checks |
| report/ui, portable-pgo | runs and profile counters | profile consumers | preserve profile keys and merge rules |
| cert, lir/pack_wire, lir/tenant_cert, lir/simplify, autodiff | proofs, IR and rewrite caches | verifier or compiler | validate graph edges and proof semantics |
| cad-field/tape, ecs/snapshot | programs and worlds | no | schema and reference checks |
| arrow-ipc, parquet, sqlite, git, tar, zip, image, video | interchange files | yes | keep the specified bytes |

## Store index

On `codex/castore`, each directory is its own index. A `BLZTREE1` preamble
and a little-endian u32 byte length delimit front-coded leaf names followed
by an `IdView<32>` of child digests. Both have the same row count. Search
the strictly increasing names and read the digest at the matching rank.
Files keep a zero tag and opaque bytes. Changing a directory's encoding
changes its digest and every ancestor, so version any change together.

## Removed formats

- `column-codec` lost its standalone zigzag and LEB128 wrappers, sequential
  delta byte compatibility and comparison benchmark. The dictionary and
  its fault tests moved here. The shared LEB128 package remains.
- `archive` lost BZAR01 compatibility, unaligned scalar wrappers, forward
  disjoint references, optional embedded 64-bit digest, enum adapter and
  owned materialization. Records place children first, allow sharing and
  can verify against an external content ID. Floats use their unsigned bits.
