# Replacing Harness SQLite storage

Keep rusqlite until the following contracts have replacements. [Kv](/packages/kv/src/lib.bl)
publishes one key at a time and [rows](/packages/rows/src/storage.rs) publishes complete
files. Neither alone commits a row, its unique keys and its search postings together.
[Search](/packages/search/src/lib.rs) uses different normalization, BM25F and rank
fusion. Reproducing FTS5 snippets and reading SQLite would still be necessary.
A replacement currently adds code even if all relational queries become row filters.

## Rows and transactions

* [Daemon](/packages/harness/harness/src/db.rs) uses WAL, NORMAL sync, a five-second busy
  timeout and one mutex-protected connection. Key objects by id, streams by
  (object, stream). Store the original nullable columns including JSON args and
  meta. On object conflict keep kind, parent, cwd and args, retain name and
  creation time when absent, and replace end time, status, exit, signal and meta.
  Stream upserts replace only path and byte count. Commit an object and its
  initial streams together. Enforce unique non-null names among running objects
  in that transaction, including status transitions.
* Use row filters for session history ordered by creation, maximum numeric
  session suffix, latest name and escaped REPL prefix lookup, live names, lost
  sessions after restart and transcript mirroring. Exclude proc, stage and repl
  from session queries. Preserve JSON mode, chat_log and missing-title predicates
  and change individual JSON keys without losing unknown fields.
* Join streams to a root and its direct stage children in creation, object and
  stream order. Exclude messages and chat. A compacted group must be nonempty
  with every eligible stream marked. Find distinct finished roots with unmarked
  streams. Publish the durable archive before committing all marks and paths,
  then permit raw file removal. Clear legacy chat marks only in the new store.
* [Chat index](/packages/harness/harness-chat-library/src/index.bl) uses WAL and FULL sync. Keep every documents
  column, including source stamps, original body, rowid and CBOR descriptor.
  Upsert by path. Commit postings with insert, delete or change of title, chat
  id or body, as the three triggers do. Patch metadata by session key or
  identity. Keep incremental refresh commits and batch disappeared-path
  deletions only after a successful scan.
* Add a transaction layer with serialized writers across processes and pinned
  reader generations. Encode paths and composite keys in rows, since Kv keys
  are restricted to 128 bytes. Write immutable changed pages, sync them, then
  durably publish a versioned root covering records, indexes and postings.
  Provide recovery for interrupted root publication, validate checksums and
  retain pages until no reader or recovery root references them. Test concurrent
  name claims and injected failures at every write, sync and publication.

## Search equivalence

1. For each identity prefer Harness, then newest update, then smallest path.
   Select this winner before applying match predicates. Keep hidden documents
   in full-text corpus statistics. Break rank ties by newest update, session key
   and path. Deduplicate each page by session key across stages.
2. Keep the 512-character input and 200-hit limits. Empty trimmed input lists
   recent sessions. Otherwise lowercase and compare chat id, session key and
   title for exact then literal prefix matches. Use the first 1600 body
   characters for these stages.
3. Next search title alone, then all fields. Quote alphanumeric terms joined
   by AND with the last term a prefix. Skip these stages for punctuation alone.
   Add FTS5-compatible `unicode61 remove_diacritics 2` tokenization, positions,
   field frequencies, lengths and document counts for ascending SQLite
   `bm25` with title, chat id and body weights 12, 16 and 1. Match
   `snippet(documents_fts,2,'','',' … ',80)`, trim and cap at 1600 characters.
   Compare ordered keys and excerpts against existing [image tests](/packages/harness/harness-chat-library/src/index/tests.bl)
   plus duplicate, accent, prefix, tied-score and long-body fixtures.

## Import and cutover

1. Coordinate daemon, CLI and library so legacy writers have stopped. Hold
   an exclusive migration lock and check the new root first. A committed import
   marker skips import forever. An invalid committed store is an error, never
   permission to restart from stale SQLite or open an empty store.
2. Add a read-only, no-follow SQLite snapshot reader with no writes to source
   files or sidecars. Under quiescence copy each legacy database and any WAL
   to private staging once, reading through a supplied directory. Refuse an
   unstable snapshot or required recovery that cannot be verified. Open only
   staged copies with SQLite so committed WAL rows survive without checkpointing
   the originals. Never invoke the existing writable open paths on originals.
3. Validate integrity, table shapes and index application id 1212369969 and
   version 1. Stream objects, streams and documents in read transactions.
   Validate CBOR, preserve nulls and raw JSON, rebuild derived indexes and
   compare counts, keyed row contents and search results. Publish the import
   marker and new roots together. On failure report the offending source and
   leave originals untouched. Crash-test restart before and after publication,
   including WAL-only commits, corrupt images and disk full. Verify original
   bytes and filenames remain unchanged.
4. Switch [metadata](/packages/harness/harness-chat-library/src/metadata.bl) to the new object snapshot for Claude and
   Codex id, name, cwd and meta. Codex's newest numeric state_N.sqlite remains
   an ongoing external input. Support live read-only no-follow access, schema
   discovery via table_info(threads), required id/title, nonempty name over
   title and optional cwd, model, reasoning_effort and updated_at_ms.
   [Blaze SQLite](/packages/sqlite/src/lib.rs) needs that reader, bounded snapshot
   import and database image tests. Keep its connection on its owning thread.
   Remove rusqlite only after these readers and the parity tests are in place.
