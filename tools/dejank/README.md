# Per-Crate De-Jank Ledger (`tools/dejank/`)

Sharded per-crate JSON memory (`tools/dejank/crates/<crate>.json`, validated against [`schema.json`](schema.json)) so 30+ parallel Horde lanes hill-climb without merge conflicts.

## Lane Protocol
1. **Read first:** open `tools/dejank/crates/<crate>.json` for every crate in your lane before auditing; do not re-investigate ruled-out items in `conclusions`.
2. **Fix and audit:** resolve items in `open`, audit for new P0/P1 soundness, crash, or quadratic-cliff bugs, and evaluate crate boundaries (`placement`).
3. **Update in the same PR:** edit only your own crate JSON file(s) — move resolved items `open` -> `fixed` (with `pr`, `lane`, `severity`, `summary`, `mechanism`, `files`), add newly discovered `open` items, record verified `conclusions`, update `placement`, and bump `wave` + `last_pr`.
4. **Clean gate:** set `"status": "clean"` **only** when zero `P0`/`P1` items remain in `open` **and** `placement.optimal` is `true`.
5. **Validate:** confirm every modified `.json` file parses as strict JSON and conforms to `schema.json` before pushing.
