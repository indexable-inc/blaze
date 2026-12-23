---
status: current
summary: "Which store files `blaze gc` and `blaze clean` reclaim and how to preview them."
---
# Collecting what blaze keeps on disk

`blaze store status` shows the size and budget of `~/.blaze/store`. If set, `BLAZE_STORE_DIR`
selects the store for these maintenance commands.

- `blaze gc --dry-run` previews a trim to the budget. `blaze store gc` takes the same options.
- `blaze clean --dry-run` previews removal of all eligible cache entries regardless of age or budget.
- Omit `--dry-run` to remove files. Both commands report entry counts and logical bytes.
  Add `--json` for a machine-readable report. A missing store stays absent.

## What can go

The collector considers `checked-crates-1` and files under `bodies-1`, `checked-bodies-1`,
`settled-1`, `instances-1`, `jit`, `registry`, `cache`, `items` and `certs`. Rebuilding
can recreate them. The collector skips symlinks, files with multiple links and directories
protected by a journal. An active store lease stops the sweep. The collector checks each
file again before deleting it, so the live count can differ from the preview.

Images have their own eviction policy. Host records, extents, other store formats,
compiler downloads and project outputs stay in place.

## The budget

`blaze gc` starts above 90% of the budget or below the free space reserve. It aims for
75% of the budget and enough free space to restore the reserve. It prefers entries that
cost little to rebuild for their size and have seen little recent use.

| Option | Environment | Default |
|---|---|---|
| `--max-bytes=N` | `BLAZE_STORE_MAX_BYTES` | smaller of 32 GiB and 15% of the volume |
| `--reserve-free=N` | `BLAZE_STORE_RESERVE_FREE_BYTES` | larger of 10 GiB and 5% of the volume |
| `--min-age=SECONDS` | `BLAZE_STORE_MIN_AGE_SECS` | 300 |

Byte counts accept binary suffixes `K`, `M`, `G` and `T`. Options override the environment.
`BLAZE_STORE_GC=off` disables budget collection. Explicit `clean` still runs.
