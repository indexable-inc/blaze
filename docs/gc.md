---
status: current
summary: "Preview cache removal and choose a disk budget for Blaze."
---
# Free disk space

Check `blaze store status` before deleting anything. To stay within budget,
preview with `blaze gc --dry-run`, then run `blaze gc`. To clear all eligible
entries regardless of age, use `blaze clean --dry-run` before `blaze clean`.
The preview reserves nothing. Active leases and files that change can affect the result.

Blaze can rebuild the removed entries. Project outputs, compiler downloads and
images stay in place. See the [collection policy](../compiler/src/store/gc.zig).

## The budget

Set `BLAZE_STORE_DIR` to choose the store. Set `BLAZE_STORE_MAX_BYTES` for its
budget and `BLAZE_STORE_RESERVE_FREE_BYTES` for space to leave free on the volume.
For example, `BLAZE_STORE_MAX_BYTES=8G blaze gc --dry-run` previews a smaller
budget without changing future runs.

Collection starts above 90% of the budget or below the free space reserve. It aims
for 75% of the budget and enough free space to restore the reserve.
`BLAZE_STORE_GC=off` disables budget collection. Explicit `clean` still runs.
