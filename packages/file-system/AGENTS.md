# Files under a supplied directory

- Narrow a supplied `Dir` with `read_only`, `flat`, `subdir` or `quota`. Use `entries` for one level and `walk` for a bounded tree. Tests pass the simulated directory.
- Read bytes and summary through the same verified handle. Keep root-relative paths and item-relative `RelSpan` values until display. Compare fresh and restored records across checkout roots.
