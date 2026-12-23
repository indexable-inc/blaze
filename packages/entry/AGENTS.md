# Program entry and capabilities

- Implement each grant beside the grant trait. A capability that can be used alone depends only on its driver and data types.
- A capability checks the world's offer in `of(&io)` and names a missing offer in `need(&io)`. Keep its script type and its trait implementations beside it.
- Narrow a supplied `Dir` with `read_only`, `flat`, `subdir` or `quota`. Use `entries` for one level and `walk` for a bounded tree. Tests pass the simulated directory.
- Read bytes and summary through the same verified handle. Keep root-relative paths and item-relative `RelSpan` values until display. Compare fresh and restored records across checkout roots.
- For simulation controls and replay, follow [the test module](/packages/entry/src/tests.bl).
