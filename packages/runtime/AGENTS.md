# Runtime

- A capability checks the world's offer in `of(&io)` and names a missing offer in `need(&io)`. Keep its script type and its trait implementations beside it. The driver must never import a capability to construct it.
- Narrow a supplied `Dir` with `read_only`, `flat`, `subdir` or `quota`. Use `entries` for one level and `walk` for a bounded tree. Tests pass the simulated directory.
- Keep the allocator that grew a `cap::Vec` alive through teardown, including exits through `?`. Across helpers, use `BrandedAlloc::scope` and `BrandedVec`. Check indices separately.
- Read bytes and summary through the same verified handle. Keep root-relative paths and item-relative `RelSpan` values until display. Compare fresh and restored records across checkout roots.
- For text templates, check the constant parser in `packages/text/src/template.bl`. Check selection and borrowing in [ownership.zig](/compiler/src/rust/tests/ownership.zig).
- For simulation controls and replay, follow [the test module](src/tests.bl).
