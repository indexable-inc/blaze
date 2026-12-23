# bstd

- Narrow a supplied `Dir` with `read_only`, `flat`, `subdir` or `quota`. Use `entries` for one level and `walk` for a bounded tree. Tests pass the simulated directory.
- Keep the allocator that grew a `cap::Vec` alive through teardown, including exits through `?`. Across helpers, use `BrandedAlloc::scope` and `BrandedVec`. Check indices separately.
- Read bytes and summary through the same verified handle. Keep root-relative paths and item-relative `RelSpan` values until display. Compare fresh and restored records across checkout roots.
- For text templates, check the constant parser in `packages/text/src/template.rs`. Check selection and borrowing in [ownership.zig](../../compiler/src/rust/tests/ownership.zig).
- For simulation controls and replay, follow [the test module](src/tests.rs).
