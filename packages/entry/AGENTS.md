# Program entry and capabilities

- Implement each grant beside the grant trait in `packages/grant`. A capability that can be used alone depends only on its driver and data types.
- A capability checks the world's offer in `of(&io)` and names a missing offer in `need(&io)`. Keep its script type and its trait implementations beside it.
- An attribute brings what its expansion names: go through `$crate::expansion`, so that no caller has to depend on `blaze_grant` for it.
- For simulation controls and replay, follow [the test driver](/packages/sim-test/sim-test.md).
