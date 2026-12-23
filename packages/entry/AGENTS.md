# Program entry and capabilities

- Implement each grant beside the grant trait. A capability that can be used alone depends only on its driver and data types.
- A capability checks the world's offer in `of(&io)` and names a missing offer in `need(&io)`. Keep its script type and its trait implementations beside it.
- For simulation controls and replay, follow [the test module](/packages/entry/src/tests.bl).
