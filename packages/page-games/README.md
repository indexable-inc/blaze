# Gallery games

One `page_games::Arcade` keeps the seven previews separate from the seven playable rounds.
Use `Arcade::default()` for a new gallery. Fresh zeroed WebAssembly storage is also valid.
Call `seed(mut games, visit)` once before preparing or drawing. The page uses the browser's
time origin in milliseconds. Reuse a seed to replay a visit with the same inputs and clock.
The gallery and the playable rounds use independent streams, regardless of scroll order.
When checking a port, replay both versions with the same draws and the same clock.
Count automatic restarts during preparation. The preview keeps using the next draw
in its stream. Compare objects in draw order before comparing screenshots.
The Plop tests in [tests.bl](/packages/page-games/src/tests.bl) cover both a
normal opening and a restart during preparation.
Each call to `draw` advances one round and emits the inside of an SVG with
`viewBox="0 0 1000 1000" preserveAspectRatio="none"`. Supply monotonic time in seconds
and the actual width divided by height. Use the same aspect ratio for pointer input.
The browser owns the controls. These games have no script, sound or network dependency.
After each playable draw, call `next_effect(mut games)` until it returns `None`.
Each event is `(19, hz, level, duration, wait)` in the order of the original
game callbacks. Durations and delays are in seconds. The host can ignore this
data. A new frame or `clear_input` discards any unread events. Preparation
and gallery draws emit none. Effect variation uses its own random stream
so collecting or ignoring effects cannot change the simulation.
Sandbox uses [grain](/packages/grain/README.md) for falling materials. The game
owns the brush controls, preview, frame clock and palette.
Before a tile comes into view, call `prepare(mut games, id, aspect)` during idle
time until it returns true. Each call advances a bounded batch of 16 ms simulation
steps without emitting SVG. Use the same aspect as `draw`. Changing it before
first paint restarts preparation. The first draw completes any remaining steps
and starts the clock, even if no idle time was available.

| ID | Game | Controls |
| --- | --- | --- |
| 0 | Plop | Aim with the pointer or left and right. Release the pointer or Space to drop. Match two balls before the pile reaches the rim. |
| 1 | Swarm | Steer with the pointer or direction keys. Dodge enemies and collect gems to upgrade the automatic gun. |
| 2 | Swing | Hold the pointer or Space to catch a hook, release to fly and hold again before reaching the spikes. |
| 3 | Overhang | Tap or press Space when the moving slab lines up with the stack. |
| 4 | Sandbox | Choose sand, water, seed, fire, stone or oil and drag to paint. Keys 1–6 also select a material. |
| 5 | Drift | Steer with left and right or hold either side. Reverse with down. Beat the ghost after the first lap. |
| 6 | Long | Point or steer with left and right. Hold the pointer or Space to sprint at the cost of length. Eat dots and avoid other snakes and the edge. |

Call `pointer` with 0 for move, 1 for press and 2 for release. Coordinates are fractions of the viewport.
Call `key` with codes 1–5 for left, right, up, down and Space or 6–11 for the six materials.
Pass `true` to press and `false` to release. Call `reset` with the game ID to start over.
Call `clear_input` on blur to release the controls. When `lost` is true, use `record`
to distinguish a new high score from a tie. The `best` score survives a restart.
Drift reports hundredths of a second, showing elapsed time until a lap is complete and then the best lap.
`lap_complete` tells the score panel when to make this change. The best lap's
[recording](/packages/replay/src/lib.bl) holds 1,024 samples at 20 Hz. The ghost
moves smoothly between samples and waits at the finish on a complete recording.
It disappears after the last available sample on a longer lap.

To inspect the same frame from every tile without opening a browser, run these commands from the repository root.

```sh
blaze test packages/page-games
blaze test packages/page-games --opt speed
blaze eval - < packages/page-games/preview.repl | sed -n '/^<svg xmlns=/,/^<\/svg>$/p' > /tmp/blaze-games.svg
```
