# Frigate geometry and animation

The source is the website prototype in `packages/site-web/prototype` on
`design/blaze-plain` at `4268676de237db83b7c9c4d863901eee43bea081`. Keep the
model in ship coordinates. The renderer applies the ship transform to both
the hull and the people, including their shadows and reflections.

To recapture, load the prototype in sandboxed Chromium with animation frames
paused, wind at 18 m/s, crew at 24 and physics enabled. Use the original
`ship.js`, `crew.js`, `waves.js` and `ocean.js`. Record the floats as little-endian
32-bit words. These are draw buffers and tracks, with no executable code.

* Save `Vessel.data` as `hull.bin`. The first `Vessel.solid` vertices are
  triangles. Draw the remaining vertices as lines.
* Save the four-component capsule vertices from `ocean.js` as `capsule.bin`
  at the point where it sets `manN`.
* Run `begin()` once to settle the sea and the crew. At each sample after
  the first, advance `weather(dt)` and `sail(dt, true)` with a 1/30 second step.
  Waiting on the GPU makes each height query refer to the same simulation
  step across captures. For every sample set `Crew.big` to 1.32 and run
  `Crew.step(dt, news(dt))` with zero step for the first sample.
* Read lift, pitch, roll, ox, oy and speed from the settled scene for `start`.
  Capture the three spring velocities `vl`, `vp` and `vr` at that same instant,
  before playback advances. Check the resulting transform in both narrow
  and wide viewports with reduced motion. Scroll with the hull still visible
  and check that the camera follows the viewport while the sea stays still.
* Save the first `Crew.many * Crew.LIMB` floats of `Crew.buf` every third
  sample from 0 through 477. Prefix the concatenated buffers with their
  160 byte offsets and one end offset as little-endian unsigned 32-bit
  integers relative to the start of the poses. Save this as `crew.bin`.
* At each saved pose, record how much each call to `body(q, dt)` adds to
  `many`. Write one unsigned byte per sailor in crew order to `sailors.bin`,
  using zero for sailors below deck.
* To place extra hands, start with all recorded crew positions. Choose the
  deck node in `Crew.nodes` farthest from its nearest occupied position.
  Add it to the occupied set and repeat until 20 stations are reserved.
  The extra hands use the gestures of five sailors whose positions and
  limb counts stay fixed. Stagger their phases and turn them about the
  vertical through the new station.

Run `blaze test packages/page-ship` to check draw ranges, stations, sail
states and the crew loop. At the original strength of 24, some sailors
are below deck. Increasing the crew brings more of them on deck until
all 40 are visible. Sail limits and area weights come from `Vessel.sails`.
Wind changes the sail plan and the crew's balance. The sailor gestures
repeat every 16 seconds. The watch chooses jobs and walks the ship
independently of the poses. Only hands who have reached their stations
can change the amount of water in the hull or haul in sail.

## Navigation

`deck.bin` contains static ship geometry from the same prototype. It has
no times, assignments or routes. All numbers are little endian. To recapture
from `Crew` before the first step, write the following sections in order.

* Write 421 nodes in order. Each has three f64 coordinates, a u16 offset
  into the edge array and a u16 edge count with bit 15 set for deck nodes.
* Concatenate each node's outgoing edges in order. Each of the 1,546 edges
  has a u16 destination, a u16 mode (walk, stair, climb, yard) and f64 cost.
* Write 53 bytes per node. Bit j, low bit first, is set for a destination
  deck node j when the prototype's `clear` predicate in `way` permits a
  straight walk on the same deck. It checks obstacles every quarter metre.
* For each job write four u16 values giving the first spot index, number
  of spots, duration in seconds and number of places. Then concatenate the
  191 spots as a u16 node and three f64 coordinates each.

The reference tests settle 24 hands at 18 m/s, step once at zero time,
then run at 30 Hz. The second voyage changes wind to 30 m/s at frame 90,
turns from frames 180 through 299 and drops to 10 m/s at frame 1320.
