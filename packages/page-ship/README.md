# Frigate geometry and animation

The source is the website prototype in `packages/site-web/prototype` on
`design/blaze-plain` at `4268676de237db83b7c9c4d863901eee43bea081`. Keep the
model in ship coordinates. The renderer applies the ship transform to both
the hull and the people, including their shadows and reflections.

To recapture, load the prototype in sandboxed Chromium with animation frames
paused, wind at 18 m/s, crew at 24 and physics enabled. Use the original
`ship.js`, `crew.js`, `waves.js` and `ocean.js`. Record the floats as little-endian
32-bit words. Only the hull, capsule mesh and navigation geometry are assets.

* Save `Vessel.data` as `hull.bin`. The first `Vessel.solid` vertices are
  triangles. The remaining pairs are endpoints for the curved rigging.
* Save the four-component capsule vertices from `ocean.js` as `capsule.bin`
  at the point where it sets `manN`.
* Run `begin()` once to settle the sea and the crew. At each sample after
  the first, advance `weather(dt)` and `sail(dt, true)` with a 1/30 second step.
  Waiting on the GPU makes each height query refer to the same simulation
  step across captures. Read lift, pitch, roll, ox, oy and speed from the
  settled scene for `start`.
  Capture the three spring velocities `vl`, `vp` and `vr` at that same instant,
  before playback advances. Check the resulting transform in both narrow
  and wide viewports with reduced motion. Scroll with the hull still visible
  and check that the camera follows the viewport while the sea stays still.

## Animation

The watch selects work, reserves stations and walks the navigation graph.
Each sailor has an individual stride and clock. [Pose targets](src/pose.bl)
follow the current leg of the route, the wheel angle and the activity at
the station. [Figure](/packages/figure/src/lib.bl) solves elbows and knees
from wrist and ankle targets. [The ship](src/body.bl) places each figure
on deck and draws tools at the solved hand positions. The same attachments
fit [CAD parts to ECS entities](/packages/figure-cad/src/lib.bl).
The [graph](/packages/page-ocean/src/graph.bl) replaces ranges of the original
hull with the fitted helm, gun carriages, cabin and moving anchor.
The same [formation](src/formation.bl) supplies picking and both cameras.

### Contact during a step

The route describes intent. A sailor may be yielding beside the route.
Sweep from the last accepted body position, including the previous offset.
Route progress, avoidance and sliding share a single travel budget. Check the
relative motion of two bodies over the entire step, including when a sailor
changes jobs. Checking only the destination misses crossings.

Use the same dimensions for a fitting and its [collision bounds](src/obstacles/solids.bl).
[CAD bounds](/packages/cad-mesh/src/geom.bl) read interleaved positions directly.
The union of two poses bounds linear motion of corresponding vertices. For a
rotating piece, include the arc between them. A box is a broad-phase bound.
[Sweeping a disc](/packages/math/src/sweep.bl) accounts for its rounded corners
in the deck plane. Check height and support separately. The cabin camera queries
the current ECS colliders, including moved furniture.

The [post profile](src/walk.bl) sets the usable width between stair rails.
The [watch](src/watch/flight.bl) reserves a direction through each narrow flight
and keeps space for the exit turn. The camera travels on a smooth ramp.
The [feet](src/pose/gait.bl) use individual treads. An anchored sole stays in
ship coordinates during stance, and the swinging boot has to clear the other
boot before touching down. A turning body can change the stance centre as it
crosses a sill.

Check the final [drawn limbs](src/formation/clearance.bl) as well as navigation.
A clear route does not imply that both solved knees, soles or a loaded line
clear the people around them. Compare consecutive frames with the same foot
anchor to measure sliding. Track arrivals and waits alongside contact counts.
A stopped crew can hide a regression.

The watch count changes when the crew control moves. Dismissed sailors
release their stations at once and stay in the formation on their way to
the hatch. A recall preserves the current step until the sailor is below
deck. After that, the sailor returns at the hatch.

Run `blaze test packages/page-ship` to check the watch, routes, capsule
ranges and tools. To compare draw buffers, pass the same time steps, wind,
gale, helm, course change and flash to the prototype and the Blaze watch.
In the prototype set `Crew.big` to the requested view scale and supply
the ship's up vector in local coordinates, elements 2, 5 and 8 of the
body transform. Compare `Crew.many` to the formation count, then compare
the first 16 floats per instance in `Crew.buf` and `Formation.instances`.
Use 1.32 for the wide view and 1.0 aboard.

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
  191 spots as a u16 node and three f64 coordinates each. Finally write
  the two horizontal f64 components of each spot’s facing vector in order.

The reference tests settle 24 hands at 18 m/s, step once at zero time,
then run at 30 Hz. The second voyage changes wind to 30 m/s at frame 90,
turns from frames 180 through 299 and drops to 10 m/s at frame 1320.
