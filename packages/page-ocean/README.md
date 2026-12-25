# Storm view

The ship and water use one clock and the same three wave bands. `render` takes
a zero-initialized `Voyage` and the current controls. A negative time returns
the static WebGPU render graph. Later calls advance the ship and return frame
uniforms. A resumed tab advances at most 100 ms. The display flags select night
with bit 0 and reduced motion with bit 1. The module mask disables the sea,
physics and crew motion with bits 0, 1 and 2 respectively.

`Surface` takes the CSS layout size, transformed canvas rectangle, viewport
height, last pointer coordinate, device pixel ratio and renderbuffer limit.
It projects the pointer and scroll position in CSS pixels. The drawing buffer
uses at most 1.6 device pixels per CSS pixel for the large view and two for
the inset. The reflection uses half its
resolution and the silhouette uses a quarter, each at least 32 pixels wide
and high.

[The graph](/packages/page-ocean/src/graph.bl) declares texture formats,
samplers, optional second attachments, layer and mip counts, and depth
buffers. Each draw range names a vertex stream, primitive, start and count.
The count can come from the frame for changing geometry. A swap exchanges
textures while the second attachment stays with the output slot. Recreate
the graph and replay the opening passes after WebGPU device loss.

[physics](/packages/physics/src/lib.bl) advances the three damped springs and
eases the camera toward its target. [npc](/packages/npc/src/lib.bl) ranks
available jobs for each sailor. The ship supplies the work to do, the cost
of reaching a station, and the number of places left at each station.

The GPU evaluates a wind-driven wave spectrum, runs a two-dimensional inverse
FFT and writes displacement, slope and breaking-wave textures. Before drawing
the surface it samples the displaced water at eleven positions under the hull.
[The browser binding](/packages/page-web/ocean.js) queues at most three samples,
returning only completed results to `Voyage::soundings`. The ship uses the
latest sample for heave, pitch, roll, bow spray and longitudinal loading.
The same bending mode drives the plank joints and the timing of wood impacts.
The windlass triggers a metal impact for each metre of chain. Both use the
existing page mixer and respect its interaction gate.

The [rig](/packages/page-ocean/src/rig.bl) samples the apparent wind at each
yard once. The sail and the rigging share that sample. The shader expands
each original pair of endpoints into a curved, tapered line using
[strand](/packages/strand/src/lib.bl). The anchor uses a separate
[weighted tether](/packages/physics/src/tether.bl). Its two-segment sag and
the soil resistance are approximations. The attachment point, contact with
the bed and torque on the hull are evaluated in world coordinates.

Run `blaze test packages/page-ocean` to check the motion, boarding, rendering
and module controls. For a browser check, [build the page](/packages/page-web/README.md)
and scroll the storm into view in a browser with WebGPU.
With 18 m/s wind the frigate starts with all sails set. Set
40 sailors and increase wind to 32 m/s. Expect the top sails to furl, foam at
wave crests and spray when the bow plunges. Go aboard and check that the
camera follows the helm. Disable physics and verify the deck levels out.
With reduced motion the view changes immediately and the clock stays still.
Switch from light to dark and back without scrolling. Check the ship shadow
and linen on the first frame after each change, then resize the window.

Hover over a sailor to highlight their entire body. Click the sailor to
follow their station and read their three highest-ranked jobs. Click the
open sea or press Escape to leave. Dragging steers without selecting a
sailor. The button goes straight to Tomas at the wheel. Test the opening
scores with reduced motion, which freezes the original order of preferences.
On watch, wind, heading changes, hunger and fatigue can change the ranking.

Change the selected sailor's clothes and hair while steering. The hands must
keep their grip. Drop anchor and watch the line pay out, the bow turn and
the ship lose speed. Weigh anchor and verify the chain returns to the bow.
Repeat on a phone and with reduced motion, where the two anchor positions
are still poses. A pinch gesture belongs to the browser.
