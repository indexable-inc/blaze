# Figure

A person is three copyable values. Keep `Body` for proportions and appearance,
`Clothing` for the outfit and `Pose` for the current targets. A renderer,
a CAD fitter and an ECS world can share these values without depending on
each other's buffers, coordinate transforms or animation clocks.

```blaze
let body = figure::Body { height:1.82, ..figure::Body::default() };
let clothes = figure::Clothing { vest:Some([0.02,0.13,0.26]), ..figure::Clothing::default() };
let mut pose = figure::Pose::default();
pose.hands[0] = math::Vec3::new(0.39,0.25,1.17);

let mut parts = 0;
let anchors = figure::parts(body,clothes,pose,true,|_| parts += 1);
assert!(parts <= figure::MAX_PARTS);
let left_palm = anchors.hands[0];
```

Coordinates run forward, left and up. The left limb comes first. Provide
the pose in reference metres, independent of height. To reach a point in
metres, divide its coordinates by `body.scale()` before assigning the
target. A nonzero tangent closes the hand along a handle. The returned
anchors are the solved locations in metres, even if the target was beyond
reach. The head radius describes clearance at the band, excluding hats
and hair.

Each callback receives a `Part` in the same frame as the anchors. The
endpoints and radii describe a tapered capsule. Project `side` across the
axis and multiply the radius in that direction by `flat`. Read `kind` for
the surface finish. For instanced rendering, `part.instance()` packs the
two centres with their radii, the side with its flattening factor and
linear RGB with the material code into four groups of four floats.

Set the detail argument to false to keep just the silhouette. Both views
use the same joint solution and hand positions. Neither path allocates.
