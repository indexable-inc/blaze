//! Single-source-of-truth North Atlantic Brigantine vessel CAD/physics blueprint (`#![no_std]`).
//!
//! Every hull contour, deck camber, bulwark sheer, staircase elevation, waterline porthole
//! pocket, watertight ocean-clipping volume, rain shelter mask, on-deck shallow-water obstacle
//! mask, and hull waterline SDF lives here ONCE as `#[gpu::helper]` functions.
//!
//! Both CPU systems (`ShipWalker`, `shipyard.rs`, hydrostatic buoyancy) and GPU compute passes
//! (`storm_world_pass`, `hull_wake_step`, `deck_swe_step`) call the exact same functions and
//! splice [`VESSEL_BLUEPRINT_IR`] into their `ShaderModule::helpers` — zero duplicate geometry!

#![forbid(unsafe_code)]

use crate as gpu;
use crate::emit::IrFn;
use crate::math::{abs, length, smoothstep, sqrt};
use crate::vec::vec2;

/// Maximum half-beam at midship in metres (`8.08 m` total beam).
pub const HULL_MAX_HALF_BEAM: f32 = 4.04;
/// Bow stem Z coordinate in ship-local metres.
pub const HULL_BOW_Z: f32 = -10.6;
/// Stern transom Z coordinate in ship-local metres.
pub const HULL_STERN_Z: f32 = 8.8;
/// Floor 0 Lower-Deck cabin floor Y elevation in ship-local metres.
pub const LOWER_DECK_FLOOR_Y: f32 = -1.55;
/// Floor 0 Lower-Deck cabin underside ceiling Y elevation in ship-local metres.
pub const LOWER_DECK_CEILING_Y: f32 = 0.58;
/// Floor 1 Main Weather Deck waist Y elevation in ship-local metres.
pub const MAIN_DECK_WAIST_Y: f32 = 0.72;
/// Floor 2 Wheelhouse Bridge interior floor Y elevation in ship-local metres.
pub const BRIDGE_FLOOR_Y: f32 = 1.85;
/// Inner cabin bulkhead half-width (`|x| = 2.60 m`).
pub const CABIN_INNER_WALL_X: f32 = 2.60;
/// Waterline porthole glass plane half-width (`|x| = 2.84 m`).
pub const PORTHOLE_GLASS_X: f32 = 2.84;

/// Exact curved North Atlantic Brigantine hull half-beam contour in metres (`8.08 m` max beam).
#[gpu::helper]
pub fn hull_half_beam(z: f32) -> f32 {
    let fore: f32 = ((z + 10.6) / 8.0).clamp(0.0, 1.0);
    let aft: f32 = ((z - 4.65) / 4.15).clamp(0.0, 1.0);
    let shoulder: f32 = fore * (2.0 - fore) + 0.42 * fore * (1.0 - fore) * (1.0 - fore);
    4.04 * shoulder * (1.0 - 0.145 * aft * aft)
}

/// Exact Main Weather Deck base elevation in ship-local Y: waist at `0.72 m`, rising smoothly
/// onto the raised bow forecastle (`1.25 m` for `z <= -6.2`).
#[gpu::helper]
pub fn main_deck_y(z: f32) -> f32 {
    let fore_ramp: f32 = 1.0 - smoothstep(-6.2, -5.4, z);
    0.72 + 0.53 * fore_ramp
}

/// Parabolic transverse camber of the planked Main Weather Deck used for both the shallow-water
/// bed and the first-person walking surface.
#[gpu::helper]
pub fn weather_deck_y(x: f32, z: f32) -> f32 {
    let half_width: f32 = (hull_half_beam(z) - 0.14).max(0.001);
    let u: f32 = (x / half_width).clamp(-1.0, 1.0);
    main_deck_y(z) + 0.014 * half_width * (1.0 - u * u)
}

/// Exact bulwark cap-rail sheer elevation in ship-local Y (flaring upward at the bow and stern).
#[gpu::helper]
pub fn bulwark_top_y(z: f32) -> f32 {
    let bt: f32 = (-z - 2.5).max(0.0) * (1.0 / 8.1);
    let st: f32 = (z - 4.5).max(0.0) * (1.0 / 4.3);
    main_deck_y(z) + 1.02 + bt * bt * 1.03 + st * st * 1.12
}

/// Companionway Staircase 1 elevation (`Floor 1 Main Deck 0.72 m` -> `Floor 0 Lower Deck -1.55 m`).
#[gpu::helper]
pub fn companionway_stair_y(z: f32) -> f32 {
    let t: f32 = ((z + 1.00) / 3.00).clamp(0.0, 1.0);
    0.72 - 2.27 * t
}

/// Exterior Aft Bridge Staircase 2 elevation (`Floor 1 Main Deck 0.72 m` -> `Floor 2 Bridge 1.85 m`).
#[gpu::helper]
pub fn bridge_stair_y(z: f32) -> f32 {
    let t: f32 = ((z - 1.40) / 2.05).clamp(0.0, 1.0);
    0.72 + 1.13 * t
}

/// Returns `true` inside the 4 exact recessed exterior waterline porthole pockets (`|x| > 2.80`,
/// `y in -0.40..0.30`, `z in -2.18..-1.02` or `3.62..4.78`) where exterior ocean presses directly
/// up against the `|x| = 2.84 m` glass panes.
#[gpu::helper]
pub fn is_in_porthole_pocket(x: f32, y: f32, z: f32) -> bool {
    let in_port_z: bool = (z > -2.18 && z < -1.02) || (z > 3.62 && z < 4.78);
    in_port_z && y > -0.40 && y < 0.30 && abs(x) > 2.80
}

/// Mathematically air-tight hull-volume ocean clipping predicate: `true` inside the lofted solid
/// hull, bulwark deck-well, and walk-in Wheelhouse Bridge; `false` outside AND inside the 4 exact
/// waterline porthole pockets (`|x| > 2.80`) so exterior ocean presses right up against the glass.
#[gpu::helper]
pub fn is_inside_watertight_hull(x: f32, y: f32, z: f32) -> bool {
    // 1. Enclosed Walk-In Wheelhouse / Bridge
    if z > 3.38 && z < 8.32 && abs(x) < 2.52 && y > 0.60 && y < 4.58 {
        return true;
    }
    // 2. Full lofted solid hull + enclosed deck-well up to bulwark cap rail
    if z > -10.68 && z < 8.88 && y > -2.65 {
        let b_top: f32 = bulwark_top_y(z) + 0.08;
        if y < b_top {
            let mut flare: f32 = 0.0;
            if z < -4.5 {
                flare = 0.26 * ((-z - 4.5) * (1.0 / 6.1));
            }
            let outer_x: f32 = hull_half_beam(z) * 1.035 + flare + 0.08;
            if abs(x) <= outer_x {
                if is_in_porthole_pocket(x, y, z) {
                    return false;
                }
                return true;
            }
        }
    }
    false
}

/// Hard interior rain-shelter predicate: `true` inside Floor 0 Lower Deck or Floor 2 Wheelhouse
/// Bridge so storm rain never phases indoors; `false` on exterior decks and open sea.
#[gpu::helper]
pub fn is_inside_rain_shelter(x: f32, y: f32, z: f32) -> bool {
    let hb: f32 = hull_half_beam(z);
    let in_lower: bool = y < 0.76 && y > -2.30 && z > -3.92 && z < 8.40 && abs(x) < hb + 0.08;
    let in_bridge: bool = y > 0.65 && y < 4.48 && z > 3.38 && z < 8.32 && abs(x) < 2.48;
    in_lower || in_bridge
}

/// Solid on-deck shallow-water obstacle predicate: `true` for bulwarks, companionway hatch
/// coaming, wheelhouse front bulkhead, mast partners, anchor capstan, and cargo crates/barrels;
/// `false` on open Main Weather Deck & Forecastle planking where green water flows freely.
#[gpu::helper]
pub fn is_deck_swe_obstacle(x: f32, z: f32) -> bool {
    let hb: f32 = hull_half_beam(z);
    if z < -10.10 || z > 3.42 || abs(x) > hb - 0.18 {
        return true;
    }
    // Companionway Hatch Coaming (water splits around coaming and never falls into Floor 0)
    if x > -1.62 && x < 0.42 && z > -1.18 && z < 2.28 {
        return true;
    }
    // Wheelhouse Front Bulkhead (water splashes against front wall and never enters Floor 2)
    if z > 3.36 && abs(x) < 2.46 {
        return true;
    }
    // Both mast partners and the anchor capstan interrupt deck wash.
    if length(vec2(x, z + 3.50)) < 0.34
        || length(vec2(x, z - 2.72)) < 0.34
        || length(vec2(x, z + 7.20)) < 0.68
    {
        return true;
    }
    // Exterior Cargo Crates & Provision Barrels
    if x > -2.92 && x < -2.04 && z > -4.38 && z < -3.42 {
        return true;
    }
    if x > -3.02 && x < -2.18 && z > 0.95 && z < 1.95 {
        return true;
    }
    if length(vec2(x - 2.58, z + 2.85)) < 0.42 || length(vec2(x - 2.62, z + 1.95)) < 0.42 {
        return true;
    }
    false
}

/// Signed distance to the curved solid hull waterline footprint in ship-local XZ
/// (`<= 0.0` inside hull, `> 0.0` outside hull).
#[gpu::helper]
pub fn hull_waterline_sdf(x: f32, z: f32) -> f32 {
    let hb: f32 = hull_half_beam(z) + 0.15;
    let dx: f32 = abs(x) - hb;
    let dz: f32 = (-10.6 - z).max(z - 8.8);
    if dx <= 0.0 && dz <= 0.0 {
        return dx.max(dz);
    }
    let ox: f32 = dx.max(0.0);
    let oz: f32 = dz.max(0.0);
    sqrt(ox * ox + oz * oz)
}

/// All 11 single-source-of-truth vessel geometry IR helpers in topological call order
/// (callees before callers) ready for direct inclusion in [`crate::emit::ShaderModule::helpers`].
pub const VESSEL_BLUEPRINT_IR: &[IrFn<'static>] = &[
    hull_half_beam::IR,
    main_deck_y::IR,
    weather_deck_y::IR,
    bulwark_top_y::IR,
    companionway_stair_y::IR,
    bridge_stair_y::IR,
    is_in_porthole_pocket::IR,
    is_inside_watertight_hull::IR,
    is_inside_rain_shelter::IR,
    is_deck_swe_obstacle::IR,
    hull_waterline_sdf::IR,
];
