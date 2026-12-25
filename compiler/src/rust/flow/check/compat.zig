//! Types that rustc knows by name: what an impl asks of their arguments is a promise of a
//! signature that names them. Elsewhere rustc refuses such a signature, so nothing may be added
//! here that `ContainsBevyParamSet` in rustc's `implied_outlives_bounds.rs` does not have.
const std = @import("std");
const ids = @import("../../ids.zig");
const ty = @import("../../types/ty.zig");

const Named = struct { crate: []const u8, item: []const u8 };
const table = [_]Named{.{ .crate = "bevy_ecs", .item = "ParamSet" }};

/// `d` is defined in the crate of that name, for a body of a crate in an edition of Rust. It must
/// name an item of its trait too: rustc learns the promise when it looks up `T::State`.
pub fn promises(ts: ty.Types, q: anytype, body: ids.Def, d: ids.Def) !bool {
    switch (q.db.crates.inReuseKey()[body.crate].options.edition) {
        .blaze, .blaze2027 => return false,
        .rust2015, .rust2018, .rust2021, .rust2024 => {},
    }
    for (table) |x| {
        if (std.mem.eql(u8, q.text(q.name(d)), x.item) and
            std.mem.eql(u8, q.db.crates.inReuseKey()[d.crate].options.name, x.crate))
        {
            break;
        }
    } else return false;
    for (try q.predicates(d)) |p| if (ts.flags(p).has_alias) return true;
    for ((try q.adt(d)).variants) |v| for (v.fields) |f| if (ts.flags(try q.typeOf(f)).has_alias) return true;
    return false;
}
