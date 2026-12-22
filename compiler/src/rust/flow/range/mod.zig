//! Rules of the blaze edition that leave no silent fault: `hazard` names what
//! `unsafe` allows, `arms` keeps enum matches complete, `range` proves that
//! arithmetic and indexing cannot fail. Old editions keep their meaning.
const std = @import("std");
const ids = @import("../../ids.zig");
const ty = @import("../../types/ty.zig");
const g = @import("../graph.zig");
const hir = @import("../../body/hir.zig");
pub const hazard = @import("../../syntax/hazard.zig");
pub const arms = @import("../../body/passes/arms.zig");

const row = @import("../../effect.zig");
const range = @import("prove.zig");

/// Whether the flow graph of `owner` is proved. Constants run at compile time,
/// where a failed check is an error already.
pub fn proves(q: anytype, owner: ids.Def, edition: ids.Edition) bool {
    if (comptime !real(@TypeOf(q))) return false;
    return edition == .blaze and (q.kind(owner) == .fn_ or q.kind(owner) == .assoc_fn);
}

fn real(comptime Q: type) bool {
    return Q == *@import("../../session.zig").Database.Worker;
}

/// The graph without the checks that cannot fail, or the first that may.
pub fn guard(a: std.mem.Allocator, ts: ty.Types, q: anytype, owner: ids.Def, edition: ids.Edition, b: *const g.Body) !range.Result {
    if (comptime !real(@TypeOf(q))) return .{ .body = b.* };
    if (!proves(q, owner, edition)) return .{ .body = b.* };
    const Source = struct {
        q: @TypeOf(q),
        owner: ids.Def,
        pub fn at(s: @This(), o: hir.Origin) bool {
            return blaze(s.q, s.owner, o);
        }
    };
    const allowed = try row.declared(q, owner, false);
    return range.prove(a, ts, q, b, Source{ .q = q, .owner = owner }, allowed & row.bit(.panic) != 0);
}

/// Effects a function has when it writes no row. A panic is a surprise in the
/// blaze edition, so only tests have it unasked.
pub fn unwritten(q: anytype, d: ids.Def) row.Row {
    if (q.db.crates[d.crate].options.edition != .blaze or tested(q, d)) return row.all;
    return row.all & ~row.bit(.panic);
}

/// `#[test]`, or below `#[cfg(test)]`.
fn tested(q: anytype, d: ids.Def) bool {
    const data = @import("../../items/data.zig");
    if (data.hasAttribute(q, d, "test")) return true;
    var at: ?ids.Def = d;
    while (at) |x| : (at = q.parent(x)) if (data.underTest(q, x)) return true;
    return false;
}

/// Whether the source at `o` was written in the blaze edition. A macro of an
/// older crate keeps the rules of that crate.
pub fn blaze(q: anytype, owner: ids.Def, o: hir.Origin) bool {
    // The item tests' crate has no tokens and no blaze source.
    if (comptime !@hasDecl(std.meta.Child(@TypeOf(q.db.crates[0])), "view")) return false;
    return q.db.crates[owner.crate].view(o.place.buffer).tokens.editionAt(@backingInt(o.token)) == .blaze;
}

test {
    _ = @import("../../tests/safe.zig");
}
