//! Rules of the blaze edition that leave no silent fault: `syntax/hazard.zig` names what
//! `unsafe` allows, `body/passes/arms.zig` keeps enum matches complete, `prove.zig` takes out the
//! checks of arithmetic and indexing that cannot fail, and refuses the others where a panic is
//! not allowed. Old editions keep their meaning.
const std = @import("std");
const ids = @import("../../ids.zig");
const ty = @import("../../types/ty.zig");
const g = @import("../graph.zig");
const hir = @import("../../body/hir.zig");
const written = @import("../../body/written.zig");
const effects = @import("../../items/effects.zig");

const row = @import("../../effect.zig");
const range = @import("prove.zig");

/// Whether the flow graph of `owner` is proved. Constants run at compile time,
/// where a failed check is an error already.
pub fn proves(q: anytype, owner: ids.Def, edition: ids.Edition) bool {
    if (comptime !written.known(@TypeOf(q))) return false;
    return edition.isBlaze() and (q.kind(owner) == .fn_ or q.kind(owner) == .assoc_fn);
}

pub const Observations = range.Observations;

/// The graph without the checks that cannot fail, or the first that may.
pub fn guard(a: std.mem.Allocator, ts: ty.Types, q: anytype, owner: ids.Def, edition: ids.Edition, b: *const g.Body, observations: ?*Observations) !range.Result {
    if (comptime !written.known(@TypeOf(q))) return .{ .body = b.* };
    if (!proves(q, owner, edition)) return .{ .body = b.* };
    const Source = struct {
        q: @TypeOf(q),
        owner: ids.Def,
        pub fn at(s: @This(), o: hir.Origin) bool {
            return written.blaze(s.q, s.owner, o);
        }
    };
    const contract = try effects.contract(q, owner, false);
    return range.prove(a, ts, q, b, Source{ .q = q, .owner = owner }, (contract.allowed | contract.trusted) & row.bit(.panic) != 0, observations);
}
