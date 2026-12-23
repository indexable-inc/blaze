//! A catch-all arm hides variants added later. In the blaze edition a match on
//! a finite enum names every variant; payloads such as `Some(_)` are free.
const ids = @import("../../ids.zig");
const hir = @import("../hir.zig");
const typed = @import("../typed.zig");
const ty = @import("../../types/ty.zig");

fn catchAll(b: *const hir.Body, p: hir.Pat, depth: u32) ?hir.Pat {
    if (depth > 256) return p;
    return switch (b.pats[@backingInt(p)]) {
        .wild => p,
        .bind => |x| if (x.sub.unwrap()) |s| catchAll(b, s, depth + 1) else p,
        .ref => |x| catchAll(b, x.pat, depth + 1),
        .deref, .box => |x| catchAll(b, x, depth + 1),
        .guard => |x| catchAll(b, x.pat, depth + 1),
        .or_ => |r| for (b.list(r)) |s| {
            if (catchAll(b, s, depth + 1)) |found| break found;
        } else null,
        .rest, .never, .path, .value, .range, .tuple, .slice, .tuple_struct, .struct_, .err => null,
    };
}

pub fn check(ts: ty.Types, q: anytype, b: *const hir.Body, t: *const typed.Typed) !?typed.Fault {
    for (b.exprs, 0..) |node, i| {
        if (node != .match or node.match.source != .match) continue;
        var scrutinee = t.expr_ty[@backingInt(node.match.value)];
        while (ts.tag(scrutinee) == .ref) scrutinee = ts.field(scrutinee, .ref, .ty);
        if (ts.tag(scrutinee) != .adt) continue;
        const d = ts.field(scrutinee, .adt, .def);
        const adt = try q.adt(d);
        if (adt.kind != .enum_ or (adt.flags.non_exhaustive and d.crate != b.owner.crate)) continue;
        // The arm may come from a macro of a crate with another edition.
        if (!@import("../written.zig").blaze(q, b.owner, b.expr_origins[i])) continue;
        if (b.isPatternTest(@fromBackingInt(@intCast(i)))) continue;
        for (b.list(node.match.arms)) |arm| if (catchAll(b, arm.pat, 0)) |p|
            return .{ .code = .wildcard_enum_arm, .origin = b.pat_origins[@backingInt(p)], .a = scrutinee };
    }
    return null;
}
