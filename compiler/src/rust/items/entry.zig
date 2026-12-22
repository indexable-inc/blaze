//! Where a program starts: its crate has a function `main` that the runtime can call.
const std = @import("std");
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const Def = @import("../ids.zig").Def;
const Error = @import("../types/query.zig").Error;
const wf = @import("wf.zig");
const hasAttribute = @import("data.zig").hasAttribute;

/// The rules of the `main` of the crate with the root `root`, in the order that rustc asks them.
pub fn check(q: anytype, root: Def) Error!void {
    if (!q.program(root) or hasAttribute(q, root, .no_main)) return;
    const d = try q.main(root) orelse return q.fail(root, "E0601");
    if (q.kind(d) != .fn_) return q.fail(root, "E0601");
    if (q.parent(d)) |owner| if (q.kind(owner) == .foreign_mod) return q.fail(d, "`main` is declared in an `extern` block");
    const f = q.node(d).item_fn;
    if (f.generics != .none) if (q.src(d, q.row(d).place).tree.as(.generics, f.generics).params.len != 0) return q.fail(d, "E0131");
    if (f.flags.is_async) return q.fail(d, "E0752");
    if (f.generics != .none) if (q.src(d, q.row(d).place).tree.as(.generics, f.generics).where_.len != 0) return q.fail(d, "E0646");
    if (hasAttribute(q, d, .target_feature)) return q.fail(d, "`main` has `#[target_feature]`");
    if (hasAttribute(q, d, .track_caller)) return q.fail(d, "`main` has `#[track_caller]`");
    const sig = q.types.get((try q.signature(d)).sig).sig;
    const tys = q.types.items(sig.tys);
    const out = tys[tys.len - 1].term();
    // It names a lifetime of a caller that is not there.
    if (q.types.flags(out).outer != 0) return q.fail(d, "E0131");
    if (out != ty.Term.unit) {
        const ends = terminates(q, d, out) catch |err| return @import("coherence.zig").propagate(q, d, err);
        if (!ends) return q.fail(d, "E0277");
    }
    if (tys.len != 1 or sig.abi != .empty or sig.flags.is_unsafe or sig.flags.variadic) return q.fail(d, "E0580");
}

fn terminates(q: anytype, d: Def, out: ty.Term) anyerror!bool {
    var arena = std.heap.ArenaAllocator.init(q.query_scratch orelse q.types.allocator());
    defer arena.deinit();
    var local: ty.Types.Local = undefined;
    try local.init(arena.allocator());
    const ts: ty.Types = .{ .global = q.types.global, .local = &local };
    const tr = q.lang(.termination) orelse return q.gap(d, "the result of `main` without the trait `Termination`");
    return wf.implemented(q, arena.allocator(), ts, .no_args, tr, try fold.eraseFree(ts, out));
}
