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

/// A `#[panic_handler]` is what the declaration `panic_impl` stands for, so it has the type that callers see there.
pub fn handler(q: anytype, d: Def) anyerror!void {
    if (!hasAttribute(q, d, .panic_handler)) return;
    const wanted = try q.signature(hook(q) orelse return);
    if ((try q.generics(d)).own.len != 0) return q.fail(d, "`#[panic_handler]` with parameters");
    const own = try q.signature(d);
    if (own.regions == wanted.regions and own.sig == wanted.sig) return;
    const a = q.types.get(try fold.erase(q.types, own.sig)).sig;
    const b = q.types.get(try fold.erase(q.types, wanted.sig)).sig;
    // An `unsafe` one is allowed. A lifetime less asks more of the caller than the declaration says.
    if (a.tys != b.tys or a.abi != b.abi or a.flags.variadic or own.regions != wanted.regions) return q.fail(d, "E0308");
}

/// Only its provider defines the language item, so the index of those has no foreign declaration.
fn hook(q: anytype) ?Def {
    for (q.db.crates) |c| for (c.langItems()) |entry| {
        const owner = q.parent(entry.def) orelse continue;
        if (q.kind(owner) == .foreign_mod and std.mem.eql(u8, q.text(entry.name), "panic_impl")) return entry.def;
    };
    return null;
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
