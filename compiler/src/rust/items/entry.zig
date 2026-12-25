//! `main` of a program: a function of no arguments that the runtime can call, whose result it can report. It can
//! be an import. E0601 (none), E0131, E0646, E0752, E0277 and E0580, in the order that rustc asks.
const std = @import("std");
const ids = @import("../ids.zig");
const query = @import("../types/query.zig");
const fold = @import("../types/fold.zig");
const wf = @import("wf.zig");
const ty = @import("../types/ty.zig");
const names = @import("../names/crate.zig");
const Def = ids.Def;
const hasAttribute = @import("data.zig").hasAttribute;
const propagate = @import("coherence.zig").propagate;

/// The function that the root of the crate calls `main`. It can be private.
pub fn find(q: anytype, root: *const names.Crate) !?Def {
    const found = root.table.resolve(root.table.root, .values, &.{try root.symbols.intern("main")}, .scope) orelse
        return null;
    if (found.unresolved != 0 or found.res != .def or q.kind(found.res.def) != .fn_) return null;
    return found.res.def;
}

/// A rule of the root module.
pub fn check(q: anytype, d: Def) query.Error!void {
    if (d.index != 0) return;
    if (comptime @TypeOf(q.db.crates).Crate != names.Crate) return;
    if (!q.db.crates.inReuseKey()[d.crate].options.program or hasAttribute(q, d, .no_main)) return;
    // Any import can give another `main`.
    const main = (find(q, q.crateSearch(d)) catch |err| return propagate(q, d, err)) orelse return q.fail(d, "E0601");
    // A name of another crate has no place in this one.
    const at = if (main.crate == d.crate) main else d;
    if (refusal(q, main, d.owner()) catch |err| return propagate(q, at, err)) |code| return q.fail(at, code);
}

/// A lifetime parameter is one of the binder, as one that an argument leaves out is.
fn named(q: anytype, d: Def) bool {
    const written = q.node(d).item_fn.generics;
    return written != .none and q.src(d, q.column(d, .place)).tree.as(.generics, written).params.len != 0;
}

/// Why `program` cannot run `d`. The impls that count are those that `program` sees: `d` can be of a crate below it.
pub fn refusal(q: anytype, d: Def, program: ids.Crate) anyerror!?[]const u8 {
    const own = d.owner() == program;
    if (q.parent(d)) |holder| if (q.kind(holder) == .foreign_mod) return "`main` is declared in an `extern` block";
    const signature = try q.signature(d);
    if (signature.is_async) return "E0752";
    if (signature.is_gen) return "`main` cannot yield: nothing loops over it";
    if (own and named(q, d)) return "E0131";
    // An `impl Trait` argument is a parameter that is not written as one.
    if ((try q.generics(d)).count() != 0) return "E0580";
    if ((try q.predicates(d)).len != 0) return "E0646";
    if (hasAttribute(q, d, .target_feature)) return "`main` is `#[target_feature]`";
    if (hasAttribute(q, d, .track_caller)) return "`main` is `#[track_caller]`";
    const ts = q.types;
    const sig = ts.get(signature.sig).sig;
    const tys = ts.items(sig.tys);
    const out = tys[tys.len - 1].term();
    // It names a lifetime of a caller that is not there.
    if (ts.flags(out).outer != 0) return "E0131";
    if (q.lang(.termination)) |tr| {
        var arena = std.heap.ArenaAllocator.init(q.query_scratch orelse ts.allocator());
        defer arena.deinit();
        const a = arena.allocator();
        var local: ty.Types.Local = undefined;
        try local.init(a);
        const own_ts: ty.Types = .{ .global = ts.global, .local = &local };
        if (!try wf.implemented(q, a, own_ts, program, .no_args, tr, try fold.eraseFree(own_ts, out))) return "E0277";
    }
    return if (tys.len != 1 or sig.abi != .empty or sig.flags.is_unsafe or sig.flags.variadic) "E0580" else null;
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
    if (a.tys != b.tys or a.abi != b.abi or a.flags.variadic or own.regions != wanted.regions) {
        return q.fail(d, "E0308");
    }
}

/// Only its provider defines the language item, so the index of those has no foreign declaration.
fn hook(q: anytype) ?Def {
    for (q.db.crates.inReuseKey()) |c| {
        for (c.langItems()) |entry| {
            const owner = q.parent(entry.def) orelse continue;
            if (q.kind(owner) == .foreign_mod and std.mem.eql(u8, q.text(entry.name), "panic_impl")) return entry.def;
        }
    }
    return null;
}
