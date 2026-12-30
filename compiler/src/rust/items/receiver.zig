//! What a method's `self` can be: the type of the impl or trait, or a type that dereferences to it, step by step.
//! Without `arbitrary_self_types` every step but the last is a pointer of the language's own list.
const std = @import("std");
const tree = @import("../syntax/tree.zig");
const defs = @import("../names/defs.zig");
const ty = @import("../types/ty.zig");
const fold = @import("../types/fold.zig");
const infer = @import("../types/infer.zig");
const solve = @import("../types/solve/root.zig");
const Def = @import("../ids.zig").Def;
const Term = ty.Term;

const bad_receiver = "E0307";

/// Whether the path `n`, in the type of the receiver of `d`, names `Self`, or the type that the header of the impl
/// names. Only what is written counts: an alias of the type does not lead to `Self`.
pub fn namesSelf(q: anytype, d: Def, n: tree.Index) bool {
    const partial = q.path(d, n) orelse return false;
    const res = partial.whole() orelse return false;
    return switch (res) {
        .self_type => true,
        .prim, .arbitrary_int => std.meta.eql(header(q, d), res),
        .def => |def| switch (q.kind(def)) {
            .struct_, .enum_, .union_ => std.meta.eql(header(q, d), res),
            else => false,
        },
        else => false,
    };
}

/// What the header of the impl around `d` names as its type, through macros but not through parentheses.
fn header(q: anytype, d: Def) ?defs.Res {
    const owner = q.parent(d) orelse return null;
    if (q.kind(owner) != .impl) return null;
    const crate = q.fact(owner, .shell);
    var at: defs.Place = .{ .buffer = q.bufferOf(owner), .node = q.node(owner).item_impl.self };
    while (q.src(owner, at).tree.tag(at.node) == .ty_macro) at = crate.output(at) orelse return null;
    const t = q.src(owner, at).tree;
    if (t.tag(at.node) != .ty_path) return null;
    const path = t.as(.ty_path, at.node).path;
    const partial = crate.path(.{ .buffer = at.buffer, .node = path }) orelse return null;
    return partial.whole();
}

/// Which types a program can step through, by the features of its crate.
const Steps = enum { listed, any, raw };

/// The code of the rule that the receiver of `d` breaks, under the clauses `env`. `root` is the root of its crate.
pub fn refused(q: anytype, a: std.mem.Allocator, ts: ty.Types, env: Term, d: Def, root: Def) anyerror!?[]const u8 {
    const s = try q.signature(d);
    const owner = q.parent(d).?;
    const own = if (q.kind(owner) == .impl)
        (try q.impl(owner)).self
    else
        q.types.items(try q.identity(owner))[0].term();
    const from = q.types.items(q.types.field(s.sig, .sig, .tys))[0].term();
    if (from == own or q.types.tag(from) == .ref and q.types.field(from, .ref, .ty) == own) return null;
    var w: Walk(@TypeOf(q)) = .{
        .q = q,
        .a = a,
        .ts = ts,
        .env = env,
        .crate = d.owner(),
        .first = (try q.generics(d)).start,
    };
    const to = try w.bare(own);
    const start = try w.bare(from);
    const steps: Steps = if (try q.enables(root, "arbitrary_self_types_pointers"))
        .raw
    else if (try q.enables(root, "arbitrary_self_types"))
        .any
    else
        .listed;
    const code = try w.reaches(start, to, steps) orelse {
        if (!try w.differs(from, own, to)) return null;
        // Two lifetimes that outlive each other are one.
        for ([_]Def{ owner, d }) |x| {
            for (try q.predicates(x)) |p| if (ts.tag(p) == .outlives_region) return error.GapReceiverLifetimes;
        }
        return "E0308";
    };
    // A feature could make it one.
    for ([_]Steps{ .any, .raw }) |more| {
        if (@backingInt(more) > @backingInt(steps) and try w.reaches(start, to, more) == null) return "E0658";
    }
    return code;
}

fn Walk(comptime Q: type) type {
    return struct {
        const W = @This();
        q: Q,
        a: std.mem.Allocator,
        ts: ty.Types,
        env: Term,
        crate: @import("../ids.zig").Crate,
        /// The method's own parameters start here.
        first: usize,

        fn reaches(w: *W, start: Term, to: Term, steps: Steps) anyerror!?[]const u8 {
            var at = start;
            for (0..@import("../recursion.zig").of(w.q) + 1) |_| {
                if (at == to) return null;
                const k = w.ts.get(at);
                if (k == .param and k.param.index >= w.first) return "E0801";
                if (steps == .listed and
                    !try w.holds(w.q.lang(.legacy_receiver) orelse return error.GapReceiverTrait, at))
                {
                    return bad_receiver;
                }
                at = switch (k) {
                    .ref => |x| x.ty,
                    .ptr => |x| if (steps == .raw) x.ty else return bad_receiver,
                    else => next: {
                        const tr, const target = if (steps == .listed)
                            .{ w.q.lang(.deref), w.q.lang(.deref_target) }
                        else
                            .{ w.q.lang(.receiver), w.q.lang(.receiver_target) };
                        if (!try w.holds(tr orelse return bad_receiver, at)) return bad_receiver;
                        break :next try w.bare(try w.ts.make(.{ .alias = .{
                            .kind = .projection,
                            .def = target orelse return bad_receiver,
                            .args = try w.ts.list(&.{.of(.ty, at)}),
                        } }));
                    },
                };
            }
            return "E0055";
        }

        /// Whether `from`, which holds the type that `own` is without lifetimes, `to`, has it with others.
        fn differs(w: *W, from: Term, own: Term, to: Term) anyerror!bool {
            if (w.ts.flags(own).has_alias) return false;
            var at = from;
            next: while (at != own) {
                if (try fold.eraseFree(w.ts, try fold.erase(w.ts, at)) == to) return true;
                switch (w.ts.get(at)) {
                    .ref => |x| at = x.ty,
                    .ptr => |x| at = x.ty,
                    .adt => |x| {
                        for (w.ts.items(x.args)) |arg| {
                            if (arg.sort == .ty) {
                                at = arg.term();
                                continue :next;
                            }
                        }
                        return false;
                    },
                    else => return false,
                }
            }
            return false;
        }

        fn holds(w: *W, tr: Def, t: Term) anyerror!bool {
            return @import("wf.zig").implemented(w.q, w.a, w.ts, w.crate, w.env, tr, t);
        }

        /// `t` without lifetimes and with the values of its associated types.
        fn bare(w: *W, t: Term) anyerror!Term {
            var out = try fold.eraseFree(w.ts, try fold.erase(w.ts, t));
            if (!w.ts.flags(out).has_alias) return out;
            var table: infer.Table = .init(w.a, w.ts, w.crate);
            table.erased = true;
            var solver = solve.Solver(Q).init(w.q, &table, try w.q.memory(), w.env);
            return if ((try solver.normalize(&out)).status == .yes) out else error.GapReceiverAlias;
        }
    };
}
