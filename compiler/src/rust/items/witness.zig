//! A written `T via W`, and what only a named impl must satisfy.
const std = @import("std");
const ty = @import("../types/ty.zig");
const query = @import("../types/query.zig");
const witness = @import("../types/witness.zig");
const Context = @import("context.zig").Context;
const Error = query.Error;
const Def = @import("../ids.zig").Def;
const Term = ty.Term;

pub fn lower(q: anytype, d: Def, c: *Context, x: anytype) Error!Term {
    const t = try @import("lower.zig").lower(q, d, c, x.ty);
    if (q.types.tag(t) == .via) return q.fail(d, "a witness type takes one witness");
    const tree = &q.source(d).tree;
    for (tree.list(tree.as(.path, x.witness).segments)) |seg|
        if (tree.as(.segment, seg).args != .none) return q.fail(d, "a witness takes no arguments");
    const r = try @import("paths.zig").resolved(q, d, x.witness, "unresolved witness");
    if (r.unresolved != 0 or r.res != .def or !witness.named(q, r.res.def)) return q.fail(d, "a witness must be a named impl");
    const w = r.res.def;
    const wanted = query.SelfKey.of(q.types, try q.typeOf(w));
    const key = query.SelfKey.of(q.types, t);
    if (wanted != .any and key != .any and !std.meta.eql(wanted, key)) return q.fail(d, "the witness is for another type");
    return q.types.make(.{ .via = .{ .ty = t, .witness = w } });
}

/// Checks what only a named impl must satisfy. The result is its trait's arguments
/// as `T via d` sees them, against which its items are checked.
pub fn header(q: anytype, d: Def, i: *const query.Impl) Error!Term {
    const tr = i.trait.?;
    if (tr.polarity == .negative) return q.fail(d, "negative named impl");
    if (i.has_defaults) return q.fail(d, "a named impl cannot be specialized");
    if (try witness.fixed(q, tr.def)) return refuse(q, d, tr.def, "cannot override");
    const a = q.types.allocator();
    var over = try witness.above(q, a, tr.def);
    defer over.deinit(a);
    supers: for (over.keys()) |super| {
        if (try witness.fixed(q, super)) continue;
        for (witness.group(q, d)) |other| if ((try q.impl(other)).trait.?.def == super) continue :supers;
        return refuse(q, d, super, "must also implement");
    }
    const args = try witness.wrap(q.types, tr.args, i.self, d);
    for ((try q.trait(tr.def)).items) |item| {
        if (q.kind(item) != .assoc_type and i.provides(q, item) == null) continue;
        const ok = witness.itemAgrees(q.types, q, tr.def, args, item, q.kind(item) != .assoc_fn) catch |err|
            return @import("coherence.zig").propagate(q, d, err);
        if (!ok) return refuse(q, d, item, "cannot supply, because of where it uses `Self`:");
    }
    return args;
}

fn refuse(q: anytype, d: Def, other: Def, what: []const u8) Error {
    return q.fail(d, try std.fmt.allocPrint(q.a, "named impl `{s}` {s} `{s}`", .{ q.text(q.name(d)), what, q.text(q.name(other)) }));
}
