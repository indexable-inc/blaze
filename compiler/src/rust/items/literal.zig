//! The attribute belongs to the defining crate. The caller's edition controls use.
const Def = @import("../ids.zig").Def;
const Error = @import("../types/query.zig").Error;
const ty = @import("../types/ty.zig");

fn marked(q: anytype, d: Def) bool {
    const c = q.db.crates[d.crate];
    if (comptime @hasField(@TypeOf(c.*), "metadata")) {
        q.read(d, .shell);
        return c.metadata.items[d.index].literal;
    }
    // Item fixtures have no names pass.
    const eq = @import("std").mem.eql;
    for (q.attrs(d)) |p| {
        const src = q.src(d, p);
        const t = &src.tree;
        if (t.tag(p.node) != .attr) continue;
        const path = t.as(.path, t.as(.attr, p.node).path);
        const seg = t.list(path.segments);
        if (seg.len == 2 and eq(u8, q.text(src.tokens.text.at(@backingInt(t.token(seg[0])))), "blaze") and
            eq(u8, q.text(src.tokens.text.at(@backingInt(t.token(seg[1])))), "literal")) return true;
    }
    return false;
}

pub const Input = union(enum) {
    scalar: @import("../types/query.zig").Literal,
    /// The list `i` in a body and its types: a `hir.Body` and a `typed.Typed`, which are above this part.
    list: struct { h: *const anyopaque, t: *const anyopaque, i: usize },
};

pub const Kind = enum { text, list, number };
const Constructor = struct { owner: Def, kind: Kind };

pub fn lookup(q: anytype, adt_def: Def, kind: Kind) Error!?Def {
    var found: ?Def = null;
    for (q.inherentImpls(.{ .def = adt_def })) |impl| {
        if (impl.crate != adt_def.crate) continue;
        for (q.children(impl)) |item| {
            if (q.kind(item) != .assoc_fn or !marked(q, item)) continue;
            if ((try validate(q, item)).kind != kind) continue;
            if (found != null) return q.fail(item, "duplicate #[blaze::literal] for type");
            found = item;
        }
    }
    return found;
}

fn shared(ts: ty.Types, t: ty.Ty, inner: ty.Ty) bool {
    const k = ts.get(t);
    return k == .ref and k.ref.region == ty.Term.re_static and k.ref.mutability == .not and k.ref.ty == inner;
}

pub fn check(q: anytype, d: Def) Error!void {
    if (!marked(q, d)) return;
    const ctor = try validate(q, d);
    _ = try lookup(q, ctor.owner, ctor.kind);
}

fn validate(q: anytype, d: Def) Error!Constructor {
    const inherent = "#[blaze::literal] requires an inherent fn";
    const signature = "#[blaze::literal] requires one &'static str, [T; N] with const N: usize, or integer and returns Self or &'static Self";
    const local = "#[blaze::literal] requires a local type";
    const parent = q.parent(d) orelse return q.fail(d, inherent);
    if (q.kind(d) != .assoc_fn or q.kind(parent) != .impl or q.node(parent).item_impl.trait != .none or q.name(parent) != .empty)
        return q.fail(d, inherent);
    const f = q.node(d).item_fn;
    const flags = f.flags;
    if (flags.is_unsafe or flags.is_async or flags.is_gen or flags.is_extern or
        flags.is_default or flags.is_safe or flags.is_final or f.body == .none)
        return q.fail(d, inherent);
    const self = try q.typeOf(parent);
    const k = q.types.get(self);
    if (k != .adt or k.adt.def.crate != d.crate) return q.fail(d, local);
    const s = try q.signature(d);
    const args = q.types.items(q.types.field(s.sig, .sig, .tys));
    if (s.has_self or s.implicit != 0 or s.regions != 0 or flags.variadic or args.len != 2 or
        (args[1].term() != self and !shared(q.types, args[1].term(), self))) return q.fail(d, signature);
    const input = args[0].term();
    const param = q.types.get(input);
    const g = try q.generics(d);
    if (param == .array) {
        const len = q.types.get(param.array.len);
        if (g.own.len != 1 or g.own[0].sort != .const_ or len != .ct_param or len.ct_param.index != g.start or
            try q.typeOf(g.own[0].def) != ty.Ty.prim(.usize)) return q.fail(d, signature);
        return .{ .owner = k.adt.def, .kind = .list };
    }
    if (g.own.len != 0) return q.fail(d, signature);
    if (shared(q.types, input, ty.Ty.prim(.str))) return .{ .owner = k.adt.def, .kind = .text };
    if (param == .arbitrary_int or (param == .prim and switch (param.prim) {
        .u8, .u16, .u32, .u64, .u128, .usize, .i8, .i16, .i32, .i64, .i128, .isize => true,
        .bool, .char, .str, .never, .f16, .f32, .f64, .f128 => false,
    })) return .{ .owner = k.adt.def, .kind = .number };
    return q.fail(d, signature);
}
