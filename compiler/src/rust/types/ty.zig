//! Types, regions, constants, lists, signatures and predicates share one
//! interned id space. Equal ids mean equal terms.
//!
//! A term that mentions an inference variable lives in the interner of the
//! body that made it and has the `local` bit. Every other term is global.
//!
//! The crates of a program lie in layers: the library, then those that it depends on,
//! then its own. Each layer has an interner, and programs share the ones below their own,
//! which come from this process or from a mapped image. A term lies in the layer of the
//! highest crate that it names. The content alone decides, so a term still has one id.
const std = @import("std");
const ids = @import("../ids.zig");
const Interner = @import("../intern.zig").Interner;
const A = std.mem.Allocator;
const Def = ids.Def;
const assert = std.debug.assert;
const meta = std.meta;

/// The bits of an id that say which of `Global.layers` has the term: the highest one that a part of it is in.
/// Above them all is the interner of a lane, for terms with inference variables.
const layer_shift = 28;
const place_bits: u32 = (1 << layer_shift) - 1;
const layer_bits: u32 = 3 << layer_shift;
const local_layer = layer_bits >> layer_shift;
/// So many steps may a walk go down into a type before it gives up: a type and its argument list are a step each, and
/// typenum nests 64 types. One limit for all, or a type that one check accepts ends the next.
pub const nesting_limit = 256;

pub const Layer = std.math.IntFittingRange(0, local_layer);

pub fn layerOf(t: Term) Layer {
    return @intCast((@backingInt(t) & layer_bits) >> layer_shift);
}

pub const Prim = @import("../names/defs.zig").Prim;
/// `GapTermSpace`: a layer, or the terms of a lane, has no numbers left. Memory is not what is missing.
pub const Error = A.Error || error{GapTermSpace};

/// A term. The aliases below say which kinds a field holds; `Arg` carries the sort at run time.
pub const Term = enum(u32) {
    /// For `squeeze`: the numbers are large.
    pub const scattered = {};
    _,

    pub fn isLocal(self: Term) bool {
        return @backingInt(self) >= layer_bits;
    }

    /// The known term of a primitive type.
    pub fn prim(p: Prim) Term {
        return @fromBackingInt(@backingInt(p));
    }

    pub const unit: Term = @fromBackingInt(first_other);
    pub const err: Term = @fromBackingInt(first_other + 1);
    pub const no_args: Term = @fromBackingInt(first_other + 2);
    pub const re_static: Term = @fromBackingInt(first_other + 3);
    pub const re_erased: Term = @fromBackingInt(first_other + 4);
    pub const @"i32": Term = prim(.i32);
    pub const @"usize": Term = prim(.usize);
    pub const @"bool": Term = prim(.bool);
    pub const never: Term = prim(.never);
};
pub const Ty = Term;
pub const Region = Term;
pub const Const = Term;
pub const List = Term;
pub const Sig = Term;
pub const Pred = Term;

pub const Sort = enum(u2) { ty, region, const_ };

/// One generic argument.
pub const Arg = packed struct(u32) {
    id: u30,
    sort: Sort,

    pub fn of(sort: Sort, value: Term) Arg {
        return .{ .id = @intCast(@backingInt(value)), .sort = sort };
    }

    pub fn term(self: Arg) Term {
        return @fromBackingInt(@as(u32, self.id));
    }
};

pub const Mutability = enum(u32) { not, mut };
pub const InferKind = enum(u32) { general, int, float };
pub const AliasKind = enum(u32) { projection, inherent, opaque_, free };
pub const ClosureKind = enum(u32) { fn_, fn_mut, fn_once };
pub const Polarity = enum(u32) { positive, negative };
pub const Constness = enum(u32) { not, const_, maybe };
pub const PatternKind = enum(u32) { half_open, closed, alternatives, non_null };

pub const SigFlags = packed struct(u32) {
    is_unsafe: bool = false,
    variadic: bool = false,
    pure: bool = false,
    _: u29 = 0,
};
pub const SigParts = @FieldType(Kind, "sig");

/// What a function in a program takes and returns. The list of types alone says it for one that is safe, has no `...`
/// and follows Rust's own convention; only another has a `Sig`. A program has a million functions, nearly all of the
/// first kind.
pub const FnShape = struct {
    term: Term,

    pub fn of(ts: Types, sig: SigParts) Error!FnShape {
        const plain = sig.abi == .empty and sig.flags == SigFlags{};
        return .{ .term = if (plain) sig.tys else try ts.make(.{ .sig = sig }) };
    }

    pub fn ofSig(ts: Types, sig: Sig) Error!FnShape {
        return .of(ts, ts.get(sig).sig);
    }

    pub fn get(shape: FnShape, ts: Types) SigParts {
        return if (ts.tag(shape.term) == .list)
            .{ .tys = shape.term, .flags = .{}, .abi = .empty }
        else
            ts.get(shape.term).sig;
    }

    pub fn items(shape: FnShape, ts: Types) []const Arg {
        return ts.items(shape.get(ts).tys);
    }
};

/// Binders bind regions only, counted by `regions`. `bound_region.depth` 0 is the
/// innermost binder. Named generics are parameters, never bound variables.
pub const Kind = union(enum(u8)) {
    prim: Prim,
    /// Non-standard integer widths preserve both sign and width in one interner word.
    arbitrary_int: struct { value: packed struct(u32) { bits: u7, signed: bool, _: u24 = 0 } },
    /// Struct, enum or union.
    adt: struct { def: Def, args: List },
    foreign: struct { def: Def },
    ref: struct { region: Region, ty: Ty, mutability: Mutability },
    ptr: struct { ty: Ty, mutability: Mutability },
    slice: struct { elem: Ty },
    array: struct { elem: Ty, len: Const },
    tuple: struct { elems: List, names: ids.Symbol = .empty },
    /// The zero-sized type of a function, tuple constructor or method.
    fn_def: struct { def: Def, args: List },
    fn_ptr: struct { regions: u32, sig: Sig },
    /// `args` are the generics of the enclosing item. Kind, signature and captures
    /// belong to the closure's own record, found by `def`.
    closure: struct { def: Def, args: List },
    coroutine: struct { def: Def, args: List },
    coroutine_closure: struct { def: Def, args: List },
    /// `preds` lists `exists_*` terms: the principal first, then autos by def.
    dynamic: struct { regions: u32, preds: List, region: Region },
    /// A generic parameter: `Self` is 0, then the parents' parameters, then own ones.
    param: struct { index: u32, name: ids.Symbol },
    /// `args` cover the parent and the item's own generics.
    alias: struct { kind: AliasKind, def: Def, args: List },
    /// Missing endpoints are `no_args`. Alternatives are pattern types with the same base.
    pattern: struct {
        ty: Ty,
        kind: PatternKind,
        start: Const = .no_args,
        end: Const = .no_args,
        alternatives: List = .no_args,
    },
    infer: struct { kind: InferKind, id: u32 },
    /// Stands for any type while a binder is entered.
    placeholder: struct { universe: u32, id: u32 },
    /// Reported already; equal to everything.
    err: struct {},

    re_infer: struct { id: u32 },
    re_static: struct {},
    /// Bodies use this for every region. `flow/` gives them identities again.
    re_erased: struct {},
    re_param: struct { index: u32, name: ids.Symbol },
    re_bound: struct { depth: u32, index: u32 },
    re_placeholder: struct { universe: u32, index: u32 },

    ct_param: struct { index: u32, name: ids.Symbol },
    /// An evaluated scalar: an integer, a bool or a char in two's complement of 128 bits, the bits of a float, or an
    /// address. Ask `ty` before you compare two.
    ct_int: struct { ty: Ty, w0: u32, w1: u32, w2: u32, w3: u32 },
    /// Evaluated aggregates, for `adt_const_params`.
    ct_tree: struct { ty: Ty, fields: List },
    ct_str: struct { text: ids.Symbol },
    ct_unevaluated: struct { def: Def, args: List },
    ct_infer: struct { id: u32 },

    /// Items are `Arg` words.
    list: []const Arg,
    /// The last type is the output.
    sig: struct { tys: List, flags: SigFlags, abi: ids.Symbol },

    /// `args` start with `Self`.
    is_trait: struct { regions: u32, trait: Def, args: List, polarity: Polarity, constness: Constness },
    is_projection: struct { regions: u32, def: Def, args: List, term: Arg },
    outlives_region: struct { regions: u32, a: Region, b: Region },
    outlives_ty: struct { regions: u32, ty: Ty, region: Region },
    const_has_type: struct { value: Const, ty: Ty },
    const_holds: struct { value: Const },
    /// Argument zero is the container. Substitute each field type for it before trait selection.
    each_field: struct { trait: Def, args: List },
    /// `Self` is left out of `args`.
    exists_trait: struct { trait: Def, args: List },
    exists_projection: struct { def: Def, args: List, term: Arg },
    exists_auto: struct { trait: Def },
};

pub const Tag = meta.Tag(Kind);

/// Facts of the whole term, stored in its first word.
pub fn isRegion(tag: Tag) bool {
    return switch (tag) {
        .re_static, .re_erased, .re_param, .re_bound, .re_infer, .re_placeholder => true,
        else => false,
    };
}

/// The first word of a term is its flags, with the tag in the low 6 bits and a `Length` after it.
pub const Flags = packed struct(u32) {
    _: u9 = 0,
    has_infer: bool = false,
    has_param: bool = false,
    has_alias: bool = false,
    has_region: bool = false, // anything but `re_erased`
    has_placeholder: bool = false,
    has_err: bool = false,
    has_unevaluated: bool = false,
    /// A lifetime that comparing two terms cannot see: erased, or inside a closure.
    has_hidden: bool = false,
    /// One more than the largest depth that escapes the term.
    outer: u14 = 0,
    reserved: u1 = 0,

    pub inline fn of(first: u32) Flags {
        return @bitCast(first & ~@as(u32, (1 << @bitSizeOf(@FieldType(Flags, "_"))) - 1));
    }

    fn join(a: Flags, b: Flags) Flags {
        const facts = (1 << @bitOffsetOf(Flags, "outer")) - (1 << @bitOffsetOf(Flags, "has_infer"));
        var out: Flags = @bitCast(@as(u32, @bitCast(a)) | (@as(u32, @bitCast(b)) & facts));
        out.outer = @max(a.outer, b.outer);
        return out;
    }
};

const first_other = meta.fieldNames(Prim).len;
/// The terms that have one number in every program come first.
pub const known_terms = known.len;

pub fn isKnown(t: Term) bool {
    return @backingInt(t) < known_terms;
}

/// The primitive type `t` is, from its number alone.
pub fn primOf(t: Term) ?Prim {
    return if (@backingInt(t) < first_other) @fromBackingInt(@intCast(@backingInt(t))) else null;
}

pub fn floating(t: Term) bool {
    return t == Term.prim(.f16) or t == Term.prim(.f32) or t == Term.prim(.f64) or t == Term.prim(.f128);
}

const known: []const []const u32 = blk: {
    var out: [first_other + 5][]const u32 = undefined;
    for (0..first_other) |i| out[i] = &.{ head(.prim, .{}, 2), i };
    out[first_other] = &.{ head(.tuple, .{}, 3), first_other + 2, 0 };
    out[first_other + 1] = &.{head(.err, .{ .has_err = true }, 1)};
    out[first_other + 2] = &.{head(.list, .{}, 1)};
    out[first_other + 3] = &.{head(.re_static, .{ .has_region = true }, 1)};
    out[first_other + 4] = &.{head(.re_erased, .{ .has_hidden = true }, 1)};
    const final = out;
    break :blk &final;
};

/// Where the words of a term name other terms, so that a walk needs no `Kind`. Bit i is word i.
const Layout = struct { terms: u8 = 0, defs: u8 = 0, binds: bool = false, own: Flags = .{} };
const layouts: [std.enums.values(Tag).len]Layout = blk: {
    @setEvalBranchQuota(10_000);
    var out: [std.enums.values(Tag).len]Layout = @splat(.{});
    for (meta.fieldNames(Kind), 0..) |name, i| {
        const P = @FieldType(Kind, name);
        if (@typeInfo(P) != .@"struct") continue;
        for (meta.fieldNames(P), 1..) |field, at| {
            const F = @FieldType(P, field);
            if (F == Term or F == Arg) out[i].terms |= 1 << at;
            if (F == Def) out[i].defs |= 1 << at;
        }
        out[i].binds = @hasField(P, "regions");
        // What it adds itself, whatever its parts are. A `re_bound` has no parts.
        if (out[i].terms != 0) out[i].own = Types.leaf(@unionInit(Kind, name, undefined));
    }
    break :blk out;
};
/// The bits of a word that are the term, in a `Term` and in an `Arg`.
pub const id_bits: u32 = (1 << 30) - 1;

/// Whether the terms with these words can differ only in terms that they name, not in kind, sorts or numbers.
pub fn alike(a: []const u32, b: []const u32) bool {
    if (a.len != b.len or tagOf(a[0]) != tagOf(b[0])) return false;
    const list = tagOf(a[0]) == .list;
    const terms = Types.parts(tagOf(a[0]));
    for (a[1..], b[1..], 1..) |x, y, i| {
        const free: u32 = if (list or terms >> @intCast(i) & 1 != 0) id_bits else 0;
        if ((x ^ y) & ~free != 0) return false;
    }
    return true;
}

/// The places of the words that name terms.
pub const Places = struct {
    left: u8,
    at: usize,
    end: usize,

    pub inline fn of(w: []const u32) Places {
        const list = tagOf(w[0]) == .list;
        return .{ .left = Types.parts(tagOf(w[0])), .at = 1, .end = if (list) w.len else 0 };
    }

    pub inline fn next(p: *Places) ?usize {
        if (p.left != 0) {
            defer p.left &= p.left - 1;
            return @ctz(p.left);
        }
        if (p.at >= p.end) return null;
        defer p.at += 1;
        return p.at;
    }
};

pub inline fn named(word: u32) Term {
    return @fromBackingInt(word & id_bits);
}

/// How many words a term has, its head too. 0 in a list of more items than fit, whose length lies before it.
const Length = u3;
const tag_bits = 6;

fn head(tag: Tag, flags: Flags, len: usize) u32 {
    const said: Length = std.math.cast(Length, len) orelse 0;
    return @as(u32, @bitCast(flags)) | @as(u32, said) << tag_bits | @backingInt(tag);
}

pub inline fn tagOf(first: u32) Tag {
    return @fromBackingInt(@intCast(first & (1 << tag_bits) - 1));
}

inline fn lengthOf(first: u32) u32 {
    return @as(Length, @truncate(first >> tag_bits));
}

pub const Shared = Interner(u32, layer_shift, known, .shared, .{ .first = lengthOf });

pub const Global = struct {
    /// Points into this value. Whoever maps an image calls `mount`.
    pub const unsaved = .{"layers"};
    /// By crate number.
    pub const Numbers = std.StaticBitSet(1 << @bitSizeOf(@FieldType(Def, "crate")));

    words: Shared,
    /// Bytes of an address and of `usize` on the machine that the program is for.
    word: u8,
    /// The lowest one first, `words` is the last. The rest is undefined.
    layers: [local_layer]*Shared,
    own: Layer,
    /// The layer of each crate. Numbers that no crate has are in the own one.
    crates: [Numbers.bit_length]Layer,

    pub fn init(self: *Global, a: A) A.Error!void {
        try self.words.init(a);
        self.word = 8;
        self.own = 0;
        self.layers[0] = &self.words;
        self.crates = @splat(0);
    }

    /// For a program on the first `crates` crates, which are those of `base`. `base` outlives it.
    pub fn initAbove(self: *Global, a: A, base: *const Global, crates: usize) A.Error!void {
        try self.words.init(a);
        self.word = base.word;
        self.crates = base.crates;
        self.own = above(base.own);
        @memset(self.crates[crates..], self.own);
        self.mount(base);
    }

    /// Puts this one on `base`, which can have moved since it was made.
    pub fn mount(self: *Global, base: ?*const Global) void {
        if (base) |b| self.layers = b.layers;
        assert(self.own == if (base) |b| above(b.own) else 0);
        self.layers[self.own] = &self.words;
    }

    /// Before any term is made: puts `layer` below the own one, for all own crates that are not in `kept`. Every
    /// program that shares `layer` gives a crate there the same number.
    pub fn insert(self: *Global, layer: *Shared, kept: *const Numbers) void {
        self.layers[self.own] = layer;
        self.own = above(self.own);
        self.layers[self.own] = &self.words;
        for (&self.crates, 0..) |*at, i| {
            if (at.* == self.own - 1 and kept.isSet(i)) {
                at.* = self.own;
            }
        }
    }

    fn above(layer: Layer) Layer {
        assert(layer + 1 < local_layer);
        return layer + 1;
    }

    pub fn deinit(self: *Global) void {
        self.words.deinit();
    }

    pub fn allocator(self: *const Global) A {
        return self.words.allocator();
    }

    inline fn get(self: *const Global, id: u32) []const u32 {
        const layer = id >> layer_shift;
        // A lower layer was handed a term of a program above it.
        assert(layer <= self.own);
        return self.layers[layer].get(id & place_bits);
    }

    fn intern(self: *Global, at: u32, w: []const u32) Error!u32 {
        return at | (self.layers[at >> layer_shift].intern(w) catch |err| return refusal(err));
    }

    /// The layer of a term that names `d` alone.
    pub fn layerOfDef(self: *const Global, d: Def) Layer {
        return if (d == Def.none) 0 else self.crates[d.crate];
    }
};

fn refusal(err: Shared.Error) Error {
    return switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        error.NoNumbers => error.GapTermSpace,
    };
}

const Words = Interner(u32, layer_shift, &.{}, .single, .{ .first = lengthOf });

/// The view a pass holds. Copy it freely; it is two pointers.
pub const Types = struct {
    global: *Global,
    /// Present while a body is inferred. One thread owns it.
    local: ?*Words = null,

    pub const Local = Words;

    pub fn allocator(self: Types) A {
        return self.global.allocator();
    }

    pub inline fn word(self: Types) u8 {
        return self.global.word;
    }

    /// The type of fixed width that has the values of `p` on this machine: `usize` and `isize` are a word.
    pub inline fn fixed(self: Types, p: Prim) Prim {
        return p.fixed(self.word());
    }

    /// What `keep` was given for the same walk. `op` is from 1 to 15.
    pub inline fn kept(self: Types, op: u4, t: Term, args: Term) ?Term {
        const local = self.local orelse return null;
        return @fromBackingInt(local.beside.get(walk(op, t, args)) orelse return null);
    }

    /// For a walk whose result follows from the words of `t` and `args` alone.
    pub fn keep(self: Types, op: u4, t: Term, args: Term, result: Term) A.Error!void {
        const local = self.local orelse return;
        try local.beside.put(local.arena.allocator(), walk(op, t, args), @backingInt(result));
    }

    inline fn walk(op: u4, t: Term, args: Term) u64 {
        const Walk = packed struct(u64) { t: u30, args: u30, op: u4 };
        return @bitCast(Walk{ .t = @intCast(@backingInt(t)), .args = @intCast(@backingInt(args)), .op = op });
    }

    pub inline fn words(self: Types, t: Term) []const u32 {
        const id = @backingInt(t);
        return if (t.isLocal()) self.local.?.get(id & place_bits) else self.global.get(id);
    }

    pub inline fn flags(self: Types, t: Term) Flags {
        return .of(self.words(t)[0]);
    }

    /// The type whose bits a value has. A pattern only says which of them occur, and that is in the layout.
    pub fn bare(self: Types, t: Term) Term {
        var at = t;
        while (self.tag(at) == .pattern) at = self.get(at).pattern.ty;
        return at;
    }

    /// The type behind any references.
    pub fn peeled(self: Types, t: Term) Term {
        var at = t;
        while (self.tag(at) == .ref) at = self.field(at, .ref, .ty);
        return at;
    }

    pub fn tag(self: Types, t: Term) Tag {
        return tagOf(self.words(t)[0]);
    }

    pub fn get(self: Types, t: Term) Kind {
        const w = self.words(t);
        switch (tagOf(w[0])) {
            .list => return .{ .list = @ptrCast(w[1..]) },
            inline else => |k| {
                const P = @FieldType(Kind, @tagName(k));
                if (P == Prim) return @unionInit(Kind, @tagName(k), @fromBackingInt(w[1]));
                const names = comptime meta.fieldNames(P);
                const fields = w[1..][0..names.len];
                var out: P = undefined;
                inline for (names, fields) |name, v| @field(out, name) = @bitCast(@as([1]u32, .{v}));
                return @unionInit(Kind, @tagName(k), out);
            },
        }
    }

    /// One field of a term that is known to be a `kind`, without the others.
    pub inline fn field(
        self: Types,
        t: Term,
        comptime kind: Tag,
        comptime name: @EnumLiteral(),
    ) @FieldType(@FieldType(Kind, @tagName(kind)), @tagName(name)) {
        const P = @FieldType(Kind, @tagName(kind));
        const at = comptime for (meta.fieldNames(P), 1..) |n, i| {
            if (std.mem.eql(u8, n, @tagName(name))) break i;
        } else unreachable;
        const w = self.words(t);
        assert(tagOf(w[0]) == kind);
        return @bitCast(@as([1]u32, .{w[at]}));
    }

    pub fn items(self: Types, l: List) []const Arg {
        const w = self.words(l);
        assert(tagOf(w[0]) == .list);
        return @ptrCast(w[1..]);
    }

    pub fn list(self: Types, args: []const Arg) Error!List {
        var f: Flags = .{};
        var layer: u32 = 0;
        for (args) |arg| {
            f = f.join(self.flags(arg.term()));
            layer = @max(layer, @backingInt(arg.term()) & layer_bits);
        }
        var buf: [33]u32 = undefined;
        if (args.len < buf.len) {
            buf[0] = head(.list, f, args.len + 1);
            @memcpy(buf[1..][0..args.len], @as([]const u32, @ptrCast(args)));
            return self.store(f, layer, buf[0 .. args.len + 1]);
        }
        const long = try self.allocator().alloc(u32, args.len + 1);
        defer self.allocator().free(long);
        long[0] = head(.list, f, args.len + 1);
        @memcpy(long[1..], @as([]const u32, @ptrCast(args)));
        return self.store(f, layer, long);
    }

    pub fn traitGoal(self: Types, tr: Def, args: List) Error!Term {
        return self.make(.{ .is_trait = .{
            .trait = tr,
            .args = args,
            .regions = 0,
            .constness = .not,
            .polarity = .positive,
        } });
    }

    pub fn make(self: Types, kind: Kind) Error!Term {
        switch (kind) {
            .list => |args| return self.list(args),
            .prim => |p| return .prim(p),
            inline else => |payload, k| {
                const P = @TypeOf(payload);
                const names = comptime meta.fieldNames(P);
                var w: [names.len + 1]u32 = undefined;
                var f: Flags = leaf(kind);
                var layer: u32 = 0;
                inline for (names, 1..) |name, i| {
                    const v = @field(payload, name);
                    w[i] = @as([1]u32, @bitCast(v))[0];
                    if (@TypeOf(v) == Term or @TypeOf(v) == Arg) {
                        const part = if (@TypeOf(v) == Arg) v.term() else v;
                        f = f.join(self.flags(part));
                        layer = @max(layer, @backingInt(part) & layer_bits);
                    }
                    if (@TypeOf(v) == Def) layer = @max(layer, @as(u32, self.global.layerOfDef(v)) << layer_shift);
                }
                // Every binder kind counts its regions in a field of this name.
                if (@hasField(P, "regions")) f.outer -|= 1;
                w[0] = head(k, f, w.len);
                return self.store(f, layer, &w);
            },
        }
    }

    /// The number of an inference variable, which is its last word.
    pub inline fn variable(self: Types, t: Term) ?u32 {
        const w = self.words(t);
        return switch (tagOf(w[0])) {
            .infer, .re_infer, .ct_infer => w[w.len - 1],
            else => null,
        };
    }

    /// The words of `t` that name terms, a bit for each. A list has as many as it is long.
    pub inline fn parts(kind: Tag) u8 {
        return layouts[@backingInt(kind)].terms;
    }

    pub inline fn binds(kind: Tag) bool {
        return layouts[@backingInt(kind)].binds;
    }

    /// The term with these words, whose parts another term of the same kind had otherwise.
    pub fn remade(self: Types, w: []u32) Error!Term {
        const kind = tagOf(w[0]);
        const layout = &layouts[@backingInt(kind)];
        var f = layout.own;
        var layer: u32 = 0;
        var left = layout.terms;
        while (left != 0) : (left &= left - 1) {
            const part = w[@ctz(left)] & id_bits;
            f = f.join(self.flags(@fromBackingInt(part)));
            layer = @max(layer, part & layer_bits);
        }
        left = layout.defs;
        while (left != 0) : (left &= left - 1)
            layer = @max(layer, @as(u32, self.global.layerOfDef(@bitCast(w[@ctz(left)]))) << layer_shift);
        if (layout.binds) f.outer -|= 1;
        w[0] = head(kind, f, w.len);
        return self.store(f, layer, w);
    }

    fn store(self: Types, f: Flags, layer: u32, w: []const u32) Error!Term {
        if (!f.has_infer) return @fromBackingInt(try self.global.intern(layer, w));
        const id = self.local.?.intern(w) catch |err| return refusal(err);
        return @fromBackingInt(id | layer_bits);
    }

    fn leaf(kind: Kind) Flags {
        return switch (kind) {
            .infer, .ct_infer => .{ .has_infer = true },
            .param, .ct_param => .{ .has_param = true },
            .re_infer => .{ .has_region = true, .has_infer = true },
            .re_param => .{ .has_param = true, .has_region = true },
            .alias => .{ .has_alias = true },
            .placeholder => .{ .has_placeholder = true },
            .re_placeholder => .{ .has_placeholder = true, .has_region = true },
            .re_static => .{ .has_region = true },
            .re_erased, .closure, .coroutine, .coroutine_closure => .{ .has_hidden = true },
            .re_bound => |b| .{ .has_region = true, .outer = @intCast(b.depth + 1) },
            .ct_unevaluated => .{ .has_unevaluated = true, .has_alias = true },
            .err => .{ .has_err = true },
            else => .{},
        };
    }
};

test "rust.types terms are unique, carry their facts and stay local with inference" {
    const t = std.testing;
    const global = try t.allocator.create(Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    const words = try t.allocator.create(Words);
    defer t.allocator.destroy(words);
    try words.init(t.allocator);
    defer words.deinit();
    const ts: Types = .{ .global = global, .local = words };

    try t.expectEqual(Prim.u8, ts.get(.prim(.u8)).prim);
    try t.expectEqual(Term.no_args, try ts.list(&.{}));
    try t.expectEqual(Term.unit, try ts.make(.{ .tuple = .{ .elems = .no_args } }));
    try t.expectEqual(Term.err, try ts.make(.{ .err = .{} }));
    try t.expectEqual(Term.re_static, try ts.make(.{ .re_static = .{} }));
    try t.expectEqual(Term.re_erased, try ts.make(.{ .re_erased = .{} }));

    const def: Def = try .init(@fromBackingInt(1), 5);
    const v = try ts.make(.{ .infer = .{ .kind = .int, .id = 4 } });
    const adt = try ts.make(.{ .adt = .{ .def = def, .args = try ts.list(&.{.of(.ty, v)}) } });
    try t.expect(adt.isLocal() and ts.flags(adt).has_infer);
    try t.expectEqual(v, ts.items(ts.field(adt, .adt, .args))[0].term());

    const bound = try ts.make(.{ .re_bound = .{ .depth = 0, .index = 0 } });
    const ref = try ts.make(.{ .ref = .{ .region = bound, .ty = .prim(.str), .mutability = .not } });
    try t.expectEqual(1, ts.flags(ref).outer);
    const sig = try ts.make(.{ .sig = .{
        .tys = try ts.list(&.{ .of(.ty, ref), .of(.ty, .unit) }),
        .flags = .{},
        .abi = .empty,
    } });
    const ptr = try ts.make(.{ .fn_ptr = .{ .regions = 1, .sig = sig } });
    try t.expectEqual(0, ts.flags(ptr).outer);
    try t.expect(!ptr.isLocal());
    var long: [100]Arg = @splat(.of(.ty, ptr));
    try t.expectEqualSlices(Arg, &long, ts.items(try ts.list(&long)));

    // A term made from its words again is the same one, whatever its parts and names are.
    @setEvalBranchQuota(100_000);
    for ([_]Term{ ptr, ref, adt, try ts.make(.{ .param = .{ .index = 0, .name = .empty } }) }) |part| {
        inline for (comptime meta.fieldNames(Kind)) |name| {
            const P = @FieldType(Kind, name);
            if (@typeInfo(P) != .@"struct") continue;
            var payload: P = std.mem.zeroes(P);
            inline for (comptime meta.fieldNames(P)) |field| {
                const F = @FieldType(P, field);
                if (F == Term) @field(payload, field) = part;
                if (F == Arg) @field(payload, field) = .of(.ty, part);
                if (F == Def) @field(payload, field) = def;
            }
            const made = try ts.make(@unionInit(Kind, name, payload));
            // Its number says the same as its words.
            const f: Flags = .of(ts.words(made)[0]);
            try t.expectEqual(f, ts.flags(made));
            try t.expectEqual(f.has_infer, made.isLocal());
            if (f.has_region or f.has_hidden or f.has_alias) {
                try t.expect(@backingInt(made) >= @backingInt(Term.re_static));
            }
            var copy: [8]u32 = undefined;
            const w = ts.words(made);
            @memcpy(copy[0..w.len], w);
            if (Types.parts(ts.tag(made)) != 0) try t.expectEqual(made, try ts.remade(copy[0..w.len]));
        }
    }
}

test "rust.types a layer without numbers left says so and keeps what it has" {
    const t = std.testing;
    const global = try t.allocator.create(Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    const ts: Types = .{ .global = global };
    const old = try ts.make(.{ .slice = .{ .elem = .bool } });
    // The first chunk beyond the last number. New shards need one each.
    global.words.next_chunk.raw = Shared.max_chunks;
    var full: usize = 0;
    for (0..200) |i| {
        if (ts.make(.{ .param = .{ .index = @intCast(i), .name = .empty } })) |x| {
            try t.expectEqual(i, ts.field(x, .param, .index));
        } else |err| {
            try t.expectEqual(error.GapTermSpace, err);
            full += 1;
        }
    }
    try t.expect(full > 100);
    try t.expectEqual(old, try ts.make(.{ .slice = .{ .elem = .bool } }));
    try t.expectEqual(Term.bool, ts.field(old, .slice, .elem));
}
