//! Types, regions, constants, lists, signatures and predicates share one
//! interned id space. Equal ids mean equal terms.
//!
//! A term that mentions an inference variable lives in the interner of the
//! body that made it and has the `local` bit. Every other term is global.
//!
//! Programs over one library share the interner of its terms, and those of one
//! process can share another for the crates they depend on. `Home` says where a
//! term lives. The content alone decides, so a term still has one id.
const std = @import("std");
const ids = @import("../ids.zig");
const Interner = @import("../intern.zig").Interner;
const A = std.mem.Allocator;
const Def = ids.Def;

pub const local_bit: u32 = 1 << 29;
/// Set above the library.
pub const own_bit: u32 = 1 << 28;
/// Set too where no other program shares the term.
const root_bit: u32 = 1 << 27;
/// Where a term lives: where the last of its parts does.
pub const Home = enum(u2) {
    /// Library is 0 and a join of two homes is their bits together.
    library = 0,
    /// It names crates that have the same number in every program that shares `Global.deps`.
    deps = 2,
    own = 3,

    const bits = own_bit | root_bit;
    pub fn of(t: Term) Home {
        return @fromBackingInt(@as(u2, @intCast((@backingInt(t) & bits) >> 27)));
    }
};
pub const Prim = @import("../names/defs.zig").Prim;

/// A term. The aliases below say which kinds a field holds; `Arg` carries the sort at run time.
pub const Term = enum(u32) {
    _,
    pub fn isLocal(self: Term) bool {
        return @backingInt(self) & local_bit != 0;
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

pub const SigFlags = packed struct(u32) { is_unsafe: bool = false, variadic: bool = false, _: u30 = 0 };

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
    tuple: struct { elems: List },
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
    pattern: struct { ty: Ty, kind: PatternKind, start: Const = .no_args, end: Const = .no_args, alternatives: List = .no_args },
    /// The layout of `ty`, and the impls of the named impl `witness`.
    via: struct { ty: Ty, witness: Def },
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
    /// An evaluated integer, bool or char, two's complement in 128 bits.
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
    /// `Self` is left out of `args`.
    exists_trait: struct { trait: Def, args: List },
    exists_projection: struct { def: Def, args: List, term: Arg },
    exists_auto: struct { trait: Def },
};

pub const Tag = std.meta.Tag(Kind);

/// Facts of the whole term, stored in its first word.
pub fn isRegion(tag: Tag) bool {
    return switch (tag) {
        .re_static, .re_erased, .re_param, .re_bound, .re_infer, .re_placeholder => true,
        else => false,
    };
}

pub const Flags = packed struct(u32) {
    tag: u8 = 0,
    has_infer: bool = false,
    has_param: bool = false,
    has_alias: bool = false,
    has_region: bool = false, // anything but `re_erased`
    has_placeholder: bool = false,
    has_err: bool = false,
    has_unevaluated: bool = false,
    has_via: bool = false,
    /// A lifetime that comparing two terms cannot see: erased, or inside a closure.
    has_hidden: bool = false,
    /// One more than the largest depth that escapes the term.
    outer: u15 = 0,

    fn join(a: Flags, b: Flags) Flags {
        const facts = 0x1ff00;
        var out: Flags = @bitCast(@as(u32, @bitCast(a)) | (@as(u32, @bitCast(b)) & facts));
        out.outer = @max(a.outer, b.outer);
        return out;
    }
};

const first_other = std.meta.fieldNames(Prim).len;
/// The primitive type `t` is, from its number alone.
pub fn primOf(t: Term) ?Prim {
    return if (@backingInt(t) < first_other) @fromBackingInt(@intCast(@backingInt(t))) else null;
}

const known: []const []const u32 = blk: {
    var out: [first_other + 5][]const u32 = undefined;
    for (0..first_other) |i| out[i] = &.{ head(.prim, .{}), i };
    out[first_other] = &.{ head(.tuple, .{}), first_other + 2 };
    out[first_other + 1] = &.{head(.err, .{ .has_err = true })};
    out[first_other + 2] = &.{head(.list, .{})};
    out[first_other + 3] = &.{head(.re_static, .{ .has_region = true })};
    out[first_other + 4] = &.{head(.re_erased, .{ .has_hidden = true })};
    const final = out;
    break :blk &final;
};

fn head(tag: Tag, flags: Flags) u32 {
    var f = flags;
    f.tag = @backingInt(tag);
    return @bitCast(f);
}

pub const Shared = Interner(u32, known, .shared);

pub const Global = struct {
    /// Points into this value. Whoever maps an image sets it.
    pub const unsaved = .{ "library", "deps", "roots" };

    words: Shared,
    /// The interner of terms that only name the library: the one of `base`, or `words`.
    library: *Shared,
    /// Null where every crate above the library is the program's own.
    deps: ?*Shared = null,
    /// Crates from this number on are above the library.
    crates: u32,
    /// The program's own ones among them. The rest is the same in all programs that share `deps`.
    roots: Numbers = .full,

    pub const Numbers = std.StaticBitSet(1 << @bitSizeOf(@FieldType(Def, "crate")));

    pub fn init(self: *Global, a: A) A.Error!void {
        try self.words.init(a);
        self.library = &self.words;
        self.deps = null;
        self.roots = .full;
        self.crates = std.math.maxInt(u32);
    }

    /// For a program on the first `crates` crates, which are those of `base`. `base` outlives it.
    pub fn initAbove(self: *Global, a: A, base: *Global, crates: u32) A.Error!void {
        std.debug.assert(base.library == &base.words);
        try self.init(a);
        self.library = base.library;
        self.crates = crates;
    }

    pub fn deinit(self: *Global) void {
        self.words.deinit();
    }

    pub fn allocator(self: *const Global) A {
        return self.words.allocator();
    }

    inline fn get(self: *const Global, id: u32) []const u32 {
        if (id & own_bit == 0) return self.library.get(id);
        // The library was handed a term of a program above it.
        std.debug.assert(self.library != &self.words);
        return (if (id & root_bit != 0) &self.words else self.deps.?).get(id & ~Home.bits);
    }

    fn intern(self: *Global, at: u32, w: []const u32) A.Error!u32 {
        const id = try (switch (at) {
            0 => self.library,
            own_bit => self.deps.?,
            else => &self.words,
        }).intern(w);
        if (id >= root_bit) return error.OutOfMemory;
        return id | at;
    }

    fn bitsOf(self: *const Global, d: Def) u32 {
        if (d == Def.none or d.crate < self.crates) return 0;
        return if (self.roots.isSet(d.crate)) Home.bits else own_bit;
    }

    /// The home of a term that names `d` alone.
    pub fn home(self: *const Global, d: Def) Home {
        return @fromBackingInt(@as(u2, @intCast(self.bitsOf(d) >> 27)));
    }
};
const Words = Interner(u32, &.{}, .single);

/// The view a pass holds. Copy it freely; it is two pointers.
pub const Types = struct {
    global: *Global,
    /// Present while a body is inferred. One thread owns it.
    local: ?*Words = null,

    pub const Local = Words;

    pub fn allocator(self: Types) A {
        return self.global.allocator();
    }

    inline fn words(self: Types, t: Term) []const u32 {
        const id = @backingInt(t);
        return if (id & local_bit != 0) self.local.?.get(id & ~local_bit) else self.global.get(id);
    }

    pub fn flags(self: Types, t: Term) Flags {
        return @bitCast(self.words(t)[0]);
    }

    /// The type whose bits a value has. A pattern only says which of them occur, and that is in the layout.
    pub fn bare(self: Types, t: Term) Term {
        var at = t;
        while (self.tag(at) == .pattern) at = self.get(at).pattern.ty;
        return at;
    }
    pub fn tag(self: Types, t: Term) Tag {
        return @fromBackingInt(self.flags(t).tag);
    }

    pub fn get(self: Types, t: Term) Kind {
        const w = self.words(t);
        switch (@as(Tag, @fromBackingInt(@as(Flags, @bitCast(w[0])).tag))) {
            .list => return .{ .list = @ptrCast(w[1..]) },
            inline else => |k| {
                const P = @FieldType(Kind, @tagName(k));
                if (P == Prim) return @unionInit(Kind, @tagName(k), @fromBackingInt(w[1]));
                const names = comptime std.meta.fieldNames(P);
                const fields = w[1..][0..names.len];
                var out: P = undefined;
                inline for (names, fields) |name, v| @field(out, name) = @bitCast(@as([1]u32, .{v}));
                return @unionInit(Kind, @tagName(k), out);
            },
        }
    }

    pub fn items(self: Types, l: List) []const Arg {
        const w = self.words(l);
        std.debug.assert(@as(Flags, @bitCast(w[0])).tag == @backingInt(Tag.list));
        return @ptrCast(w[1..]);
    }

    pub fn list(self: Types, args: []const Arg) A.Error!List {
        var f: Flags = .{};
        var home: u32 = 0;
        for (args) |arg| {
            f = f.join(self.flags(arg.term()));
            home |= @backingInt(arg.term()) & Home.bits;
        }
        var buf: [33]u32 = undefined;
        if (args.len < buf.len) {
            buf[0] = head(.list, f);
            @memcpy(buf[1..][0..args.len], @as([]const u32, @ptrCast(args)));
            return self.store(f, home, buf[0 .. args.len + 1]);
        }
        const long = try self.allocator().alloc(u32, args.len + 1);
        defer self.allocator().free(long);
        long[0] = head(.list, f);
        @memcpy(long[1..], @as([]const u32, @ptrCast(args)));
        return self.store(f, home, long);
    }

    pub fn make(self: Types, kind: Kind) A.Error!Term {
        switch (kind) {
            .list => |args| return self.list(args),
            .prim => |p| return .prim(p),
            inline else => |payload, k| {
                const P = @TypeOf(payload);
                const names = comptime std.meta.fieldNames(P);
                var w: [names.len + 1]u32 = undefined;
                var f: Flags = leaf(kind);
                var home: u32 = 0;
                inline for (names, 1..) |name, i| {
                    const v = @field(payload, name);
                    w[i] = @as([1]u32, @bitCast(v))[0];
                    if (@TypeOf(v) == Term or @TypeOf(v) == Arg) {
                        const part = if (@TypeOf(v) == Arg) v.term() else v;
                        f = f.join(self.flags(part));
                        home |= @backingInt(part) & Home.bits;
                    }
                    if (@TypeOf(v) == Def) home |= self.global.bitsOf(v);
                }
                // Every binder kind counts its regions in a field of this name.
                if (@hasField(P, "regions")) f.outer -|= 1;
                w[0] = head(k, f);
                return self.store(f, home, &w);
            },
        }
    }

    fn store(self: Types, f: Flags, home: u32, w: []const u32) A.Error!Term {
        if (!f.has_infer) return @fromBackingInt(try self.global.intern(home, w));
        const id = try self.local.?.intern(w);
        if (id >= local_bit) return error.OutOfMemory;
        return @fromBackingInt(id | local_bit);
    }

    fn leaf(kind: Kind) Flags {
        return switch (kind) {
            .infer, .ct_infer => .{ .has_infer = true },
            .param, .ct_param => .{ .has_param = true },
            .re_infer => .{ .has_region = true, .has_infer = true },
            .re_param => .{ .has_param = true, .has_region = true },
            .alias => .{ .has_alias = true },
            .via => .{ .has_via = true },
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
    try t.expectEqual(v, ts.items(ts.get(adt).adt.args)[0].term());

    const bound = try ts.make(.{ .re_bound = .{ .depth = 0, .index = 0 } });
    const ref = try ts.make(.{ .ref = .{ .region = bound, .ty = .prim(.str), .mutability = .not } });
    try t.expectEqual(1, ts.flags(ref).outer);
    const sig = try ts.make(.{ .sig = .{ .tys = try ts.list(&.{ .of(.ty, ref), .of(.ty, .unit) }), .flags = .{}, .abi = .empty } });
    const ptr = try ts.make(.{ .fn_ptr = .{ .regions = 1, .sig = sig } });
    try t.expectEqual(0, ts.flags(ptr).outer);
    try t.expect(!ptr.isLocal());
    var long: [100]Arg = @splat(.of(.ty, ptr));
    try t.expectEqualSlices(Arg, &long, ts.items(try ts.list(&long)));
}
