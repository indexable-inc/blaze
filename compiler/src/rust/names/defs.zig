//! What name resolution produces for one crate. Later stages read only this
//! and the trees. Everything is immutable once the crate is resolved.
const std = @import("std");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const tokens = @import("../syntax/tokens.zig");
const Asleep = @import("../../store/asleep.zig").Asleep;
const Def = ids.Def;

/// One parsed buffer: a file, or the output of one macro call.
pub const Source = struct {
    pub const derived = .{"mate"};
    tokens: tokens.Tokens,
    /// By token: the other delimiter of a pair.
    mate: []const u32,
    tree: tree.Tree,
    /// What was read. An expansion that nobody printed has none.
    src: []const u8,
    /// For a file its path; for an expansion the call it replaces.
    from: From,

    pub const From = union(enum) { file: []const u8, call: Place };

    pub fn derive(s: *Source) void {
        // They were matched before.
        @import("tt.zig").match(s.tokens.tags, @constCast(s.mate)) catch unreachable;
    }
};

/// A node anywhere in the crate.
pub const Place = struct {
    buffer: ids.Buffer,
    node: tree.Index,
};

/// Where something is written: a node, and the token to point at.
pub const Origin = struct { place: Place, token: tree.Token };

pub const Kind = enum(u8) {
    module,
    struct_,
    union_,
    enum_,
    variant,
    /// The value side of a unit or tuple struct or variant; its parent is the type.
    constructor,
    trait,
    trait_alias,
    type_alias,
    foreign_type,
    impl,
    fn_,
    const_,
    static,
    assoc_type,
    assoc_fn,
    assoc_const,
    field,
    param_type,
    param_const,
    param_lifetime,
    closure,
    /// A const block, array length, discriminant or constant argument.
    anon_const,
    opaque_type,
    /// `impl Trait` in argument position.
    param_impl,
    use,
    extern_crate,
    foreign_mod,
    global_asm,
    macro,
};

pub const Visibility = union(enum) {
    public,
    /// Visible inside this module and its descendants.
    restricted: Def,
};

pub const ConstContext = union(enum) {
    argument,
    array_length,
    condition,
    inline_body,
    parameter: Def,
};

/// One row per definition, in source order; a parent comes before its children.
pub const Row = struct {
    const_context: ConstContext = .argument,
    kind: Kind,
    parent: Def,
    name: ids.Symbol,
    place: Place,
    vis: Visibility,
};

pub const Namespace = enum(u2) { types, values, macros };

/// What a path or identifier means.
pub const Res = union(enum) {
    def: Def,
    arbitrary_int: struct { signed: bool, bits: u7 },
    prim: Prim,
    /// `Self` in a trait, or in an impl.
    self_type: Def,
    /// The explicit type in <T>::member. All segments await type checking.
    qualified: Place,
    /// `Self(..)` or `Self { .. }` as a value.
    self_constructor: Def,
    /// The `pat_bind`, `param_self` or closure parameter that introduced the name.
    /// All alternatives of an or-pattern name the first one.
    local: Place,
    /// `'static`, `'_` or an elided lifetime.
    static_lifetime,
    inferred_lifetime,
    /// A `for<'a>` or late-bound parameter; `depth` counts binders outwards.
    bound_lifetime: struct { depth: u32, index: u32 },
    /// A loop or block label.
    label: Place,
    tool,
    /// Reported.
    err,
};

/// A path resolves as far as modules, enums and traits reach. Bodies resolve the
/// remaining segments, such as `T::Item` and `Vec::new`, from types.
pub const Partial = struct { res: Res, unresolved: u32 = 0 };

/// The ones of `nodes` that no `cfg` removes.
pub fn active(a: std.mem.Allocator, names: anytype, buffer: ids.Buffer, nodes: []const tree.Index) std.mem.Allocator.Error![]const tree.Index {
    if (comptime !@hasDecl(std.meta.Child(@TypeOf(names)), "active")) return nodes;
    for (nodes, 0..) |n, i| {
        if (names.active(.{ .buffer = buffer, .node = n })) continue;
        var kept: std.ArrayList(tree.Index) = .empty;
        try kept.appendSlice(a, nodes[0..i]);
        for (nodes[i + 1 ..]) |x| if (names.active(.{ .buffer = buffer, .node = x })) try kept.append(a, x);
        return kept.items;
    }
    return nodes;
}

pub fn integerName(word: []const u8) ?Res {
    if (word.len < 2 or word.len > 4 or (word[0] != 'u' and word[0] != 'i') or word[1] == '0') return null;
    var bits: u16 = 0;
    for (word[1..]) |ch| {
        if (!std.ascii.isDigit(ch)) return null;
        bits = bits * 10 + (ch - '0');
    }
    if (bits >= 128 or bits == 8 or bits == 16 or bits == 32 or bits == 64) return null;
    return .{ .arbitrary_int = .{ .signed = word[0] == 'i', .bits = @intCast(bits) } };
}

pub const Fault = struct { place: Place, token: tree.Token, code: Code, text: []const u8 };
pub const Code = enum {
    syntax,
    unresolved_import,
    unresolved_path,
    unresolved_macro,
    no_rule_matched,
    ambiguous,
    private,
    duplicate,
    missing_file,
    recursion_limit,
    invalid_attribute,
    compile_error,
    /// Syntax that this edition has only behind a feature. `text` names the feature.
    feature_gate,
    /// Valid Rust that blaze does not handle yet. `text` names the construct.
    gap,

    pub fn state(code: Code) @import("../state.zig").State {
        return switch (code) {
            .gap => .gap,
            .syntax, .unresolved_import, .unresolved_path, .unresolved_macro, .no_rule_matched, .ambiguous, .private, .duplicate, .missing_file, .recursion_limit, .invalid_attribute, .compile_error, .feature_gate => .wrong,
        };
    }
};

/// The interface of `names.Crate`. `names/` implements it:
///
///   row(def) Row
///   children(def) []const Def                      source order
///   buffer(id) *const Source
///   expansion(place) ?ids.Buffer                   output of a macro call or derive
///   path(place) ?Partial                           for every `path`, `use_tree` leaf, `pat_bind`, label, lifetime
///   traitsInScope(place) []const Def               for method lookup in the body at `place`
///   attrs(def) []const Place                       after cfg and cfg_attr
///   lookup(module, Namespace, Symbol) ?Res         public view, through re-exports
///   langItems() , diagnosticItems()                []const struct { name: Symbol, def: Def }
///   faults() []const Fault
pub const interface = {};

// A single identifier parses as a type even when it names a const parameter.
pub fn constPath(c: anytype, owner: Def, p: Place) ?tree.Index {
    const t = c.ast(p.buffer);
    if (p.node == .none or t.tag(p.node) != .ty_path) return null;
    const i = t.as(.ty_path, p.node).path;
    if (i == .none or t.tag(i) != .path) return null;
    const path = t.as(.path, i);
    if (path.qself != .none or path.global != .no or path.segments.len != 1) return null;
    const name = c.symbol(p, t.token(t.list(path.segments)[0]));
    if (c.candidate(owner, name, .types) != null) return null;
    const value = c.candidate(owner, name, .values) orelse return null;
    if (value != .def) return null;
    const kind = c.row(value.def).kind;
    return if (kind == .param_const or kind == .const_ or kind == .assoc_const) i else null;
}

// Body paths need not have been lowered when the anonymous constant is
// queried. Match explicit arguments to their parameters once, in order.
pub fn constArguments(c: anytype, p: Place, seg: tree.Index, target: Def) void {
    const t = c.ast(p.buffer);
    const list = t.as(.segment, seg).args;
    if (list == .none or t.tag(list) != .angle_args) return;
    const args = t.list(t.as(.angle_args, list).args);
    for (args) |a| {
        if (t.tag(a) == .arg_const) break;
    } else return;
    const h = c.home(target);
    const at = h.row(target).place;
    const decl = h.ast(at.buffer);
    const generics = switch (decl.get(at.node)) {
        inline .item_fn, .item_struct, .item_enum, .item_union, .item_type, .item_trait, .item_trait_alias, .item_const => |x| x.generics,
        else => return,
    };
    if (generics == .none or decl.tag(generics) != .generics) return;
    var next: usize = 0;
    for (decl.list(decl.as(.generics, generics).params)) |param| {
        if (next == args.len) return;
        if (!h.active(.{ .buffer = at.buffer, .node = param })) continue;
        const arg = args[next];
        if (decl.tag(param) == .param_lifetime and t.tag(arg) != .lifetime) continue;
        next += 1;
        if (decl.tag(param) != .param_const or t.tag(arg) != .arg_const) continue;
        const name = h.symbol(at, decl.as(.param_const, param).name);
        const param_def = h.params.get(.{ .owner = target, .name = name }) orelse continue;
        const value = t.as(.arg_const, arg).value;
        const d = c.owners.get(.{ .buffer = p.buffer, .node = value }) orelse continue;
        if (c.row(d).kind == .anon_const) c.rows.items(.const_context)[d.index] = .{ .parameter = param_def };
    }
}

// Files and expansions already number their nodes densely. Keep the large
// path answers only for nodes with a resolution. Pages never move on growth.
pub const Places = struct {
    const A = std.mem.Allocator;
    const Slot = struct { owner: Def = Def.none, result: u32 = 0 };
    const page_size = 512;
    buffers: std.ArrayList(Asleep([]Slot)) = .empty,
    pages: std.ArrayList(Asleep(*[page_size]Partial)) = .empty,
    count: u32 = 0,

    pub fn addBuffer(self: *Places, a: A, n: usize) !void {
        const rows = try a.alloc(Slot, n);
        @memset(rows, .{});
        try self.buffers.append(a, .{ .value = rows });
    }

    fn slot(self: *const Places, p: Place) ?*Slot {
        const i = @backingInt(p.buffer);
        if (i >= self.buffers.items.len) return null;
        const rows = self.buffers.items[i].get();
        const j = @backingInt(p.node);
        return if (j < rows.len) &rows[j] else null;
    }

    fn ensure(self: *Places, a: A, p: Place, n: usize) !*Slot {
        if (self.slot(p)) |r| return r;
        // cfg_attr can materialize extra attribute paths after parsing.
        const j = @backingInt(p.node);
        if (j >= n) return error.InvalidPlace;
        const rows = &self.buffers.items[@backingInt(p.buffer)].value;
        const old = rows.len;
        rows.* = try a.realloc(rows.*, n);
        @memset(rows.*[old..], .{});
        return &rows.*[j];
    }

    pub fn get(self: *const Places, p: Place) ?Def {
        const d = (self.slot(p) orelse return null).owner;
        return if (d == Def.none) null else d;
    }

    pub fn put(self: *Places, a: A, p: Place, n: usize, d: Def) !void {
        (try self.ensure(a, p, n)).owner = d;
    }

    pub fn forget(self: *Places, p: Place) void {
        if (self.slot(p)) |cell| cell.owner = .none;
    }

    fn answer(self: *const Places, id: u32) *Partial {
        const i = id - 1;
        return &self.pages.items[i / page_size].get()[i % page_size];
    }

    pub fn path(self: *const Places, p: Place) ?Partial {
        const id = (self.slot(p) orelse return null).result;
        return if (id == 0) null else self.answer(id).*;
    }

    pub fn record(self: *Places, a: A, p: Place, n: usize, r: Partial) !?Partial {
        const cell = try self.ensure(a, p, n);
        const old = if (cell.result != 0) self.answer(cell.result).* else null;
        if (cell.result == 0) {
            if (self.count == std.math.maxInt(u32)) return error.TooManyResolutions;
            if (self.count % page_size == 0) try self.pages.append(a, .{ .value = try a.create([page_size]Partial) });
            self.count += 1;
            cell.result = self.count;
        }
        self.answer(cell.result).* = r;
        return old;
    }
};

// Every visited node checks this set, but most buffers have no disabled nodes.
pub const Inactive = struct {
    const A = std.mem.Allocator;
    buffers: std.ArrayList(std.ArrayList(u64)) = .empty,

    pub const empty: Inactive = .{};

    pub fn contains(self: *const Inactive, p: Place) bool {
        const i = @backingInt(p.buffer);
        if (i >= self.buffers.items.len) return false;
        const words = self.buffers.items[i].items;
        const node = @backingInt(p.node);
        return node / 64 < words.len and words[node / 64] & (@as(u64, 1) << @truncate(node)) != 0;
    }

    pub fn put(self: *Inactive, a: A, p: Place, _: void) A.Error!void {
        const i: usize = @backingInt(p.buffer);
        const old = self.buffers.items.len;
        if (i >= old) {
            try self.buffers.resize(a, i + 1);
            @memset(self.buffers.items[old..], .empty);
        }
        const words = &self.buffers.items[i];
        const node = @backingInt(p.node);
        const n = words.items.len;
        if (node / 64 >= n) {
            try words.resize(a, node / 64 + 1);
            @memset(words.items[n..], 0);
        }
        words.items[node / 64] |= @as(u64, 1) << @truncate(node);
    }
};

test "rust.names disabled nodes stay local to their buffer across word growth" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var set: Inactive = .empty;
    for ([_]u32{ 63, 128, 64, 0, 128 }) |n| {
        try set.put(arena.allocator(), .{ .buffer = @fromBackingInt(3), .node = @fromBackingInt(n) }, {});
    }
    for (0..5) |b| {
        for (0..130) |n| try std.testing.expectEqual(b == 3 and (n == 63 or n == 128 or n == 64 or n == 0), set.contains(.{ .buffer = @fromBackingInt(@as(u32, @intCast(b))), .node = @fromBackingInt(@as(u32, @intCast(n))) }));
    }
}

pub const Prim = enum(u32) { bool, char, str, never, i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize, f16, f32, f64, f128 };

/// The width that ends an integer literal, as in `5u7`.
pub fn suffix(raw: []const u8, end: *usize) ?@FieldType(Res, "arbitrary_int") {
    const start = raw.len -| 4;
    for (raw[start..], start..) |ch, i| {
        if (ch != 'u' and ch != 'i') continue;
        const res = integerName(raw[i..]) orelse return null;
        end.* = i;
        return res.arbitrary_int;
    }
    return null;
}
