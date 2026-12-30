//! What name resolution produces for one crate. Later stages read only this
//! and the trees. Everything is immutable once the crate is resolved.
const std = @import("std");
const ids = @import("../ids.zig");
const Sparse = @import("../../store/sparse.zig").Sparse;
const tree = @import("../syntax/tree.zig");
const tokens = @import("../syntax/tokens.zig");
const Def = ids.Def;
const Map = @import("../map.zig").Map;
const ArrayList = std.ArrayList;
const assert = std.debug.assert;
const math = std.math;
const Allocator = std.mem.Allocator;
const meta = std.meta;

/// One parsed buffer: a file, or the output of one macro call.
pub const Source = struct {
    tokens: tokens.Tokens,
    tree: tree.Tree,
    /// For a file its path; for an expansion the call it replaces.
    from: union(enum) { file: []const u8, call: Place },
};

/// Bare queries in an inline loop resolve only the argument in lexical scope.
pub const Reflection = struct {
    kind: enum { variants, fields },
    args: tree.Index,
    from_value: bool = false,

    pub fn domain(src: *const Source, symbols: *const @import("../symbols.zig").Symbols, iter: tree.Index) ?Reflection {
        const t = &src.tree;
        if (t.tag(iter) != .expr_call) return null;
        const call = t.as(.expr_call, iter);
        if (t.tag(call.callee) != .expr_path) return null;
        const path = t.as(.expr_path, call.callee).path;
        if (t.tag(path) != .path) return null;
        const p = t.as(.path, path);
        if (p.global != .no or p.qself != .none or p.segments.len != 1) return null;
        const seg = t.list(p.segments)[0];
        const tok = @backingInt(t.token(seg));
        if (!@import("../edition.zig").enabled(.reflection, src.tokens.editionAt(tok))) return null;
        const args = t.as(.segment, seg).args;
        const word = symbols.get(src.tokens.text.at(tok));
        if (call.args.len == 1 and
            args == .none and
            src.tokens.editionAt(tok).isBlaze() and
            std.mem.eql(u8, word, "fields_of"))
        {
            const value = t.list(call.args)[0];
            if (t.tag(value) == .expr_mode or t.tag(value) == .expr_attrs) return null;
            return .{ .kind = .fields, .args = value, .from_value = true };
        }
        if (call.args.len != 0 or args == .none or t.tag(args) != .angle_args) return null;
        return .{ .kind = meta.stringToEnum(@FieldType(Reflection, "kind"), word) orelse return null, .args = args };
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
    /// `N` in the expression `[x; N]`.
    repeat_count,
    condition,
    inline_body,
    parameter: Def,
    /// Not a constant but a block with items: the closure, the constant or the item right around it.
    block: Def,
    record_default,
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
pub const Partial = struct {
    res: Res,
    unresolved: u32 = 0,

    /// An answer recorded on the whole constant after expansion, shared by item and body lowering.
    pub fn constParameter(p: Partial, c: anytype) ?Def {
        if (p.res != .def or c.column(p.res.def, .kind) != .param_const) return null;
        assert(p.unresolved == 0);
        return p.res.def;
    }
};

/// The ones of `nodes` that no `cfg` removes.
pub fn active(
    a: Allocator,
    names: anytype,
    buffer: ids.Buffer,
    nodes: []const tree.Index,
) Allocator.Error![]const tree.Index {
    if (comptime !@hasDecl(meta.Child(@TypeOf(names)), "active")) return nodes;
    for (nodes, 0..) |n, i| {
        if (names.active(.{ .buffer = buffer, .node = n })) continue;
        var kept: ArrayList(tree.Index) = .empty;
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

pub const Fault = struct {
    place: Place,
    token: tree.Token,
    code: Code,
    text: []const u8,
    /// The name has several candidates: `text` is a sentence that lists them.
    choices: ?enum { type_name, value, prefix, macro } = null,
    /// The item that had the name first, where this one has it again.
    first: ?Def = null,
    /// The name itself when there are `choices`, for whoever looks for repairs.
    word: []const u8 = "",
};
pub const Code = enum {
    syntax,
    unresolved_import,
    unresolved_path,
    /// The same, in a module that another crate marks unstable: another version of that crate may have the name. `text`
    /// is the whole path.
    unresolved_unstable,
    /// The name is a parameter, or `Self`, of an item around this one.
    outer_parameter,
    /// The label is outside the closure or block that would jump to it.
    outer_label,
    /// The name is a local of a function around this item.
    outer_local,
    /// A constant names a local, which has a value only when the program runs.
    constant_local,
    /// A binding has the name of a static, a constant or a constructor, which the pattern would mean instead.
    shadowed,
    /// `pub(in path)` names something else than a module.
    no_module,
    /// `pub(in path)` names a module that is not around the item.
    unrelated_module,
    /// E0770: the type of a constant parameter names another parameter.
    dependent_parameter,
    /// E0128: a parameter's default names that parameter or a later one.
    later_parameter,
    /// A constant in a type computes with a generic parameter.
    generic_operation,
    /// The value of an enum's variant names a generic parameter.
    generic_discriminant,
    /// E0109: a module in a path has generic arguments.
    module_arguments,
    /// E0449: the item is as visible as the enum, the trait or the types that it belongs to.
    needless_visibility,
    /// E0130, E0561, E0642: a parameter of a function without a body has at most a name.
    parameter_pattern,
    /// E0783: `...` in a pattern, which editions before 2021 have.
    dotted_range,
    /// A parameter called `'static` or `'_`.
    lifetime_name,
    unresolved_macro,
    no_rule_matched,
    ambiguous,
    private,
    duplicate,
    missing_file,
    /// A file that this package may not name, or that changed. `text` says why.
    refused_file,
    recursion_limit,
    invalid_attribute,
    /// E0539: an attribute takes other arguments than these.
    malformed_attribute,
    /// E0565: an attribute has an argument where it takes none, or a literal for a name.
    attribute_arguments,
    /// E0805: an attribute takes one argument, not none and not several.
    attribute_count,
    /// E0538: an attribute gives an argument twice.
    attribute_twice,
    /// E0589: an attribute asks for an alignment that is no power of two, or too large.
    attribute_alignment,
    /// E0452: an attribute lists a lint after the reason.
    attribute_reason,
    /// E0542: an attribute does not say since when.
    attribute_since,
    /// E0546: an attribute does not name its feature.
    attribute_feature,
    compile_error,
    /// Syntax that this edition has only behind a feature. `text` names the feature.
    feature_gate,
    /// The crate asks for what its build script makes only with a system library that is not here. `text` names the
    /// library.
    missing_library,
    /// Valid Rust that blaze does not handle yet. `text` names the construct.
    gap,
    /// A required environment value is missing, possibly because the crate's script did not run.
    missing_env,

    pub fn state(code: Code) @import("../state.zig").State {
        return switch (code) {
            .gap, .missing_library, .missing_env => .gap,
            .syntax,
            .unresolved_import,
            .unresolved_path,
            .unresolved_unstable,
            .outer_parameter,
            .outer_label,
            .outer_local,
            .constant_local,
            .shadowed,
            .no_module,
            .unrelated_module,
            .dependent_parameter,
            .later_parameter,
            .generic_operation,
            .generic_discriminant,
            .module_arguments,
            .needless_visibility,
            .parameter_pattern,
            .dotted_range,
            .lifetime_name,
            .unresolved_macro,
            .no_rule_matched,
            .ambiguous,
            .private,
            .duplicate,
            .missing_file,
            .refused_file,
            .recursion_limit,
            .invalid_attribute,
            .malformed_attribute,
            .attribute_arguments,
            .attribute_count,
            .attribute_twice,
            .attribute_alignment,
            .attribute_reason,
            .attribute_since,
            .attribute_feature,
            .compile_error,
            .feature_gate,
            => .wrong,
        };
    }
};

/// The interface of `names.Crate`. `names/` implements it:
///
///   row(def) Row
///   children(def) []const Def                      source order
///   sources() []const Source
///   expansion(place) ?ids.Buffer                   output of a macro call or derive
///   path(place) ?Partial                           for every `path`, `use_tree` leaf, `pat_bind`, label, lifetime
///   traitsInScope(place) []const Def               for method lookup in the body at `place`
///   attrs(def) []const Place                       after cfg and cfg_attr
///   lookup(module, Namespace, Symbol) ?Res         public view, through re-exports
///   langItems() , diagnosticItems()                []const struct { name: Symbol, def: Def }
///   faults() []const Fault
pub const interface = {};

// A single identifier parses as a type even when it names a const parameter.
pub fn constPath(c: anytype, owner: Def, p: Place) Allocator.Error!?tree.Index {
    const t = c.ast(p.buffer);
    if (p.node == .none or t.tag(p.node) != .ty_path) return null;
    const i = t.as(.ty_path, p.node).path;
    if (i == .none or t.tag(i) != .path) return null;
    const path = t.as(.path, i);
    if (path.qself != .none or path.global != .no or path.segments.len != 1) return null;
    const name = c.symbol(p, t.token(t.list(path.segments)[0]));
    if (c.candidate(owner, name, .types) != null) return null;
    const value = c.candidate(owner, name, .values) orelse {
        if (c.options.edition != .blaze2027) return null;
        const module = c.scope(owner);
        if ((try c.candidates(module, name, .types, false, c.work)).len != 0) return null;
        for (try c.candidates(module, name, .values, false, c.work)) |hit| {
            if (c.column(hit.def, .kind) == .const_) return i;
        }
        return null;
    };
    if (value != .def) return null;
    const kind = c.column(value.def, .kind);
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
    const at = h.column(target, .place);
    const decl = h.ast(at.buffer);
    const generics = switch (decl.get(at.node)) {
        inline .item_fn,
        .item_struct,
        .item_enum,
        .item_union,
        .item_type,
        .item_trait,
        .item_trait_alias,
        .item_const,
        => |x| x.generics,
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
        if (c.column(d, .kind) == .anon_const) c.rows.items(.const_context)[d.index] = .{ .parameter = param_def };
    }
}

// Files and expansions already number their nodes densely, so a table by node serves the crate while it is made. Few
// nodes have a definition or an answer, so what stays has room for those only.
pub const Places = struct {
    const A = Allocator;
    const Slot = extern struct {
        owner: Def = Def.none,
        result: u32 = 0,

        const lane = 8;

        /// A bit for each slot that is not the default.
        inline fn used(slots: []const Slot) u8 {
            var all: [lane]Slot = @splat(.{});
            if (slots.len == lane) all = slots[0..lane].* else @memcpy(all[0..slots.len], slots);
            const empty: @Vector(lane, u64) = @splat(comptime @bitCast([2]u32{ @bitCast(Def.none), 0 }));
            const read: *align(@alignOf(Slot)) const [lane]u64 = @ptrCast(&all);
            return @bitCast(@as(@Vector(lane, u64), read.*) != empty);
        }
    };
    buffers: ArrayList([]Slot) = .empty,
    results: ArrayList(Partial) = .empty,
    settled: ?Settled = null,
    /// What came after `settle`: of the body that an edit put into a crate that was done.
    later: Map(Place, Later) = .empty,

    const Later = struct { owner: ?Def = null, result: ?Partial = null };

    const Settled = struct {
        /// The first group of each buffer, and the number of all.
        starts: []const u32,
        owners: Sparse(Def),
        results: Sparse(Small),
        /// What `Small` has no room for.
        large: []const Partial,

        inline fn at(s: *const Settled, p: Place) ?u32 {
            const i = @backingInt(p.buffer);
            if (i + 1 >= s.starts.len) return null;
            const node = @backingInt(p.node);
            return if (node / Sparse(Def).group < s.starts[i + 1] - s.starts[i])
                s.starts[i] * Sparse(Def).group + node
            else
                null;
        }
    };

    const Small = packed struct(u64) {
        kind: enum(u8) {
            def,
            prim,
            self_type,
            self_constructor,
            local,
            static_lifetime,
            inferred_lifetime,
            tool,
            err,
            large,
        },
        unresolved: u24,
        word: u32,

        /// Null: it has no room.
        fn of(buffer: ids.Buffer, r: Partial) ?Small {
            const unresolved = math.cast(u24, r.unresolved) orelse return null;
            return switch (r.res) {
                inline .def, .self_type, .self_constructor => |d, tag| .{
                    .kind = @field(@FieldType(Small, "kind"), @tagName(tag)),
                    .unresolved = unresolved,
                    .word = @bitCast(d),
                },
                .prim => |x| .{ .kind = .prim, .unresolved = unresolved, .word = @backingInt(x) },
                .local => |x| if (x.buffer == buffer)
                    .{ .kind = .local, .unresolved = unresolved, .word = @backingInt(x.node) }
                else
                    null,
                inline .static_lifetime, .inferred_lifetime, .tool, .err => |_, tag| .{
                    .kind = @field(@FieldType(Small, "kind"), @tagName(tag)),
                    .unresolved = unresolved,
                    .word = 0,
                },
                .arbitrary_int, .qualified, .bound_lifetime, .label => null,
            };
        }

        inline fn get(s: Small, buffer: ids.Buffer, large: []const Partial) Partial {
            return .{ .unresolved = s.unresolved, .res = switch (s.kind) {
                inline .def, .self_type, .self_constructor => |tag| @unionInit(Res, @tagName(tag), @bitCast(s.word)),
                .prim => .{ .prim = @fromBackingInt(s.word) },
                .local => .{ .local = .{ .buffer = buffer, .node = @fromBackingInt(s.word) } },
                inline .static_lifetime, .inferred_lifetime, .tool, .err => |tag| @unionInit(Res, @tagName(tag), {}),
                .large => return large[s.word],
            } };
        }
    };

    pub fn addBuffer(self: *Places, a: A, n: usize) !void {
        // An expansion in a body that an edit put in: `later` has its places.
        if (self.settled != null) return;
        const rows = try a.alloc(Slot, n);
        @memset(rows, .{});
        try self.buffers.append(a, rows);
    }

    fn slot(self: *const Places, p: Place) ?*Slot {
        const i = @backingInt(p.buffer);
        if (i >= self.buffers.items.len) return null;
        const rows = self.buffers.items[i];
        const j = @backingInt(p.node);
        return if (j < rows.len) &rows[j] else null;
    }

    fn ensure(self: *Places, a: A, p: Place, n: usize) !*Slot {
        assert(self.settled == null);
        if (self.slot(p)) |r| return r;
        // cfg_attr can materialize extra attribute paths after parsing.
        const j = @backingInt(p.node);
        if (j >= n) return error.InvalidPlace;
        const rows = &self.buffers.items[@backingInt(p.buffer)];
        const old = rows.len;
        rows.* = try a.realloc(rows.*, n);
        @memset(rows.*[old..], .{});
        return &rows.*[j];
    }

    pub fn get(self: *const Places, p: Place) ?Def {
        if (self.settled) |*s| {
            if (s.at(p)) |i| if (s.owners.get(i)) |d| return d;
            return if (self.later.count() == 0) null else (self.later.get(p) orelse return null).owner;
        }
        const d = (self.slot(p) orelse return null).owner;
        return if (d == Def.none) null else d;
    }

    pub fn put(self: *Places, a: A, p: Place, n: usize, d: Def) !void {
        if (self.settled != null) {
            if (self.get(p) == d) return;
            return self.add(a, p, "owner", d);
        }
        (try self.ensure(a, p, n)).owner = d;
    }

    pub fn forget(self: *Places, p: Place) void {
        assert(self.settled == null);
        if (self.slot(p)) |cell| cell.owner = .none;
    }

    pub fn path(self: *const Places, p: Place) ?Partial {
        if (self.settled) |*s| {
            if (s.at(p)) |i| if (s.results.get(i)) |x| return x.get(p.buffer, s.large);
            return if (self.later.count() == 0) null else (self.later.get(p) orelse return null).result;
        }
        const id = (self.slot(p) orelse return null).result;
        return if (id == 0) null else self.results.items[id - 1];
    }

    /// What was there when the crate was done stays. A walk of an edited function meets its signature again. What
    /// `Splice.next` does not match there, such as a block with items or a closure with an attribute, is a new
    /// definition at a settled place.
    fn add(self: *Places, a: A, p: Place, comptime what: []const u8, x: anytype) !void {
        if (self.settled.?.at(p)) |i| if (@field(self.settled.?, what ++ "s").get(i) != null) return error.NotSpliced;
        const e = try self.later.getOrPutValue(a, p, .{});
        @field(e.value_ptr, what) = x;
    }

    pub fn record(self: *Places, a: A, p: Place, n: usize, r: Partial) !?Partial {
        if (self.settled != null) {
            const old = self.path(p);
            if (old == null or !meta.eql(old.?, r)) try self.add(a, p, "result", r);
            return old;
        }
        const cell = try self.ensure(a, p, n);
        if (cell.result != 0) {
            const old = self.results.items[cell.result - 1];
            self.results.items[cell.result - 1] = r;
            return old;
        }
        if (self.results.items.len == math.maxInt(u32)) return error.TooManyResolutions;
        try self.results.append(a, r);
        cell.result = @intCast(self.results.items.len);
        return null;
    }

    /// Nothing changes any more. `a` holds all that is left.
    pub fn settle(self: *Places, a: A) !void {
        const starts = try a.alloc(u32, self.buffers.items.len + 1);
        var groups: usize = 0;
        var owners: usize = 0;
        for (self.buffers.items, starts[0 .. starts.len - 1]) |rows, *start| {
            start.* = @intCast(groups);
            groups += (rows.len + Sparse(Def).group - 1) / Sparse(Def).group;
            for (rows) |r| owners += @intFromBool(r.owner != Def.none);
        }
        const total = math.mul(u32, math.cast(u32, groups) orelse return error.TooManyNodes, Sparse(Def).group) catch
            return error.TooManyNodes;
        starts[starts.len - 1] = @intCast(groups);
        var defs: Sparse(Def).Builder = try .init(a, total, owners);
        var results: Sparse(Small).Builder = try .init(a, total, self.results.items.len);
        var rest: ArrayList(Partial) = .empty;
        for (self.buffers.items, starts[0 .. starts.len - 1], 0..) |rows, start, i| {
            const buffer: ids.Buffer = @fromBackingInt(@as(u32, @intCast(i)));
            var from: usize = 0;
            while (from < rows.len) : (from += Slot.lane) {
                const here = rows[from..@min(rows.len, from + Slot.lane)];
                // Most nodes have neither.
                var left = Slot.used(here);
                while (left != 0) : (left &= left - 1) {
                    const r = here[@ctz(left)];
                    const at: u32 = @intCast(start * Sparse(Def).group + from + @ctz(left));
                    if (r.owner != Def.none) defs.put(at, r.owner);
                    if (r.result == 0) continue;
                    const result = self.results.items[r.result - 1];
                    results.put(at, Small.of(buffer, result) orelse small: {
                        try rest.append(a, result);
                        break :small .{ .kind = .large, .unresolved = 0, .word = @intCast(rest.items.len - 1) };
                    });
                }
            }
        }
        self.* = .{ .settled = .{
            .starts = starts,
            .owners = defs.finish(),
            .results = results.finish(),
            .large = rest.items,
        } };
    }
};

test "rust.names settled places give what was recorded" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const n = 70;
    const of = struct {
        fn of(b: usize, node: usize) Place {
            return .{
                .buffer = @fromBackingInt(@as(u32, @intCast(b))),
                .node = @fromBackingInt(@as(u32, @intCast(node))),
            };
        }
    }.of;
    const d: Def = .{ .crate = 3, .index = 9 };
    const cases = [_]Partial{
        .{ .res = .{ .def = d }, .unresolved = 2 },
        .{ .res = .{ .arbitrary_int = .{ .signed = true, .bits = 7 } } },
        .{ .res = .{ .prim = .f128 }, .unresolved = 1 },
        .{ .res = .{ .self_type = d } },
        .{ .res = .{ .qualified = of(1, 5) } },
        .{ .res = .{ .self_constructor = d } },
        .{ .res = .{ .local = of(0, 5) } },
        .{ .res = .{ .local = of(2, 5) } },
        .{ .res = .static_lifetime },
        .{ .res = .inferred_lifetime },
        .{ .res = .{ .bound_lifetime = .{ .depth = 1, .index = 2 } } },
        .{ .res = .{ .label = of(2, 1) } },
        .{ .res = .tool },
        .{ .res = .err, .unresolved = math.maxInt(u32) },
    };
    var places: Places = .{};
    for ([_]usize{ n, 0, 3 }) |rows| try places.addBuffer(a, rows);
    for (cases, 0..) |r, i| {
        try t.expectEqual(null, try places.record(a, of(0, 5 * i), n, .{ .res = .err }));
        try t.expectEqual(Res.err, (try places.record(a, of(0, 5 * i), n, r)).?.res);
        try places.put(a, of(0, 3 * i), n, .{ .crate = 1, .index = @intCast(i) });
    }
    places.forget(of(0, 3));
    // A buffer can get more nodes.
    try places.put(a, of(1, 2), 40, d);
    for (0..2) |round| {
        for (0..4) |b| {
            for (0..n + 40) |i| {
                const p = of(b, i);
                const def: ?Def = if (b == 0 and i % 3 == 0 and i / 3 < cases.len and i != 3)
                    .{ .crate = 1, .index = @intCast(i / 3) }
                else if (b == 1 and i == 2)
                    d
                else
                    null;
                try t.expectEqual(def, places.get(p));
                try t.expectEqual(
                    @as(?Partial, if (b == 0 and i % 5 == 0 and i / 5 < cases.len) cases[i / 5] else null),
                    places.path(p),
                );
            }
        }
        if (round == 0) try places.settle(a);
    }
}

// Every visited node checks this set, but most buffers have no disabled nodes.
pub const Inactive = struct {
    const A = Allocator;
    buffers: ArrayList(ArrayList(u64)) = .empty,
    /// Of a finished crate that is not edited, in place of `buffers`. Few buffers have such a node.
    settled: ?struct { spans: Sparse(Span), words: []const u64 } = null,

    pub const empty: Inactive = .{};
    const Span = extern struct { start: u32, len: u32 };

    /// `a` holds all that is left. `more`: nodes can still be added, after an edit.
    pub fn settle(self: *Inactive, a: A, more: bool) A.Error!void {
        const from = self.buffers.items;
        if (more) {
            const lists = try a.alloc(ArrayList(u64), from.len);
            for (lists, from) |*to, x| to.* = .fromOwnedSlice(try a.dupe(u64, x.items));
            self.buffers = .fromOwnedSlice(lists);
            return;
        }
        var used: usize = 0;
        var n: usize = 0;
        for (from) |x| {
            used += @intFromBool(x.items.len != 0);
            n += x.items.len;
        }
        const words = try a.alloc(u64, n);
        var spans: Sparse(Span).Builder = try .init(a, from.len, used);
        var at: usize = 0;
        for (from, 0..) |x, i| {
            if (x.items.len != 0) {
                @memcpy(words[at..][0..x.items.len], x.items);
                // Nodes have 32 bits, and a word holds 64 of them.
                spans.put(@intCast(i), .{ .start = @intCast(at), .len = @intCast(x.items.len) });
                at += x.items.len;
            }
        }
        self.* = .{ .settled = .{ .spans = spans.finish(), .words = words } };
    }

    fn wordsOf(self: *const Inactive, buffer: ids.Buffer) []const u64 {
        const i = @backingInt(buffer);
        if (self.settled) |*s| {
            const span = s.spans.get(i) orelse return &.{};
            return s.words[span.start..][0..span.len];
        }
        return if (i < self.buffers.items.len) self.buffers.items[i].items else &.{};
    }

    pub fn contains(self: *const Inactive, p: Place) bool {
        const words = self.wordsOf(p.buffer);
        const node = @backingInt(p.node);
        return node / 64 < words.len and words[node / 64] & (@as(u64, 1) << @truncate(node)) != 0;
    }

    pub fn put(self: *Inactive, a: A, p: Place, _: void) A.Error!void {
        assert(self.settled == null);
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
    var more = set;
    try more.settle(arena.allocator(), true);
    var last = set;
    try last.settle(arena.allocator(), false);
    for ([_]*const Inactive{ &set, &more, &last }) |x| {
        for (0..5) |b| {
            for (0..130) |n| {
                try std.testing.expectEqual(
                    b == 3 and (n == 63 or n == 128 or n == 64 or n == 0),
                    x.contains(.{
                        .buffer = @fromBackingInt(@as(u32, @intCast(b))),
                        .node = @fromBackingInt(@as(u32, @intCast(n))),
                    }),
                );
            }
        }
    }
}

pub const Prim = enum(u32) {
    bool,
    char,
    str,
    never,
    i8,
    i16,
    i32,
    i64,
    i128,
    isize,
    u8,
    u16,
    u32,
    u64,
    u128,
    usize,
    f16,
    f32,
    f64,
    f128,

    /// The type of fixed width with the values of this one, where an address has `word` bytes.
    pub inline fn fixed(p: Prim, word: u8) Prim {
        return switch (p) {
            .usize => if (word == 4) .u32 else .u64,
            .isize => if (word == 4) .i32 else .i64,
            else => p,
        };
    }
};

/// Item signatures and body checking must see the same explicit type.
/// Hexadecimal digits can spell an apparent float suffix, as in 0xf32.
pub const Number = struct {
    base: u8,
    end: usize,
    primitive: ?Prim = null,
    width: ?@FieldType(Res, "arbitrary_int") = null,
};

pub fn number(raw: []const u8, tag: tokens.Tag) Number {
    assert(tag == .int_lit or tag == .float_lit);
    assert(raw.len != 0);
    const base: u8 = if (raw.len >= 2 and raw[0] == '0') switch (raw[1]) {
        'x' => 16,
        'o' => 8,
        'b' => 2,
        else => 10,
    } else 10;
    inline for (comptime meta.fieldNames(Prim)) |s| {
        if ((s[0] == 'i' or s[0] == 'u' or (s[0] == 'f' and base == 10)) and std.mem.endsWith(u8, raw, s))
            return .{ .base = base, .end = raw.len - s.len, .primitive = @field(Prim, s) };
    }
    if (tag == .float_lit) return .{ .base = base, .end = raw.len };
    var end = raw.len;
    const width = suffix(raw, &end);
    return .{ .base = base, .end = end, .width = width };
}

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

pub fn within(q: anytype, scope: Def, from: Def) !bool {
    var at = from;
    for (0..256) |_| {
        if (at == scope) return true;
        at = q.parent(at) orelse return false;
    }
    return error.VisibilityDepth;
}
