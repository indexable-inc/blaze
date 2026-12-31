//! Expand conditional attributes before committing effects. A cfg emitted
//! late in the list can remove every earlier attribute on the same owner.
const std = @import("std");
const IdMap = @import("../map.zig").Map;
const tree = @import("../syntax/tree.zig");
const ids = @import("../ids.zig");
const defs = @import("defs.zig");
const cfg = @import("cfg.zig");
const tt = @import("tt.zig");
const lexer = @import("../syntax/lexer.zig");
const Crate = @import("crate.zig").Crate;
const Place = defs.Place;
const A = std.mem.Allocator;
const Index = tree.Index;
const Str = []const u8;
const builtin_attrs = @import("builtin/attributes.zig");
const proc = @import("proc.zig");
const ArrayList = std.ArrayList;
const heap = std.heap;
const mem = std.mem;
const meta = std.meta;

const path_word = "path";
const cfg_attr = "cfg_attr";
const blaze = "blaze";
const lang_word = "lang";
const macro_use_word = "macro_use";
const macro_export_word = "macro_export";
const Attr = @FieldType(tree.Node, "attr");

pub const Transparency = enum { transparent, semiopaque, @"opaque" };

/// The attributes that later stages ask of an item by name, often once for each use of it. The answer is made once.
pub const Asked = enum {
    cold,
    ignore,
    @"inline",
    link,
    link_name,
    link_ordinal,
    linkage,
    may_dangle,
    naked,
    no_main,
    no_mangle,
    panic_handler,
    panic_runtime,
    rustc_allocator,
    rustc_allocator_zeroed,
    rustc_allow_incoherent_impl,
    rustc_coherence_is_core,
    rustc_comptime,
    rustc_const_stable,
    rustc_const_stable_indirect,
    rustc_const_unstable,
    rustc_deallocator,
    rustc_default_body_unstable,
    rustc_deprecated_safe_2024,
    rustc_do_not_const_check,
    rustc_has_incoherent_inherent_impls,
    rustc_inherit_overflow_checks,
    rustc_intrinsic,
    rustc_non_const_trait_method,
    rustc_nounwind,
    rustc_preserve_ub_checks,
    rustc_promotable,
    rustc_reallocator,
    rustc_std_internal_symbol,
    should_panic,
    target_feature,
    @"test",
    thread_local,
    track_caller,
    unstable,
    used,

    const of = blk: {
        @setEvalBranchQuota(100_000);
        var out: [@import("../symbols.zig").count]?Asked = @splat(null);
        for (std.enums.values(Asked)) |m| out[@backingInt(known(@tagName(m)))] = m;
        break :blk out;
    };
};
pub const AskedSet = std.EnumSet(Asked);

/// The asked ones among attributes with one name and no path before it. `buffers` are those of the item's crate.
pub fn asked(buffers: []const defs.Source, places: []const Place) AskedSet {
    var out: AskedSet = .empty;
    for (places) |p| {
        const src = &buffers[@backingInt(p.buffer)];
        const t = &src.tree;
        if (t.tag(p.node) != .attr) continue;
        const path = t.as(.path, t.as(.attr, p.node).path);
        if (path.segments.len != 1 or path.global != .no) continue;
        const word = @backingInt(src.tokens.text.at(@backingInt(t.token(t.list(path.segments)[0]))));
        if (word < Asked.of.len) if (Asked.of[word]) |m| out.insert(m);
    }
    return out;
}

pub const Given = enum { duplicate, compare, marker, format, hash_fields };

pub const Stability = union(enum) { inherited, stable: ?[3]u16, unstable: ids.Symbol };

pub const Attrs = struct {
    given: ?Given = null,
    no_given: []const ids.Symbol = &.{},
    transparency: ?Transparency = null,
    places: []const Place = &.{},
    /// Empty until the crate is complete.
    asked: AskedSet = .empty,
    path: ?Str = null,
    lang: ?ids.Symbol = null,
    diagnostic: ?ids.Symbol = null,
    /// The first `#[link_name]`, as rustc has it.
    link_name: ?ids.Symbol = null,
    /// The first `#[export_name]`: the symbol that a definition is found by.
    export_name: ?ids.Symbol = null,
    /// The first `#[link_section]`: where the linker puts a static or a function.
    link_section: ?ids.Symbol = null,
    variant_tag: ?ids.Symbol = null,
    literal: bool = false,
    deferred: bool = false,
    no_std: bool = false,
    no_core: bool = false,
    no_implicit_prelude: bool = false,
    prelude_import: bool = false,
    macro_use: bool = false,
    macro_names: ArrayList(ids.Symbol) = .empty,
    macro_export: bool = false,
    /// The crate's `#![feature(..)]`.
    features: ArrayList(ids.Symbol) = .empty,
    /// `#[stable]` ends what an unstable parent hands down.
    stability: Stability = .inherited,
    local_inner_macros: bool = false,
    builtin: ?ids.Symbol = null,
    /// The function is a procedural macro.
    procedural: ?proc.Macro = null,

    const single = .{ "places", path_word, "macro_names", "features", "procedural", "no_given" };

    const symbol_fields = blk: {
        var list: []const Str = &.{};
        for (meta.fieldNames(Attrs)) |name| {
            if (@FieldType(Attrs, name) == ?ids.Symbol) list = list ++ .{name};
        }
        break :blk list;
    };

    /// The names that attributes give, always in the same places. A macro can make one, as in
    /// `#[lang = env!("NAME")]`, and then no token of the attribute has it.
    pub fn names(m: *const Attrs) [symbol_fields.len]?ids.Symbol {
        var out: [symbol_fields.len]?ids.Symbol = undefined;
        inline for (symbol_fields, &out) |field, *name| name.* = @field(m, field);
        return out;
    }

    /// Whether other definitions can have the same but for `places`.
    fn common(m: *const Attrs) bool {
        return m.path == null and
            m.macro_names.items.len == 0 and
            m.features.items.len == 0 and
            m.procedural == null and
            m.no_given.len == 0;
    }

    const Common = struct {
        pub fn hash(_: Common, m: *const Attrs) u64 {
            var h = std.hash.Wyhash.init(0);
            inline for (comptime meta.fieldNames(Attrs)) |name| {
                if (comptime !isSingle(name)) std.hash.autoHash(&h, @field(m, name));
            }
            return h.final();
        }

        pub fn eql(_: Common, x: *const Attrs, y: *const Attrs) bool {
            inline for (comptime meta.fieldNames(Attrs)) |name| {
                if (comptime !isSingle(name)) if (!meta.eql(@field(x, name), @field(y, name))) return false;
            }
            return true;
        }

        fn isSingle(comptime name: Str) bool {
            for (single) |x| if (eq(x, name)) return true;
            return false;
        }
    };

    /// One value for all that are equal but for their places, which it loses. `a` holds them.
    pub fn share(a: A, scratch: A, all: []const *Attrs) A.Error![]*Attrs {
        const out = try a.alloc(*Attrs, all.len);
        var known_ones: std.HashMapUnmanaged(*Attrs, void, Common, 80) = .empty;
        defer known_ones.deinit(scratch);
        for (all, out) |m, *to| {
            const e = if (m.common()) try known_ones.getOrPut(scratch, m) else null;
            if (e) |slot| {
                if (slot.found_existing) {
                    to.* = slot.key_ptr.*;
                    continue;
                }
            }
            const one = try a.create(Attrs);
            one.* = m.*;
            one.places = &.{};
            to.* = one;
            if (e) |slot| slot.key_ptr.* = one;
        }
        return out;
    }
};

const known = @import("../symbols.zig").known;
/// Attributes that are gone, each with what is written now.
const removed: std.StaticStringMap(Str) = .initComptime(.{
    .{ "specialization", "use Rust’s `#![feature(min_specialization)]`" },
    .{ "handles", "write `.clone()` to copy a counted handle" },
    .{ "converts", "use a wrapper type and convert explicitly" },
});

fn eq(a: Str, b: Str) bool {
    return mem.eql(u8, a, b);
}

pub fn read(c: *Crate, place: Place, list: tree.List) !?Attrs {
    return readIn(c, place, list, null, null, false);
}

/// The attributes with every `cfg_attr` replaced by what it gives. Null: a `cfg` among them fails.
pub fn decided(c: *Crate, place: Place, list: tree.List) !?[]const Place {
    if (list.len == 0) return &.{};
    const mark = c.scratch.mark();
    defer c.scratch.rewind(mark);
    const places = try decide(c, c.scratch.allocator(), place, list) orelse return null;
    return try c.a.dupe(Place, places);
}

fn decide(c: *Crate, temp: A, place: Place, list: tree.List) !?[]const Place {
    const t = &c.buffers.items[@backingInt(place.buffer)].tree;
    const v = c.view(place.buffer);
    var places: ArrayList(Place) = .empty;
    try places.ensureTotalCapacity(temp, list.len);
    var ranges: ArrayList(cfg.Range) = .empty;
    for (0..list.len) |i| {
        // Re-fetch extra after each insertion of generated nodes.
        const n = t.list(list)[i];
        const at: Place = .{ .buffer = place.buffer, .node = n };
        if (t.tag(n) == .doc or t.tag(n) == .clause or t.tag(n) == .condition) {
            try places.append(temp, at);
            continue;
        }
        if (t.tag(n) != .attr) {
            try c.fault(at, .invalid_attribute, "attribute");
            continue;
        }
        const attr = t.as(.attr, n);
        const path = t.as(.path, attr.path);
        if (path.global == .no and path.segments.len == 1) {
            const start = @backingInt(t.token(t.list(path.segments)[0]));
            const word = v.tokens.text.at(start);
            if (word == known("cfg") or word == known(cfg_attr)) {
                const name = v.word(start);
                ranges.clearRetainingCapacity();
                var needs: cfg.Needs = .{};
                const keep = cfg.appendActive(
                    temp,
                    v,
                    start,
                    @backingInt(attr.args.end),
                    c.outside_body_key.cfg,
                    &ranges,
                    &needs,
                ) catch |err| {
                    switch (err) {
                        error.OutOfMemory => return error.OutOfMemory,
                        else => |e| try c.fault(
                            at,
                            cfg.code(e),
                            if (e == error.EscapedCfgLiteralTooLong) @errorName(e) else name,
                        ),
                    }
                    return null;
                };
                // The attributes of the crate decide which features it has, so none of them needs one.
                if (@backingInt(place.buffer) != 0 or place.node != .none) try c.gate(at, &needs);
                if (!keep) return null;
                if (word == known(cfg_attr)) {
                    for (ranges.items) |r| {
                        const node = synthetic(c.a, t, v, attr.inner, r) catch |err| switch (err) {
                            error.OutOfMemory => return error.OutOfMemory,
                            error.InvalidAttribute => {
                                try c.fault(at, .invalid_attribute, v.word(r.start));
                                continue;
                            },
                        };
                        try places.append(temp, .{ .buffer = place.buffer, .node = node });
                    }
                    continue;
                }
            }
            if (word == known("link")) {
                var needs: cfg.Needs = .{};
                const holds = links(
                    v,
                    @backingInt(attr.args.start),
                    @backingInt(attr.args.end),
                    c.outside_body_key.cfg,
                    &needs,
                ) catch |err| {
                    try c.fault(at, cfg.code(err), v.word(start));
                    return null;
                };
                try c.gate(at, &needs);
                if (!holds) continue;
            }
        }
        try places.append(temp, at);
    }
    return places.items;
}

/// Whether the condition in a `#[link(..)]` holds, such as `cfg(not(target_feature = "crt-static"))` in std. Where it
/// does not, the attribute says nothing.
fn links(v: tt.View, start: u32, end: u32, set: cfg.Set, needs: *cfg.Needs) cfg.Error!bool {
    if (end - start < 2 or v.tokens.tags[start] != .l_paren) return true;
    var i = start + 1;
    while (i + 1 < end) : (i += 1) {
        const condition = v.tokens.tags[i + 1] == .l_paren and mem.eql(u8, v.word(i), "cfg");
        if (condition and !try cfg.eval(v, i + 2, v.mate(i + 1), set, needs)) return false;
        switch (v.tokens.tags[i + 1]) {
            .l_paren, .l_bracket, .l_brace, .open_none => i = v.mate(i + 1),
            else => {},
        }
    }
    return true;
}

pub fn readIn(
    c: *Crate,
    place: Place,
    list: tree.List,
    scope: ?ids.Def,
    verdict: ?*builtin_attrs.Verdict,
    last: bool,
) !?Attrs {
    if (list.len == 0) return Attrs{};
    const mark = c.scratch.mark();
    defer c.scratch.rewind(mark);
    const temp = c.scratch.allocator();
    const t = &c.buffers.items[@backingInt(place.buffer)].tree;
    const v = c.view(place.buffer);
    const places = try decide(c, temp, place, list) orelse return null;
    // Resolve once, but delay attribute effects until all guards hold.
    var small: [8]?builtin_attrs.Resolved = undefined;
    const resolved = if (places.len <= small.len)
        small[0..places.len]
    else
        try temp.alloc(?builtin_attrs.Resolved, places.len);
    if (verdict) |v_out| {
        v_out.* = try builtin_attrs.guard(c, scope.?, place, places, resolved, last);
        if (v_out.* != .now) return null;
    }
    var helpers: IdMap(ids.Symbol, void) = .empty;
    var blocked: ArrayList(ids.Symbol) = .empty;
    var out: Attrs = .{};
    for (places, 0..) |at, i| {
        if (t.tag(at.node) == .doc) continue;
        if (t.tag(at.node) != .attr) {
            try promised(c, t, v, place, at);
            continue;
        }
        if (c.provided.count() != 0) {
            if (c.provided.get(at)) |given| {
                if (given.derive_helpers) |names| for (names) |name| try helpers.put(temp, name, {});
                continue;
            }
            if (helpers.count() != 0) {
                const path = t.as(.path, t.as(.attr, at.node).path);
                if (path.global == .no and
                    path.segments.len == 1 and
                    helpers.contains(c.symbol(at, t.token(t.list(path.segments)[0]))))
                {
                    continue;
                }
            }
        }
        if (c.macros.refused_attrs.contains(at)) continue;
        if (scope) |module| switch (try @import("builtin.zig").attribute(c, module, place, at, resolved[i])) {
            .keep => continue,
            .remove => return null,
            .ordinary => {},
        };
        try inspect(c, t, v, place, at, &out, &blocked);
    }
    if (blocked.items.len != 0) out.no_given = try c.a.dupe(ids.Symbol, blocked.items);
    out.places = try c.a.dupe(Place, places);
    return out;
}

/// A clause after the signature of the function at `place`.
fn promised(c: *Crate, t: *const tree.Tree, v: tt.View, place: Place, at: Place) !void {
    const f = t.as(.item_fn, place.node);
    switch (t.get(at.node)) {
        .clause => |x| _ = @import("../effect.zig").clause(c.symbols, v.tokens, x.words) catch |err|
            return c.fault(at, .syntax, switch (err) {
                error.DuplicateEffect => "an effect may appear only once after `never` and after `may`",
                error.UnknownEffect => "`never` and `may` name effects, such as `panic`, `alloc`, `block` and `io`",
                error.GapEffectArguments => "a comma stands between two effects, as in `never panic, alloc`",
            }),
        .condition => |x| {
            if (f.body == .none and
                t.tag(if (x.kind == .ensures) t.as(.expr_closure, x.value).body else x.value) == .expr_within)
                return c.fault(
                    at,
                    .syntax,
                    "a range in a signature needs a function body to check: a declaration takes the integer type",
                );
            if (f.body == .none) {
                return c.fault(
                    at,
                    .syntax,
                    "`requires` and `ensures` need a function body to check: a declaration cannot have them yet",
                );
            }
            try c.builtins.attributes.contracts.put(c.a, at, .{ .ensures = x.kind == .ensures, .native = true });
        },
        else => unreachable,
    }
}

/// About how many attributes `synthetic` can add to this tree: a reservation, not a limit.
pub fn conditional(t: *const tree.Tree, v: tt.View) usize {
    var n: usize = 0;
    const tags = (t.grown orelse return 0).rows.items(.tag);
    var at: usize = 0;
    while (mem.findScalarPos(tree.Tag, tags, at, .attr)) |i| {
        at = i + 1;
        const x = t.as(.attr, @fromBackingInt(@as(u32, @intCast(i))));
        const path = t.as(.path, x.path);
        if (path.segments.len != 1 or
            v.tokens.text.at(@backingInt(t.token(t.list(path.segments)[0]))) != known(cfg_attr))
        {
            continue;
        }
        n += mem.countScalar(
            @import("../syntax/tokens.zig").Tag,
            v.tokens.tags[@backingInt(x.args.start)..@backingInt(x.args.end)],
            .comma,
        );
    }
    return n;
}

fn synthetic(a: A, t: *tree.Tree, v: tt.View, inner: @FieldType(Attr, "inner"), r: cfg.Range) !Index {
    var start = r.start;
    var end = r.end;
    const tags = v.tokens.tags;
    const wrapped = tags[start] == .kw_unsafe;
    if (wrapped) {
        if (end - start < 4 or tags[start + 1] != .l_paren or v.mate(start + 1) != end - 1) {
            return error.InvalidAttribute;
        }
        start += 2;
        end -= 1;
    }
    const global = tags[start] == .colon_colon;
    var i = start + @as(u32, @intFromBool(global));
    // Segments have no lists, so these are the only writes to
    // it until the complete list has been recorded.
    var segments: tree.List = .{ .start = @intCast(t.lists.items.len) };
    while (true) {
        if (i >= end or !tt.ident(tags[i])) return error.InvalidAttribute;
        const seg = try t.add(a, @fromBackingInt(i), .{ .segment = .{ .args = .none } });
        try t.lists.append(a, seg);
        segments.len += 1;
        i += 1;
        if (i == end or tags[i] != .colon_colon) break;
        i += 1;
    }
    if (i < end) switch (tags[i]) {
        .eq => if (i + 1 == end) return error.InvalidAttribute,
        .l_paren, .l_brace, .l_bracket => if (v.mate(i) != end - 1) return error.InvalidAttribute,
        else => return error.InvalidAttribute,
    };
    const p = try t.add(a, @fromBackingInt(start), .{ .path = .{
        .global = if (global) .yes else .no,
        .qself = .none,
        .trait_len = 0,
        .segments = segments,
    } });
    return t.add(a, @fromBackingInt(r.start), .{ .attr = .{
        .path = p,
        .args = .{ .start = @fromBackingInt(i), .end = @fromBackingInt(end) },
        .inner = inner,
        .is_unsafe = if (wrapped) .yes else .no,
    } });
}

fn inspect(
    crate: *Crate,
    syntax_tree: *tree.Tree,
    token_view: tt.View,
    place: Place,
    attr_place: Place,
    out: *Attrs,
    blocked: *ArrayList(ids.Symbol),
) !void {
    const attr = syntax_tree.as(.attr, attr_place.node);
    const path = syntax_tree.as(.path, attr.path);
    const segments = syntax_tree.list(path.segments);
    if (segments.len == 0) return crate.fault(attr_place, .invalid_attribute, "attribute path");
    const word = token_view.tokens.text.at(@backingInt(syntax_tree.token(segments[0])));
    const name = token_view.word(@backingInt(syntax_tree.token(segments[0])));
    const start = @backingInt(attr.args.start);
    const end = @backingInt(attr.args.end);
    const tags = token_view.tokens.tags;
    if (segments.len != 1 or path.global == .yes) {
        if (path.global == .no and word == known(blaze) and segments.len == 2) {
            const clause = token_view.word(@backingInt(syntax_tree.token(segments[1])));
            if (eq(clause, "law")) {
                if (attr.inner == .inner or attr.is_unsafe != .no or start != end or place.node == .none or
                    syntax_tree.tag(place.node) != .item_fn or syntax_tree.as(.item_fn, place.node).body == .none)
                    return crate.fault(attr_place, .invalid_attribute, "#[blaze::law] needs a function body");
                return crate.builtins.attributes.contracts.put(crate.a, attr_place, .{
                    .law = true,
                    .ensures = true,
                    .native = false,
                });
            }
            const ensures = eq(clause, "ensures");
            if (ensures or eq(clause, "requires")) {
                if (attr.inner == .inner or
                    syntax_tree.tag(place.node) != .item_fn or
                    syntax_tree.as(.item_fn, place.node).body == .none or
                    end - start < 3 or
                    tags[start] != .l_paren)
                    return crate.fault(attr_place, .invalid_attribute, clause);
                return crate.builtins.attributes.contracts.put(crate.a, attr_place, .{
                    .ensures = ensures,
                    .native = true,
                });
            }
        }
        if (word == known(blaze) and segments.len == 2) {
            if (removed.get(token_view.word(@backingInt(syntax_tree.token(segments[1]))))) |instead| {
                return crate.fault(attr_place, .invalid_attribute, instead);
            }
        }
        if (word == known(blaze) and
            segments.len >= 2 and
            eq(token_view.word(@backingInt(syntax_tree.token(segments[1]))), "given"))
        {
            if (path.global != .no or
                segments.len != 2 or
                attr.inner != .outer or
                attr.is_unsafe != .no or
                place.node == .none or
                syntax_tree.tag(place.node) != .item_trait)
                return crate.fault(attr_place, .invalid_attribute, "#[blaze::given] requires a trait");
            if (out.given != null) return crate.fault(attr_place, .duplicate, "#[blaze::given]");
            const args = tags[start..end];
            if (args.len != 3 or args[0] != .l_paren or !tt.ident(args[1]) or args[2] != .r_paren)
                return crate.fault(attr_place, .invalid_attribute, "expected #[blaze::given(recipe)]");
            out.given = meta.stringToEnum(Given, token_view.word(start + 1)) orelse
                return crate.fault(attr_place, .invalid_attribute, "unknown given trait recipe");
            return crate.record(.{ .buffer = attr_place.buffer, .node = attr.path }, .{ .res = .tool });
        }
        if (crate.options.edition.isBlaze() and
            path.global == .no and
            word == known(blaze) and
            segments.len == 2 and
            eq(token_view.word(@backingInt(syntax_tree.token(segments[1]))), "intercept"))
        {
            // `builtin/derive.zig` reads the argument and writes the impl.
            if (attr.inner != .outer or
                attr.is_unsafe != .no or
                place.node == .none or
                syntax_tree.tag(place.node) != .item_trait)
                return crate.fault(attr_place, .invalid_attribute, "expected #[blaze::intercept(Wrapper)] on a trait");
            return crate.record(.{ .buffer = attr_place.buffer, .node = attr.path }, .{ .res = .tool });
        }
        if (crate.options.edition == .blaze2027 and
            word == known(blaze) and
            segments.len >= 2 and
            eq(token_view.word(@backingInt(syntax_tree.token(segments[1]))), "no"))
        {
            if (path.global != .no or
                segments.len != 2 or
                attr.inner != .outer or
                attr.is_unsafe != .no or
                place.node == .none or
                (syntax_tree.tag(place.node) != .item_struct and syntax_tree.tag(place.node) != .item_enum))
                return crate.fault(attr_place, .invalid_attribute, "#[blaze::no] requires a struct or enum");
            const args = tags[start..end];
            if (args.len != 3 or args[0] != .l_paren or !tt.ident(args[1]) or args[2] != .r_paren)
                return crate.fault(attr_place, .invalid_attribute, "expected one trait, as in #[blaze::no(Debug)]");
            const trait = try crate.intern(token_view.word(start + 1));
            if (mem.findScalar(ids.Symbol, blocked.items, trait) != null) {
                return crate.fault(attr_place, .duplicate, crate.text(trait));
            }
            try blocked.append(crate.scratch.allocator(), trait);
            return crate.record(.{ .buffer = attr_place.buffer, .node = attr.path }, .{ .res = .tool });
        }
        if (word == known(blaze) and
            segments.len == 2 and
            eq(token_view.word(@backingInt(syntax_tree.token(segments[1]))), "tag") and
            token_view.tokens.editionAt(start).isBlaze())
        {
            if (path.global != .no or
                attr.inner != .outer or
                attr.is_unsafe != .no or
                place.node == .none or
                syntax_tree.tag(place.node) != .variant)
                return crate.fault(attr_place, .invalid_attribute, "#[blaze::tag] requires an enum variant");
            if (out.variant_tag != null) return crate.fault(attr_place, .duplicate, "#[blaze::tag]");
            const args = tags[start..end];
            if (!((args.len == 3 and args[0] == .l_paren and args[2] == .r_paren) or
                (args.len == 2 and args[0] == .eq)) or (args[1] != .str_lit and args[1] != .raw_str_lit))
                return crate.fault(attr_place, .invalid_attribute, "#[blaze::tag] requires one string");
            const value = lexer.unescapeStringLit(
                crate.a,
                token_view.word(start + 1),
                @fromBackingInt(@backingInt(args[1])),
            ) catch |err| switch (err) {
                error.InvalidLiteral => return crate.fault(attr_place, .invalid_attribute, "invalid variant tag"),
                error.OutOfMemory => return error.OutOfMemory,
            };
            defer crate.a.free(value);
            out.variant_tag = try crate.symbols.intern(value);
            return crate.record(.{ .buffer = attr_place.buffer, .node = attr.path }, .{ .res = .tool });
        }
        if (word == known(blaze) and
            segments.len >= 2 and
            eq(token_view.word(@backingInt(syntax_tree.token(segments[1]))), "literal"))
        {
            if (path.global != .no or
                segments.len != 2 or
                attr.inner != .outer or
                attr.is_unsafe != .no or
                start != end)
                return crate.fault(attr_place, .invalid_attribute, "expected #[blaze::literal]");
            if (place.node == .none or syntax_tree.tag(place.node) != .item_fn)
                return crate.fault(attr_place, .invalid_attribute, "#[blaze::literal] requires an inherent fn");
            if (out.literal) return crate.fault(attr_place, .duplicate, "#[blaze::literal]");
            out.literal = true;
            return crate.record(.{ .buffer = attr_place.buffer, .node = attr.path }, .{ .res = .tool });
        }
        const effect = if (path.global == .no and segments.len == 2 and word == known(blaze))
            @import("../effect.zig").mark(token_view.word(@backingInt(syntax_tree.token(segments[1]))))
        else
            null;
        // Sources written for the older compiler still opt in; the widths are always on.
        const widths = path.global == .no and
            attr.inner == .inner and
            segments.len == 2 and
            word == known(blaze) and
            eq(token_view.word(@backingInt(syntax_tree.token(segments[1]))), "arbitrary_ints") and
            start == end;
        if (effect) |m| {
            const effects = @import("../effect.zig");
            if (crate.options.edition == .blaze2027 and effects.limit(m) != effects.all)
                return crate.fault(
                    attr_place,
                    .invalid_attribute,
                    "use blaze::limit with the forbidden effects, for example #[blaze::limit(alloc, panic)]",
                );
            if (m == .limit or m == .may) {
                const list = effects.arguments(crate.symbols, token_view.tokens, attr.args, m) catch |err|
                    return crate.fault(attr_place, .invalid_attribute, switch (err) {
                        error.DuplicateEffect => "an effect may appear only once in this list",
                        error.UnknownEffect => "unknown effect in this list",
                        error.GapEffectArguments => "expected a list of effects such as (panic, alloc, block)",
                    });
                if (m == .may and (attr.inner == .inner or syntax_tree.tag(place.node) != .item_fn))
                    return crate.fault(attr_place, .invalid_attribute, "#[blaze::may] requires a function");
                if (list.trust != null and attr.inner == .inner)
                    return crate.fault(attr_place, .invalid_attribute, "a module limit must be checked");
            }
            if (m == .linear or m == .must_handle) crate.obligations = true;
            if (m == .drop_with) {
                if (out.lang != null) return crate.fault(attr_place, .duplicate, lang_word);
                out.lang = try crate.symbols.intern("drop_with");
            }
            try crate.record(.{ .buffer = attr_place.buffer, .node = attr.path }, .{ .res = .tool });
        } else if (widths or isTool(word) or word == known(blaze) or crate.builtins.attributes.tools.contains(name)) {
            try crate.record(.{ .buffer = attr_place.buffer, .node = attr.path }, .{ .res = .tool });
        } else if (crate.proc(attr_place) == null) {
            try unresolved(
                crate,
                place,
                attr_place,
                token_view.word(@backingInt(syntax_tree.token(segments[segments.len - 1]))),
            );
        }
        return;
    }
    if (word == known("rustc_intrinsic") and syntax_tree.tag(place.node) == .item_fn) {
        if (attr_place.buffer != place.buffer) {
            crate.quotes = true;
        } else {
            const intrinsic = token_view.word(@backingInt(syntax_tree.as(.item_fn, place.node).name));
            if (eq(intrinsic, "blaze_code_of") or eq(intrinsic, "blaze_code_run")) crate.quotes = true;
        }
    }
    // What follows relies on it.
    const shapes = @import("shapes.zig");
    if (eq(name, "link") and shapes.hostLink(token_view, start, end)) {
        if (place.node == .none or crate.ast(place.buffer).tag(place.node) != .item_foreign_mod)
            return crate.fault(attr_place, .invalid_attribute, "host symbols require an extern block");
        for (crate.outside_body_key.cfg.values) |fact| {
            if (eq(fact.key, "target_os") and eq(fact.value, "macos")) break;
        } else return crate.fault(attr_place, .invalid_attribute, "link(kind = \"host\") requires the macOS loader");
    } else if (shapes.check(token_view, name, start, end, &crate.unchecked_lints)) |code| {
        return crate.fault(attr_place, code, name);
    }
    const transparency = word == known("rustc_macro_transparency");
    const limit = word == known("recursion_limit") and
        @backingInt(place.buffer) == 0 and
        syntax_tree.tag(place.node) == .root;
    if (limit or
        transparency or
        word == known(path_word) or
        word == known(lang_word) or
        word == known("rustc_diagnostic_item") or
        word == known("link_name") or
        word == known("export_name") or
        word == known("link_section"))
    {
        if (end <= start or tags[start] != .eq) return crate.fault(attr_place, .invalid_attribute, name);
        const ungrouped = (cfg.Range{ .start = start + 1, .end = end }).ungroup(token_view);
        if (ungrouped.end - ungrouped.start != 1 and !limit and !transparency and word != known(path_word)) {
            out.deferred = true;
            return;
        }
        if (ungrouped.end - ungrouped.start != 1 or
            (tags[ungrouped.start] != .str_lit and tags[ungrouped.start] != .raw_str_lit))
            return crate.fault(attr_place, .invalid_attribute, name);
        const value = lexer.unescapeStringLit(
            crate.a,
            token_view.word(ungrouped.start),
            @fromBackingInt(@backingInt(tags[ungrouped.start])),
        ) catch |e| switch (e) {
            error.OutOfMemory => return error.OutOfMemory,
            error.InvalidLiteral => return crate.fault(attr_place, .invalid_attribute, name),
        };
        if (limit) {
            const slot = &crate.builtins.attributes.recursion_limit;
            if (slot.* == null) {
                slot.* = std.fmt.parseUnsigned(usize, value, 10) catch
                    return crate.fault(attr_place, .invalid_attribute, name);
            }
        } else if (transparency) {
            if (out.transparency != null) return crate.fault(attr_place, .duplicate, name);
            out.transparency = meta.stringToEnum(Transparency, value).?;
        } else if (word == known(path_word)) {
            if (out.path != null) return crate.fault(attr_place, .duplicate, name);
            out.path = value;
        } else if (word == known("link_name")) {
            if (out.link_name == null) out.link_name = try crate.symbols.intern(value);
        } else if (word == known("export_name")) {
            if (value.len == 0) return crate.fault(attr_place, .invalid_attribute, name);
            if (out.export_name == null) out.export_name = try crate.symbols.intern(value);
        } else if (word == known("link_section")) {
            if (value.len == 0) return crate.fault(attr_place, .invalid_attribute, name);
            if (out.link_section == null) out.link_section = try crate.symbols.intern(value);
        } else {
            const slot = if (word == known(lang_word)) &out.lang else &out.diagnostic;
            if (slot.* != null) return crate.fault(attr_place, .duplicate, name);
            slot.* = try crate.symbols.intern(value);
        }
        return;
    }
    if (word == known("no_std")) out.no_std = true;
    if (word == known("no_core")) out.no_core = true;
    if (word == known("no_implicit_prelude")) out.no_implicit_prelude = true;
    if (word == known("prelude_import")) {
        out.prelude_import = true;
        return;
    }
    if (word == known("stable")) {
        out.stability = .{ .stable = null };
        var i = start + 1;
        while (i + 2 < end) : (i += 1) {
            if (tags[i + 1] != .eq or !eq(token_view.word(i), "since")) continue;
            const first = i + 2;
            const last = if (tags[first] == .open_none) token_view.mate(first) else first;
            const ungrouped = (cfg.Range{ .start = first, .end = last + 1 }).ungroup(token_view);
            if (ungrouped.end != ungrouped.start + 1 or
                (tags[ungrouped.start] != .str_lit and tags[ungrouped.start] != .raw_str_lit))
            {
                break;
            }
            const value = lexer.unescapeStringLit(
                crate.scratch.allocator(),
                token_view.word(ungrouped.start),
                @fromBackingInt(@backingInt(tags[ungrouped.start])),
            ) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                error.InvalidLiteral => break,
            };
            out.stability = .{ .stable = cfg.stableSince(value) };
            break;
        }
        return;
    }
    if (word == known("unstable") or word == known("feature")) {
        var i = start + 1;
        if (word == known("feature")) {
            while (i < end - 1) : (i += 1) {
                if (tt.ident(tags[i])) try out.features.append(crate.a, token_view.tokens.text.at(i));
            }
            return;
        }
        while (i + 2 < end) : (i += 1) {
            if (token_view.tokens.text.at(i) == known("feature") and tags[i + 1] == .eq and tags[i + 2] == .str_lit) {
                out.stability = .{ .unstable = try crate.symbols.intern(mem.trim(u8, token_view.word(i + 2), "\"")) };
                return;
            }
        }
        return crate.fault(attr_place, .invalid_attribute, name);
    }
    if (word == known("rustc_builtin_macro")) {
        out.builtin = if (start == end) .empty else try crate.symbols.intern(token_view.word(start + 1));
        return;
    }
    if (word == known("register_tool") and @backingInt(place.buffer) == 0 and syntax_tree.tag(place.node) == .root) {
        var i = start + 1;
        while (i < end - 1) : (i += 1) {
            if (tt.ident(tags[i])) try crate.builtins.attributes.tools.put(crate.a, token_view.word(i), {});
        }
        return;
    }
    if (word == known(macro_use_word) or word == known(macro_export_word) or word == known("macro_escape")) {
        _ = try crate.macroRefused(attr_place, token_view, @backingInt(syntax_tree.token(segments[0])), null, false);
    }
    // The old spelling of macro_use on a module; it never took arguments.
    if (word == known("macro_escape")) {
        if (start != end) return crate.fault(attr_place, .invalid_attribute, name);
        out.macro_use = true;
        return;
    }
    if (word == known(macro_use_word) or word == known(macro_export_word)) {
        if (word == known(macro_use_word)) {
            if (start == end) {
                out.macro_use = true;
                return;
            }
            const target = crate.ast(place.buffer).tag(place.node);
            // Only warned about elsewhere.
            if (target != .item_extern_crate and target != .item_mod) return;
            if (target == .item_mod) return crate.fault(attr_place, .invalid_attribute, name);
            var i = start + 1;
            while (i < end - 1) : (i += 1) {
                if (tt.ident(tags[i])) {
                    try out.macro_names.append(crate.a, try crate.symbols.intern(token_view.word(i)));
                }
            }
            return;
        }
        out.macro_export = true;
        if (start == end) return;
        if (out.macro_export and
            word == known(macro_export_word) and
            tags[start] == .l_paren and
            token_view.mate(start) == end - 1)
        {
            if (end - start == 2) return;
            if ((end - start == 3 or (end - start == 4 and tags[start + 2] == .comma)) and
                eq(token_view.word(start + 1), "local_inner_macros"))
            {
                out.local_inner_macros = true;
                return;
            }
        }
        try crate.fault(attr_place, .gap, name);
        return;
    }
    if (word == known("proc_macro") or word == known("proc_macro_attribute") or word == known("proc_macro_derive")) {
        if (out.procedural != null) return crate.fault(attr_place, .duplicate, name);
        if (word != known("proc_macro_derive")) {
            out.procedural = if (word == known("proc_macro")) .function else .attribute;
            return;
        }
        var helpers: ArrayList(ids.Symbol) = .empty;
        var i = start + 2;
        // `, attributes(` stands before them.
        while (i < end - 1) : (i += 1) {
            if (tt.ident(tags[i]) and i > start + 3) try helpers.append(crate.a, token_view.tokens.text.at(i));
        }
        out.procedural = .{ .derive = .{
            .name = try crate.symbols.intern(token_view.word(start + 1)),
            .helpers = helpers.items,
        } };
        return;
    }
    if (isInert(name) or crate.proc(attr_place) != null) return;
    if (@import("builtin.zig").deferred(name)) return;
    try unresolved(crate, place, attr_place, name);
}

fn unresolved(c: *Crate, p: Place, at: Place, name: Str) !void {
    const tag = c.ast(p.buffer).tag(p.node);
    if (tag == .item_struct or tag == .item_enum or tag == .item_union)
        return c.builtins.attributes.unresolved.put(c.a, at, name);
    if (c.outside_body_key.expander != null and
        (tag == .field or tag == .variant or tag == .param_type or tag == .param_const or tag == .param_lifetime))
        return proc.candidate(c, p, at, name);
    if (tag == .item_foreign_mod) {
        const entry = try c.builtins.attributes.foreign_attrs.getOrPut(c.a, p);
        if (!entry.found_existing) entry.value_ptr.* = at;
    }
    try c.fault(at, .gap, name);
}

/// Whether an attribute belongs to the compiler or to a tool, so that no macro has its name.
pub fn own(c: *const Crate, at: Place) bool {
    const t = c.ast(at.buffer);
    const path = t.as(.path, t.as(.attr, at.node).path);
    if (path.segments.len == 0) return true;
    if (path.global == .yes) return false;
    const token = @backingInt(t.token(t.list(path.segments)[0]));
    const v = c.view(at.buffer);
    const word = v.tokens.text.at(token);
    const name = v.word(token);
    if (path.segments.len != 1) {
        return isTool(word) or word == known(blaze) or c.builtins.attributes.tools.contains(name);
    }
    if (isInert(name) or @import("builtin.zig").deferred(name)) return true;
    inline for (.{
        cfg_attr,        path_word,              lang_word,           "prelude_import",
        "register_tool", "macro_escape",         macro_use_word,      macro_export_word,
        "proc_macro",    "proc_macro_attribute", "proc_macro_derive",
    }) |s| {
        if (word == known(s)) return true;
    }
    return false;
}

fn isTool(word: ids.Symbol) bool {
    return word == known("clippy") or word == known("rustfmt") or word == known("diagnostic") or
        word == known("rustdoc") or word == known("miri") or word == known("rust_analyzer");
}

fn isInert(name: Str) bool {
    return mem.startsWith(u8, name, "rustc_") or meta.stringToEnum(Inert, name) != null;
}

const Inert = enum {
    /// A type's name in the checks of a sanitizer that we do not have.
    cfi_encoding,
    coverage,
    needs_allocator,
    needs_panic_runtime,
    panic_runtime,
    compiler_builtins,
    default_lib_allocator,
    unstable_removed,
    cfg,
    allow,
    warn,
    deny,
    forbid,
    expect,
    doc,
    feature,
    stable,
    unstable,
    unstable_feature_bound,
    deprecated,
    must_use,
    must_not_suspend,
    @"inline",
    cold,
    optimize,
    target_feature,
    track_caller,
    non_exhaustive,
    repr,
    link,
    link_name,
    link_ordinal,
    link_section,
    linkage,
    no_mangle,
    export_name,
    used,
    thread_local,
    naked,
    no_std,
    no_core,
    no_main,
    no_implicit_prelude,
    no_builtins,
    crate_name,
    crate_type,
    windows_subsystem,
    recursion_limit,
    type_length_limit,
    automatically_derived,
    fundamental,
    marker,
    may_dangle,
    allow_internal_unstable,
    allow_internal_unsafe,
    panic_handler,
    alloc_error_handler,
    should_panic,
    ignore,
    instruction_set,
    ffi_returns_twice,
    ffi_pure,
    ffi_const,
    define_opaque,
    coroutine,
    pattern_complexity_limit,
    move_size_limit,
    no_link,
    debugger_visualizer,
    collapse_debuginfo,
};

test "rust.names generated attributes preserve paths, arguments and safety" {
    const testing = std.testing;
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    var t: tree.Tree = .{};
    _ = try t.add(a, @fromBackingInt(0), .{ .root = .{ .items = .{}, .attrs = .{} } });
    const v = try tt.lex(a, symbols,
        \\cfg_attr(true, unsafe(export_name = "foo"), rustfmt::skip, inline(always))
    , .rust2024);
    var needs: cfg.Needs = .{};
    const ranges = (try cfg.expand(a, v, 0, @intCast(v.tokens.tags.len - 1), .{}, &needs)).?;
    try testing.expectEqual(3, ranges.len);
    for (ranges, [_]Str{ "export_name", "skip", "inline" }, 0..) |r, name, i| {
        const node = try synthetic(a, &t, v, .inner, r);
        const attr = t.as(.attr, node);
        try testing.expect(attr.inner == .inner);
        try testing.expectEqual(i == 0, attr.is_unsafe == .yes);
        const segments = t.list(t.as(.path, attr.path).segments);
        try testing.expectEqual(i == 1, segments.len == 2);
        try testing.expectEqualStrings(name, v.word(@backingInt(t.token(segments[segments.len - 1]))));
        try testing.expectEqual(i == 1, attr.args.start == attr.args.end);
        try testing.expect(isInert(name) or isTool(v.tokens.text.at(r.start)));
    }
}

test "rust.names forwarded meta and literal fragments in conditional attributes" {
    const fixture = struct {
        fn source(_: A, _: Str) anyerror!Str {
            return
            \\#[rustc_builtin_macro(stringify)] #[macro_export] macro_rules! spelling { () => {} }
            \\#[rustc_builtin_macro(concat)] #[macro_export] macro_rules! join { () => {} }
            \\macro_rules! prefix { ($s:expr) => { join!("prefix", $s) } }
            \\#[lang = spelling!(example)]
            \\#[rustc_diagnostic_item = join!(spelling!(example), "_tag")]
            \\fn tagged() { let _ = prefix!("suffix"); }
            \\extern "C" {
            \\    #[link_name = "plain"] #[link_name = join!("not", "this")] fn first();
            \\    #[link_name = join!(spelling!(made), "_up")] #[link_name = "late"] fn second();
            \\    fn third();
            \\}
            \\#[export_name = join!(spelling!(made), "_out")] #[export_name = "late"] fn fourth() {}
            \\#[unsafe(no_mangle)] #[unsafe(export_name = "given")] #[export_name = join!("not", "this")] fn fifth() {}
            \\#[link_section = join!(spelling!(made), "_at")] #[link_section = "late"] static SIXTH: u8 = 0;
            \\macro_rules! declare {
            \\    ($pred:meta, $width:literal, $key:literal) => {
            \\        #[cfg(all($pred, target_pointer_width = $width))]
            \\        #[cfg_attr($pred, rustc_diagnostic_item = $key)]
            \\        pub struct Item;
            \\    }
            \\}
            \\declare!(not(windows), "64", "kept");
            \\declare!(windows, "64", "wrong_platform");
            \\declare!(unix, "32", "wrong_width");
            ;
        }
    };
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    const c = try @import("crate.zig").build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "lib.rs",
        .read = fixture.source,
        .edition = .rust2021,
        .cfg = cfg.appleSilicon,
    });
    try t.expectEqual(0, c.faults().len);
    try t.expectEqual(1, c.langItems().len);
    try t.expectEqualStrings("example", c.text(c.langItems()[0].name));
    try t.expectEqual(2, c.diagnosticItems().len);
    for (c.diagnosticItems()) |entry| {
        const expected = if (entry.def == c.langItems()[0].def) "example_tag" else "kept";
        try t.expectEqualStrings(expected, c.text(entry.name));
    }
    var names: usize = 0;
    for (c.rows.items(.name), c.metadata.items) |name, m| {
        const given: ?Str = if (eq(c.text(name), "fourth"))
            "made_out"
        else if (eq(c.text(name), "fifth"))
            "given"
        else
            null;
        try t.expectEqual(given == null, m.export_name == null);
        if (given) |x| try t.expectEqualStrings(x, c.text(m.export_name.?));
        if (eq(c.text(name), "SIXTH")) {
            try t.expectEqualStrings("made_at", c.text(m.link_section.?));
        } else {
            try t.expectEqual(null, m.link_section);
        }
        const expected = if (eq(c.text(name), "first")) "plain" else if (eq(c.text(name), "second")) "made_up" else {
            try t.expectEqual(null, m.link_name);
            continue;
        };
        try t.expectEqualStrings(expected, c.text(m.link_name.?));
        names += 1;
    }
    try t.expectEqual(2, names);
}

/// The attributes of which the first counts, each a field of `Attrs`.
const Name = enum { link_name, export_name, link_section };

// Macro imports need the completed item scope. Literal attributes remain
// available during collection, including for builtins used by item macros.
pub fn finish(c: *Crate, d: ids.Def) !void {
    const m = c.metadata.items[d.index];
    if (!m.deferred) return;
    m.deferred = false;
    var seen: std.EnumSet(Name) = .empty;
    for (m.places) |at| {
        const t = c.ast(at.buffer);
        if (t.tag(at.node) != .attr) continue;
        const attr = t.as(.attr, at.node);
        const path = t.as(.path, attr.path);
        if (path.global != .no or path.segments.len != 1) continue;
        const v = c.view(at.buffer);
        const name = v.word(@backingInt(t.token(t.list(path.segments)[0])));
        const lang = eq(name, lang_word);
        const names = meta.stringToEnum(Name, name);
        if (!lang and names == null and !eq(name, "rustc_diagnostic_item")) continue;
        if (names) |n| {
            if (seen.contains(n)) continue;
            seen.insert(n);
        }
        const start = @backingInt(attr.args.start);
        const end = @backingInt(attr.args.end);
        if (start >= end or v.tokens.tags[start] != .eq) continue;
        const r = (cfg.Range{ .start = start + 1, .end = end }).ungroup(v);
        if (r.end - r.start == 1) continue;
        const slot = if (names) |n| switch (n) {
            inline else => |x| &@field(m, @tagName(x)),
        } else if (lang) &m.lang else &m.diagnostic;
        if (names == null and slot.* != null) {
            try c.fault(at, .duplicate, name);
            continue;
        }
        const value = @import("builtin/input.zig").message(c, c.scope(d), at, v, r.start, r.end) catch |err| {
            if (err == error.OutOfMemory) return error.OutOfMemory;
            if (err == error.BuiltinReported) continue;
            if (err == error.EagerRecursionLimit) {
                try c.fault(at, .recursion_limit, name);
                continue;
            }
            try c.fault(at, .gap, @errorName(err));
            continue;
        };
        if (value.len == 0 and names != null and names != .link_name) {
            try c.fault(at, .invalid_attribute, name);
            continue;
        }
        const sym = try c.intern(value);
        slot.* = sym;
        if (names != null) continue;
        const entries = if (lang) &c.langs else &c.diagnostics;
        try entries.append(c.a, .{ .name = sym, .def = d });
    }
}

test "rust.builtin registered tools, macro_escape and unregistered paths" {
    const fixture = struct {
        fn read(_: A, source: Str) anyerror!Str {
            return source;
        }
    };
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    for ([_]struct { Str, []const Str }{
        .{ "#[blaze::limit(alloc, alloc)] fn f(){}", &.{"an effect may appear only once in this list"} },
        .{ "#![blaze::may(io)]", &.{"#[blaze::may] requires a function"} },
        .{ "#[blaze::literal(x)] const fn f(){}", &.{"expected #[blaze::literal]"} },
        .{ "#[blaze::literal] #[blaze::literal] const fn f(){}", &.{"#[blaze::literal]"} },
        .{ "#[blaze::literal] struct S;", &.{"#[blaze::literal] requires an inherent fn"} },
        .{ "#![register_tool(prove, check)] #[prove::spec(x > 1)] fn f(){} #[check::off] struct S;", &.{} },
        .{ "#![register_tool(prove)] #[check::off] fn f(){}", &.{"off"} },
        .{ "#[macro_escape] mod m { macro_rules! make { () => { fn made(){} } } } make!();", &.{} },
        .{ "mod m { #![macro_escape] macro_rules! make { () => { fn made(){} } } } make!();", &.{} },
        .{ "#[macro_escape(make)] mod m {}", &.{"macro_escape"} },
        .{ "#![register_tool = \"prove\"] fn f(){}", &.{"register_tool"} },
    }) |case| {
        const c = try @import("crate.zig").build(a, .{
            .symbols = symbols,
            .id = @fromBackingInt(0),
            .name = "sample",
            .file = case[0],
            .read = fixture.read,
            .edition = .rust2021,
        });
        try t.expectEqual(case[1].len, c.faults().len);
        for (case[1], c.faults()) |want, fault| try t.expectEqualStrings(want, fault.text);
    }
}

test "rust.names what no path names, or only a procedural macro uses to run, is not part of the program" {
    const testing = std.testing;
    const front = @import("crate.zig");
    const fixture = struct {
        fn read(_: A, source: Str) anyerror!Str {
            return source;
        }
    };
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(front.Symbols);
    try syms.init(a);
    defer syms.deinit();
    const Made = struct { name: Str, text: Str = "", deps: []const usize = &.{}, sees: ?bool = null };
    const crates = [_]Made{
        .{ .name = "used", .text = "pub struct S;" },
        .{
            .name = "macros",
            .text = "use used::S; #[proc_macro] pub fn build(i: S) -> S { i }",
            .deps = &.{0},
            .sees = true,
        },
        .{ .name = "plain", .text = "fn f() { let _ = used::S; }", .deps = &.{0}, .sees = true },
        .{ .name = "only", .text = "use macros::build;", .deps = &.{1}, .sees = false },
        .{ .name = "above", .text = "extern crate only;", .deps = &.{3}, .sees = false },
        .{ .name = "first", .text = "use macros::build; use plain as p;", .deps = &.{ 1, 2 }, .sees = true },
        .{ .name = "direct", .text = "use macros::build; type T = ::used::S;", .deps = &.{ 1, 0 }, .sees = true },
        .{ .name = "last", .text = "use {plain as p, above as a};", .deps = &.{ 2, 4 }, .sees = true },
        .{ .name = "idle", .text = "mod used { pub struct S; } type T = used::S;", .deps = &.{ 0, 2 }, .sees = false },
    };
    var built: [crates.len]Crate = undefined;
    for (crates, &built, 0..) |x, *c, i| {
        errdefer std.debug.print("{s}\n", .{x.name});
        const deps = try a.alloc(front.Dependency, x.deps.len);
        for (deps, x.deps) |*dep, at| dep.* = .{ .name = crates[at].name, .crate = &built[at] };
        c.* = try front.build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(@as(u32, @intCast(i))),
            .name = x.name,
            .file = x.text,
            .read = fixture.read,
            .edition = .rust2021,
            .deps = deps,
        });
        if (x.sees) |want| try testing.expectEqual(want, c.sees(built[0].options.id));
    }
}

test "rust.names a procedural macro is imported by name, and a call waits for its output" {
    const testing = std.testing;
    const front = @import("crate.zig");
    const fixture = struct {
        fn read(_: A, source: Str) anyerror!Str {
            return source;
        }
    };
    const macros =
        "pub struct S; #[proc_macro] pub fn build(i: S) -> S { i } #[proc_macro_attribute] pub fn wrap(_: S, i: S) -> S { i } #[proc_macro_derive(Show, attributes(show))] pub fn derive_show(i: S) -> S { i }";
    for ([_]struct { Str, ?Str }{
        .{ "pub use m::{Show, build, wrap}; pub use m::*;", null },
        .{ "#[macro_use] extern crate m;", null },
        .{ "mod f { pub fn wrap() {} } pub use f::wrap; pub use m::wrap;", null },
        .{ "use m::derive_show;", "derive_show" },
        .{ "use m::Shown;", "Shown" },
        .{ "use m::Show; #[derive(Show)] struct A;", "Show" },
        .{ "m::build!();", "build: MissingMacroOutput" },
        .{ "use m::wrap; #[wrap] fn f() {}", "wrap" },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const syms = try a.create(front.Symbols);
        try syms.init(a);
        defer syms.deinit();
        const m = try a.create(Crate);
        m.* = try front.build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(0),
            .name = "m",
            .file = macros,
            .read = fixture.read,
            .edition = .rust2021,
        });
        try testing.expectEqual(0, m.faults().len);
        const c = try front.build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(1),
            .name = "sample",
            .file = case[0],
            .read = fixture.read,
            .edition = .rust2021,
            .deps = &.{.{ .name = "m", .crate = m }},
        });
        errdefer for (c.faults()) |f| std.debug.print("{t} {s}\n", .{ f.code, f.text });
        try testing.expectEqual(@as(usize, @intFromBool(case[1] != null)), c.faults().len);
        if (case[1]) |text| try testing.expectEqualStrings(text, c.faults()[0].text);
    }
}
