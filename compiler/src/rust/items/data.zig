const std = @import("std");
const ids = @import("../ids.zig");
const Def = ids.Def;
const defs = @import("../names/defs.zig");
const Tokens = @import("../syntax/tokens.zig").Tokens;
const Tag = @import("../syntax/tokens.zig").Tag;
const ty = @import("../types/ty.zig");
const Context = @import("context.zig").Context;
const paths = @import("paths.zig");
const query = @import("../types/query.zig");
const Error = query.Error;
const Adt = query.Adt;
const attrs = @import("../names/attrs.zig");
const mem = std.mem;

const feature_word = "feature";

const Group = enum {
    fields,
    associated,

    fn accepts(group: Group, kind: defs.Kind) bool {
        return switch (group) {
            .fields => kind == .field,
            .associated => kind == .assoc_type or kind == .assoc_fn or kind == .assoc_const,
        };
    }
};

// Usually a single run in the definitions, even after cfg and expansion.
pub fn members(q: anytype, d: Def, group: Group) Error![]const Def {
    const children = q.children(d);
    var first: usize = children.len;
    var last: usize = 0;
    var count: usize = 0;
    for (children, 0..) |child, i| {
        if (!group.accepts(q.kind(child))) continue;
        first = @min(first, i);
        last = i + 1;
        count += 1;
    }
    if (count == 0) return &.{};
    if (last - first == count) return children[first..last];
    const out = try q.a.alloc(Def, count);
    var at: usize = 0;
    for (children[first..last]) |child| {
        if (!group.accepts(q.kind(child))) continue;
        out[at] = child;
        at += 1;
    }
    return out;
}

fn variant(q: anytype, d: Def) Error!Adt.Variant {
    const node = q.node(d);
    const data = switch (node) {
        inline .variant, .item_struct, .item_union => |x| x.data,
        else => return q.fail(d, "missing variant data"),
    };
    var out: Adt.Variant = .{
        .def = d,
        .shape = switch (q.source(d).tree.tag(data)) {
            .data_tuple => .tuple,
            .data_record => .record,
            .data_unit => .unit,
            else => return q.fail(d, "unknown variant shape"),
        },
        .constructor = null,
        .fields = try members(q, d, .fields),
        .discriminant = .previous_plus_one,
    };
    for (q.children(d)) |child| {
        if (q.kind(child) != .constructor) continue;
        if (out.shape == .record) return q.fail(d, "record constructor");
        if (out.constructor != null) return q.fail(d, "duplicate constructor");
        out.constructor = child;
    }
    if (out.shape != .record and out.constructor == null)
        return q.fail(d, "missing constructor");
    if (out.shape == .unit and out.fields.len != 0)
        return q.fail(d, "unit variant with fields");
    if (node == .variant and node.variant.discriminant != .none) {
        const value = q.find(d, node.variant.discriminant) orelse return q.fail(d, "missing discriminant");
        if (q.kind(value) != .anon_const) return q.fail(d, "discriminant definition kind");
        out.discriminant = .{ .explicit = value };
    }
    return out;
}

pub fn adt(q: anytype, d: Def) Error!Adt {
    var out: Adt = .{
        .kind = switch (q.kind(d)) {
            .enum_ => .enum_,
            .struct_ => .struct_,
            .union_ => .union_,
            else => return q.fail(d, "expected ADT"),
        },
        .variants = &.{},
        .repr = .{},
    };
    if (out.kind == .enum_) {
        var count: usize = 0;
        for (q.children(d)) |child| {
            if (q.kind(child) == .variant) count += 1;
        }
        const variants = try q.a.alloc(Adt.Variant, count);
        var i: usize = 0;
        for (q.children(d)) |child| {
            if (q.kind(child) != .variant) continue;
            variants[i] = try variant(q, child);
            i += 1;
        }
        out.variants = variants;
    } else {
        const node = q.node(d);
        out.sealed = if (out.kind == .struct_) node.item_struct.sealed == .yes else node.item_union.sealed == .yes;
        const one = try q.a.alloc(Adt.Variant, 1);
        one[0] = try variant(q, d);
        out.variants = one;
    }
    if (q.langOf(d)) |item| switch (item) {
        .phantom_data => out.flags.phantom_data = true,
        .owned_box => out.flags.owned_box = true,
        .manually_drop => out.flags.manually_drop = true,
        .unsafe_cell => out.flags.unsafe_cell = true,
        .maybe_dangling => out.flags.maybe_dangling = true,
        else => {},
    };
    for (out.variants) |v| {
        for (v.fields) |f| {
            if (q.node(f).field.flags.is_unsafe) out.flags.unsafe_fields = true;
        }
    }
    var hints: Hints = .{};
    for (q.attrs(d)) |p| {
        var attr = Attribute.get(q, d, p) orelse continue;
        if (attr.is("fundamental")) out.flags.fundamental = true;
        if (attr.is("non_exhaustive")) out.flags.non_exhaustive = true;
        // Only the processor knows its size.
        if (attr.is("rustc_scalable_vector")) out.repr.scalable = true;
        if (attr.is("repr")) try attr.representation(q, d, &out.repr, &hints);
    }
    const repr = out.repr;
    if (repr.pack != null and repr.alignment != null) return q.fail(d, "E0587");
    if (repr.transparent and
        (repr.c or hints.rust or repr.int != null or repr.pack != null or repr.alignment != null or repr.simd))
        return q.fail(d, "E0692");
    // This is no lint, so nothing allows it.
    if (hints.rust and (repr.c or repr.simd or repr.int != null)) return q.fail(d, "E0566");
    if (hints.conflict(&out) and !@import("../names/lints.zig").mayMixLayouts(q, d)) return q.fail(d, "E0566");
    if (out.kind != .enum_ and repr.int != null) return q.fail(d, "E0517");
    if (out.kind != .struct_ and repr.simd) return q.fail(d, "E0517");
    return out;
}

/// What `Adt.Repr` does not say of the attributes that it comes from.
const Hints = struct {
    rust: bool = false,
    several_ints: bool = false,

    /// Whether the attributes ask for two layouts. Of two integers the last one counts, and an integer or `simd` counts
    /// before `C`. For an enum that has more than unit variants, `C` and an integer are one layout.
    fn conflict(hints: Hints, out: *const Adt) bool {
        const repr = out.repr;
        return hints.several_ints or (repr.c and (repr.simd or (repr.int != null and out.unitOnly())));
    }
};

const Attribute = struct {
    name: ids.Symbol,
    tokens: *const Tokens,
    at: usize,
    end: usize,

    fn get(q: anytype, d: Def, p: defs.Place) ?Attribute {
        const src = q.src(d, p);
        const name = attrs.wordOf(&src.tree, &src.tokens, p.node) orelse return null;
        const args = src.tree.as(.attr, p.node).args;
        return .{
            .name = name,
            .tokens = &src.tokens,
            .at = @backingInt(args.start),
            .end = @backingInt(args.end),
        };
    }

    /// Steps over the marks of a macro's fragment: `#[repr($t)]` with `$t: ty` is `#[repr(u8)]`.
    fn unmark(self: *Attribute) void {
        while (self.at < self.end) switch (self.tokens.tags[self.at]) {
            .open_none, .close_none => self.at += 1,
            else => return,
        };
    }

    fn is(self: Attribute, comptime name: []const u8) bool {
        return self.name == @import("../symbols.zig").known(name);
    }

    fn eat(self: *Attribute, tag: Tag) bool {
        self.unmark();
        if (self.at == self.end or self.tokens.tags[self.at] != tag) return false;
        self.at += 1;
        return true;
    }

    fn word(self: *Attribute, q: anytype) ?[]const u8 {
        self.unmark();
        if (self.at == self.end) return null;
        const token = self.at;
        self.at += 1;
        return q.text(self.tokens.text.at(token));
    }

    /// What follows its opening parenthesis.
    fn alignment(self: *Attribute, q: anytype, d: Def) Error!u32 {
        const value = @import("../syntax/scale.zig").unsigned(u32, self.word(q) orelse "", 0) catch return unread(q, d);
        if (!self.eat(.r_paren)) return unread(q, d);
        return value;
    }

    /// `names/shapes.zig` has refused what no `repr` takes, but the item is asked for all the same.
    fn unread(q: anytype, d: Def) Error {
        return q.fail(d, "arguments of repr");
    }

    fn representation(self: *Attribute, q: anytype, d: Def, repr: *Adt.Repr, hints: *Hints) Error!void {
        if (!self.eat(.l_paren)) return unread(q, d);
        while (!self.eat(.r_paren)) {
            const key = self.word(q) orelse return unread(q, d);
            if (mem.eql(u8, key, "align")) {
                if (!self.eat(.l_paren)) return unread(q, d);
                repr.alignment = @max(repr.alignment orelse 1, try self.alignment(q, d));
            } else if (mem.eql(u8, key, "packed")) {
                const pack = if (self.eat(.l_paren)) try self.alignment(q, d) else 1;
                repr.pack = @min(repr.pack orelse pack, pack);
            } else if (mem.eql(u8, key, "C")) {
                repr.c = true;
            } else if (mem.eql(u8, key, "Rust")) {
                hints.rust = true;
            } else if (mem.eql(u8, key, "transparent")) {
                repr.transparent = true;
            } else if (mem.eql(u8, key, "simd")) {
                repr.simd = true;
            } else {
                const prim = std.meta.stringToEnum(ty.Prim, key) orelse return unread(q, d);
                switch (prim) {
                    .i8, .i16, .i32, .i64, .i128, .isize, .u8, .u16, .u32, .u64, .u128, .usize => {},
                    .bool, .char, .str, .never, .f16, .f32, .f64, .f128 => return unread(q, d),
                }
                if (repr.int != null) hints.several_ints = true;
                repr.int = prim;
            }
            if (!self.eat(.comma)) {
                if (!self.eat(.r_paren)) return unread(q, d);
                break;
            }
        }
        self.unmark();
        if (self.at != self.end) return unread(q, d);
    }
};

pub fn trait(q: anytype, d: Def) Error!query.Trait {
    var out: query.Trait = .{ .items = try members(q, d, .associated), .flags = .{} };
    switch (q.node(d)) {
        .item_trait => |x| {
            out.flags.auto = x.flags.is_auto;
            out.flags.unsafe_ = x.flags.is_unsafe;
            out.flags.const_ = x.flags.is_const;
        },
        .item_trait_alias => {},
        else => return q.fail(d, "expected trait"),
    }
    for (q.attrs(d)) |p| {
        var attr = Attribute.get(q, d, p) orelse continue;
        inline for (.{
            .{ "fundamental", "fundamental" },
            .{ "marker", "marker" },
            .{ "const_trait", "const_" },
            .{ "rustc_coinductive", "coinductive" },
            .{ "rustc_paren_sugar", "paren_sugar" },
            .{ "rustc_specialization_trait", "specialization" },
            .{ "rustc_unsafe_specialization_marker", "specialization" },
            .{ "rustc_deny_explicit_impl", "deny_explicit_impl" },
            .{ "rustc_dyn_incompatible_trait", "no_object" },
        }) |entry| {
            if (attr.is(entry[0])) @field(out.flags, entry[1]) = true;
        }
        if (attr.is("rustc_skip_during_method_dispatch")) {
            if (!attr.eat(.l_paren)) return q.fail(d, "method dispatch attribute");
            while (!attr.eat(.r_paren)) {
                const target = attr.word(q) orelse return q.fail(d, "method dispatch target");
                if (mem.eql(u8, target, "array")) {
                    out.flags.skip_array_method = true;
                } else if (mem.eql(u8, target, "boxed_slice")) {
                    out.flags.skip_boxed_slice_method = true;
                } else return q.fail(d, "method dispatch target");
                if (!attr.eat(.comma)) {
                    if (!attr.eat(.r_paren)) return q.fail(d, "method dispatch attribute");
                    break;
                }
            }
            if (attr.at != attr.end) return q.fail(d, "method dispatch trailing tokens");
        }
    }
    return out;
}

pub fn impl(q: anytype, d: Def) Error!query.Impl {
    const x = switch (q.node(d)) {
        .item_impl => |node| node,
        else => return q.fail(d, "expected impl"),
    };
    var out: query.Impl = .{
        .self = try q.typeOf(d),
        .items = try members(q, d, .associated),
        .trait = null,
        .has_defaults = x.flags.is_default,
    };
    if (x.trait != .none) {
        var header: u32 = @import("generics.zig").implSelfRegions(q, d);
        var c: Context = .{ .impl_region = &header, .shown = true };
        const tr = try paths.traitRef(q, d, &c, x.trait, out.self);
        out.trait = .{
            .def = tr.def,
            .args = tr.args,
            .polarity = if (x.flags.is_negative) .negative else .positive,
            .constness = if (x.flags.is_const) .const_ else .not,
            .any_lifetimes = try @import("../types/outlives.zig").takesAny(q.types, tr.args),
        };
    } else if (x.flags.is_negative) return q.fail(d, "negative inherent impl");
    for (out.items) |member| {
        switch (q.node(member)) {
            inline .item_fn, .item_type, .item_const => |item| out.has_defaults = out.has_defaults or
                item.flags.is_default,
            else => return q.fail(member, "associated item syntax"),
        }
    }
    return out;
}

pub fn hasAttribute(q: anytype, d: Def, name: attrs.Asked) bool {
    return q.asked(d).contains(name);
}

/// Whether `d` is the function with this name that the compiler itself gives a body.
pub fn intrinsic(q: anytype, d: Def, name: []const u8) bool {
    return !d.isMade() and
        q.kind(d) == .fn_ and
        mem.eql(u8, q.text(q.name(d)), name) and
        hasAttribute(q, d, .rustc_intrinsic);
}

/// Whether the body that the trait gives `d` is behind a feature that the crate of `user` has not enabled.
pub fn hiddenDefault(q: anytype, d: Def, user: Def) Error!bool {
    if (d.crate == user.crate or !hasAttribute(q, d, .rustc_default_body_unstable)) return false;
    for (q.attrs(d)) |p| {
        var attr = Attribute.get(q, d, p) orelse continue;
        if (!attr.is("rustc_default_body_unstable")) continue;
        while (attr.at < attr.end) {
            if (mem.eql(u8, attr.word(q).?, feature_word)) {
                if (!attr.eat(.eq)) return true;
                const written = attr.word(q) orelse return true;
                return !try q.enables(user, mem.trim(u8, written, "\""));
            }
        }
    }
    return true;
}

pub const Inlining = enum { auto, hint, always, never };

/// What `#[inline]` on `d` asks for.
pub fn inlining(q: anytype, d: Def) Inlining {
    if (!hasAttribute(q, d, .@"inline")) return .auto;
    for (q.attrs(d)) |p| {
        var attr = Attribute.get(q, d, p) orelse continue;
        if (!attr.is("inline")) continue;
        if (!attr.eat(.l_paren)) return .hint;
        const asked = attr.word(q) orelse return .hint;
        if (mem.eql(u8, asked, "never")) return .never;
        return if (mem.eql(u8, asked, "always")) .always else .hint;
    }
    return .auto;
}

/// Whether only a crate that calls `d` holds its code.
pub fn inlined(q: anytype, d: Def) bool {
    return switch (inlining(q, d)) {
        .hint, .always => true,
        .auto, .never => false,
    };
}

/// Whether an unused static stays in the program: `#[used]`, but not `#[used(compiler)]`, which leaves it to the
/// linker.
pub fn linkerKeeps(q: anytype, d: Def) bool {
    if (!hasAttribute(q, d, .used)) return false;
    for (q.attrs(d)) |p| {
        var attr = Attribute.get(q, d, p) orelse continue;
        if (!attr.is("used")) continue;
        if (!attr.eat(.l_paren)) return true;
        if (!mem.eql(u8, attr.word(q) orelse return true, "compiler")) return true;
    }
    return false;
}

/// The first attribute of `d` that `allowed` does not name. One with a path belongs to a tool.
pub fn attributeOutside(q: anytype, d: Def, allowed: []const []const u8) ?[]const u8 {
    for (q.attrs(d)) |p| {
        const attr = Attribute.get(q, d, p) orelse continue;
        const name = q.text(attr.name);
        for (allowed) |x| {
            if (mem.eql(u8, x, name)) break;
        } else return name;
    }
    return null;
}

/// The feature without which no constant may use `d`.
pub fn constFeature(q: anytype, d: Def) ?[]const u8 {
    return feature(q, d, .rustc_const_unstable);
}

/// The feature in `#[<name>(feature = "...")]`.
pub fn feature(q: anytype, d: Def, comptime name: attrs.Asked) ?[]const u8 {
    if (!hasAttribute(q, d, name)) return null;
    for (q.attrs(d)) |p| {
        var attr = Attribute.get(q, d, p) orelse continue;
        if (!attr.is(@tagName(name))) continue;
        while (attr.word(q)) |word| {
            if (mem.eql(u8, word, feature_word) and attr.eat(.eq)) {
                return mem.trim(u8, attr.word(q) orelse return null, "\"");
            }
        }
    }
    return null;
}

/// Whether `#[target_feature(enable = "a,b")]` on `d` names one that `gives` this one. Ask `processor.has`.
pub fn targetFeature(q: anytype, d: Def, name: []const u8, gives: *const fn ([]const u8, []const u8) bool) bool {
    if (!hasAttribute(q, d, .target_feature)) return false;
    for (q.attrs(d)) |p| {
        var attr = Attribute.get(q, d, p) orelse continue;
        if (!attr.is("target_feature") or !attr.eat(.l_paren)) continue;
        while (attr.word(q)) |word| {
            if (!mem.eql(u8, word, "enable") or !attr.eat(.eq)) break;
            var each = mem.splitScalar(u8, mem.trim(u8, attr.word(q) orelse break, "\""), ',');
            while (each.next()) |x| if (gives(x, name)) return true;
            if (!attr.eat(.comma)) break;
        }
    }
    return false;
}

/// `#[cfg(test)]` and nothing else in it.
pub fn underTest(q: anytype, d: Def) bool {
    for (q.attrs(d)) |p| {
        var attr = Attribute.get(q, d, p) orelse continue;
        if (!attr.is("cfg") or !attr.eat(.l_paren)) continue;
        if (mem.eql(u8, attr.word(q) orelse continue, "test") and attr.eat(.r_paren)) return true;
    }
    return false;
}

/// Whether `d` has `#[attribute(.., name, ..)]`.
pub fn lists(q: anytype, d: Def, comptime attribute: []const u8, name: []const u8) bool {
    for (q.attrs(d)) |p| {
        var attr = Attribute.get(q, d, p) orelse continue;
        if (!attr.is(attribute) or !attr.eat(.l_paren)) continue;
        while (!attr.eat(.r_paren)) {
            const word = attr.word(q) orelse break;
            if (mem.eql(u8, word, name)) return true;
            if (!attr.eat(.comma)) break;
        }
    }
    return false;
}

pub const FeatureSet = std.StringArrayHashMapUnmanaged(void);

/// The names in `#![feature(..)]` on a crate root.
pub fn enabledFeatures(q: anytype, a: mem.Allocator, root: Def, out: *FeatureSet) !void {
    for (q.attrs(root)) |p| {
        var attr = Attribute.get(q, root, p) orelse continue;
        if (!attr.is(feature_word) or !attr.eat(.l_paren)) continue;
        while (!attr.eat(.r_paren)) {
            try out.put(a, attr.word(q) orelse break, {});
            _ = attr.eat(.comma);
        }
    }
}

/// Removes every name that a stability attribute of `d` declares.
pub fn declaredFeatures(q: anytype, d: Def, missing: *FeatureSet) void {
    for (q.attrs(d)) |p| {
        var attr = Attribute.get(q, d, p) orelse continue;
        if (attr.is("cfg") or attr.is("cfg_attr")) continue;
        while (attr.word(q)) |word| {
            if (!mem.eql(u8, word, feature_word) or !attr.eat(.eq)) continue;
            _ = missing.swapRemove(mem.trim(u8, attr.word(q) orelse continue, "\""));
        }
    }
}
