//! The arguments that each attribute of the compiler takes. `rustc` reads the same shapes, so a row here is the
//! one place that says what `#[inline]`, `#[repr]` or `#[link]` may hold. Whoever reads the attribute relies on it.
const std = @import("std");
const tt = @import("tt.zig");
const Range = @import("cfg.zig").Range;
const model = @import("../package/model.zig");
const Str = []const u8;
const Code = @import("defs.zig").Code;
const eq = std.mem.eql;
const mem = std.mem;

const feature = "feature";

const Value = union(enum) {
    none,
    text,
    /// Text that is one of these.
    of: []const Str,
    /// Signed names with commas between.
    modifiers: []const Str,
    /// `(8)`, which `packed` can leave out.
    alignment: enum { required, optional },
    /// One condition, as in `cfg`.
    predicate,
};
const Key = struct { Str, Value };

fn words(comptime names: []const Str) []const Key {
    comptime var out: [names.len]Key = undefined;
    for (names, &out) |n, *k| k.* = .{ n, .none };
    const done = out;
    return &done;
}

/// What stands without a list: nothing, or `= ".."`. `rustc` only warns about a value that `ignored` allows.
const Bare = struct { word: bool = false, value: enum { none, text, ignored } = .none };

const Shape = union(enum) {
    word,
    text: struct { word: bool = false, of: ?[]const Str = null },
    /// One argument in parentheses.
    one: struct {
        bare: Bare = .{},
        keys: []const Key = &.{},
        number: bool = false,
        extra: Code = .malformed_attribute,
    },
    /// Any number of arguments. Without `keys` each is a name. `needs` says what is wrong without the first ones.
    list: struct {
        bare: Bare = .{},
        keys: ?[]const Key = null,
        least: usize = 0,
        again: bool = false,
        needs: []const Code = &.{},
        extra: Code = .attribute_arguments,
    },
    numbers,
    /// `arm::a32`
    instruction_set,
    /// `(Name, attributes(a, b))`
    derive: Bare,
    lints,
    doc,
    /// Whatever is in the list, `rustc` warns about.
    loose,
};

const kinds = [_]Str{ "dylib", "static", "framework", "raw-dylib", "link-arg" };
const repr = words(&.{
    "C",    "Rust",  "transparent", "simd", "i8",  "i16", "i32",
    "i64",  "i128",  "isize",       "u8",   "u16", "u32", "u64",
    "u128", "usize",
}) ++
    [_]Key{ .{ "align", .{ .alignment = .required } }, .{ "packed", .{ .alignment = .optional } } };
const link = [_]Key{
    .{ "name", .text },
    .{ "kind", .{ .of = &kinds } },
    .{ "cfg", .predicate },
    .{ "modifiers", .{ .modifiers = &.{ "bundle", "verbatim", "whole-archive", "as-needed", "export-symbols" } } },
    .{ "wasm_import_module", .text },
    .{ "import_name_type", .text },
};
const stable = [_]Key{ .{ feature, .text }, .{ "since", .text } };
const unstable = [_]Key{
    .{ feature, .text },    .{ "issue", .text }, .{ "reason", .text }, .{ "implied_by", .text },
    .{ "old_name", .text },
};

const shapes = std.StaticStringMap(Shape).initComptime(blk: {
    @setEvalBranchQuota(20_000);
    var out: []const struct { Str, Shape } = &.{
        .{ "must_use", .{ .text = .{ .word = true } } },
        .{ "must_not_suspend", .{ .text = .{ .word = true } } },
        .{ "rustc_macro_transparency", .{ .text = .{ .of = &.{ "transparent", "semiopaque", "opaque" } } } },
        .{ "windows_subsystem", .{ .text = .{ .of = &.{ "windows", "console" } } } },
        .{
            "linkage",
            .{ .text = .{ .of = &.{
                "weak",     "weak_odr",     "extern_weak", "available_externally",
                "linkonce", "linkonce_odr",
            } } },
        },
        .{
            "inline",
            .{ .one = .{ .bare = .{ .word = true, .value = .ignored }, .keys = words(&.{ "always", "never" }) } },
        },
        .{
            "used",
            .{ .one = .{ .bare = .{ .word = true, .value = .ignored }, .keys = words(&.{ "compiler", "linker" }) } },
        },
        .{ "coverage", .{ .one = .{ .keys = words(&.{ "on", "off" }) } } },
        .{ "optimize", .{ .one = .{ .keys = words(&.{ "size", "speed", "none" }) } } },
        .{
            "collapse_debuginfo",
            .{ .one = .{ .keys = words(&.{ "yes", "no", "external" }), .extra = .attribute_arguments } },
        },
        .{
            "should_panic",
            .{ .one = .{ .bare = .{ .word = true, .value = .text }, .keys = &.{.{ "expected", .text }} } },
        },
        .{
            "debugger_visualizer",
            .{ .one = .{ .keys = &.{ .{ "natvis_file", .text }, .{ "gdb_script_file", .text } } } },
        },
        .{ "link_ordinal", .{ .one = .{ .number = true } } },
        .{
            "rustc_unroll",
            .{ .one = .{ .bare = .{ .word = true }, .keys = words(&.{ "full", "never" }), .number = true } },
        },
        .{
            "rustc_assert_variance",
            .{ .one = .{ .keys = words(&.{ "bivariant", "covariant", "contravariant", "invariant" }) } },
        },
        .{ "rustc_deprecated_safe_2024", .{ .one = .{ .keys = &.{.{ "audit_that", .text }} } } },
        .{ "instruction_set", .instruction_set },
        .{ "repr", .{ .list = .{ .keys = repr } } },
        .{ "link", .{ .list = .{ .keys = &link } } },
        .{
            "deprecated",
            .{ .list = .{
                .bare = .{ .word = true, .value = .text },
                .keys = &.{ .{ "since", .text }, .{ "note", .text }, .{ "suggestion", .text } },
            } },
        },
        .{
            "target_feature",
            .{ .list = .{ .keys = &.{.{ "enable", .text }}, .again = true, .extra = .malformed_attribute } },
        },
        .{
            "unstable_removed",
            .{ .list = .{
                .keys = &.{ .{ feature, .text }, .{ "reason", .text }, .{ "link", .text }, .{ "since", .text } },
                .least = 4,
            } },
        },
        .{
            "rustc_skip_during_method_dispatch",
            .{ .list = .{ .keys = words(&.{ "array", "boxed_slice" }), .least = 1 } },
        },
        .{ "rustc_must_implement_one_of", .{ .list = .{ .least = 2, .extra = .malformed_attribute } } },
        .{ feature, .{ .list = .{} } },
        .{ "register_tool", .{ .list = .{} } },
        .{ "macro_use", .{ .list = .{ .bare = .{ .word = true } } } },
        .{ "macro_export", .loose },
        .{ "proc_macro_derive", .{ .derive = .{} } },
        .{ "rustc_builtin_macro", .{ .derive = .{ .word = true } } },
        .{ "rustc_legacy_const_generics", .numbers },
        .{ "doc", .doc },
    };
    for (.{ "stable", "rustc_const_stable" }) |n| {
        out = out ++
            .{.{ n, Shape{ .list = .{ .keys = &stable, .needs = &.{ .attribute_feature, .attribute_since } } } }};
    }
    for (.{ "unstable", "rustc_const_unstable" }) |n| {
        out = out ++ .{.{ n, Shape{ .list = .{ .keys = &unstable, .needs = &.{.attribute_feature} } } }};
    }
    for (.{ "rustc_align", "rustc_align_static" }) |n| {
        out = out ++ .{.{ n, Shape{ .one = .{ .number = true, .extra = .attribute_alignment } } }};
    }
    for (std.meta.fieldNames(model.Level)) |n| out = out ++ .{.{ n, Shape.lints }};
    for (.{
        "cfi_encoding",             "link_name",  "link_section",          "export_name",
        "crate_type",               "crate_name", "recursion_limit",       "type_length_limit",
        "pattern_complexity_limit", "lang",       "rustc_diagnostic_item", "rustc_doc_primitive",
        "move_size_limit",
    }) |n| out = out ++ .{.{ n, Shape{ .text = .{} } }};
    for (.{
        "cold",                     "track_caller",               "non_exhaustive",
        "no_mangle",                "thread_local",               "naked",
        "automatically_derived",    "fundamental",                "marker",
        "allow_internal_unsafe",    "ffi_pure",                   "ffi_const",
        "no_link",                  "no_implicit_prelude",        "no_std",
        "no_core",                  "no_main",                    "no_builtins",
        "may_dangle",               "needs_allocator",            "panic_runtime",
        "needs_panic_runtime",      "compiler_builtins",          "default_lib_allocator",
        "coroutine",                "proc_macro",                 "rustc_splat",
        "rustc_paren_sugar",        "rustc_specialization_trait", "rustc_inherit_overflow_checks",
        "rustc_preserve_ub_checks", "rustc_no_implicit_autorefs", "rustc_pass_by_value",
        "rustc_nounwind",           "rustc_intrinsic",            "rustc_coherence_is_core",
        "rustc_allocator",          "rustc_std_internal_symbol",  "rustc_main",
    }) |n| out = out ++ .{.{ n, Shape.word }};
    break :blk out[0..out.len].*;
});

/// The arguments are the tokens from `start` to `end`: nothing, `= value` or a list in parentheses.
pub fn hostLink(v: tt.View, start: u32, end: u32) bool {
    const tags = v.tokens.tags[start..end];
    return (tags.len == 5 or (tags.len == 6 and tags[4] == .comma)) and
        tags[0] == .l_paren and tags[tags.len - 1] == .r_paren and
        eq(u8, v.word(start + 1), "kind") and tags[2] == .eq and
        (tags[3] == .str_lit or tags[3] == .raw_str_lit) and eq(u8, inside(v.word(start + 3)), "host");
}

pub fn namesLint(v: tt.View, start: u32, end: u32, lint: model.Lint) bool {
    const r: Reader = .{ .v = v, .all = .{ .start = start, .end = end } };
    var items = r.list(r.all) orelse return false;
    while (items.next()) |item| {
        const name = r.lintName(item) orelse continue;
        if (lint.answers(name)) return true;
    }
    return false;
}

pub fn check(v: tt.View, name: Str, start: u32, end: u32, unchecked_lints: *bool) ?Code {
    const shape = shapes.get(name) orelse return null;
    const r: Reader = .{ .v = v, .all = .{ .start = start, .end = end } };
    return switch (shape) {
        .word => if (start == end) null else .attribute_arguments,
        .text => |x| if (start == end)
            (if (x.word) null else .malformed_attribute)
        else if (r.value(r.all)) |value|
            r.text(value, x.of)
        else
            .malformed_attribute,
        .one => |x| {
            var items = r.list(r.all) orelse return r.alone(x.bare);
            const item = items.next() orelse return .attribute_count;
            if (items.next() != null) return .attribute_count;
            if (r.single(item)) |tag| {
                if (x.number and (tag == .int_lit or tag == .float_lit)) {
                    if (x.extra == .attribute_alignment) return r.alignment(item);
                    const scaled = scale.parse(v.word(item.start)) catch return .malformed_attribute;
                    return if (tag == .int_lit or scaled != null) null else .malformed_attribute;
                }
            }
            return r.key(item, x.keys, x.extra);
        },
        .list => |x| {
            var items = r.list(r.all) orelse return r.alone(x.bare);
            var count: usize = 0;
            var seen: u32 = 0;
            while (items.next()) |item| : (count += 1) {
                const keys = x.keys orelse {
                    const tag = r.single(item) orelse return x.extra;
                    if (!tt.ident(tag)) return x.extra;
                    continue;
                };
                if (r.key(item, keys, x.extra)) |wrong| return wrong;
                const at = r.find(item, keys).?;
                const bit = @as(u32, 1) << @intCast(at);
                if (seen & bit != 0 and keys[at][1] == .text and !x.again) return .attribute_twice;
                seen |= bit;
            }
            for (x.needs, 0..) |code, n| if (seen & @as(u32, 1) << @intCast(n) == 0) return code;
            return if (count < x.least) .malformed_attribute else null;
        },
        .numbers => {
            var items = r.list(r.all) orelse return .malformed_attribute;
            var item = items.next() orelse return .malformed_attribute;
            while (true) {
                const tag = r.single(item) orelse return .malformed_attribute;
                if ((tag != .int_lit and tag != .float_lit) or !digits(v.word(item.start))) return .malformed_attribute;
                item = items.next() orelse return null;
            }
        },
        .instruction_set => {
            var items = r.list(r.all) orelse return .malformed_attribute;
            const item = items.next() orelse return .attribute_count;
            if (items.next() != null) return .attribute_count;
            return if (item.end - item.start == 3 and
                eq(u8, v.word(item.start), "arm") and
                v.tokens.tags[item.start + 1] == .colon_colon) null else .malformed_attribute;
        },
        .derive => |bare| {
            var items = r.list(r.all) orelse return r.alone(bare);
            const first = items.next() orelse return .malformed_attribute;
            if (!tt.ident(r.single(first) orelse return .attribute_arguments)) return .attribute_arguments;
            const second = items.next() orelse return null;
            if (!eq(u8, v.word(second.start), "attributes")) return .malformed_attribute;
            var helpers = r.list(.{ .start = second.start + 1, .end = second.end }) orelse return .malformed_attribute;
            while (helpers.next()) |helper| {
                if (!tt.ident(r.single(helper) orelse return .attribute_arguments)) return .attribute_arguments;
            }
            return if (items.next() == null) null else .attribute_arguments;
        },
        .lints => {
            var items = r.list(r.all) orelse return .malformed_attribute;
            const level = std.meta.stringToEnum(model.Level, name).?;
            while (items.next()) |item| {
                if (r.lintName(item)) |lint| {
                    if (model.uncheckedLint(lint, level)) unchecked_lints.* = true;
                    continue;
                }
                const value = r.value(.{ .start = item.start + 1, .end = item.end }) orelse continue;
                if (r.text(value, null)) |wrong| return wrong;
                if (eq(u8, v.word(item.start), "reason") and items.next() != null) return .attribute_reason;
            }
            return null;
        },
        .doc => {
            var items = r.list(r.all) orelse return null;
            while (items.next()) |item| {
                if (!eq(u8, v.word(item.start), "alias")) continue;
                const rest: Range = .{ .start = item.start + 1, .end = item.end };
                if (r.value(rest)) |value| if (r.text(value, null)) |wrong| return wrong;
                var names = r.list(rest) orelse continue;
                while (names.next()) |one| if (r.text(one, null)) |wrong| return wrong;
            }
            return null;
        },
        .loose => if (r.value(r.all) != null) .malformed_attribute else null,
    };
}

const Items = struct {
    v: tt.View,
    at: u32,
    end: u32,

    /// What stands before the next comma, without the marks of a macro's fragment.
    fn next(self: *Items) ?Range {
        if (self.at >= self.end) return null;
        const start = self.at;
        const tags = self.v.tokens.tags;
        while (self.at < self.end and tags[self.at] != .comma) self.at = switch (tags[self.at]) {
            .l_paren, .l_bracket, .l_brace, .open_none => self.v.mate(self.at) + 1,
            else => self.at + 1,
        };
        const out: Range = .{ .start = start, .end = self.at };
        self.at += 1;
        return out.ungroup(self.v);
    }
};

const Reader = struct {
    v: tt.View,
    all: Range,

    fn list(r: Reader, at: Range) ?Items {
        if (at.start >= at.end) return null;
        return switch (r.v.tokens.tags[at.start]) {
            .l_paren, .l_bracket, .l_brace => .{ .v = r.v, .at = at.start + 1, .end = r.v.mate(at.start) },
            else => null,
        };
    }

    fn value(r: Reader, at: Range) ?Range {
        if (at.start >= at.end or r.v.tokens.tags[at.start] != .eq) return null;
        return (Range{ .start = at.start + 1, .end = at.end }).ungroup(r.v);
    }

    fn single(r: Reader, at: Range) ?@import("../syntax/tokens.zig").Tag {
        return if (at.end == at.start + 1) r.v.tokens.tags[at.start] else null;
    }

    fn lintName(r: Reader, at: Range) ?Str {
        if (!tt.ident(r.single(at) orelse return null)) return null;
        return r.v.word(at.start);
    }

    /// A macro may still give the text: `= concat!(..)`.
    fn text(r: Reader, at: Range, of: ?[]const Str) ?Code {
        const tag = r.single(at) orelse {
            const literal = at.start == at.end or
                !tt.ident(r.v.tokens.tags[at.start]) and r.v.tokens.tags[at.start] != .colon_colon;
            return if (literal) .malformed_attribute else null;
        };
        if (tag != .str_lit and tag != .raw_str_lit) return .malformed_attribute;
        const known = of orelse return null;
        const said = inside(r.v.word(at.start));
        for (known) |x| if (eq(u8, x, said)) return null;
        return .malformed_attribute;
    }

    fn alone(r: Reader, bare: Bare) ?Code {
        const given = r.value(r.all) orelse return if (bare.word) null else .malformed_attribute;
        return switch (bare.value) {
            .none => .malformed_attribute,
            .ignored => null,
            .text => r.text(given, null),
        };
    }

    fn find(r: Reader, at: Range, keys: []const Key) ?usize {
        if (at.start >= at.end) return null;
        const said = r.v.word(at.start);
        const name = if (mem.startsWith(u8, said, "r#")) said[2..] else said;
        return for (keys, 0..) |k, i| {
            if (eq(u8, k[0], name)) break i;
        } else null;
    }

    fn key(r: Reader, at: Range, keys: []const Key, extra: Code) ?Code {
        if (at.start >= at.end) return .malformed_attribute;
        if (!tt.ident(r.v.tokens.tags[at.start])) return extra;
        const rest: Range = .{ .start = at.start + 1, .end = at.end };
        if (rest.start < rest.end and r.v.tokens.tags[rest.start] == .colon_colon) return .malformed_attribute;
        const i = r.find(at, keys) orelse return .malformed_attribute;
        switch (keys[i][1]) {
            .none => return if (rest.start == rest.end) null else extra,
            .text => return r.text(r.value(rest) orelse return .malformed_attribute, null),
            .of => |all| return r.text(r.value(rest) orelse return .malformed_attribute, all),
            .modifiers => |all| {
                const given = r.value(rest) orelse return .malformed_attribute;
                if (r.text(given, null)) |wrong| return wrong;
                if (r.single(given) == null) return null;
                var each = mem.splitScalar(u8, inside(r.v.word(given.start)), ',');
                while (each.next()) |one| {
                    if (one.len == 0 or one[0] != '+' and one[0] != '-') return .malformed_attribute;
                    for (all) |x| {
                        if (eq(u8, x, one[1..])) break;
                    } else return .malformed_attribute;
                }
                return null;
            },
            .alignment => |need| {
                if (rest.start == rest.end and need == .optional) return null;
                var items = r.list(rest) orelse return .malformed_attribute;
                const one = items.next() orelse return .attribute_count;
                if (items.next() != null) return .attribute_count;
                return r.alignment(one);
            },
            .predicate => {
                var items = r.list(rest) orelse return .malformed_attribute;
                const one = items.next() orelse return .attribute_count;
                if (items.next() != null) return .attribute_count;
                return if (tt.ident(r.v.tokens.tags[one.start])) null else .attribute_arguments;
            },
        }
    }

    fn alignment(r: Reader, at: Range) ?Code {
        const tag = r.single(at) orelse return .attribute_alignment;
        if (tag != .int_lit and tag != .float_lit) return .attribute_alignment;
        const n = scale.unsigned(u32, r.v.word(at.start), 0) catch return .attribute_alignment;
        return if (n == 0 or n > 1 << 29 or n & (n - 1) != 0) .attribute_alignment else null;
    }
};

/// What stands between the quotes, with its escapes.
fn inside(literal: Str) Str {
    const first = mem.findScalar(u8, literal, '"') orelse return literal;
    return literal[first + 1 .. mem.findScalarLast(u8, literal, '"').?];
}

const scale = @import("../syntax/scale.zig");

fn digits(literal: Str) bool {
    _ = scale.unsigned(u128, literal, 0) catch return false;
    return true;
}

test "rust.names an attribute takes the arguments that rustc reads" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    for ([_]struct { Str, ?Code }{
        .{ "cold", null },
        .{ "cold()", .attribute_arguments },
        .{ "cold = 1", .attribute_arguments },
        .{ "must_use", null },
        .{ "must_use = concat!(\"a\", \"b\")", null },
        .{ "must_use = b\"a\"", .malformed_attribute },
        .{ "must_use(a)", .malformed_attribute },
        .{ "link_name", .malformed_attribute },
        .{ "windows_subsystem = \"wrong\"", .malformed_attribute },
        .{ "inline(always,)", null },
        .{ "inline = 1", null },
        .{ "inline()", .attribute_count },
        .{ "inline(always, never)", .attribute_count },
        .{ "inline(a)", .malformed_attribute },
        .{ "coverage", .malformed_attribute },
        .{ "rustc_unroll(4)", null },
        .{ "rustc_unroll(1.5)", .malformed_attribute },
        .{ "rustc_align(3)", .attribute_alignment },
        .{ "repr(align(0.5KiB))", null },
        .{ "repr(align(0.1KiB))", .attribute_alignment },
        .{ "should_panic(expected = \"a\")", null },
        .{ "should_panic(expected)", .malformed_attribute },
        .{ "repr(C, packed(2), align(8), u8)", null },
        .{ "repr(D)", .malformed_attribute },
        .{ "repr(\"C\")", .attribute_arguments },
        .{ "repr(C = 1)", .attribute_arguments },
        .{ "repr(align)", .malformed_attribute },
        .{ "repr(packed())", .attribute_count },
        .{ "repr(align(8u8))", .attribute_alignment },
        .{ "link(name = \"a\", kind = \"static\", modifiers = \"+bundle,-verbatim\")", null },
        .{ "link(name = \"a\", modifiers = \"+a\")", .malformed_attribute },
        .{ "link(name = \"a\", cfg(a, b))", .attribute_count },
        .{ "link(name = \"a\", name = \"b\")", .attribute_twice },
        .{ "target_feature(enable = \"a\", enable = \"b\")", null },
        .{ "deprecated(since = \"a\", \"b\")", .attribute_arguments },
        .{ "stable(feature = \"a\")", .attribute_since },
        .{ "unstable(issue = \"1\")", .attribute_feature },
        .{ "macro_use(a, b)", null },
        .{ "macro_use(a::b)", .attribute_arguments },
        .{ "proc_macro_derive(A, attributes(b, c))", null },
        .{ "proc_macro_derive(A, b)", .malformed_attribute },
        .{ "instruction_set(arm::a32)", null },
        .{ "instruction_set(a32)", .malformed_attribute },
        .{ "rustc_legacy_const_generics(1, 2)", null },
        .{ "rustc_legacy_const_generics(1, a)", .malformed_attribute },
        .{ "allow(a, reason = \"b\")", null },
        .{ "allow(reason = \"b\", a)", .attribute_reason },
        .{ "deny = \"a\"", .malformed_attribute },
        .{ "doc(alias(\"a\", \"b\"))", null },
        .{ "doc(alias(1))", .malformed_attribute },
        .{ "macro_export(a)", null },
    }) |row| {
        errdefer std.debug.print("{s}\n", .{row[0]});
        const v = try tt.lex(a, symbols, row[0], .rust2024);
        var unchecked_lints = false;
        try std.testing.expectEqual(row[1], check(v, v.word(0), 1, @intCast(v.tokens.tags.len - 1), &unchecked_lints));
    }
}
