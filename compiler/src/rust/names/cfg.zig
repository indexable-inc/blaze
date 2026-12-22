//! Evaluate cfg on token ranges. cfg_attr emits ranges into the original
//! buffer, so a synthesized attribute keeps the edition and origin of its path.
const std = @import("std");
const tt = @import("tt.zig");
const lexer = @import("../syntax/lexer.zig");
const A = std.mem.Allocator;
const View = tt.View;
const Tag = @import("../syntax/tokens.zig").Tag;
const Str = []const u8;

pub const Range = struct {
    start: u32,
    end: u32,

    // A forwarded fragment must fill exactly one grammar slot.
    pub fn ungroup(self: Range, v: View) Range {
        var r = self;
        while (r.start < r.end and v.tokens.tags[r.start] == .open_none and v.mate[r.start] == r.end - 1) {
            r.start += 1;
            r.end -= 1;
        }
        return r;
    }
};
pub const Value = struct { key: Str, value: Str };
const package = @import("../package/cfg.zig");
pub const Set = struct {
    flags: []const Str = &.{},
    values: []const Value = &.{},
    features: []const Str = &.{},
    /// Release used by the language's version predicate.
    version: ?Str = null,

    /// What a panic does in this crate's code. `cfg(panic)` and the code always agree, so a set that does not say
    /// `unwind` gets none.
    pub fn panic(self: Set) error{InvalidCfg}!package.Panic {
        for (self.values) |v| if (eq(v.key, "panic")) return std.meta.stringToEnum(package.Panic, v.value) orelse error.InvalidCfg;
        return .abort;
    }

    /// `cfg(key = "value")`
    pub fn holds(self: Set, key: Str, value: Str) bool {
        return self.contains(false, key, value);
    }

    fn contains(self: Set, target: bool, key: Str, value: ?Str) bool {
        if (value) |s| {
            if (!target and eq(key, "feature")) {
                for (self.features) |f| if (eq(f, s)) return true;
            }
            for (self.values) |v| {
                if (sameKey(target, key, v.key) and eq(s, v.value)) return true;
            }
        } else {
            for (self.flags) |f| if (sameKey(target, key, f)) return true;
        }
        return false;
    }

    fn sameKey(target: bool, key: Str, actual: Str) bool {
        if (!target) return eq(key, actual);
        return std.mem.startsWith(u8, actual, "target_") and eq(key, actual["target_".len..]);
    }
};

/// aarch64-apple-darwin, optimized. Explicit input to the ladder;
/// cfg never consults the machine on which the compiler happens to run.
pub const appleSilicon: Set = .{
    .flags = &.{
        "target_has_atomic",       "target_has_atomic_load_store", "target_has_reliable_f128",
        "target_has_reliable_f16", "target_has_reliable_f16_math", "target_has_reliable_f16b",
        "target_has_threads",      "target_thread_local",          "unix",
    },
    .values = &(base ++ atomics ++ cpu),
};
const base = [_]Value{
    .{ .key = "fmt_debug", .value = "full" },
    .{ .key = "panic", .value = @tagName(package.panic("aarch64-apple-darwin", .target) catch unreachable) },
    .{ .key = "relocation_model", .value = "pic" },
    .{ .key = "target_abi", .value = "" },
    .{ .key = "target_arch", .value = "aarch64" },
    .{ .key = "target_endian", .value = "little" },
    .{ .key = "target_env", .value = "" },
    .{ .key = "target_family", .value = "unix" },
    .{ .key = "target_object_format", .value = "mach-o" },
    .{ .key = "target_os", .value = "macos" },
    .{ .key = "target_pointer_width", .value = "64" },
    .{ .key = "target_vendor", .value = "apple" },
};
const atomics = blk: {
    const widths = [_]Str{ "8", "16", "32", "64", "128", "ptr" };
    const keys = [_]Str{ "target_has_atomic", "target_has_atomic_load_store", "target_has_atomic_primitive_alignment" };
    var out: [widths.len * keys.len]Value = undefined;
    for (keys, 0..) |key, i| {
        for (widths, 0..) |w, j| out[i * widths.len + j] = .{ .key = key, .value = w };
    }
    break :blk out;
};
const cpu = blk: {
    const features = [_]Str{
        "aes",   "crc",    "dit",  "dotprod", "dpb",    "dpb2",  "fcma",  "fhm",
        "flagm", "flagm2", "fp16", "frintts", "jsconv", "lor",   "lse",   "lse2",
        "neon",  "paca",   "pacg", "pan",     "pmuv3",  "ras",   "rcpc",  "rcpc2",
        "rdm",   "sb",     "sha2", "sha3",    "ssbs",   "v8.1a", "v8.2a", "v8.3a",
        "v8.4a", "vh",
    };
    var out: [features.len]Value = undefined;
    for (features, 0..) |f, i| out[i] = .{ .key = "target_feature", .value = f };
    break :blk out;
};

fn eq(a: Str, b: Str) bool {
    return std.mem.eql(u8, a, b);
}

const Error = error{
    InvalidCfg,
    InvalidCfgVersion,
    MissingCfgVersion,
    CfgRecursionLimit,
    EscapedCfgLiteralTooLong,
    UnsupportedCfgPredicate,
};

fn version(text: Str) Error![3]u16 {
    var parts = std.mem.splitScalar(u8, text, '.');
    var out: [3]u16 = @splat(0);
    var i: usize = 0;
    while (parts.next()) |part| : (i += 1) {
        if (i >= out.len) return error.InvalidCfgVersion;
        for (part) |ch| if (!std.ascii.isDigit(ch)) return error.InvalidCfgVersion;
        out[i] = std.fmt.parseInt(u16, part, 10) catch return error.InvalidCfgVersion;
    }
    return out;
}

const Cursor = struct {
    view: View,
    set: Set,
    at: u32,
    end: u32,

    fn peek(self: Cursor) Tag {
        return if (self.at < self.end) self.view.tokens.tags[self.at] else .eof;
    }

    fn eat(self: *Cursor, tag: Tag) bool {
        if (self.peek() != tag) return false;
        self.at += 1;
        return true;
    }

    fn literal(self: *Cursor, buf: []u8) Error!Str {
        const last = if (self.peek() == .open_none) self.view.mate[self.at] else self.at;
        if (last >= self.end) return error.InvalidCfg;
        const r = (Range{ .start = self.at, .end = last + 1 }).ungroup(self.view);
        if (r.end - r.start != 1) return error.InvalidCfg;
        const tag = self.view.tokens.tags[r.start];
        if (tag != .str_lit and tag != .raw_str_lit) return error.InvalidCfg;
        const raw = self.view.word(r.start);
        self.at = last + 1;
        const start = std.mem.indexOfScalar(u8, raw, '"') orelse return error.InvalidCfg;
        const end = std.mem.lastIndexOfScalar(u8, raw, '"') orelse return error.InvalidCfg;
        if (start == end or raw.len - end - 1 != start -| 1) return error.InvalidCfg;
        const text = raw[start + 1 .. end];
        if (tag == .raw_str_lit or std.mem.indexOfScalar(u8, text, '\\') == null) return text;
        var stack = std.heap.FixedBufferAllocator.init(buf);
        return lexer.unescapeStringLit(stack.allocator(), raw, @fromBackingInt(@backingInt(tag))) catch |e| switch (e) {
            error.OutOfMemory => error.EscapedCfgLiteralTooLong,
            error.InvalidLiteral => error.InvalidCfg,
        };
    }

    fn compare(self: *Cursor, target: bool, name: Str) Error!bool {
        var buf: [2048]u8 = undefined;
        const value = try self.literal(&buf);
        return self.set.contains(target, name, value);
    }

    fn checkVersion(self: *Cursor) Error!bool {
        var buf: [128]u8 = undefined;
        const required = try version(try self.literal(&buf));
        const actual = try version(self.set.version orelse return error.MissingCfgVersion);
        _ = self.eat(.comma);
        if (!self.eat(.r_paren)) return error.InvalidCfg;
        return std.mem.order(u16, &actual, &required) != .lt;
    }

    fn predicate(self: *Cursor, target: bool, depth: u32) Error!bool {
        if (depth >= 128) return error.CfgRecursionLimit;
        if (self.eat(.open_none)) {
            const yes = try self.predicate(target, depth + 1);
            if (!self.eat(.close_none)) return error.InvalidCfg;
            return yes;
        }
        if (self.eat(.kw_true)) return true;
        if (self.eat(.kw_false)) return false;
        if (!tt.ident(self.peek())) return error.InvalidCfg;
        const name = self.view.word(self.at);
        self.at += 1;
        if (self.eat(.eq)) return self.compare(target, name);
        if (!self.eat(.l_paren)) return self.set.contains(target, name, null);
        if (eq(name, "version")) return self.checkVersion();
        const neg = eq(name, "not");
        const any = eq(name, "any");
        const prefix = eq(name, "target");
        if (!any and !neg and !prefix and !eq(name, "all")) return error.UnsupportedCfgPredicate;
        var result = !any;
        var count: u32 = 0;
        // Even a dead branch must be a valid predicate.
        while (self.peek() != .r_paren) {
            const inner = try self.predicate(target or prefix, depth + 1);
            result = if (any) result or inner else result and inner;
            count += 1;
            if (!self.eat(.comma)) break;
        }
        if (!self.eat(.r_paren) or (neg and count != 1)) return error.InvalidCfg;
        return if (neg) !result else result;
    }
};

pub fn eval(view: View, start: u32, end: u32, set: Set) Error!bool {
    if (start >= end or end > view.tokens.tags.len) return error.InvalidCfg;
    var p: Cursor = .{ .view = view, .at = start, .end = end, .set = set };
    const yes = try p.predicate(false, 0);
    _ = p.eat(.comma);
    if (p.at != end) return error.InvalidCfg;
    return yes;
}

const ExpandError = A.Error || Error;
const Expansion = struct {
    a: A,
    view: View,
    set: Set,
    out: *std.ArrayList(Range),

    fn attr(self: *Expansion, start: u32, end: u32, depth: u32) ExpandError!bool {
        if (depth >= 128) return error.CfgRecursionLimit;
        if (start >= end or end > self.view.tokens.tags.len) return error.InvalidCfg;
        if (self.view.tokens.tags[start] == .open_none) {
            const r = (Range{ .start = start, .end = end }).ungroup(self.view);
            if (r.start == start) return error.InvalidCfg;
            return self.attr(r.start, r.end, depth + 1);
        }
        const name = self.view.word(start);
        const nested = eq(name, "cfg_attr");
        const tags = self.view.tokens.tags;
        if ((nested or eq(name, "cfg")) and !(start + 1 < end and tags[start + 1] == .colon_colon)) {
            if (end - start < 3 or tags[start + 1] != .l_paren or self.view.mate[start + 1] != end - 1) return error.InvalidCfg;
            if (nested) {
                var p: Cursor = .{ .view = self.view, .at = start + 2, .end = end - 1, .set = self.set };
                const yes = try p.predicate(false, 0);
                if (!p.eat(.comma)) return error.InvalidCfg;
                while (p.at < p.end) {
                    const first = p.at;
                    while (p.at < p.end and p.peek() != .comma) : (p.at += 1) {
                        switch (p.peek()) {
                            .l_paren, .l_brace, .l_bracket, .open_none => {
                                const close = self.view.mate[p.at];
                                if (close <= p.at or close >= p.end) return error.InvalidCfg;
                                p.at = close;
                            },
                            else => {},
                        }
                    }
                    if (p.at == first) return error.InvalidCfg;
                    if (yes and !try self.attr(first, p.at, depth + 1)) return false;
                    _ = p.eat(.comma);
                }
                return true;
            }
            if (!try eval(self.view, start + 2, end - 1, self.set)) return false;
        }
        try self.out.append(self.a, .{ .start = start, .end = end });
        return true;
    }
};

/// Input excludes the brackets. null removes the owner, an empty list
/// removes just this attribute. Retain a true cfg like any inert attribute.
pub fn expand(a: A, view: View, start: u32, end: u32, set: Set) ExpandError!?[]const Range {
    var out: std.ArrayList(Range) = .empty;
    defer out.deinit(a);
    if (!try appendActive(a, view, start, end, set, &out)) return null;
    return try out.toOwnedSlice(a);
}

/// A nested cfg can disable the owner after emitting earlier attributes.
/// Keep the caller's prefix intact on both rejection and failure.
pub fn appendActive(a: A, view: View, start: u32, end: u32, set: Set, out: *std.ArrayList(Range)) ExpandError!bool {
    var batch: Expansion = .{ .a = a, .view = view, .set = set, .out = out };
    const mark = out.items.len;
    errdefer out.shrinkRetainingCapacity(mark);
    if (try batch.attr(start, end, 0)) return true;
    out.shrinkRetainingCapacity(mark);
    return false;
}

test "rust.names cfg predicates and ordered conditional attributes" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(tt.Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    var set = appleSilicon;
    set.features = &.{"alpha"};
    set.version = "1.90.1";
    const cases = [_]struct { Str, ?bool }{
        .{ "all()", true },
        .{ "any()", false },
        .{ "any(true,not())", null },
        .{ "not(true,false)", null },
        .{ "unix,,", null },
        .{ "not(any(false, windows, test)),", true },
        .{ "all(target_has_atomic, target_has_atomic = \"128\", target_thread_local,)", true },
        .{ "all(target_has_atomic, target_has_atomic = \"256\")", false },
        .{ "target(os = \"macos\", not(vendor = \"other\"))", true },
        .{ "all(feature = \"\\x61lpha\", target_feature = r#\"neon\"#)", true },
        .{ "any(feature = \"neon\", target_feature = \"alpha\")", false },
        .{ "version(\"1.90\")", true },
        .{ "version(\"1.90.2\")", false },
    };
    for (cases) |case| {
        const v = try tt.lex(a, symbols, case[0], .rust2024);
        const got = eval(v, 0, @intCast(v.tokens.tags.len - 1), set);
        if (case[1]) |yes| try t.expectEqual(yes, try got) else try t.expectError(error.InvalidCfg, got);
    }
    const attrs = [_]struct { Str, ?[]const Str }{
        .{ "cfg_attr(unix, a(x,y), cfg_attr(true, b, c), d,)", &.{ "a", "b", "c", "d" } },
        .{ "cfg_attr(any(), a, cfg(false))", &.{} },
        .{ "cfg_attr(unix, a, cfg_attr(unix, cfg(test)), b)", null },
        .{ "cfg(unix)", &.{"cfg"} },
        .{ "cfg(test)", null },
    };
    for (attrs) |case| {
        const v = try tt.lex(a, symbols, case[0], .rust2024);
        const active = try expand(a, v, 0, @intCast(v.tokens.tags.len - 1), set);
        if (case[1]) |names| {
            try t.expectEqual(names.len, active.?.len);
            for (names, active.?) |name, r| try t.expectEqualStrings(name, v.word(r.start));
        } else try t.expect(active == null);
    }
}
