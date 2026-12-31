//! Evaluate cfg on token ranges. cfg_attr emits ranges into the original
//! buffer, so a synthesized attribute keeps the edition and origin of its path.
const std = @import("std");
const tt = @import("tt.zig");
const lexer = @import("../syntax/lexer.zig");
const A = std.mem.Allocator;
const View = tt.View;
const Tag = @import("../syntax/tokens.zig").Tag;
const Str = []const u8;
const ArrayList = std.ArrayList;
const mem = std.mem;
const testing = std.testing;

pub const Range = struct {
    start: u32,
    end: u32,

    // A forwarded fragment must fill exactly one grammar slot.
    pub fn ungroup(self: Range, v: View) Range {
        var r = self;
        while (r.start < r.end and v.tokens.tags[r.start] == .open_none and v.mate(r.start) == r.end - 1) {
            r.start += 1;
            r.end -= 1;
        }
        return r;
    }
};
pub const Value = struct { key: Str, value: Str };
const package = @import("../package/cfg.zig");
/// The Rust release whose language and library this compiler has.
pub const release = "1.102.0";
pub const Set = struct {
    flags: []const Str = &.{},
    values: []const Value = &.{},
    features: []const Str = &.{},
    /// What `version` compares with.
    version: Str = release,

    pub fn fromFlags(a: A, raw: []const Str, features: []const Str) !Set {
        var flags: ArrayList(Str) = .empty;
        var values: ArrayList(Value) = .empty;
        for (raw) |flag| {
            if (mem.indexOfScalar(u8, flag, '=')) |at| {
                try values.append(a, .{ .key = flag[0..at], .value = mem.trim(u8, flag[at + 1 ..], "\"") });
            } else try flags.append(a, flag);
        }
        return .{ .flags = flags.items, .values = values.items, .features = features };
    }

    /// The first value of `key`.
    pub fn first(self: Set, key: Str) ?Str {
        return for (self.values) |v| {
            if (eq(v.key, key)) break v.value;
        } else null;
    }

    /// What a panic does in this crate's code. `cfg(panic)` and the code always agree, so a set that does not say
    /// `unwind` gets none.
    pub fn panic(self: Set) error{InvalidCfg}!package.Panic {
        return std.meta.stringToEnum(package.Panic, self.first("panic") orelse return .abort) orelse error.InvalidCfg;
    }

    /// Whether `+` and the like panic in this crate's code where the result does not fit.
    pub fn overflow(self: Set) bool {
        return self.contains(false, "overflow_checks", null);
    }

    /// Whether runtime checks for undefined behavior are enabled in this crate's code.
    pub fn ubChecks(self: Set) bool {
        return self.contains(false, "ub_checks", null);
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
        return mem.startsWith(u8, actual, "target_") and eq(key, actual["target_".len..]);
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

/// The language feature that lets a crate ask each of these.
pub const Feature = enum {
    cfg_contract_checks,
    cfg_overflow_checks,
    cfg_relocation_model,
    cfg_sanitize,
    cfg_sanitizer_cfi,
    cfg_target_compact,
    cfg_target_has_atomic,
    cfg_target_has_reliable_f16_f128,
    cfg_target_has_reliable_f16b,
    cfg_target_has_threads,
    cfg_target_object_format,
    cfg_target_thread_local,
    cfg_ub_checks,
    cfg_version,
    fmt_debug,
};
const gated = std.StaticStringMap(Feature).initComptime(.{
    .{ "contract_checks", .cfg_contract_checks },
    .{ "fmt_debug", .fmt_debug },
    .{ "overflow_checks", .cfg_overflow_checks },
    .{ "relocation_model", .cfg_relocation_model },
    .{ "sanitize", .cfg_sanitize },
    .{ "sanitizer_cfi_generalize_pointers", .cfg_sanitizer_cfi },
    .{ "sanitizer_cfi_normalize_integers", .cfg_sanitizer_cfi },
    .{ "target_has_atomic_load_store", .cfg_target_has_atomic },
    .{ "target_has_reliable_f128", .cfg_target_has_reliable_f16_f128 },
    .{ "target_has_reliable_f128_math", .cfg_target_has_reliable_f16_f128 },
    .{ "target_has_reliable_f16", .cfg_target_has_reliable_f16_f128 },
    .{ "target_has_reliable_f16_math", .cfg_target_has_reliable_f16_f128 },
    .{ "target_has_reliable_f16b", .cfg_target_has_reliable_f16b },
    .{ "target_has_threads", .cfg_target_has_threads },
    .{ "target_object_format", .cfg_target_object_format },
    .{ "target_thread_local", .cfg_target_thread_local },
    .{ "ub_checks", .cfg_ub_checks },
    .{ "version", .cfg_version },
});
comptime {
    // `target(..)` is a form, not a name.
    for (std.enums.values(Feature)) |f| {
        if (f != .cfg_target_compact and mem.findScalar(Feature, gated.values(), f) == null)
            @compileError("no predicate needs " ++ @tagName(f));
    }
}
/// The features that evaluated predicates need, each with the first token that asks. Also of a branch that decides
/// nothing. `Crate.gate` judges them.
pub const Needs = std.EnumMap(Feature, u32);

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
    return mem.eql(u8, a, b);
}

pub const Error = error{
    InvalidCfg,
    CfgRecursionLimit,
    EscapedCfgLiteralTooLong,
    /// A literal or a path where a name belongs.
    CfgArguments,
    /// Not the one condition that is asked for.
    CfgCount,
};

/// What `err` of a condition is to whoever wrote it.
pub fn code(err: Error) @import("defs.zig").Code {
    return switch (err) {
        error.InvalidCfg => .malformed_attribute,
        error.CfgArguments => .attribute_arguments,
        error.CfgCount => .attribute_count,
        error.CfgRecursionLimit => .recursion_limit,
        error.EscapedCfgLiteralTooLong => .gap,
    };
}

/// `1.90` or `1.90.1`. rustc takes any other text for a release still to come, with a warning.
pub fn version(text: Str) ?[3]u16 {
    return parseVersion(text, 2);
}

/// Staged library declarations also use the compiler release or just a major.
pub fn stableSince(text: Str) ?[3]u16 {
    if (eq(text, "CURRENT_RUSTC_VERSION")) return version(release).?;
    return parseVersion(text, 1);
}

fn parseVersion(text: Str, minimum: usize) ?[3]u16 {
    var parts = mem.splitScalar(u8, text, '.');
    var out: [3]u16 = @splat(0);
    var i: usize = 0;
    while (parts.next()) |part| : (i += 1) {
        if (i >= out.len) return null;
        for (part) |ch| if (!std.ascii.isDigit(ch)) return null;
        out[i] = std.fmt.parseInt(u16, part, 10) catch return null;
    }
    return if (i < minimum) null else out;
}

const Cursor = struct {
    view: View,
    set: Set,
    at: u32,
    end: u32,
    needs: *Needs,

    fn peek(self: Cursor) Tag {
        return if (self.at < self.end) self.view.tokens.tags[self.at] else .eof;
    }

    fn eat(self: *Cursor, tag: Tag) bool {
        if (self.peek() != tag) return false;
        self.at += 1;
        return true;
    }

    fn literal(self: *Cursor, buf: []u8) Error!Str {
        const last = if (self.peek() == .open_none) self.view.mate(self.at) else self.at;
        if (last >= self.end) return error.InvalidCfg;
        const r = (Range{ .start = self.at, .end = last + 1 }).ungroup(self.view);
        if (r.end - r.start != 1) return error.InvalidCfg;
        const tag = self.view.tokens.tags[r.start];
        if (tag != .str_lit and tag != .raw_str_lit) return error.InvalidCfg;
        const raw = self.view.word(r.start);
        self.at = last + 1;
        const start = mem.indexOfScalar(u8, raw, '"') orelse return error.InvalidCfg;
        const end = mem.lastIndexOfScalar(u8, raw, '"') orelse return error.InvalidCfg;
        if (start == end or raw.len - end - 1 != start -| 1) return error.InvalidCfg;
        const text = raw[start + 1 .. end];
        if (tag == .raw_str_lit or mem.indexOfScalar(u8, text, '\\') == null) return text;
        var stack = std.heap.FixedBufferAllocator.init(buf);
        return lexer.unescapeStringLit(stack.allocator(), raw, @fromBackingInt(@backingInt(tag))) catch |e| switch (e) {
            error.OutOfMemory => error.EscapedCfgLiteralTooLong,
            error.InvalidLiteral => error.InvalidCfg,
        };
    }

    fn need(self: *Cursor, feature: Feature, token: u32) void {
        if (!self.needs.contains(feature)) self.needs.put(feature, token);
    }

    fn asks(self: *Cursor, target: bool, name: Str, token: u32) void {
        if (!target) {
            if (gated.get(name)) |f| self.need(f, token);
        } else for (gated.keys(), gated.values()) |key, f| {
            if (Set.sameKey(true, name, key)) self.need(f, token);
        }
    }

    fn compare(self: *Cursor, target: bool, name: Str) Error!bool {
        var buf: [2048]u8 = undefined;
        const value = try self.literal(&buf);
        return self.set.contains(target, name, value);
    }

    fn checkVersion(self: *Cursor) Error!bool {
        var buf: [128]u8 = undefined;
        const required = version(try self.literal(&buf));
        const actual = version(self.set.version).?;
        _ = self.eat(.comma);
        if (!self.eat(.r_paren)) return error.InvalidCfg;
        return mem.order(u16, &actual, &(required orelse return false)) != .lt;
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
        if (!tt.ident(self.peek())) return switch (self.peek()) {
            .str_lit, .raw_str_lit, .byte_str_lit, .char_lit, .byte_lit, .int_lit, .float_lit => error.CfgArguments,
            else => error.InvalidCfg,
        };
        const name = self.view.word(self.at);
        const token = self.at;
        self.at += 1;
        if (self.peek() == .colon_colon or path(name)) return error.CfgArguments;
        if (self.peek() != .l_paren) self.asks(target, name, token);
        if (self.eat(.eq)) return self.compare(target, name);
        if (!self.eat(.l_paren)) return self.set.contains(target, name, null);
        if (eq(name, "version")) {
            self.need(.cfg_version, token);
            return self.checkVersion();
        }
        const neg = eq(name, "not");
        const any = eq(name, "any");
        const prefix = eq(name, "target");
        if (!any and !neg and !prefix and !eq(name, "all")) return error.InvalidCfg;
        if (prefix) self.need(.cfg_target_compact, token);
        var result = !any;
        var count: u32 = 0;
        // Even a dead branch must be a valid predicate.
        while (self.peek() != .r_paren) {
            const inner = try self.predicate(target or prefix, depth + 1);
            result = if (any) result or inner else result and inner;
            count += 1;
            if (!self.eat(.comma)) break;
        }
        if (neg and count != 1) return error.CfgCount;
        if (!self.eat(.r_paren)) return error.InvalidCfg;
        return if (neg) !result else result;
    }
};

/// Whether the word starts a path, so that no condition has its name, written `r#crate` neither.
fn path(name: Str) bool {
    const start = mem.findNone(u8, name, "$") orelse return false;
    const plain = if (mem.startsWith(u8, name[start..], "r#")) name[start + 2 ..] else name[start..];
    for ([_]Str{ "crate", "self", "super", "Self" }) |x| if (eq(plain, x)) return true;
    return false;
}

pub fn eval(view: View, start: u32, end: u32, set: Set, needs: *Needs) Error!bool {
    if (start >= end) return error.CfgCount;
    if (end > view.tokens.tags.len) return error.InvalidCfg;
    var p: Cursor = .{ .view = view, .at = start, .end = end, .set = set, .needs = needs };
    const yes = try p.predicate(false, 0);
    if (p.eat(.comma) and p.at < end and p.peek() != .comma) return error.CfgCount;
    if (p.at != end) return error.InvalidCfg;
    return yes;
}

const ExpandError = A.Error || Error;
const Expansion = struct {
    a: A,
    view: View,
    set: Set,
    out: *ArrayList(Range),
    needs: *Needs,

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
            if (end - start < 2 or tags[start + 1] != .l_paren or self.view.mate(start + 1) != end - 1) {
                return error.InvalidCfg;
            }
            if (nested) {
                var p: Cursor = .{
                    .view = self.view,
                    .at = start + 2,
                    .end = end - 1,
                    .set = self.set,
                    .needs = self.needs,
                };
                if (p.at == p.end) return error.InvalidCfg;
                const yes = try p.predicate(false, 0);
                if (!p.eat(.comma)) return error.InvalidCfg;
                while (p.at < p.end) {
                    const first = p.at;
                    while (p.at < p.end and p.peek() != .comma) : (p.at += 1) {
                        switch (p.peek()) {
                            .l_paren, .l_brace, .l_bracket, .open_none => {
                                const close = self.view.mate(p.at);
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
            if (!try eval(self.view, start + 2, end - 1, self.set, self.needs)) return false;
        }
        try self.out.append(self.a, .{ .start = start, .end = end });
        return true;
    }
};

/// Input excludes the brackets. null removes the owner, an empty list
/// removes just this attribute. Retain a true cfg like any inert attribute.
pub fn expand(a: A, view: View, start: u32, end: u32, set: Set, needs: *Needs) ExpandError!?[]const Range {
    var out: ArrayList(Range) = .empty;
    defer out.deinit(a);
    if (!try appendActive(a, view, start, end, set, &out, needs)) return null;
    return try out.toOwnedSlice(a);
}

/// A nested cfg can disable the owner after emitting earlier attributes.
/// Keep the caller's prefix intact on both rejection and failure.
pub fn appendActive(
    a: A,
    view: View,
    start: u32,
    end: u32,
    set: Set,
    out: *ArrayList(Range),
    needs: *Needs,
) ExpandError!bool {
    var batch: Expansion = .{ .a = a, .view = view, .set = set, .out = out, .needs = needs };
    const mark = out.items.len;
    errdefer out.shrinkRetainingCapacity(mark);
    if (try batch.attr(start, end, 0)) return true;
    out.shrinkRetainingCapacity(mark);
    return false;
}

test "rust.names a library release can name the bundled version or just the major" {
    try testing.expectEqual(version(release), stableSince("CURRENT_RUSTC_VERSION"));
    try testing.expectEqual(version("1.0.0"), stableSince("1"));
    try testing.expectEqual(null, version("CURRENT_RUSTC_VERSION"));
    try testing.expectEqual(null, stableSince("1.80-nightly"));
}

test "rust.names cfg predicates and ordered conditional attributes" {
    const t = testing;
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
        .{ "version(\"0.7\",)", true },
        .{ "version(\"1\")", false },
        .{ "version(\"1.90.0-stable\")", false },
        .{ "version(\"1.0.65536\")", false },
        .{ "version(\"1.0.0.0\")", false },
        .{ "version(\".7\")", false },
        .{ "version(1.20)", null },
        .{ "version(\"1.43\", \"1.44\")", null },
    };
    for (cases) |case| {
        const v = try tt.lex(a, symbols, case[0], .rust2024);
        var needs: Needs = .{};
        const got = eval(v, 0, @intCast(v.tokens.tags.len - 1), set, &needs);
        if (case[1]) |yes| try t.expectEqual(yes, try got) else try t.expect(std.meta.isError(got));
    }
    for ([_]struct { Str, Error }{
        .{ "", error.CfgCount },
        .{ "unix, windows", error.CfgCount },
        .{ "not(unix, windows)", error.CfgCount },
        .{ "\"unix\"", error.CfgArguments },
        .{ "any(true, crate)", error.CfgArguments },
        .{ "r#self", error.CfgArguments },
        .{ "crate = \"a\"", error.CfgArguments },
        .{ "a::b", error.CfgArguments },
        .{ "unix = 1", error.InvalidCfg },
        .{ "some(unix)", error.InvalidCfg },
    }) |case| {
        const v = try tt.lex(a, symbols, case[0], .rust2024);
        var needs: Needs = .{};
        try t.expectError(case[1], eval(v, 0, @intCast(v.tokens.tags.len - 1), set, &needs));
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
        var needs: Needs = .{};
        const active = try expand(a, v, 0, @intCast(v.tokens.tags.len - 1), set, &needs);
        if (case[1]) |names| {
            try t.expectEqual(names.len, active.?.len);
            for (names, active.?) |name, r| try t.expectEqualStrings(name, v.word(r.start));
        } else try t.expect(active == null);
    }
}
