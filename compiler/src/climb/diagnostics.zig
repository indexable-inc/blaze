const std = @import("std");
const Allocator = std.mem.Allocator;
pub const CrateStatus = enum { PASS, FAIL_EXEC, BLOCKED_LOWER, BLOCKED_TYPECK, BLOCKED_PARSE, TIMEOUT, UNRESOLVED };

pub const CrateError = struct {
    line: ?u32 = null,
    fn_name: ?[]const u8 = null,
    error_class: []const u8,
    symbol_or_construct: []const u8,
    file: ?[]const u8 = null,
    message: []const u8 = "",
};

pub const DiffStatus = enum { skipped, match, mismatch, rustc_failed, rustc_timeout };

pub const CrateRunResult = struct {
    failing_tests: []const []const u8 = &.{},
    crate_id: usize,
    name: []const u8,
    version: []const u8 = "",
    depth: u32 = 0,
    status: CrateStatus,
    elapsed_ms: u64 = 0,
    exit_code: ?u8 = null,
    signal: ?u8 = null,
    passed_tests: u32 = 0,
    failed_tests: u32 = 0,
    errors: []CrateError = &.{},
    diff_status: DiffStatus = .skipped,
    rustc_passed: u32 = 0,
    rustc_failed: u32 = 0,
    raw_stderr_snippet: []const u8 = "",
};

const DiagList = std.ArrayListUnmanaged(CrateError);
fn diagField(v: std.json.Value, keys: []const []const u8) ?[]const u8 {
    for (keys) |key| {
        const field = v.object.get(key) orelse continue;
        if (field == .string) return field.string;
    }
    return null;
}

fn diagJson(a: Allocator, out: *DiagList, v: std.json.Value) Allocator.Error!void {
    if (v == .array) {
        for (v.array.items) |item| try diagJson(a, out, item);
    } else if (v == .object) {
        if (v.object.get("errors")) |items| if (items == .array) return diagJson(a, out, items);
        const class = diagField(v, &.{ "error_class", "kind", "error" }) orelse return;
        try out.append(a, .{
            .error_class = class,
            .symbol_or_construct = diagField(v, &.{ "symbol_or_construct", "symbol", "construct", "name" }) orelse "",
            .fn_name = diagField(v, &.{ "fn_name", "function" }),
            .line = if (v.object.get("line")) |l| if (l == .integer) std.math.cast(u32, l.integer) else null else null,
            .file = diagField(v, &.{"file"}),
            .message = diagField(v, &.{"message"}) orelse "",
        });
    }
}

/// Accept a complete document or individual records mixed with stderr.
pub fn parseJsonErrors(arena: Allocator, input: []const u8) ![]CrateError {
    var out: DiagList = .empty;
    const parse = std.json.parseFromSliceLeaky;
    if (parse(std.json.Value, arena, input, .{ .allocate = .alloc_always })) |doc| {
        try diagJson(arena, &out, doc);
    } else |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        var lines = std.mem.tokenizeScalar(u8, input, '\n');
        while (lines.next()) |line| {
            const trimmed = std.mem.trimStart(u8, line, " \t");
            if (trimmed.len == 0 or (trimmed[0] != '{' and trimmed[0] != '[')) continue;
            const record = parse(std.json.Value, arena, line, .{ .allocate = .alloc_always }) catch |e| switch (e) {
                error.OutOfMemory => return error.OutOfMemory,
                else => continue,
            };
            try diagJson(arena, &out, record);
        }
    }
    return out.items;
}

fn diagWord(s: []const u8) []const u8 {
    return s[0 .. std.mem.findAny(u8, s, " \t") orelse s.len];
}

/// Diagnostic strings borrow the input buffer.
/// Returned details borrow input. Allocate the list in a report arena.
pub fn parseStderrErrors(arena: Allocator, input: []const u8) ![]CrateError {
    const details = [_]struct { prefix: []const u8, class: []const u8 }{
        .{ .prefix = "-> unknown call: ", .class = "UnknownFunction" },
        .{ .prefix = "-> unknown method: ", .class = "UnknownMethod" },
        .{ .prefix = "-> unresolved path ending in ", .class = "UnresolvedPath" },
        .{ .prefix = "-> unexpanded macro: ", .class = "UnexpandedMacro" },
        .{ .prefix = "-> default for ", .class = "MissingDefault" },
    };
    var out: DiagList = .empty;
    var row: ?u32 = null;
    var context: ?[]const u8 = null;
    var file: ?[]const u8 = null;
    var fallback: ?CrateError = null;
    var paired = false;
    var lines = std.mem.tokenizeScalar(u8, input, '\n');
    next_line: while (lines.next()) |raw| {
        const line = std.mem.trim(u8, raw, " \t\r");
        const loc = if (std.mem.findLast(u8, line, " in ")) |i| line[i + 4 ..] else null;
        for (details) |detail| {
            if (!std.mem.startsWith(u8, line, detail.prefix)) continue;
            try out.append(arena, .{
                .error_class = detail.class,
                .symbol_or_construct = diagWord(line[detail.prefix.len..]),
                .line = row,
                .fn_name = context,
                .file = loc orelse file,
                .message = line,
            });
            paired = true;
            continue :next_line;
        }
        const lower = "blaze: lower error ";
        const generic = "blaze: error: ";
        if (std.mem.startsWith(u8, line, lower)) {
            if (paired) {
                const last = &out.items[out.items.len - 1];
                if (last.file == null) last.file = loc;
            } else try out.append(arena, .{
                .error_class = diagWord(line[lower.len..]),
                .symbol_or_construct = context orelse loc orelse "",
                .line = row,
                .fn_name = context,
                .file = file orelse loc,
                .message = line,
            });
            paired = false;
            context = null;
            row = null;
            file = null;
        } else if (std.mem.startsWith(u8, line, generic)) {
            fallback = .{
                .error_class = diagWord(line[generic.len..]),
                .symbol_or_construct = context orelse "",
                .file = file,
                .message = line,
            };
        } else if (std.mem.find(u8, line, ": ")) |i| {
            const tail = line[i + 2 ..];
            const at = std.mem.find(u8, tail, " at ") orelse continue;
            var parts = std.mem.splitScalar(u8, line[0..i], ':');
            const path = parts.first();
            const number = std.fmt.parseInt(u32, parts.next() orelse continue, 10) catch continue;
            _ = std.fmt.parseInt(u32, parts.next() orelse continue, 10) catch continue;
            row = number;
            context = tail[0..at];
            file = path;
        }
    }
    if (out.items.len == 0) {
        if (fallback) |err| try out.append(arena, err);
    }
    return out.items;
}

pub fn classifyFailure(input: []const u8) CrateStatus {
    const has = std.ascii.findIgnoreCase;
    if (std.mem.eql(u8, input, "CompileError")) return .BLOCKED_PARSE;
    if (std.mem.eql(u8, input, "UnsupportedConstruct")) return .BLOCKED_LOWER;
    if (has(input, "parse error") != null or has(input, "ParseError") != null or has(input, "ParseFailed") != null or has(input, "syntax error") != null) return .BLOCKED_PARSE;
    if (has(input, "typeck") != null or has(input, "type check") != null or has(input, "TypeMismatch") != null or has(input, "type error") != null) return .BLOCKED_TYPECK;
    if (has(input, "lower") != null or has(input, "-> ") != null or has(input, "UnknownFunction") != null or has(input, "UnknownMethod") != null or has(input, "UnresolvedPath") != null or has(input, "UnexpandedMacro") != null or has(input, "MissingDefault") != null) return .BLOCKED_LOWER;
    return .FAIL_EXEC;
}

pub const LowerModule = enum {
    expr,
    call,
    methods,
    iter,
    traits,
    stdlib,

    pub fn path(self: LowerModule) []const u8 {
        return switch (self) {
            inline .expr, .call, .methods, .iter, .traits, .stdlib => |m| "lower/" ++ @tagName(m) ++ ".zig",
        };
    }
};

const method_routes = std.StaticStringMap(LowerModule).initComptime(.{
    .{ "iter", .iter },
    .{ "iter_mut", .iter },
    .{ "into_iter", .iter },
    .{ "next", .iter },
    .{ "map", .iter },
    .{ "flat_map", .iter },
    .{ "filter", .iter },
    .{ "filter_map", .iter },
    .{ "collect", .iter },
    .{ "fold", .iter },
    .{ "enumerate", .iter },
    .{ "zip", .iter },
    .{ "chain", .iter },
    .{ "take", .iter },
    .{ "skip", .iter },
    .{ "rev", .iter },
    .{ "for_each", .iter },
    .{ "any", .iter },
    .{ "all", .iter },
    .{ "find", .iter },
    .{ "position", .iter },
    .{ "peekable", .iter },
    .{ "expr_for", .iter },
    .{ "Iterator", .iter },
    .{ "IntoIterator", .iter },
    .{ "FromIterator", .iter },
    .{ "Default", .traits },
    .{ "Clone", .traits },
    .{ "Debug", .traits },
    .{ "Display", .traits },
    .{ "From", .traits },
    .{ "Into", .traits },
    .{ "AsRef", .traits },
    .{ "Deref", .traits },
    .{ "Drop", .traits },
    .{ "DynTrait", .traits },
    .{ "Vtable", .traits },
    .{ "catch_unwind", .stdlib },
    .{ "create_dir", .stdlib },
    .{ "read_to_string", .stdlib },
    .{ "max_value", .stdlib },
    .{ "min_value", .stdlib },
    .{ "from_utf8", .stdlib },
});

pub fn routeLowerModule(error_class: []const u8, symbol_or_construct: []const u8) LowerModule {
    const sym = symbol_or_construct;
    for ([_][]const u8{ "std::", "core::", "alloc::", "libc::" }) |prefix| {
        if (std.mem.startsWith(u8, sym, prefix)) return .stdlib;
    }
    const method = std.mem.trimStart(u8, sym, ".");
    const known = method_routes.get(method);
    if (known == .iter) return .iter;
    if (std.mem.find(u8, error_class, "Iter") != null) return .iter;
    if (std.mem.find(u8, error_class, "Trait") != null or std.mem.eql(u8, error_class, "MissingDefault")) return .traits;
    if (known) |route| return route;
    if (std.mem.find(u8, error_class, "Method") != null) return .methods;
    if (std.mem.find(u8, error_class, "Function") != null or std.mem.find(u8, error_class, "Call") != null) return .call;
    if (std.mem.eql(u8, error_class, "UnresolvedPath")) return .stdlib;
    return .expr;
}

pub fn owner(s: CrateStatus, e: CrateError) []const u8 {
    return switch (s) {
        .BLOCKED_PARSE => "front/parser/mod.zig",
        .BLOCKED_TYPECK => "sema/typeck.zig",
        .TIMEOUT => "climb/watchdog.zig",
        .UNRESOLVED => "front/manifest.zig",
        .FAIL_EXEC => "cli/run_cmd.zig",
        .PASS, .BLOCKED_LOWER => routeLowerModule(e.error_class, e.symbol_or_construct).path(),
    };
}

const BlockerKey = struct {
    error_class: []const u8,
    symbol_or_construct: []const u8,

    const Context = struct {
        pub fn hash(_: Context, key: BlockerKey) u64 {
            return std.hash.Wyhash.hash(std.hash.Wyhash.hash(0, key.error_class), key.symbol_or_construct);
        }
        pub fn eql(_: Context, a: BlockerKey, b: BlockerKey) bool {
            return std.mem.eql(u8, a.error_class, b.error_class) and std.mem.eql(u8, a.symbol_or_construct, b.symbol_or_construct);
        }
    };
};

pub const BlockerCluster = struct {
    owner: []const u8 = "",
    error_class: []const u8,
    symbol_or_construct: []const u8,
    total_hits: usize,
    crates_affected: [][]const u8,
    crates_exclusively_blocked_count: usize,
    suggested_lower_module: LowerModule,
    bellman_ev: u64,
};

fn blockerBefore(_: void, a: BlockerCluster, b: BlockerCluster) bool {
    if (a.bellman_ev != b.bellman_ev) return a.bellman_ev > b.bellman_ev;
    const order = std.mem.order(u8, a.error_class, b.error_class);
    if (order != .eq) return order == .lt;
    return std.mem.order(u8, a.symbol_or_construct, b.symbol_or_construct) == .lt;
}

/// One result per crate. Names and diagnostics borrow the input. Free each
/// crates_affected slice and then the returned slice, or use an arena.
pub fn rankBlockers(gpa: Allocator, results: []const CrateRunResult) ![]BlockerCluster {
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    const a = scratch.allocator();
    const Group = struct {
        owner: []const u8,
        hits: usize = 0,
        names: std.ArrayListUnmanaged([]const u8) = .empty,
        exclusive: usize = 0,
        last: ?usize = null,
    };
    var groups: std.HashMapUnmanaged(BlockerKey, Group, BlockerKey.Context, 80) = .empty;
    for (results, 0..) |r, i| {
        if (r.status == .PASS or r.errors.len == 0) continue;
        var distinct: usize = 0;
        var last_group: *Group = undefined;
        for (r.errors) |e| {
            const key: BlockerKey = .{ .error_class = e.error_class, .symbol_or_construct = e.symbol_or_construct };
            const slot = try groups.getOrPut(a, key);
            const group = slot.value_ptr;
            last_group = group;
            if (!slot.found_existing) group.* = .{ .owner = owner(r.status, e) };
            group.hits += 1;
            if (group.last != i) {
                group.last = i;
                distinct += 1;
                try group.names.append(a, r.name);
            }
        }
        if (distinct == 1) last_group.exclusive += 1;
    }
    const out = try gpa.alloc(BlockerCluster, groups.count());
    var filled: usize = 0;
    errdefer {
        for (out[0..filled]) |b| gpa.free(b.crates_affected);
        gpa.free(out);
    }
    var it = groups.iterator();
    while (it.next()) |entry| {
        const key = entry.key_ptr;
        const group = entry.value_ptr;
        out[filled] = .{
            .owner = group.owner,
            .error_class = key.error_class,
            .symbol_or_construct = key.symbol_or_construct,
            .total_hits = group.hits,
            .crates_affected = try gpa.dupe([]const u8, group.names.items),
            .crates_exclusively_blocked_count = group.exclusive,
            .suggested_lower_module = routeLowerModule(key.error_class, key.symbol_or_construct),
            .bellman_ev = (group.exclusive * 10 + group.names.items.len) * 100 + group.hits,
        };
        filled += 1;
    }
    std.mem.sort(BlockerCluster, out, {}, blockerBefore);
    return out;
}
