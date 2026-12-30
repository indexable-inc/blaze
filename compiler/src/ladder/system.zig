//! Which system a crate is scored for. A crate compiles when it does on a system that it is for, and some have
//! nothing for this one: they stop at `compile_error!`, use names that only another libc has, or are empty here.
const std = @import("std");
const ledger = @import("ledger.zig");
const toml = @import("../rust/package/toml.zig");
const cfg = @import("../rust/package/cfg.zig");
const convention = @import("code.zig").convention;
pub const here = @import("mod.zig").here;
const Code = @import("../rust/names/defs.zig").Code;
const A = std.mem.Allocator;
const S = []const u8;
const mem = std.mem;

/// Asked in this order after what the author says.
const usual = [_]S{ "x86_64-unknown-linux-gnu", "x86_64-pc-windows-msvc" };

/// The table with which docs.rs builds a package.
pub fn docs(a: A, manifest: S) !?toml.Table {
    for (try toml.parse(a, manifest)) |table| {
        if (table.path.len != 4) continue;
        for (table.path, [_]S{ "package", "metadata", "docs", "rs" }) |part, want| {
            if (!mem.eql(u8, part, want)) break;
        } else return table;
    }
    return null;
}

/// The other systems to ask for a crate that has `root` on `target`, the best first. None when it is fine there.
pub fn others(a: A, manifest: S, root: *const ledger.Root, target: S) ![]const S {
    // A macro crate runs in the compiler, whatever that compiles for. Asked about another system, a crate that is
    // for others only is not whole.
    if (!mem.eql(u8, target, here)) {
        for (root.rows.bad.items) |row| {
            if (row.rung == .graph and mem.eql(u8, row.reason, @errorName(error.UnitOfAnotherSystem))) return &.{here};
        }
        return &.{};
    }
    var found = try authors(a, manifest);
    switch (against(root)) {
        .other => return &.{},
        // A script fails for many reasons, so only what the author says counts.
        .script => if (found.contains(here)) return &.{},
        .system => for (usual) |t| try found.put(a, t, {}),
    }
    var out: std.ArrayList(S) = .empty;
    for (found.keys()) |t| if (!mem.eql(u8, t, here) and known(t)) try out.append(a, t);
    return out.items;
}

/// Whether the author names systems, none of them known here, and what is against the crate can be the system.
pub fn lacking(a: A, manifest: S, root: *const ledger.Root) !bool {
    if (against(root) == .other) return false;
    const named = try authors(a, manifest);
    for (named.keys()) |t| if (known(t)) return false;
    return named.count() != 0;
}

/// Whether this compiler has cfgs and machine code for it.
fn known(target: S) bool {
    _ = cfg.flags(target, .target) catch return false;
    _ = convention(target) catch return false;
    return true;
}

/// The systems that docs.rs builds the package for, the default one first.
fn authors(a: A, manifest: S) !std.StringArrayHashMapUnmanaged(void) {
    var found: std.StringArrayHashMapUnmanaged(void) = .empty;
    if (try docs(a, manifest)) |table| {
        if (table.field("default-target")) |f| {
            if (!f.quoted) return error.InvalidDocsTarget;
            try found.put(a, f.value, {});
        }
        if (table.field("targets")) |f| for (f.array orelse return error.InvalidDocsTarget) |t| try found.put(a, t, {});
    }
    return found;
}

/// What is against the crate: maybe the system, a build script that gave nothing, or neither.
fn against(root: *const ledger.Root) enum { other, script, system } {
    if (!root.loads()) return .other;
    if (empty(root)) return .system;
    var script = false;
    for (root.rows.bad.items) |row| {
        if (row.rung == .names) {
            const own = if (mem.startsWith(u8, row.reason, blocked)) row.reason[blocked.len..] else row.reason;
            const code = std.meta.stringToEnum(Code, own[0 .. mem.findScalar(u8, own, ':') orelse continue]) orelse
                continue;
            switch (code) {
                .compile_error,
                .unresolved_import,
                .unresolved_path,
                .unresolved_macro,
                .missing_file,
                .refused_file,
                => return .system,
                .gap => script = script or mem.eql(u8, own, @import("names.zig").no_outputs),
                .syntax,
                .unresolved_unstable,
                .outer_parameter,
                .outer_label,
                .outer_local,
                .constant_local,
                .later_parameter,
                .generic_operation,
                .generic_discriminant,
                .shadowed,
                .no_module,
                .unrelated_module,
                .dependent_parameter,
                .module_arguments,
                .needless_visibility,
                .parameter_pattern,
                .dotted_range,
                .lifetime_name,
                .no_rule_matched,
                .ambiguous,
                .private,
                .duplicate,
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
                .feature_gate,
                .missing_library,
                .missing_env,
                => {},
            }
        }
    }
    return if (script) .script else .other;
}

const blocked = "blocked by names: ";

/// A crate without one path, as one that starts with `#![cfg(windows)]` is anywhere else.
fn empty(root: *const ledger.Root) bool {
    return root.cells.getPtrConst(.names).total == 0;
}

/// Why the score `new`, on another system, says no more about the crate than `old`. Null when all its names are
/// found there, so that it counts.
pub fn dropped(old: *const ledger.Root, new: *const ledger.Root) ?S {
    if (!new.loads()) return if (new.rows.bad.items.len == 0) "it was not loaded" else new.rows.bad.items[0].reason;
    if (empty(new)) return "it is empty";
    if (empty(old)) return null;
    for (new.rows.bad.items) |row| if (row.rung == .graph or row.rung == .names) return row.reason;
    return null;
}

test "rust.session a crate that is not for this system is asked about the author's and then the usual ones" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const none = "[package]\nname = 'a'\n";
    const some = none ++
        "[package.metadata.docs.rs]\ndefault-target = 'aarch64-unknown-linux-gnu'\ntargets = ['x86_64-pc-windows-msvc', 'thumbv7em-none-eabi', '" ++
        here ++
        "']\n";
    const away = none ++ "[package.metadata.docs.rs]\ntargets = ['aarch64-unknown-linux-gnu', 'thumbv7em-none-eabi']\n";
    const Case = struct { reason: S, total: u64 = 3, manifest: S = none, want: []const S };
    for ([_]Case{
        .{ .reason = "", .manifest = some, .want = &.{} },
        .{ .reason = "gap: build outputs", .want = &.{} },
        .{ .reason = "gap: build outputs", .manifest = some, .want = &.{} },
        .{
            .reason = "blocked by names: gap: build outputs",
            .manifest = away,
            .want = &.{"aarch64-unknown-linux-gnu"},
        },
        .{ .reason = "gap: other", .manifest = away, .want = &.{} },
        .{ .reason = "no_rule_matched: x", .want = &.{} },
        .{ .reason = "compile_error: only Linux", .want = &usual },
        .{ .reason = "blocked by names: unresolved_import: libc::epoll_event", .want = &usual },
        .{ .reason = "", .total = 0, .want = &usual },
        .{
            .reason = "unresolved_path: x",
            .manifest = some,
            .want = &.{ "aarch64-unknown-linux-gnu", "x86_64-pc-windows-msvc", "x86_64-unknown-linux-gnu" },
        },
    }) |case| {
        errdefer std.debug.print("{s} of {d}\n", .{ case.reason, case.total });
        const root = try sample(a, case.reason, case.total);
        const got = try others(a, case.manifest, &root, here);
        var want: std.ArrayList(S) = .empty;
        for (case.want) |name| if (!mem.eql(u8, name, here)) try want.append(a, name);
        try t.expectEqual(want.items.len, got.len);
        for (want.items, got) |x, y| try t.expectEqualStrings(x, y);
    }
    var root = try sample(a, "compile_error: x", 3);
    try t.expectEqual(0, (try others(a, some, &root, "x86_64-pc-windows-gnu")).len);
    root = .{ .dir = "/x" };
    try root.rows.bad.append(a, .{
        .key = 0,
        .rung = .graph,
        .mark = .wrong,
        .path = "",
        .reason = "UnitOfAnotherSystem",
        .file = "",
        .line = 0,
        .detail = "",
    });
    const got = try others(a, some, &root, "x86_64-pc-windows-gnu");
    try t.expectEqual(1, got.len);
    try t.expectEqualStrings(here, got[0]);
}

test "rust.session a crate only for unknown systems is told from one that fails here for another reason" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const start = "[package]\nname = 'a'\n[package.metadata.docs.rs]\ntargets = [";
    const Case = struct { targets: S, reason: S = "unresolved_import: x", want: bool };
    for ([_]Case{
        .{ .targets = "'aarch64-linux-android', 'thumbv7em-none-eabi'", .want = true },
        .{ .targets = "'aarch64-linux-android', 'thumbv7em-none-eabi'", .reason = "no_rule_matched: x", .want = false },
        .{ .targets = "'aarch64-linux-android', 'x86_64-unknown-linux-gnu'", .want = false },
        .{ .targets = "'thumbv7em-none-eabi'", .reason = "gap: build outputs", .want = true },
        .{ .targets = "'wasm32-unknown-unknown'", .reason = "gap: build outputs", .want = false },
        .{ .targets = "", .want = false },
    }) |case| {
        const root = try sample(a, case.reason, 3);
        try t.expectEqual(case.want, try lacking(a, try mem.concat(a, u8, &.{ start, case.targets, "]\n" }), &root));
    }
}

test "rust.session the score of another system counts only when every name is found there" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const bad = try sample(a, "compile_error: x", 3);
    const none = try sample(a, "", 0);
    const good = try sample(a, "", 3);
    const Case = struct { *const ledger.Root, *const ledger.Root, ?S };
    for ([_]Case{
        .{ &bad, &good, null },              .{ &none, &good, null },         .{ &none, &bad, null },
        .{ &bad, &bad, "compile_error: x" }, .{ &bad, &none, "it is empty" }, .{ &none, &none, "it is empty" },
    }) |case| {
        try t.expectEqualDeep(case[2], dropped(case[0], case[1]));
    }
}

fn sample(a: A, reason: S, total: u64) !ledger.Root {
    var root: ledger.Root = .{ .dir = "/x/a" };
    root.cells.getPtr(.names).* = .{ .measured = true, .done = total, .total = total };
    if (reason.len != 0) try root.rows.bad.append(a, .{ .key = 1, .rung = .names, .mark = .wrong, .reason = reason });
    return root;
}
