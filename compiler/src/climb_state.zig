//! Run-scoped arena owns decoded records, dependency decisions and dispatch plan.
const std = @import("std");
const c = @import("climb.zig");
const A = std.mem.Allocator;
const S = []const u8;
const Io = std.Io;
const Status = enum { PASS, FAIL_EXEC, LOWER, PARSE, TYPECK, TIMEOUT, UNRESOLVED };

fn status(s: c.CrateStatus) Status {
    return switch (s) {
        .BLOCKED_LOWER => .LOWER,
        .BLOCKED_PARSE => .PARSE,
        .BLOCKED_TYPECK => .TYPECK,
        .PASS => .PASS,
        .FAIL_EXEC => .FAIL_EXEC,
        .TIMEOUT => .TIMEOUT,
        .UNRESOLVED => .UNRESOLVED,
    };
}

pub fn owner(s: c.CrateStatus, e: c.CrateError) S {
    const routes = std.StaticStringMap(S).initComptime(.{
        .{ "PARSE", "front/parser.zig" }, .{ "TYPECK", "sema/typeck.zig" }, .{ "TIMEOUT", "climb.zig" }, .{ "UNRESOLVED", "front/manifest.zig" }, .{ "FAIL_EXEC", "cli/run_cmd.zig" },
    });
    return routes.get(@tagName(status(s))) orelse c.routeLowerModule(e.error_class, e.symbol_or_construct).path();
}

const Diagnostic = struct { kind: S, symbol: S, file: ?S, line: ?u32, fn_name: ?S, subsystem_hint: S };
const Record = struct {
    name: S,
    version: S,
    source: ?S,
    directory: ?S = null,
    depth: u32,
    status: Status,
    pass_count: u32,
    fail_count: u32,
    elapsed_ms: u64,
    failing_tests: []const S,
    top_errors: []const Diagnostic,
    consecutive_fail_runs: u64,
    last_changed_epoch: u64,
    fingerprint: u64,
    fn reusable(self: Record, hash: u64, deps_ok: bool) bool {
        return self.status == .PASS and self.fingerprint == hash and deps_ok;
    }
};
const Priority = struct { kind: S, symbol: S, crates_unlocked: usize, hits: usize, bellman_ev: u64, subsystem_hint: S, crates: []const S };
pub const Track = struct { file: S, blockers: []const Priority };
pub const Ledger = struct {
    epoch: u64 = 0,
    crates: []const Record = &.{},
    blockers: []const Priority = &.{},
    pub fn load(a: A, io: Io, path: S) !Ledger {
        const bytes = Io.Dir.cwd().readFileAlloc(io, path, a, .limited(256 << 20)) catch |err| switch (err) {
            error.FileNotFound => return .{},
            else => {
                @branchHint(.cold);
                return err;
            },
        };
        return std.json.parseFromSliceLeaky(Ledger, a, bytes, .{});
    }
    pub fn save(self: Ledger, a: A, io: Io, path: S) !void {
        const data = try std.json.Stringify.valueAlloc(a, self, .{});
        var file = try Io.Dir.cwd().createFileAtomic(io, path, .{ .make_path = true, .replace = true });
        defer file.deinit(io);
        try file.file.writeStreamingAll(io, data);
        try file.replace(io);
    }
};

pub const Delta = struct {
    newly_pass: std.ArrayList(S) = .empty,
    regressions: usize = 0,
    unchanged: usize = 0,
    blocked: usize = 0,
    reused: usize = 0,
    fn count(self: *Delta, a: A, name: S, old: ?Status, new: Status) !void {
        if (new != .PASS) self.blocked += 1;
        if (old == new) self.unchanged += 1 else if (new == .PASS) try self.newly_pass.append(a, name) else if (old == .PASS) self.regressions += 1;
    }
    pub fn print(self: Delta, w: anytype) !void {
        try w.print("Delta vs prev: +{d} newly PASS", .{self.newly_pass.items.len});
        for (self.newly_pass.items, 0..) |name, i| try w.print("{s}{s}", .{ if (i == 0) " (" else ", ", name });
        if (self.newly_pass.items.len != 0) try w.writeAll(")");
        try w.print(", {d} regressions, {d} remaining blocked, {d} reused\n", .{ self.regressions, self.blocked, self.reused });
    }
};

fn key(a: A, name: S, version: S, source: ?S, directory: ?S) !S {
    return std.fmt.allocPrint(a, "{s}\x00{s}\x00{s}\x00{s}", .{ name, version, source orelse "", directory orelse "" });
}
fn before(_: void, x: S, y: S) bool {
    return std.mem.lessThan(u8, x, y);
}

fn fingerprint(a: A, io: Io, n: c.CrateNode, dag: *const c.CrateDag) !u64 {
    const base = n.dir_path orelse return 0;
    var scratch = std.heap.ArenaAllocator.init(a);
    defer scratch.deinit();
    const tmp = scratch.allocator();
    var dir = try Io.Dir.cwd().openDir(io, base, .{ .iterate = true });
    defer dir.close(io);
    var walker = try dir.walkSelectively(tmp);
    defer walker.deinit();
    var paths: std.ArrayList(S) = .empty;
    while (try walker.next(io)) |e| {
        if (e.kind == .directory) {
            for ([_]S{ ".git", ".blaze", "target" }) |skip| {
                if (std.mem.eql(u8, e.basename, skip)) break;
            } else try walker.enter(io, e);
        }
        if (e.kind == .file and (std.mem.endsWith(u8, e.basename, ".rs") or std.mem.endsWith(u8, e.basename, ".bl") or std.mem.eql(u8, e.basename, "Cargo.toml"))) try paths.append(tmp, try tmp.dupe(u8, e.path));
    }
    std.mem.sort(S, paths.items, {}, before);
    var h = std.hash.Wyhash.init(0);
    h.update(base);
    for (paths.items) |path| {
        const bytes = try dir.readFileAlloc(io, path, std.heap.page_allocator, .limited(128 << 20));
        defer std.heap.page_allocator.free(bytes);
        h.update(path);
        h.update(std.mem.asBytes(&std.hash.Wyhash.hash(0, bytes)));
    }
    for (n.deps) |id| {
        const dep = dag.nodes[id];
        h.update(try key(tmp, dep.name, dep.version, dep.source, dep.dir_path));
    }
    return h.final();
}

pub const Input = struct { old: ?Record = null, hash: u64 = 0, reuse: bool = false };
pub fn prepare(a: A, io: Io, dag: *const c.CrateDag, prev: Ledger, failed_only: bool, max_depth: ?u32) ![]Input {
    var index: std.StringHashMapUnmanaged(Record) = .empty;
    const inputs = try a.alloc(Input, dag.nodes.len);
    errdefer a.free(inputs);
    @memset(inputs, .{});
    for (prev.crates) |r| try index.put(a, try key(a, r.name, r.version, r.source, r.directory), r);
    for (dag.topo_order) |id| {
        const n = dag.nodes[id];
        if (n.depth > (max_depth orelse std.math.maxInt(u32))) break;
        const old = index.get(try key(a, n.name, n.version, n.source, n.dir_path));
        const hash = try fingerprint(a, io, n, dag);
        var ok = failed_only and !n.in_cycle and n.entry_path != null;
        for (n.deps) |dep| ok = ok and inputs[dep].reuse;
        inputs[id] = .{ .old = old, .hash = hash, .reuse = if (old) |r| r.reusable(hash, ok) else false };
    }
    return inputs;
}

fn group(a: A, ranked: []const Priority) ![]const Track {
    var out: std.ArrayList(Track) = .empty;
    var lists: std.array_hash_map.String(std.ArrayList(Priority)) = .empty;
    for (ranked) |p| {
        const slot = try lists.getOrPut(a, p.subsystem_hint);
        if (!slot.found_existing) slot.value_ptr.* = .empty;
        try slot.value_ptr.append(a, p);
    }
    for (lists.keys(), lists.values()) |file, list| try out.append(a, .{ .file = file, .blockers = list.items });
    return out.items;
}

pub fn finish(a: A, dag: *const c.CrateDag, inputs: []const Input, epoch: u64, report: *c.ClimbReport, top: usize) !Ledger {
    const records = try a.alloc(Record, report.results.len);
    for (report.results, records) |r, *rec| {
        const input = inputs[r.crate_id];
        const old = input.old;
        const prior = if (old) |o| o.status else null;
        const s = status(r.status);
        try report.delta.count(a, r.name, prior, s);
        if (input.reuse) report.delta.reused += 1;
        const errors = try a.alloc(Diagnostic, @min(10, r.errors.len));
        for (errors, r.errors[0..errors.len]) |*d, e| d.* = .{
            .kind = e.error_class,
            .symbol = e.symbol_or_construct,
            .file = e.file,
            .line = e.line,
            .fn_name = e.fn_name,
            .subsystem_hint = owner(r.status, e),
        };
        rec.* = .{
            .name = r.name,
            .version = r.version,
            .source = dag.nodes[r.crate_id].source,
            .directory = dag.nodes[r.crate_id].dir_path,
            .depth = r.depth,
            .status = s,
            .pass_count = r.passed_tests,
            .fail_count = r.failed_tests,
            .elapsed_ms = r.elapsed_ms,
            .failing_tests = r.failing_tests,
            .top_errors = errors,
            .fingerprint = input.hash,
            .consecutive_fail_runs = if (s == .PASS) 0 else if (old) |o| o.consecutive_fail_runs + 1 else 1,
            .last_changed_epoch = if (prior == s) old.?.last_changed_epoch else epoch,
        };
    }
    const ranked = try a.alloc(Priority, report.blockers.len);
    for (ranked, report.blockers) |*p, b| p.* = .{
        .kind = b.error_class,
        .symbol = b.symbol_or_construct,
        .hits = b.total_hits,
        .crates_unlocked = b.crates_exclusively_blocked_count,
        .bellman_ev = b.bellman_ev,
        .subsystem_hint = b.owner,
        .crates = b.crates_affected,
    };
    report.tracks = try group(a, ranked[0..@min(top, ranked.len)]);
    return .{ .epoch = epoch, .crates = records, .blockers = ranked };
}

const t = std.testing;
const example: Record = .{
    .name = "tiny",
    .version = "1",
    .source = null,
    .depth = 0,
    .status = .PASS,
    .pass_count = 2,
    .fail_count = 0,
    .elapsed_ms = 4,
    .failing_tests = &.{},
    .top_errors = &.{},
    .consecutive_fail_runs = 0,
    .last_changed_epoch = 1,
    .fingerprint = 123,
};

test "climb ledger round trip" {
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const path = try std.fs.path.join(a, &.{ try tmp.dir.realPathFileAlloc(t.io, ".", a), ".blaze/climb-state.json" });
    const ledger: Ledger = .{ .epoch = 1, .crates = &.{example} };
    try ledger.save(a, t.io, path);
    try t.expectEqualDeep(ledger, try Ledger.load(a, t.io, path));
}
test "climb delta" {
    var d: Delta = .{};
    defer d.newly_pass.deinit(t.allocator);
    try d.count(t.allocator, "a", .LOWER, .PASS);
    try d.count(t.allocator, "b", .PASS, .TIMEOUT);
    try d.count(t.allocator, "c", .PASS, .PASS);
    try t.expectEqualStrings("a", d.newly_pass.items[0]);
    try t.expect(d.regressions == 1 and d.unchanged == 1 and d.blocked == 1);
}
test "climb failed-only requires unchanged PASS and green dependencies" {
    var r = example;
    try t.expect(r.reusable(123, true));
    try t.expect(!r.reusable(124, true));
    try t.expect(!r.reusable(123, false));
    r.status = .LOWER;
    try t.expect(!r.reusable(123, true));
}
test "climb disjoint tracks preserve descending Bellman EV" {
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var p: Priority = .{
        .kind = "UnknownFunction",
        .symbol = "f",
        .hits = 3,
        .crates_unlocked = 1,
        .bellman_ev = 1103,
        .subsystem_hint = "lower/call.zig",
        .crates = &.{"tiny"},
    };
    var ranked = [_]Priority{ p, p, p };
    ranked[1].subsystem_hint = "front/parser.zig";
    ranked[1].bellman_ev = 1102;
    p.bellman_ev = 1101;
    ranked[2] = p;
    const tracks = try group(arena.allocator(), &ranked);
    try t.expect(tracks.len == 2 and tracks[0].blockers.len == 2);
    try t.expect(tracks[0].blockers[0].bellman_ev > tracks[0].blockers[1].bellman_ev);
}
