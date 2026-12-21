//! Immutable session steps. The caller owns a request arena and holds the
//! writer lock from snapshot selection through publication of the new head.
//! Publishing a node before its ref means interruption can leave an orphan,
//! but readers cannot observe a partially written node or head.
const std = @import("std");
const Io = std.Io;
const Bytes = []const u8;
const V = std.json.Value;
const eq = @import("common.zig").eq;
const cwd = Io.Dir.cwd;
const max_node = 16 << 20;
pub const empty = "0000000000000000";
pub const Kind = enum { def, expr };

fn validHex(bytes: Bytes) bool {
    if (bytes.len == 0 or bytes.len > empty.len) return false;
    for (bytes) |c| if (!std.ascii.isHex(c) or std.ascii.isUpper(c)) return false;
    return true;
}

const Node = struct {
    step_valid: Bytes = empty,
    parent_valid: Bytes,
    kind: Kind,
    source: Bytes,
    result_json: Bytes,
    elapsed_us: u64,

    // Hash the canonical wire record with its self-reference zeroed.
    fn key(self: Node, a: std.mem.Allocator) ![16]u8 {
        var canonical = self;
        canonical.step_valid = empty;
        const data = try std.json.Stringify.valueAlloc(a, canonical, .{});
        defer a.free(data);
        var hash: [32]u8 = undefined;
        std.crypto.hash.Blake3.hash(data, &hash, .{});
        return std.fmt.bytesToHex(hash[0..8].*, .lower);
    }
};

const Command = enum { @":fork", @":undo", @":checkout", @":history", @":diff" };
const Publication = enum { step, branch, advance };

pub const Dag = struct {
    a: std.mem.Allocator,
    io: Io,
    root: Bytes,
    id: Bytes,

    fn refPath(self: Dag, id: Bytes) !Bytes {
        if (id.len == 0 or id.len > 128) return error.InvalidSession;
        for (id) |c| if (!std.ascii.isAlphanumeric(c) and c != '-' and c != '_') return error.InvalidSession;
        return std.fmt.allocPrint(self.a, "{s}/refs/{s}.head", .{ self.root, id });
    }

    fn nodePath(self: Dag, key: Bytes) !Bytes {
        if (key.len != empty.len or !validHex(key) or eq(key, empty)) return error.InvalidValId;
        return std.fmt.allocPrint(self.a, "{s}/nodes/{s}.node", .{ self.root, key });
    }

    pub fn lock(self: Dag) !Io.File {
        _ = try self.refPath(self.id);
        for ([_]Bytes{ "nodes", "refs" }) |dir| {
            try cwd().createDirPath(self.io, try std.fs.path.join(self.a, &.{ self.root, dir }));
        }
        return cwd().createFile(self.io, try std.fs.path.join(self.a, &.{ self.root, "writer.lock" }), .{ .lock = .exclusive, .truncate = false });
    }

    pub fn head(self: Dag) !Bytes {
        const key = cwd().readFileAlloc(self.io, try self.refPath(self.id), self.a, .limited(17)) catch |err| switch (err) {
            error.FileNotFound => return empty,
            else => return err,
        };
        if (key.len != empty.len or !validHex(key)) return error.InvalidHead;
        return key;
    }

    fn read(self: Dag, key: Bytes) !Node {
        const data = try cwd().readFileAlloc(self.io, try self.nodePath(key), self.a, .limited(max_node));
        const node = try std.json.parseFromSliceLeaky(Node, self.a, data, .{});
        if (!eq(node.step_valid, key) or node.parent_valid.len != empty.len or !validHex(node.parent_valid) or
            !eq(&try node.key(self.a), key)) return error.CorruptNode;
        return node;
    }

    fn publish(self: Dag, path: Bytes, bytes: Bytes, mode: Publication) !void {
        var tmp = try cwd().createFileAtomic(self.io, path, .{
            .replace = mode == .advance,
            .permissions = if (@import("builtin").os.tag == .windows) .default_file else @fromBackingInt(@intCast(0o600)),
        });
        defer tmp.deinit(self.io);
        try tmp.file.writeStreamingAll(self.io, bytes);
        try tmp.file.sync(self.io);
        if (mode == .advance) return tmp.replace(self.io);
        tmp.link(self.io) catch |err| switch (err) {
            error.PathAlreadyExists => {
                if (mode == .branch) return error.BranchExists;
                const existing = try cwd().readFileAlloc(self.io, path, self.a, .limited(max_node));
                if (!eq(existing, bytes)) return error.ValIdCollision;
            },
            else => return err,
        };
    }

    pub fn commit(self: Dag, parent: Bytes, kind: Kind, source: Bytes, result_json: Bytes, elapsed_us: u64) !Bytes {
        var node: Node = .{ .parent_valid = parent, .kind = kind, .source = source, .result_json = result_json, .elapsed_us = elapsed_us };
        node.step_valid = try self.a.dupe(u8, &try node.key(self.a));
        const bytes = try std.json.Stringify.valueAlloc(self.a, node, .{});
        if (bytes.len >= max_node) return error.StepTooLarge;
        try self.publish(try self.nodePath(node.step_valid), bytes, .step);
        try self.publish(try self.refPath(self.id), node.step_valid, .advance);
        return node.step_valid;
    }

    pub fn reset(self: Dag) !void {
        try self.publish(try self.refPath(self.id), empty, .advance);
    }

    fn resolve(self: Dag, prefix: Bytes) !Bytes {
        if (!validHex(prefix)) return error.InvalidValId;
        if (prefix.len == empty.len) {
            if (!eq(prefix, empty)) _ = try self.read(prefix);
            return prefix;
        }
        var dir = try cwd().openDir(self.io, try std.fs.path.join(self.a, &.{ self.root, "nodes" }), .{ .iterate = true });
        defer dir.close(self.io);
        var match: ?Bytes = null;
        var it = dir.iterate();
        while (try it.next(self.io)) |entry| {
            const name = entry.name;
            if (entry.kind != .file or name.len != 21 or !eq(name[16..], ".node") or !validHex(name[0..16]) or !std.mem.startsWith(u8, name, prefix)) continue;
            if (match != null) return error.AmbiguousValId;
            match = try self.a.dupe(u8, name[0..16]);
        }
        const key = match orelse return error.UnknownValId;
        _ = try self.read(key);
        return key;
    }

    const Walk = struct {
        dag: Dag,
        key: Bytes,
        seen: std.StringHashMapUnmanaged(void) = .empty,

        fn next(self: *Walk) !?Node {
            if (eq(self.key, empty)) return null;
            if ((try self.seen.getOrPut(self.dag.a, self.key)).found_existing) return error.CyclicSession;
            const node = try self.dag.read(self.key);
            self.key = node.parent_valid;
            return node;
        }
    };

    pub fn definitions(self: Dag, parent: Bytes) ![]const Bytes {
        var out: std.ArrayList(Bytes) = .empty;
        var walk: Walk = .{ .dag = self, .key = parent };
        while (try walk.next()) |node| {
            if (node.kind == .def) try out.append(self.a, node.source);
        }
        std.mem.reverse(Bytes, out.items);
        return out.items;
    }

    fn value(self: Dag, result: anytype) !V {
        const bytes = try std.json.Stringify.valueAlloc(self.a, result, .{});
        return std.json.parseFromSliceLeaky(V, self.a, bytes, .{});
    }

    fn history(self: Dag, parent: Bytes) !V {
        const Row = struct { step_valid: Bytes, parent_valid: Bytes, kind: Kind, source: Bytes, result: V, elapsed_us: u64 };
        var rows: std.ArrayList(Row) = .empty;
        var walk: Walk = .{ .dag = self, .key = parent };
        while (try walk.next()) |node| {
            try rows.append(self.a, .{
                .step_valid = node.step_valid,
                .parent_valid = node.parent_valid,
                .kind = node.kind,
                .source = node.source,
                .result = try std.json.parseFromSliceLeaky(V, self.a, node.result_json, .{}),
                .elapsed_us = node.elapsed_us,
            });
        }
        return self.value(rows.items);
    }

    // Match occurrences so shadowing with identical source is visible.
    fn difference(self: Dag, lhs: []const Bytes, rhs: []const Bytes) ![]const Bytes {
        var counts: std.StringHashMapUnmanaged(usize) = .empty;
        for (rhs) |src| {
            const slot = try counts.getOrPut(self.a, src);
            if (!slot.found_existing) slot.value_ptr.* = 0;
            slot.value_ptr.* += 1;
        }
        var out: std.ArrayList(Bytes) = .empty;
        for (lhs) |src| {
            if (counts.getPtr(src)) |count| {
                if (count.* > 0) {
                    count.* -= 1;
                    continue;
                }
            }
            try out.append(self.a, src);
        }
        return out.items;
    }

    pub fn command(self: Dag, parent: Bytes, code: Bytes) !?V {
        var words = std.mem.tokenizeAny(u8, code, " \t\n\r");
        const cmd = std.meta.stringToEnum(Command, words.next() orelse return null) orelse return null;
        const arg = words.next();
        const second = words.next();
        if (words.next() != null or (second != null and cmd != .@":diff")) return error.InvalidArguments;
        var key = parent;
        var branch = self.id;
        switch (cmd) {
            .@":fork" => branch = arg orelse return error.MissingBranch,
            .@":undo" => {
                const count = try std.fmt.parseInt(usize, arg orelse "1", 10);
                var walk: Walk = .{ .dag = self, .key = parent };
                for (0..count) |_| _ = try walk.next() orelse return error.BeforeRoot;
                key = walk.key;
                if (!eq(key, empty)) _ = try self.read(key);
            },
            .@":checkout" => key = try self.resolve(arg orelse return error.MissingValId),
            .@":history" => {
                if (arg != null and !eq(arg.?, "--json")) return error.InvalidArguments;
                return try self.history(parent);
            },
            .@":diff" => {
                const lhs = try self.definitions(try self.resolve(arg orelse return error.MissingValId));
                const rhs = try self.definitions(try self.resolve(second orelse return error.MissingValId));
                return try self.value(.{ .added = try self.difference(rhs, lhs), .removed = try self.difference(lhs, rhs) });
            },
        }
        const response = try self.value(.{ .step_valid = key, .session = branch });
        try self.publish(try self.refPath(branch), key, if (cmd == .@":fork") .branch else .advance);
        return response;
    }
};

test "e2e_tests. repl immutable session fork undo checkout history diff" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dag: Dag = .{ .a = a, .io = io, .root = try tmp.dir.realPathFileAlloc(io, ".", a), .id = "main" };
    const lock_file = try dag.lock();
    defer lock_file.close(io);
    try t.expectEqualStrings(empty, try dag.head());
    const base = try dag.commit(empty, .def, "let a = 1;", "null", 1);
    const tip = try dag.commit(base, .expr, "a + 1", "2", 2);
    _ = try dag.command(tip, ":fork alt");
    try t.expectError(error.BranchExists, dag.command(tip, ":fork alt"));
    try t.expectError(error.InvalidSession, dag.command(tip, ":fork ../outside"));
    var alt = dag;
    alt.id = "alt";
    try t.expectEqualStrings(tip, try alt.head());
    _ = try dag.command(tip, ":undo");
    try t.expectEqualStrings(base, try dag.head());
    try t.expectError(error.BeforeRoot, dag.command(base, ":undo 2"));
    try t.expectEqualStrings(base, try dag.head());
    const extra = try dag.commit(base, .def, "let b = 2;", "null", 3);
    try t.expectEqualStrings(tip, try alt.head());
    const diff = (try dag.command(extra, try std.fmt.allocPrint(a, ":diff {s} {s}", .{ tip, extra }))).?;
    try t.expectEqualStrings("let b = 2;", diff.object.get("added").?.array.items[0].string);
    try t.expectEqual(@as(usize, 0), diff.object.get("removed").?.array.items.len);
    _ = try dag.command(extra, try std.fmt.allocPrint(a, ":checkout {s}", .{tip[0..12]}));
    try t.expectEqualStrings(tip, try dag.head());
    const rows = (try dag.command(tip, ":history --json")).?.array.items;
    try t.expectEqual(@as(usize, 2), rows.len);
    try t.expectEqual(@as(i64, 2), rows[0].object.get("result").?.integer);
    try t.expectEqualStrings(base, rows[1].object.get("step_valid").?.string);
    try dag.reset();
    try t.expectEqualStrings(empty, try dag.head());
    try t.expectEqualStrings(tip, try alt.head());
    try t.expectEqualStrings(base, try dag.commit(empty, .def, "let a = 1;", "null", 1));
}

test "e2e_tests. repl interrupted publication and ValId collision preserve previous head" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dag: Dag = .{ .a = a, .io = io, .root = try tmp.dir.realPathFileAlloc(io, ".", a), .id = "main" };
    const lock_file = try dag.lock();
    defer lock_file.close(io);
    const base = try dag.commit(empty, .def, "let x = 3;", "null", 1);
    const tip = try dag.commit(base, .expr, "x", "3", 1);
    _ = try dag.command(tip, ":undo");
    const path = try dag.nodePath(tip);
    const data = try cwd().readFileAlloc(io, path, a, .limited(max_node));
    const pos = std.mem.indexOf(u8, data, "\"x\"") orelse return error.MissingSource;
    data[pos + 1] = 'y';
    try cwd().writeFile(io, .{ .sub_path = path, .data = data });
    try t.expectError(error.CorruptNode, dag.command(base, try std.fmt.allocPrint(a, ":checkout {s}", .{tip})));
    try t.expectError(error.ValIdCollision, dag.commit(base, .expr, "x", "3", 1));
    try t.expectEqualStrings(base, try dag.head());
}
