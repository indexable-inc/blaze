const support = @import("support.zig");
const std = @import("std");
const gpa = std.testing.allocator;
const os_fast = @import("../os_fast.zig");
const daemon = @import("../daemon.zig");
const extents = @import("../extents.zig");
const Workspace = @import("../../sema/workspace/mod.zig").Workspace;

test "hardware floor signed Mach-O 4.4 MB" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.SkipZigTest;
    const macho = @import("../../codegen/macho.zig");
    const io = std.testing.io;
    var module: @import("../../codegen/aarch64.zig").CompiledModule = .{ .code_words = 1_100_000 };
    defer module.deinit(gpa);
    try module.fn_byte_offsets.append(gpa, 0);
    try module.words.resize(gpa, module.code_words);
    for (module.words.items, 0..) |*word, i| word.* = 0x52800000 | (@as(u32, @intCast(i % 65536)) << 5);
    module.words.items[module.code_words - 1] = 0xd65f03c0;
    const a = std.heap.smp_allocator;
    const reference = try macho.emitExecutable(a, &module, 0, "bench");
    defer a.free(reference);
    // Digest of the entire fixture emitted by the original eight-worker signer.
    try std.testing.expectEqualStrings("381ab9098bc2d04348e77df57dfb3b5ba495170e382edcb445a745f4ba857d32", &std.fmt.bytesToHex(extents.hash(reference), .lower));
    var samples: [if (builtin.mode == .fast) 31 else 1]u64 = undefined;
    for (&samples) |*ns| {
        const start = support.now();
        const image = try macho.emitExecutable(a, &module, 0, "bench");
        ns.* = support.elapsed(start);
        defer a.free(image);
        try std.testing.expectEqualSlices(u8, reference, image);
    }
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "bench", .data = reference });
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const path = try tmp.dir.realPathFileAlloc(io, "bench", arena.allocator());
    const result = try std.process.run(arena.allocator(), io, .{ .argv = &.{ "/usr/bin/codesign", "--verify", "--strict", path } });
    try std.testing.expectEqual(std.process.Child.Term{ .exited = 0 }, result.term);
    if (builtin.mode == .fast) {
        const ns: f64 = @floatFromInt(support.median(&samples));
        std.debug.print("Mach-O {d} bytes median {d:.4} ms {d:.3} GB/s\n", .{ reference.len, ns / 1e6, @as(f64, @floatFromInt(reference.len)) / ns });
    }
}

test "hardware floor parallel manifest stats and kqueue invalidation" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .macos) return error.SkipZigTest;
    const fp = @import("../exec.zig").Fingerprints;
    const t = std.testing;
    const io = t.io;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmp.dir.realPathFileAlloc(io, ".", a);
    const sock = try std.fmt.allocPrint(a, ".zig-cache/tmp/{s}/sock", .{tmp.sub_path});
    const names = try a.alloc([]const u8, 1000);
    for (names, 0..) |*name, i| {
        const leaf = try std.fmt.allocPrint(a, "f{d}.rs", .{i});
        try tmp.dir.writeFile(io, .{ .sub_path = leaf, .data = "fn f(){1}" });
        name.* = try std.fs.path.join(a, &.{ dir, leaf });
    }
    const server = try daemon.Daemon.start(std.heap.smp_allocator, .{ .workspace_dir = dir, .store_dir = dir, .socket_path = sock });
    defer server.stop();
    const started = std.Io.Timestamp.now(io, .real).nanoseconds;
    const manifest = try fp.capture(a, io, names, &.{dir}, &.{}, started) orelse return error.UnstableInput;
    // Advance only the age cutoff. All filesystem metadata and syscall
    // timings come from the live fixture, including the same-second miss.
    const mature = started + 2 * std.time.ns_per_s;
    const file = try tmp.dir.openFile(io, "f999.rs", .{ .mode = .read_write });
    defer file.close(io);
    const stamp = (try file.stat(io)).mtime;
    try t.expect(!try fp.valid(a, io, manifest, stamp.nanoseconds));
    try t.expect(!try fp.valid(a, io, manifest[0 .. manifest.len - 1], mature));
    var samples: [if (builtin.mode == .fast) 31 else 1]u64 = undefined;
    for (&samples) |*ns| {
        const start = support.now();
        const valid = try fp.valid(std.heap.smp_allocator, io, manifest, mature);
        ns.* = support.elapsed(start);
        try t.expect(valid);
    }
    const stat_ns = support.median(&samples);
    const roots = try std.fmt.allocPrint(a, "{s}\x00", .{dir});
    const index: [32]u8 = @splat(1);
    const baseline = try daemon.Client.root(sock, index, roots) orelse return error.MissingDigest;
    for (&samples) |*ns| {
        const start = support.now();
        const digest = try daemon.Client.root(sock, index, roots) orelse return error.MissingDigest;
        ns.* = support.elapsed(start);
        try t.expectEqual(baseline, digest);
    }
    const socket_ns = support.median(&samples);
    try file.setTimestamps(io, .{ .modify_timestamp = .{ .new = .{ .nanoseconds = stamp.nanoseconds - std.time.ns_per_s } } });
    try t.expect(!try fp.valid(a, io, manifest, mature));
    try file.writePositionalAll(io, "2", "fn f(){".len);
    try file.setTimestamps(io, .{ .modify_timestamp = .{ .new = stamp } });
    try t.expect(!try fp.valid(a, io, manifest, mature));
    const edited = try daemon.Client.root(sock, index, roots) orelse return error.MissingDigest;
    try t.expect(!std.mem.eql(u8, &baseline, &edited));
    try tmp.dir.writeFile(io, .{ .sub_path = "new.rs", .data = "fn added(){}" });
    const added = try daemon.Client.root(sock, index, roots) orelse return error.MissingDigest;
    try t.expect(!std.mem.eql(u8, &edited, &added));
    if (builtin.mode == .fast) {
        std.debug.print("1000 files median {d} ns, clean root socket median {d} ns\n", .{ stat_ns, socket_ns });
    }
}

test "hardware floor disconnected CLI and watched inventories agree" {
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    const t = std.testing;
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDir(io, "src", .default_dir);
    try tmp.dir.writeFile(io, .{ .sub_path = "src/a.rs", .data = "fn a(){1}" });
    const src = try tmp.dir.realPathFileAlloc(io, "src", a);
    const socket = try std.fmt.allocPrint(a, ".zig-cache/tmp/{s}/daemon.sock", .{tmp.sub_path});
    const roots = try std.fmt.allocPrint(a, "{s}\x00", .{src});
    const index: [32]u8 = @splat(3);
    const base = try daemon.Client.root(socket, index, roots) orelse return error.MissingDigest;
    const file = try tmp.dir.openFile(io, "src/a.rs", .{ .mode = .read_write });
    defer file.close(io);
    const stamp = (try file.stat(io)).mtime;
    try file.writePositionalAll(io, "2", "fn a(){".len);
    try file.setTimestamps(io, .{ .modify_timestamp = .{ .new = stamp } });
    const edit = try daemon.Client.root(socket, index, roots) orelse return error.MissingDigest;
    try t.expect(!std.mem.eql(u8, &base, &edit));
    try tmp.dir.writeFile(io, .{ .sub_path = "src/new.rs", .data = "fn b(){}" });
    const added = try daemon.Client.root(socket, index, roots) orelse return error.MissingDigest;
    try t.expect(!std.mem.eql(u8, &edit, &added));
    const server = try daemon.Daemon.start(gpa, .{ .workspace_dir = src, .store_dir = src, .socket_path = socket });
    defer server.stop();
    try t.expectEqual(added, try daemon.Client.root(socket, index, roots) orelse return error.MissingDigest);
}

test "os_fast clone never replaces an existing destination" {
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const base = ".zig-cache/tmp/" ++ tmp.sub_path;
    try tmp.dir.writeFile(io, .{ .sub_path = "source", .data = "original" });
    try os_fast.cloneOrCopyFile(io, base ++ "/source", base ++ "/copy");
    try tmp.dir.writeFile(io, .{ .sub_path = "source", .data = "changed" });
    try std.testing.expectError(error.PathAlreadyExists, os_fast.cloneOrCopyFile(io, base ++ "/source", base ++ "/copy"));
    var buf: [16]u8 = undefined;
    try std.testing.expectEqualStrings("original", try tmp.dir.readFile(io, "copy", &buf));
}

const StdScan = struct {
    const Row = struct {
        path: []const u8,
        size: u64,
        mtime_ns: i128,
        ctime_ns: i128,
        inode: ?std.Io.File.INode,

        fn less(_: void, a: Row, b: Row) bool {
            return std.mem.lessThan(u8, a.path, b.path);
        }
    };
    alloc: std.mem.Allocator,
    parent: []const u8 = "",
    dirs: std.ArrayList([]const u8) = .empty,
    files: std.ArrayList(Row) = .empty,
    calls: usize = 0,
    ns: u64 = 0,

    selection: ?*const std.StringHashMapUnmanaged(void) = null,

    fn visit(self: *StdScan, e: os_fast.Entry) anyerror!void {
        const dir = e.kind == .directory;
        if (!dir and (e.kind != .file or !std.mem.endsWith(u8, e.name, ".rs"))) return;
        const path = try std.fmt.allocPrint(self.alloc, "{s}/{s}", .{ self.parent, e.name });
        if (self.selection) |set| {
            if (dir or !set.contains(path)) return;
        }
        if (dir) return self.dirs.append(self.alloc, path);
        try self.files.append(self.alloc, .{ .path = path, .size = e.size, .mtime_ns = e.mtime_ns, .ctime_ns = e.ctime_ns, .inode = e.inode });
    }

    // Use the same Darwin readdir primitive as std.Io.Dir.Iterator, counting
    // actual buffer refills (including EOF), not iterator.next invocations.
    fn posixScan(self: *StdScan, dir: std.Io.Dir) !void {
        var buf: [65536]u8 align(8) = undefined;
        var base: i64 = 0;
        while (true) {
            const n = std.c.getdirentries(dir.handle, &buf, buf.len, &base);
            self.calls += 1;
            if (n < 0) return std.posix.unexpectedErrno(std.posix.errno(n));
            if (n == 0) return;
            var offset: usize = 0;
            while (offset < n) {
                const e: *align(1) const std.c.dirent = @ptrCast(&buf[offset]);
                offset += e.reclen;
                const name = @as([*]const u8, @ptrCast(&e.name))[0..e.namlen];
                if (e.ino == 0 or std.mem.eql(u8, name, ".") or std.mem.eql(u8, name, "..")) continue;
                const stat = try dir.statFile(std.testing.io, name, .{ .follow_symlinks = false });
                self.calls += 1;
                try self.visit(.{ .name = name, .kind = stat.kind, .size = stat.size, .mtime_ns = stat.mtime.nanoseconds, .ctime_ns = stat.ctime.nanoseconds, .inode = @intCast(stat.inode) });
            }
        }
    }

    fn run(alloc: std.mem.Allocator, comptime bulk: bool, roots: []const []const u8, selection: ?*const std.StringHashMapUnmanaged(void)) !StdScan {
        const io = std.testing.io;
        var scan = StdScan{ .alloc = alloc, .selection = selection };
        try scan.dirs.appendSlice(alloc, roots);
        const start = support.now();
        var i: usize = 0;
        while (i < scan.dirs.items.len) : (i += 1) {
            scan.parent = scan.dirs.items[i];
            const dir = try std.Io.Dir.cwd().openDir(io, scan.parent, .{ .iterate = true });
            defer dir.close(io);
            if (bulk) {
                const calls = try os_fast.bulkScanDir(io, dir, &scan, visit);
                if (calls == 0) return error.ExpectedGetattrlistbulk;
                scan.calls += calls;
            } else try scan.posixScan(dir);
        }
        scan.ns = support.elapsed(start);
        std.mem.sort(Row, scan.files.items, {}, Row.less);
        return scan;
    }
};

test "os_fast getattrlistbulk library/std exact Rust path, size and nanosecond mtime parity" {
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    try compareStd(alloc, &.{"../library/std"}, null);
}

fn compareStd(alloc: std.mem.Allocator, roots: []const []const u8, selection: ?*const std.StringHashMapUnmanaged(void)) !void {
    _ = try StdScan.run(alloc, false, roots, selection); // warm the same directory tree for both timed walks
    const bulk = try StdScan.run(alloc, true, roots, selection);
    const posix = try StdScan.run(alloc, false, roots, selection);
    try std.testing.expect(posix.files.items.len > 0);
    if (selection) |set| try std.testing.expectEqual(set.count(), posix.files.items.len);
    try std.testing.expectEqualDeep(posix.files.items, bulk.files.items);
    try std.testing.expectEqual(posix.dirs.items.len, bulk.dirs.items.len);
    const p: f64 = @floatFromInt(posix.ns);
    const b: f64 = @floatFromInt(bulk.ns);
    std.debug.print("\nlibrary/std {d} .rs, {d} dirs | readdir+stat {d} calls {d:.4} ms | getattrlistbulk {d} calls {d:.4} ms | {d:.2}x fewer enumeration+stat calls, {d:.2}x speedup\n", .{
        posix.files.items.len, posix.dirs.items.len, posix.calls, p / 1e6, bulk.calls, b / 1e6, @as(f64, @floatFromInt(posix.calls)) / @as(f64, @floatFromInt(bulk.calls)), p / b,
    });
}

// The check workspace includes dependencies outside library/std. Resolve
// the real input set before timing either walk, including those directories.
test "os_fast resolved std workspace parity" {
    if (@import("builtin").os.tag != .macos) return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    const io = std.testing.io;
    const root = "../library/std";
    var ws = try Workspace.loadFromPathWithOptions(std.heap.smp_allocator, io, root, .{ .compute_content_hashes = false });
    defer ws.deinit(std.heap.smp_allocator);
    var files: std.StringHashMapUnmanaged(void) = .empty;
    var dirs: std.StringHashMapUnmanaged(void) = .empty;
    var roots: std.ArrayList([]const u8) = .empty;
    for (ws.files.items(.path)) |sym| {
        const rel = ws.interner.get(sym);
        if (!std.mem.endsWith(u8, rel, ".rs")) continue;
        const path = try std.fs.path.resolveAlloc(alloc, &.{ root, rel });
        try files.put(alloc, path, {});
        const parent = std.fs.path.dirname(path) orelse return error.MissingParent;
        if (!(try dirs.getOrPut(alloc, parent)).found_existing) try roots.append(alloc, parent);
    }
    try compareStd(alloc, roots.items, &files);
}

test "OS externs stay in store/os_fast.zig" {
    const io = std.testing.io;
    var src = try std.Io.Dir.cwd().openDir(io, "src", .{ .iterate = true });
    defer src.close(io);
    var files = try src.walk(gpa);
    defer files.deinit();
    while (try files.next(io)) |entry| {
        if (entry.kind != .file or !std.mem.endsWith(u8, entry.basename, ".zig")) continue;
        if (std.mem.eql(u8, entry.path, "store" ++ std.fs.path.sep_str ++ "os_fast.zig")) continue;
        const code = try src.readFileAllocOptions(io, entry.path, gpa, .limited(16 << 20), .of(u8), 0);
        defer gpa.free(code);
        var tokens = std.zig.Tokenizer.init(code);
        while (true) {
            const token = tokens.next();
            if (token.tag == .eof) break;
            if (token.tag != .keyword_extern) continue;
            var kind = tokens.next();
            if (kind.tag == .string_literal) kind = tokens.next();
            if (kind.tag != .keyword_fn and kind.tag != .keyword_var) continue;
            const name = tokens.next().loc;
            // These symbols are defined by inline assembly in the compiler.
            if (std.mem.startsWith(u8, code[name.start..name.end], "blaze_")) continue;
            std.debug.print("{s}: move {s} to store/os_fast.zig\n", .{ entry.path, code[name.start..name.end] });
            return error.OsExternOutsidePlatformModule;
        }
    }
}
