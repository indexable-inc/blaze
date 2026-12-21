//! Object cache for trusted cc::Build driver requests. Use the compiler's
//! dependency file so conditional, generated and nested includes follow C rules.
//! The caller pins the toolchain (including system headers) via compiler_id.
const std = @import("std");
const builtin = @import("builtin");
const sysroot = @import("c_sysroot.zig");
const S = []const u8;
const A = std.mem.Allocator;
const Io = std.Io;
const cwd = Io.Dir.cwd;
const Blake = std.crypto.hash.Blake3;
const Id = [32]u8;
const fmt = std.fmt.allocPrint;
const hex = std.fmt.bytesToHex;

pub const Request = struct {
    session: ?*Session = null,
    store: S = ".blaze/store",
    source: S,
    compiler_id: S,
    driver: enum { zig, host } = .zig,
    target: ?S = null,
    /// Independent options, supplied as single argv entries. For order-sensitive
    /// options such as include searches use ordered_flags.
    flags: []const S = &.{},
    ordered_flags: []const S = &.{},
};
pub const Object = struct { key: Id, path: S, hit: bool };

const Input = struct { path: S, bytes: S };
/// Retain the last publication in the same arena as compile(). Revalidate
/// every byte, including the on-disk commit record and object, before reuse.
pub const Session = struct {
    last: ?struct { args: []const S, inputs: []const Input, obj: Object } = null,

    fn reuse(self: *Session, io: Io, args: []const S) !?Object {
        const last = self.last orelse return null;
        if (last.args.len != args.len) return null;
        for (last.args, args) |prev, current| if (!std.mem.eql(u8, prev, current)) return null;
        var buf: [8192]u8 = undefined;
        for (last.inputs) |input| {
            if (input.bytes.len >= buf.len) return null;
            const file = cwd().openFile(io, input.path, .{}) catch |err| switch (err) {
                error.FileNotFound => return null,
                else => return err,
            };
            defer file.close(io);
            const count = try file.readPositionalAll(io, buf[0 .. input.bytes.len + 1], 0);
            if (!std.mem.eql(u8, input.bytes, buf[0..count])) return null;
        }
        var obj = last.obj;
        obj.hit = true;
        return obj;
    }
};

fn field(h: *Blake, bytes: S) void {
    var n: [8]u8 = undefined;
    std.mem.writeInt(u64, &n, bytes.len, .little);
    h.update(&n);
    h.update(bytes);
}

fn digest(bytes: S) Id {
    var id: Id = undefined;
    Blake.hash(bytes, &id, .{});
    return id;
}

fn read(a: A, io: Io, path: S) !S {
    // Avoid growing an allocating reader for each tiny local header.
    var buf: [4096]u8 = undefined;
    const file = try cwd().openFile(io, path, .{});
    defer file.close(io);
    const n = try file.readPositionalAll(io, &buf, 0);
    if (n < buf.len) return a.dupe(u8, buf[0..n]);
    var reader = file.reader(io, &.{});
    return reader.interface.allocRemaining(a, .limited(256 << 20)) catch |err| switch (err) {
        error.ReadFailed => return reader.err.?,
        else => return err,
    };
}

fn atomic(a_path: S, io: Io, bytes: S) !void {
    var tmp = try cwd().createFileAtomic(io, a_path, .{ .replace = true });
    defer tmp.deinit(io);
    try tmp.file.writeStreamingAll(io, bytes);
    try tmp.replace(io);
}

fn less(_: void, x: S, y: S) bool {
    return std.mem.lessThan(u8, x, y);
}

fn object(a: A, dir: S, key: Id, hit: bool) !Object {
    return .{ .key = key, .hit = hit, .path = try fmt(a, "{s}/{s}.o", .{ dir, hex(key, .lower) }) };
}

// Clang may rewrite drive and separator spellings in its makefile output.
// Only the source gets this comparison. Header spellings remain cache inputs.
fn isSource(a: A, io: Io, source: S, prerequisite: S) !bool {
    if (std.mem.eql(u8, source, prerequisite)) return true;
    if (builtin.os.tag != .windows) return false;
    const input = try cwd().realPathFileAlloc(io, source, a);
    defer a.free(input);
    const resolved = try cwd().realPathFileAlloc(io, prerequisite, a);
    defer a.free(resolved);
    return std.mem.eql(u8, input, resolved);
}

fn keyFor(a: A, io: Io, base: Id, deps: S, source: S, snapshot: ?*std.ArrayList(Input)) !Id {
    var tokenizer: std.Build.Cache.DepTokenizer = .{ .bytes = deps };
    var h = Blake.init(.{});
    h.update(&base);
    var found = false;
    while (tokenizer.next()) |tok| {
        const path = switch (tok) {
            .target, .target_must_resolve => continue,
            .prereq => |s| s,
            .prereq_must_resolve => blk: {
                var buf: std.ArrayList(u8) = .empty;
                try tok.resolve(a, &buf);
                break :blk buf.items;
            },
            else => return error.InvalidDepFile,
        };
        if (!found and try isSource(a, io, source, path)) {
            found = true;
            // Source path and content are already included in base.
        } else {
            field(&h, path);
            const bytes = try read(a, io, path);
            field(&h, bytes);
            if (snapshot) |list| try list.append(a, .{ .path = path, .bytes = bytes });
        }
    }
    if (!found) return error.InvalidDepFile;
    var id: Id = undefined;
    h.final(&id);
    return id;
}

// The index is the commit record. An interrupted publication may leave an
// unreferenced object, but no reader trusts it without verifying both hashes.
fn lookup(a: A, io: Io, dir: S, index: S, base: Id, source: S) !?Object {
    const bytes = read(a, io, index) catch |err| switch (err) {
        error.FileNotFound => return null,
        else => return err,
    };
    if (bytes.len < 96 or !std.mem.eql(u8, bytes[0..32], &digest(bytes[32..]))) return error.CorruptObject;
    const key = keyFor(a, io, base, bytes[96..], source, null) catch |err| switch (err) {
        error.FileNotFound => return null,
        else => return err,
    };
    if (!std.mem.eql(u8, &key, bytes[32..64])) return null;
    const obj = try object(a, dir, key, true);
    const data = read(a, io, obj.path) catch |err| switch (err) {
        error.FileNotFound => return error.CorruptObject,
        else => return err,
    };
    if (!std.mem.eql(u8, bytes[64..96], &digest(data))) return error.CorruptObject;
    return obj;
}

fn cleanup(io: Io, path: S) void {
    cwd().deleteFile(io, path) catch |err| switch (err) {
        error.FileNotFound => {},
        else => std.log.warn("cc cache cleanup {s}: {t}", .{ path, err }),
    };
}

pub const Compilation = union(enum) {
    ssa: @import("../ir/ssa/mod.zig").Module,
    object: Object,
};

fn shimTarget(req: Request) ?S {
    if (req.driver != .zig or !std.mem.endsWith(u8, req.source, ".c")) return null;
    if (req.target) |target| return target;
    if (builtin.cpu.arch == .aarch64 and builtin.os.tag == .macos) return "aarch64-macos";
    if (builtin.cpu.arch == .x86_64 and builtin.abi == .gnu) {
        if (builtin.os.tag == .linux) return "x86_64-linux-gnu";
        if (builtin.os.tag == .windows) return "x86_64-windows-gnu";
    }
    return null;
}

/// The request arena owns the source backing SSA symbol names. Flags can
/// change preprocessing, integer semantics or ABI, so leave them to Zig.
pub fn compile(a: A, io: Io, req: Request) !Compilation {
    if (req.flags.len == 0 and req.ordered_flags.len == 0) {
        if (shimTarget(req)) |target| {
            if (sysroot.headers(target) != null) {
                const bytes = try read(a, io, req.source);
                if (try sysroot.tryCompileCShimToSsa(a, bytes, target)) |module| return .{ .ssa = module };
                return .{ .object = try cachedObject(a, io, req, bytes) };
            }
        }
    }
    return .{ .object = try compileObject(a, io, req) };
}

/// Object-only consumers use an arena for argv, file buffers and the returned path.
pub fn compileObject(a: A, io: Io, req: Request) !Object {
    return cachedObject(a, io, req, null);
}

fn cachedObject(a: A, io: Io, req: Request, source_bytes: ?S) !Object {
    if (req.compiler_id.len == 0) return error.MissingCompilerId;
    const source = req.source;

    const dir = try fmt(a, "{s}/extents/cc", .{req.store});
    const cxx = !std.mem.endsWith(u8, source, ".c");
    var argv: std.ArrayList(S) = .empty;
    if (req.driver == .zig) try argv.append(a, "zig");
    try argv.append(a, if (cxx) "c++" else "cc");
    // Keep DWARF and its build-local paths out of objects by default.
    // A caller requesting debug information can override this below.
    try argv.append(a, "-g0");
    if (req.target) |target| try argv.appendSlice(a, &.{ "-target", target });
    const flags = try a.dupe(S, req.flags);
    std.mem.sort(S, flags, {}, less);
    try argv.appendSlice(a, flags);
    try argv.appendSlice(a, req.ordered_flags);
    // Zig's full libc headers must win for sources needing libc internals.
    // -MMD omits system headers, so key the complete embedded set via argv.
    var include_dir: ?S = null;
    if (shimTarget(req)) |target| {
        if (sysroot.headers(target)) |headers| {
            var hash = Blake.init(.{});
            field(&hash, target);
            for (headers) |header| {
                field(&hash, header.name);
                field(&hash, header.bytes);
            }
            var id: Id = undefined;
            hash.final(&id);
            include_dir = try fmt(a, "{s}/include/{s}", .{ dir, hex(id, .lower) });
            try argv.appendSlice(a, &.{ "-idirafter", include_dir.? });
        }
    }
    try argv.appendSlice(a, &.{ "-c", source });
    var h = Blake.init(.{});
    const argc = argv.items.len;
    if (req.session) |session| {
        try argv.appendSlice(a, &.{ req.store, req.compiler_id });
        if (try session.reuse(io, argv.items)) |cached| return cached;
        argv.shrinkRetainingCapacity(argc);
    }
    const src_bytes = source_bytes orelse try read(a, io, source);
    const expected = digest(src_bytes);
    field(&h, "blaze-cc-v1");
    field(&h, req.compiler_id);
    field(&h, req.target orelse try builtin.target.zigTriple(a));
    for (argv.items) |arg| field(&h, arg);
    h.update(&expected);
    var base: Id = undefined;
    h.final(&base);

    const index = try fmt(a, "{s}/{s}.idx", .{ dir, hex(base, .lower) });
    if (try lookup(a, io, dir, index, base, source)) |cached| return cached;

    try cwd().createDirPath(io, dir);
    if (include_dir) |path| {
        const root = try cwd().createDirPathOpen(io, path, .{});
        defer root.close(io);
        try sysroot.materializeSysroot(io, shimTarget(req).?, root);
    }
    var nonce: [16]u8 = undefined;
    io.random(&nonce);
    const tmp = try fmt(a, "{s}/{s}.tmp.o", .{ dir, hex(nonce, .lower) });
    const dep = try fmt(a, "{s}.d", .{tmp});
    defer cleanup(io, tmp);
    defer cleanup(io, dep);
    try argv.appendSlice(a, &.{ "-MMD", "-MF", dep, "-MT", "obj", "-o", tmp });
    var env = std.process.Environ.Map.init(a);
    try env.put("SOURCE_DATE_EPOCH", "0");
    if (req.driver == .zig) try env.put("ZIG_GLOBAL_CACHE_DIR", try fmt(a, "{s}/zig", .{dir}));
    const result = try std.process.run(a, io, .{ .argv = argv.items, .environ_map = &env });
    if (result.term != .exited or result.term.exited != 0) {
        std.log.warn("cc failed for {s}: {s}", .{ source, result.stderr });
        return error.CompilationFailed;
    }
    if (!std.mem.eql(u8, &expected, &digest(try read(a, io, source)))) return error.InputChanged;
    const deps = try read(a, io, dep);
    var snapshot: std.ArrayList(Input) = .empty;
    const key = try keyFor(a, io, base, deps, source, if (req.session != null) &snapshot else null);
    const obj = try object(a, dir, key, false);
    const data = try read(a, io, tmp);
    if (data.len == 0) return error.EmptyObject;
    const record = try a.alloc(u8, 96 + deps.len);
    @memcpy(record[32..64], &key);
    @memcpy(record[64..96], &digest(data));
    @memcpy(record[96..], deps);
    @memcpy(record[0..32], &digest(record[32..]));
    try cwd().rename(tmp, cwd(), obj.path, io);
    try atomic(index, io, record);
    if (req.session) |session| {
        try snapshot.append(a, .{ .path = index, .bytes = record });
        try snapshot.append(a, .{ .path = obj.path, .bytes = data });
        const args = try a.alloc(S, argc + 2);
        for (argv.items[0..argc], 0..) |arg, i| args[i] = try a.dupe(u8, arg);
        args[argc] = try a.dupe(u8, req.store);
        args[argc + 1] = try a.dupe(u8, req.compiler_id);
        try snapshot.append(a, .{ .path = args[argc - 1], .bytes = src_bytes });
        session.last = .{ .args = args, .inputs = snapshot.items, .obj = obj };
    }
    return obj;
}
