//! Directory rename publishes immutable entries. GC and selection serialize
//! on one lock. Hint readers only try a lock when a transition is due.
const std = @import("std");
const builtin = @import("builtin");
const Io = std.Io;
const cwd = Io.Dir.cwd;
const S = []const u8;
const A = std.mem.Allocator;
const Env = std.process.Environ;
const lookup = @import("../sema/workspace/mod.zig").lookupEnv;
const fmt = std.fmt.allocPrint;
const path = std.fs.path;
const windows = builtin.os.tag == .windows;
const target = @tagName(builtin.cpu.arch) ++ switch (builtin.os.tag) {
    .windows => "-pc-windows-msvc",
    .macos => "-apple-darwin",
    else => "-unknown-linux-gnu",
};
pub const current_version = "0.20261205.0";
const origin = "https://blaze-releases.ix.dev";
const limit = 512 * 1024 * 1024;
const state_file = "update_state.bin";
const pending = 128;
const hex_etag = 2;

fn eq(x: S, y: S) bool {
    return std.mem.eql(u8, x, y);
}
fn trim(x: S) S {
    return std.mem.trim(u8, x, " \r\n\t");
}
fn now(io: Io) u64 {
    return @intCast(@max(0, Io.Timestamp.now(io, .real).toSeconds()));
}
fn pid() u32 {
    return if (windows) std.os.windows.GetCurrentProcessId() else @intCast(std.c.getpid());
}
pub fn validVersion(v: S) bool {
    if (v.len > 128) return false;
    _ = std.SemanticVersion.parse(v) catch return false;
    return true;
}
pub fn isNewerVersion(latest: S, current: S) bool {
    const l = std.SemanticVersion.parse(latest) catch return false;
    return l.order(std.SemanticVersion.parse(current) catch return false) == .gt;
}
pub fn disabled(no_check: ?S, ci: bool, json: bool) bool {
    return json or ci or eq(no_check orelse "", "1");
}

// Unpacked fields total 67 bytes. SemVer is ASCII, so eight characters
// fit in seven bytes. This leaves both epoch counters and the ETag intact.
pub const UpdateState = struct {
    flags: u8 = 0,
    checked_epoch_sec: u64 = 0,
    notified_epoch_sec: u64 = 0,
    latest_len: u8 = 0,
    latest_ver: [24]u8 = @splat(0),
    etag: [16]u8 = @splat(0),
    pub fn encode(s: UpdateState) [64]u8 {
        var b: [64]u8 = undefined;
        @memcpy(b[0..4], "BZUP");
        b[4] = 1;
        b[5] = s.flags;
        std.mem.writeInt(u64, b[6..14], s.checked_epoch_sec, .little);
        std.mem.writeInt(u64, b[14..22], s.notified_epoch_sec, .little);
        b[22] = s.latest_len;
        for (0..3) |i| {
            var word: u56 = 0;
            inline for (0..8) |j| word |= @as(u56, s.latest_ver[i * 8 + j] & 127) << (7 * j);
            std.mem.writeInt(u56, b[23 + i * 7 ..][0..7], word, .little);
        }
        b[44..60].* = s.etag;
        std.mem.writeInt(u32, b[60..64], std.hash.Crc32.hash(b[0..60]), .little);
        return b;
    }
    pub fn decode(b: S) !UpdateState {
        if (b.len != 64 or !eq(b[0..4], "BZUP") or b[4] != 1 or b[22] > 24 or std.mem.readInt(u32, b[60..64], .little) != std.hash.Crc32.hash(b[0..60])) return error.InvalidUpdateState;
        var v: [24]u8 = undefined;
        for (0..3) |i| {
            const word = std.mem.readInt(u56, b[23 + i * 7 ..][0..7], .little);
            inline for (0..8) |j| v[i * 8 + j] = @intCast((word >> (7 * j)) & 127);
        }
        return .{ .flags = b[5], .checked_epoch_sec = std.mem.readInt(u64, b[6..14], .little), .notified_epoch_sec = std.mem.readInt(u64, b[14..22], .little), .latest_len = b[22], .latest_ver = v, .etag = b[44..60].* };
    }
    pub fn stale(s: UpdateState, time: u64) bool {
        return time < s.checked_epoch_sec or time - s.checked_epoch_sec > (if (s.flags & pending != 0) @as(u64, 300) else 14400);
    }
    fn latest(s: *const UpdateState) S {
        return s.latest_ver[0..s.latest_len];
    }
    // R2 commonly sends a quoted 32-digit hexadecimal entity tag.
    pub fn setTag(s: *UpdateState, value: S) void {
        s.flags &= ~@as(u8, hex_etag);
        s.etag = @splat(0);
        if (value.len <= 16) {
            @memcpy(s.etag[0..value.len], value);
        } else if (value.len == 34 and value[0] == '"' and value[33] == '"') {
            var raw: [16]u8 = undefined;
            _ = std.fmt.hexToBytes(&raw, value[1..33]) catch return;
            if (!eq(&std.fmt.bytesToHex(raw, .lower), value[1..33])) return;
            s.etag = raw;
            s.flags |= hex_etag;
        }
    }
    pub fn getTag(s: *const UpdateState, a: A) !S {
        if (s.flags & hex_etag != 0) return fmt(a, "\"{s}\"", .{std.fmt.bytesToHex(s.etag, .lower)});
        return std.mem.sliceTo(&s.etag, 0);
    }
};
fn atomic(io: Io, name: S, bytes: S) !void {
    var tmp = try cwd().createFileAtomic(io, name, .{ .replace = true });
    defer tmp.deinit(io);
    try tmp.file.writeStreamingAll(io, bytes);
    try tmp.replace(io);
}
fn home(a: A, env: Env) !S {
    return lookup(env, "BLAZE_HOME") orelse try path.join(a, &.{ lookup(env, "HOME") orelse return error.MissingHome, ".blaze" });
}
fn rootPath(a: A, env: Env) !S {
    if (lookup(env, "BLAZE_STORE_DIR")) |dir| return if (dir.len == 0) error.EmptyStorePath else dir;
    return path.join(a, &.{ try home(a, env), "store" });
}
fn readState(io: Io, name: S) !UpdateState {
    var buf: [65]u8 = undefined;
    const f = cwd().openFile(io, name, .{}) catch |err| switch (err) {
        error.FileNotFound => return .{},
        else => return err,
    };
    defer f.close(io);
    const n = try f.readPositional(io, &.{&buf}, 0);
    return UpdateState.decode(buf[0..n]) catch .{};
}
fn lock(io: Io, name: S, nonblocking: bool) !Io.File {
    return cwd().createFile(io, name, .{ .truncate = false, .lock = .exclusive, .lock_nonblocking = nonblocking });
}
pub fn checkUpdateHint(gpa: A, io: Io, env: Env, current_ver: S, is_json_or_ci: bool) void {
    if (is_json_or_ci or disabled(lookup(env, "BLAZE_NO_UPDATE_CHECK"), lookup(env, "CI") != null, false)) return;
    _ = gpa;
    var buf: [8192]u8 = undefined;
    var stack = std.heap.FixedBufferAllocator.init(&buf);
    hint(stack.allocator(), io, env, current_ver) catch return;
}
fn hint(a: A, io: Io, env: Env, version: S) !void {
    const root = try rootPath(a, env);
    const name = try path.join(a, &.{ root, state_file });
    const time = now(io);
    var s = try readState(io, name);
    if (!s.stale(time) and (s.notified_epoch_sec != 0 or s.latest_len == 0)) return;
    const exe = try std.process.executablePathAlloc(io, a);
    const parent = path.basename(path.dirname(exe) orelse "");
    const current = if (parent.len > 13 and parent[parent.len - 13] == '-' and validVersion(parent[0 .. parent.len - 13])) parent[0 .. parent.len - 13] else version;
    if (!s.stale(time) and !isNewerVersion(s.latest(), current)) return;
    try cwd().createDirPath(io, root);
    const guard = try lock(io, try path.join(a, &.{ root, "update.lock" }), true);
    defer guard.close(io);
    s = try readState(io, name);
    const notify = s.notified_epoch_sec == 0 and isNewerVersion(s.latest(), current);
    const spawn = s.stale(time);
    if (!notify and !spawn) return;
    if (notify) s.notified_epoch_sec = time;
    if (spawn) {
        // The lease doubles as backoff if spawn or HTTP fails.
        s.flags |= pending;
        s.checked_epoch_sec = time;
    }
    try atomic(io, name, &s.encode());
    if (notify) std.debug.print("hint: blaze {s} available (current: {s}) -- run 'blaze self update'\n", .{ s.latest(), current });
    if (spawn) {
        const child = try std.process.spawn(io, .{ .argv = &.{ exe, "toolchain", "_refresh-update-state" }, .stdin = .ignore, .stdout = .ignore, .stderr = .ignore, .pgid = if (windows) null else 0, .create_no_window = windows });
        if (windows) {
            std.os.windows.CloseHandle(child.thread_handle);
            std.os.windows.CloseHandle(child.id.?);
        }
    }
}
pub fn digest(bytes: S) [64]u8 {
    var hash: [32]u8 = undefined;
    std.crypto.hash.Blake3.hash(bytes, &hash, .{});
    return std.fmt.bytesToHex(hash, .lower);
}
// Like store/exec.zig, trust a local immutable file while its identity and
// change timestamp match. A copied or modified entry must pass a full hash.
const Manifest = struct { version: S, blake3: S, target: S, installed_epoch_sec: u64, seal: S = "" };
fn seal(hash: S, st: Io.File.Stat) [64]u8 {
    return digest(&(hash[0..64].* ++ std.mem.toBytes(st.inode) ++ std.mem.toBytes(st.size) ++ std.mem.toBytes(@as(i128, st.ctime.toNanoseconds()))));
}
pub const Entry = struct {
    version: S,
    hash: S,
    name: S,
    size: u64,
    active: bool,
    unchanged: bool,
    fn less(_: void, l: Entry, r: Entry) bool {
        if (isNewerVersion(r.version, l.version)) return true;
        if (isNewerVersion(l.version, r.version)) return false;
        return std.mem.lessThan(u8, l.name, r.name);
    }
};
pub const Release = struct { version: S, url: S, blake3: S, target: ?S = null, gzip: bool = false };
pub const Store = struct {
    a: A,
    io: Io,
    root: S,
    bin: S,
    env: Env,
    pub fn init(p: std.process.Init) !Store {
        const a = p.arena.allocator();
        const env = p.minimal.environ;
        const root = try rootPath(a, env);
        const abs = if (path.isAbsolute(root)) root else try path.join(a, &.{ try std.process.currentPathAlloc(p.io, a), root });
        const bin = lookup(env, "BLAZE_BIN_DIR") orelse try path.join(a, &.{ try home(a, env), "bin" });
        return .{ .a = a, .io = p.io, .root = abs, .bin = bin, .env = env };
    }
    fn join(s: Store, parts: []const S) !S {
        return path.join(s.a, parts);
    }
    fn acquire(s: Store) !Io.File {
        try cwd().createDirPath(s.io, try s.join(&.{ s.root, "toolchains" }));
        return lock(s.io, try s.join(&.{ s.root, "toolchains", ".lock" }), false);
    }
    fn linkTarget(s: Store, key: S) !?S {
        var buf: [Io.Dir.max_path_bytes]u8 = undefined;
        const n = cwd().readLink(s.io, try s.join(&.{ s.bin, key }), &buf) catch |err| switch (err) {
            error.FileNotFound, error.NotLink => return null,
            else => return err,
        };
        return try s.a.dupe(u8, buf[0..n]);
    }
    fn binary(s: Store, name: S) !S {
        return s.join(&.{ s.root, "toolchains", name, "blaze" });
    }
    fn inspect(s: Store, name: S, active: ?S) !Entry {
        const file = try s.join(&.{ s.root, "toolchains", name, "manifest.json" });
        const data = try cwd().readFileAlloc(s.io, file, s.a, .limited(4096));
        const m = try std.json.parseFromSliceLeaky(Manifest, s.a, data, .{});
        if (!validVersion(m.version) or m.blake3.len != 64 or !eq(name, try fmt(s.a, "{s}-{s}", .{ m.version, m.blake3[0..12] }))) return error.InvalidManifest;
        if (!eq(m.target, target)) return error.WrongTarget;
        const exe = try s.binary(name);
        const st = try cwd().statFile(s.io, exe, .{ .follow_symlinks = false });
        if (st.kind != .file) return error.InvalidBinary;
        return .{ .name = name, .version = m.version, .hash = m.blake3, .size = st.size, .active = eq(active orelse "", exe), .unchanged = eq(m.seal, &seal(m.blake3, st)) };
    }
    pub fn list(s: Store) ![]Entry {
        var dir = cwd().openDir(s.io, try s.join(&.{ s.root, "toolchains" }), .{ .iterate = true }) catch |err| switch (err) {
            error.FileNotFound => return &.{},
            else => return err,
        };
        defer dir.close(s.io);
        const active = try s.linkTarget("blaze");
        var items: std.ArrayList(Entry) = .empty;
        var it = dir.iterate();
        while (try it.next(s.io)) |e| {
            if (e.kind != .directory or e.name[0] == '.') continue;
            try items.append(s.a, try s.inspect(try s.a.dupe(u8, e.name), active));
        }
        std.mem.sort(Entry, items.items, {}, Entry.less);
        return items.items;
    }
    fn verify(s: Store, e: Entry) !void {
        if (e.unchanged) return;
        const bytes = try cwd().readFileAlloc(s.io, try s.binary(e.name), s.a, .limited(limit));
        defer s.a.free(bytes);
        if (!eq(&digest(bytes), e.hash)) return error.DigestMismatch;
    }
    fn writeImmutable(s: Store, dir: Io.Dir, file: S, data: S, comptime mode: u16) !void {
        const f = try dir.createFile(s.io, file, .{ .exclusive = true, .permissions = if (windows) .default_file else .fromMode(mode) });
        defer f.close(s.io);
        try f.writeStreamingAll(s.io, data);
        try f.sync(s.io);
    }
    pub fn install(s: Store, version: S, bytes: S, expected: ?S) !Entry {
        if (!validVersion(version)) return error.InvalidVersion;
        if (bytes.len == 0 or bytes.len > limit) return error.InvalidBinary;
        const hash = digest(bytes);
        if (expected) |h| if (!eq(h, &hash)) return error.DigestMismatch;
        const name = try fmt(s.a, "{s}-{s}", .{ version, hash[0..12] });
        const guard = try s.acquire();
        defer guard.close(s.io);
        const active = try s.linkTarget("blaze");
        if (s.inspect(name, active)) |existing| {
            if (!eq(existing.hash, &hash)) return error.DigestMismatch;
            try s.verify(existing);
            return existing;
        } else |err| if (err != error.FileNotFound) return err;
        const dest = try s.join(&.{ s.root, "toolchains", name });
        const temp = try s.join(&.{ s.root, "toolchains", try fmt(s.a, ".stage-{d}", .{pid()}) });
        try cwd().createDir(s.io, temp, .default_dir);
        errdefer cwd().deleteTree(s.io, temp) catch {};
        {
            const dir = try cwd().openDir(s.io, temp, .{});
            defer dir.close(s.io);
            try s.writeImmutable(dir, "blaze", bytes, 0o555);
            const stat = try dir.statFile(s.io, "blaze", .{});
            if (stat.size != bytes.len) return error.InvalidBinary;
            const json = try std.json.Stringify.valueAlloc(s.a, Manifest{ .version = version, .blake3 = &hash, .target = target, .installed_epoch_sec = now(s.io), .seal = &seal(&hash, stat) }, .{});
            try s.writeImmutable(dir, "manifest.json", json, 0o444);
        }
        try cwd().rename(temp, cwd(), dest, s.io);
        return s.inspect(name, active);
    }
    fn switchActive(s: Store, e: Entry, key: S) !void {
        const active = try s.join(&.{ s.bin, key });
        const next = try s.join(&.{ s.bin, try fmt(s.a, ".{s}.next.{d}", .{ key, pid() }) });
        try cwd().symLink(s.io, try s.binary(e.name), next, .{});
        {
            errdefer cwd().deleteFile(s.io, next) catch |err| std.log.warn("removing staged toolchain link {s}: {t}", .{ next, err });
            if (builtin.os.tag != .macos and builtin.os.tag != .linux) return cwd().rename(next, cwd(), active, s.io);
            // Activation and rollback both select an immutable version. Only
            // exchange links: EXCHANGE can displace even a directory.
            const st = cwd().statFile(s.io, active, .{ .follow_symlinks = false }) catch |err| switch (err) {
                error.FileNotFound => return cwd().rename(next, cwd(), active, s.io),
                else => return err,
            };
            if (st.kind != .sym_link) return cwd().rename(next, cwd(), active, s.io);
            atomicSwapPaths(next, active) catch |err| switch (err) {
                error.OperationUnsupported => return cwd().rename(next, cwd(), active, s.io),
                else => return err,
            };
        }
        // Publication succeeded. Only the displaced link remains at next.
        try cwd().deleteFile(s.io, next);
    }
    pub fn use(s: Store, version: S, also_zig: bool) !void {
        const guard = try s.acquire();
        defer guard.close(s.io);
        // Only open the selected manifest. Other versions may be large in
        // number or undergoing repair.
        var dir = try cwd().openDir(s.io, try s.join(&.{ s.root, "toolchains" }), .{ .iterate = true });
        defer dir.close(s.io);
        var it = dir.iterate();
        var chosen: ?S = null;
        while (try it.next(s.io)) |item| {
            const name = item.name;
            if (item.kind != .directory or name.len <= 13 or name[name.len - 13] != '-') continue;
            if (!eq(name, version) and !eq(name[0 .. name.len - 13], version)) continue;
            if (chosen != null) return error.AmbiguousVersion;
            chosen = try s.a.dupe(u8, name);
        }
        const e = try s.inspect(chosen orelse return error.ToolchainNotInstalled, null);
        try s.verify(e);
        try cwd().createDirPath(s.io, s.bin);
        try s.switchActive(e, "blaze");
        if (also_zig) try s.switchActive(e, "blaze-zig");
    }
    pub fn gc(s: Store) !usize {
        const guard = try s.acquire();
        defer guard.close(s.io);
        const other = try s.linkTarget("blaze-zig");
        const pinned = try s.projectPin();
        var count: usize = 0;
        for (try s.list()) |e| {
            if (e.active or eq(e.version, pinned orelse "") or eq(try s.binary(e.name), other orelse "")) continue;
            const dir = try s.join(&.{ s.root, "toolchains", e.name });
            const trash = try s.join(&.{ s.root, "toolchains", try fmt(s.a, ".gc-{s}", .{e.name}) });
            try cwd().rename(dir, cwd(), trash, s.io);
            try cwd().deleteTree(s.io, trash);
            count += 1;
        }
        return count;
    }
    pub fn writePin(s: Store, dir: S, v: S) !void {
        if (!validVersion(v)) return error.InvalidVersion;
        try atomic(s.io, try s.join(&.{ dir, ".blaze-toolchain" }), try fmt(s.a, "{s}\n", .{v}));
    }
    pub fn pin(s: Store, v: S) !void {
        return s.writePin(".", v);
    }
    pub fn projectPin(s: Store) !?S {
        return s.resolveProjectPin(try std.process.currentPathAlloc(s.io, s.a));
    }
    pub fn resolveProjectPin(s: Store, start: S) !?S {
        var dir: ?S = start;
        while (dir) |base| : (dir = path.dirname(base)) {
            for ([_]S{ ".blaze-toolchain", "blaze.toml", "Cargo.toml" }, 0..) |file, i| {
                const raw = cwd().readFileAlloc(s.io, try s.join(&.{ base, file }), s.a, .limited(4 << 20)) catch |err| switch (err) {
                    error.FileNotFound => continue,
                    else => return err,
                };
                const v = if (i == 0) trim(raw) else (try parsePin(raw, i == 2)) orelse continue;
                if (!validVersion(v)) return error.InvalidPin;
                return v;
            }
        }
        return null;
    }
    fn fetch(s: Store, url: S, header: ?S, max: usize) !S {
        // Keep curl configuration and redirects from changing transport policy.
        const local = std.mem.startsWith(u8, url, "http://127.0.0.1:") or std.mem.startsWith(u8, url, "http://localhost:");
        const res = try std.process.run(s.a, s.io, .{ .argv = &.{ "curl", "-q", "-fsSL", "--proto", if (local) "=http,https" else "=https", "--connect-timeout", "2", "--max-time", if (header != null) "4" else "90", "-H", header orelse "", "-w", if (header != null) "\n%{http_code}\n%header{etag}" else "", "--", url }, .stdout_limit = .limited(max), .stderr_limit = .limited(4096) });
        if (res.term != .exited or res.term.exited != 0) return error.ReleaseFetchFailed;
        return res.stdout;
    }
    fn updateUrl(s: Store) S {
        return lookup(s.env, "BLAZE_UPDATE_URL") orelse lookup(s.env, "BLAZE_RELEASE_URL") orelse origin ++ "/channels/canary";
    }
    fn latestVersion(s: Store, raw: S) !S {
        const data = trim(raw);
        if (data.len == 0) return error.InvalidVersion;
        const value = if (data[0] == '{') blk: {
            const m = try std.json.parseFromSliceLeaky(struct { version: ?S = null, latest: ?S = null, tag_name: ?S = null }, s.a, data, .{ .ignore_unknown_fields = true });
            break :blk m.version orelse m.latest orelse m.tag_name orelse return error.InvalidVersion;
        } else data;
        const v = if (std.mem.startsWith(u8, value, "v")) value[1..] else value;
        if (!validVersion(v)) return error.InvalidVersion;
        return v;
    }
    pub fn refresh(s: Store) !void {
        try cwd().createDirPath(s.io, s.root);
        const name = try s.join(&.{ s.root, state_file });
        const old = try readState(s.io, name);
        const tag = try old.getTag(s.a);
        if (std.mem.indexOfAny(u8, tag, "\r\n") != null) return error.InvalidETag;
        const response = try s.fetch(s.updateUrl(), if (tag.len == 0) "" else try fmt(s.a, "If-None-Match: {s}", .{tag}), 65536);
        var lines = std.mem.splitBackwardsScalar(u8, response, '\n');
        const etag = lines.first();
        const status = lines.next() orelse return error.InvalidResponse;
        const guard = try lock(s.io, try s.join(&.{ s.root, "update.lock" }), false);
        defer guard.close(s.io);
        var next = try readState(s.io, name);
        if (eq(status, "200")) {
            const v = try s.latestVersion(lines.rest());
            if (v.len > 24) return error.InvalidVersion;
            if (!eq(next.latest(), v)) next.notified_epoch_sec = 0;
            next.latest_len = @intCast(v.len);
            next.latest_ver = @splat(0);
            @memcpy(next.latest_ver[0..v.len], v);
            next.setTag(etag);
        } else if (!eq(status, "304") or tag.len == 0) return error.InvalidResponse;
        next.checked_epoch_sec = now(s.io);
        next.flags &= ~@as(u8, pending);
        try atomic(s.io, name, &next.encode());
    }
    pub fn release(s: Store, version: ?S) !Release {
        if (lookup(s.env, "BLAZE_RELEASE_URL")) |url| {
            const raw = try s.fetch(url, null, 65536);
            const r = try std.json.parseFromSliceLeaky(Release, s.a, raw, .{ .ignore_unknown_fields = true });
            if (!validVersion(r.version) or (version != null and !eq(version.?, r.version))) return error.InvalidVersion;
            if (r.target) |triple| if (!eq(triple, target)) return error.WrongTarget;
            if (r.blake3.len != 64) return error.InvalidManifest;
            return r;
        }
        const v = version orelse try s.latestVersion(try s.fetch(s.updateUrl(), null, 65536));
        if (!validVersion(v)) return error.InvalidVersion;
        const dir = try fmt(s.a, origin ++ "/v{s}", .{v});
        const asset = try fmt(s.a, "blaze-v{s}-" ++ target ++ (if (windows) ".exe.gz" else ".gz"), .{v});
        const sums = try s.fetch(try fmt(s.a, "{s}/B3SUMS", .{dir}), null, 1 << 20);
        var lines = std.mem.tokenizeScalar(u8, sums, '\n');
        while (lines.next()) |line| {
            if (line.len > 65 and eq(trim(line[64..]), asset)) return .{ .version = v, .url = try fmt(s.a, "{s}/{s}", .{ dir, asset }), .blake3 = line[0..64], .gzip = true };
        }
        return error.MissingChecksum;
    }
    pub fn installRelease(s: Store, r: Release) !Entry {
        const raw = try s.fetch(r.url, null, limit);
        if (!r.gzip) return s.install(r.version, raw, r.blake3);
        if (!eq(&digest(raw), r.blake3)) return error.DigestMismatch;
        var input = Io.Reader.fixed(raw);
        var buf: [std.compress.flate.max_window_len]u8 = undefined;
        var dec = std.compress.flate.Decompress.init(&input, .gzip, &buf);
        return s.install(r.version, try dec.reader.allocRemaining(s.a, .limited(limit)), null);
    }
};
fn parsePin(raw: S, cargo: bool) !?S {
    var enabled = !cargo;
    var lines = std.mem.tokenizeScalar(u8, raw, '\n');
    while (lines.next()) |line| {
        const l = trim(line[0 .. std.mem.indexOfScalar(u8, line, '#') orelse line.len]);
        if (l.len == 0) continue;
        if (l[0] == '[') {
            enabled = cargo and (eq(l, "[workspace.metadata.blaze]") or eq(l, "[package.metadata.blaze]"));
            continue;
        }
        if (!enabled) continue;
        const p = std.mem.indexOfScalar(u8, l, '=') orelse continue;
        if (!eq(trim(l[0..p]), "toolchain")) continue;
        const v = trim(l[p + 1 ..]);
        if (v.len < 2 or (v[0] != '"' and v[0] != 39) or v[v.len - 1] != v[0]) return error.InvalidPin;
        return v[1 .. v.len - 1];
    }
    return null;
}

extern "c" fn renamex_np(a: [*:0]const u8, b: [*:0]const u8, flags: c_uint) c_int;

/// Success means the kernel exchanged both names at one linearization point.
/// Never emulate exchange with three renames, which temporarily loses a name.
pub fn atomicSwapPaths(a: S, b: S) !void {
    if (builtin.os.tag != .macos and builtin.os.tag != .linux) return error.OperationUnsupported;
    if (std.mem.findScalar(u8, a, 0) != null or std.mem.findScalar(u8, b, 0) != null) return error.BadPathName;
    const from = try std.posix.toPosixPath(a);
    const to = try std.posix.toPosixPath(b);
    const linux = std.os.linux;
    const RENAME_SWAP = 0x00000002;
    const result = if (builtin.os.tag == .macos)
        std.c.errno(renamex_np(&from, &to, RENAME_SWAP))
    else
        linux.errno(linux.renameat2(linux.AT.FDCWD, &from, linux.AT.FDCWD, &to, .{ .EXCHANGE = true }));
    switch (result) {
        .SUCCESS => return,
        .NOSYS, .OPNOTSUPP, .INVAL => return error.OperationUnsupported,
        .NOENT => return error.FileNotFound,
        .ACCES, .PERM => return error.AccessDenied,
        .ROFS => return error.ReadOnlyFileSystem,
        .XDEV => return error.CrossDevice,
        .NOTDIR => return error.NotDir,
        .NOSPC => return error.NoSpaceLeft,
        .IO => return error.HardwareFailure,
        .NAMETOOLONG => return error.NameTooLong,
        else => return error.ExchangeFailed,
    }
}

test "store.store_tests.toolchain: RENAME_SWAP exchanges sibling directory identities and rolls back" {
    if (builtin.os.tag != .macos and builtin.os.tag != .linux) return error.SkipZigTest;
    const t = std.testing;
    const io = t.io;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDir(io, "active", .default_dir);
    try tmp.dir.createDir(io, "stage", .default_dir);
    const a = try tmp.dir.realPathFileAlloc(io, "active", t.allocator);
    defer t.allocator.free(a);
    const b = try tmp.dir.realPathFileAlloc(io, "stage", t.allocator);
    defer t.allocator.free(b);
    const old = (try cwd().statFile(io, a, .{})).inode;
    const new = (try cwd().statFile(io, b, .{})).inode;
    try t.expect(old != new);
    try atomicSwapPaths(a, b);
    try t.expectEqual(new, (try cwd().statFile(io, a, .{})).inode);
    try t.expectEqual(old, (try cwd().statFile(io, b, .{})).inode);
    try atomicSwapPaths(a, b);
    try t.expectEqual(old, (try cwd().statFile(io, a, .{})).inode);
    try t.expectEqual(new, (try cwd().statFile(io, b, .{})).inode);
}
