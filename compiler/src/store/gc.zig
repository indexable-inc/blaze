//! Snapshot policy is pure. Run filesystem operations on a maintenance
//! thread or explicit CLI invocation. Slices borrow the caller's arena.
const std = @import("std");
const builtin = @import("builtin");
const Io = std.Io;
const Alloc = std.mem.Allocator;
const Path = []const u8;
const GiB = 1 << 30;
pub const Tier = enum { toolchain_pin, active_lease, main_protected, probation_1hit };
pub const Entry = struct {
    key: [32]u8,
    size_bytes: u64,
    rebuild_cost_us: u64 = 1,
    last_access_sec: u64,
    created_sec: u64,
    hits: u32 = 1,
    pinned: bool = false,
    tier: Tier = .probation_1hit,
    fn immune(e: Entry, now: u64, c: Config) bool {
        return e.pinned or e.tier == .active_lease or e.tier == .toolchain_pin or now -| e.created_sec < c.min_age_secs;
    }
    pub fn value(e: Entry, now: u64, c: Config) f64 {
        const age: f64 = @floatFromInt(now -| e.last_access_sec);
        const half: f64 = @floatFromInt(@max(1, c.half_life_secs));
        const weight: f64 = if (e.tier == .probation_1hit and e.hits <= 1) 0.25 else 1;
        const cost: f64 = @floatFromInt(@max(1, e.rebuild_cost_us));
        const size: f64 = @floatFromInt(@max(4096, e.size_bytes));
        return @exp2(-age / half) * weight * cost / size;
    }
};
pub const Mode = enum { auto, off };
pub const Config = struct {
    mode: Mode = .auto,
    max_bytes: ?u64 = null,
    reserve_free: ?u64 = null,
    min_floor: u64 = 0,
    min_age_secs: u64 = 300,
    half_life_secs: u64 = 86400,
};
pub const Volume = struct { total: u64, free: u64 };
pub const Report = struct {
    used_store: u64,
    entries: usize = 0,
    pinned_bytes: u64 = 0,
    volume_total: u64,
    free_disk: u64,
    max_bytes: u64,
    reserve_free: u64,
    effective_budget: u64,
    high_water: u64,
    low_water: u64,
    triggered: bool,
    reclaimed_entries: usize = 0,
    reclaimed_bytes: u64 = 0,
};
pub const Plan = struct { victims: []const usize, report: Report };
fn pct(n: u64, p: u8) u64 {
    return @intCast(@as(u128, n) * p / 100);
}
/// Cached samples suffice for a zero-syscall idle tick.
pub fn pressure(used: u64, disk: Volume, c: Config) Report {
    const cap = c.max_bytes orelse @min(32 * GiB, pct(disk.total, 15));
    const reserve = c.reserve_free orelse @max(10 * GiB, pct(disk.total, 5));
    const available = (@as(u128, used) + disk.free) -| reserve;
    const budget: u64 = @intCast(@min(cap, @max(c.min_floor, available)));
    const high = pct(budget, 90);
    return .{
        .used_store = used,
        .volume_total = disk.total,
        .free_disk = disk.free,
        .max_bytes = cap,
        .reserve_free = reserve,
        .effective_budget = budget,
        .high_water = high,
        .low_water = pct(budget, 75),
        .triggered = c.mode == .auto and (used > high or disk.free < reserve),
    };
}
// Both LP64 statvfs ABIs start with two unsigned longs. Darwin's block
// and inode counters are 32-bit even on arm64. Linux adds six spare ints.
const Disk = struct {
    const Count = if (builtin.os.tag == .macos) u32 else u64;
    const Stat = extern struct {
        bsize: u64,
        frsize: u64,
        blocks: Count,
        bfree: Count,
        bavail: Count,
        files: Count,
        ffree: Count,
        favail: Count,
        fsid: u64,
        flags: u64,
        namemax: u64,
        spare: [6]c_int,
    };
    extern "c" fn fstatvfs(fd: c_int, stat: *Stat) c_int;
    extern "c" fn getiopolicy_np(kind: c_int, scope: c_int) c_int;
    extern "c" fn setiopolicy_np(kind: c_int, scope: c_int, policy: c_int) c_int;
    const win = std.os.windows;
    extern "kernel32" fn GetDiskFreeSpaceExW(path: [*:0]const u16, available: *u64, total: *u64, free: ?*u64) callconv(.winapi) win.BOOL;
    extern "kernel32" fn OpenProcess(access: u32, inherit: win.BOOL, pid: u32) callconv(.winapi) ?win.HANDLE;
};

fn volume(io: Io, dir: Io.Dir) !Volume {
    if (builtin.os.tag == .windows) {
        var path: [Io.Dir.max_path_bytes]u8 = undefined;
        const n = try dir.realPath(io, &path);
        var wide: [std.os.windows.PATH_MAX_WIDE + 1]u16 = undefined;
        const len = try std.os.windows.wtf8ToWtf16Le(wide[0 .. wide.len - 1], path[0..n]);
        wide[len] = 0;
        var result: Volume = undefined;
        if (Disk.GetDiskFreeSpaceExW(wide[0..len :0], &result.free, &result.total, null) == .FALSE) return error.DiskSpaceQueryFailed;
        return result;
    }
    var stat: Disk.Stat = undefined;
    if (Disk.fstatvfs(dir.handle, &stat) != 0) return error.DiskSpaceQueryFailed;
    const unit = if (stat.frsize == 0) stat.bsize else stat.frsize;
    return .{ .total = unit *| stat.blocks, .free = unit *| stat.bavail };
}

fn dead(pid: u32) !bool {
    if (pid == 0) return error.InvalidLeasePid;
    if (builtin.os.tag == .windows) {
        // PROCESS_QUERY_LIMITED_INFORMATION. Access denied is not proof of death.
        const process = Disk.OpenProcess(0x1000, .FALSE, pid) orelse return std.os.windows.GetLastError() == .INVALID_PARAMETER;
        std.os.windows.CloseHandle(process);
        return false;
    }
    if (pid > std.math.maxInt(i32)) return error.InvalidLeasePid;
    std.posix.kill(@intCast(pid), @fromBackingInt(0)) catch |err| switch (err) {
        error.ProcessNotFound => return true,
        error.PermissionDenied => return false,
        else => return err,
    };
    return false;
}

fn processId() u32 {
    if (builtin.os.tag == .windows) return std.os.windows.GetCurrentProcessId();
    return @intCast(std.c.getpid());
}

// IOPOL_TYPE_DISK, IOPOL_SCOPE_THREAD, IOPOL_THROTTLE. Best effort.
fn throttle() ?c_int {
    if (builtin.os.tag != .macos) return null;
    const old = Disk.getiopolicy_np(0, 1);
    if (old < 0 or Disk.setiopolicy_np(0, 1, 3) != 0) return null;
    return old;
}

fn restore(old: ?c_int) void {
    if (builtin.os.tag == .macos) {
        if (old) |policy| _ = Disk.setiopolicy_np(0, 1, policy);
    }
}

const Rank = struct {
    index: usize,
    density: f64,
    fn less(entries: []const Entry, a: Rank, b: Rank) bool {
        if (a.density != b.density) return a.density < b.density;
        const x = entries[a.index];
        const y = entries[b.index];
        if (x.last_access_sec != y.last_access_sec) return x.last_access_sec < y.last_access_sec;
        return std.mem.lessThan(u8, &x.key, &y.key);
    }
};
fn inventory(entries: []const Entry, now: u64, disk: Volume, c: Config) !Report {
    var used: u64 = 0;
    var pinned: u64 = 0;
    for (entries) |e| {
        used = try std.math.add(u64, used, e.size_bytes);
        if (e.immune(now, c)) pinned += e.size_bytes;
    }
    var r = pressure(used, disk, c);
    r.entries = entries.len;
    r.pinned_bytes = pinned;
    return r;
}
pub fn plan(arena: Alloc, entries: []const Entry, now: u64, disk: Volume, c: Config) !Plan {
    return select(arena, entries, now, c, try inventory(entries, now, disk, c));
}
fn select(arena: Alloc, entries: []const Entry, now: u64, c: Config, initial: Report) !Plan {
    var r = initial;
    if (!r.triggered) return .{ .report = r, .victims = &.{} };
    const goal = @max(r.used_store -| r.low_water, r.reserve_free -| r.free_disk);
    var ranks: std.ArrayList(Rank) = .empty;
    for (entries, 0..) |e, i| {
        if (!e.immune(now, c) and e.size_bytes != 0) try ranks.append(arena, .{ .index = i, .density = e.value(now, c) });
    }
    std.mem.sortUnstable(Rank, ranks.items, entries, Rank.less);
    var victims: std.ArrayList(usize) = .empty;
    for (ranks.items) |rank| {
        if (r.reclaimed_bytes >= goal) break;
        try victims.append(arena, rank.index);
        r.reclaimed_bytes += entries[rank.index].size_bytes;
    }
    r.reclaimed_entries = victims.items.len;
    return .{ .report = r, .victims = victims.items };
}

const lease_dir = ".gc-leases";
var sequence = std.atomic.Value(u64).init(0);
pub const Lease = struct {
    name: [48]u8,
    len: usize,
    pub fn acquire(io: Io, root: Io.Dir) !Lease {
        try root.createDirPath(io, lease_dir);
        const dir = try root.openDir(io, lease_dir, .{ .follow_symlinks = false });
        defer dir.close(io);
        while (true) {
            var l: Lease = undefined;
            const name = try std.fmt.bufPrint(&l.name, "{d}-{d}", .{ processId(), sequence.fetchAdd(1, .monotonic) });
            l.len = name.len;
            const file = dir.createFile(io, name, .{ .exclusive = true }) catch |err| switch (err) {
                error.PathAlreadyExists => continue,
                else => return err,
            };
            file.close(io);
            return l;
        }
    }
    pub fn release(l: Lease, io: Io, root: Io.Dir) !void {
        const dir = try root.openDir(io, lease_dir, .{ .follow_symlinks = false });
        defer dir.close(io);
        try dir.deleteFile(io, l.name[0..l.len]);
    }
};

fn leased(io: Io, root: Io.Dir, reap: bool) !bool {
    const dir = root.openDir(io, lease_dir, .{ .iterate = true, .follow_symlinks = false }) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    defer dir.close(io);
    var active = false;
    var it = dir.iterate();
    while (try it.next(io)) |e| {
        if (e.kind != .file) return true;
        const dash = std.mem.indexOfScalar(u8, e.name, '-') orelse return true;
        const pid = std.fmt.parseInt(u31, e.name[0..dash], 10) catch return true;
        _ = std.fmt.parseInt(u64, e.name[dash + 1 ..], 10) catch return true;
        if (pid == 0 or !try dead(pid)) {
            active = true;
        } else if (reap) dir.deleteFile(io, e.name) catch |err| switch (err) {
            error.FileNotFound => {},
            else => return err,
        };
    }
    return active;
}

const Object = struct { path: Path, inode: Io.File.INode, mtime: Io.Timestamp, ctime: Io.Timestamp };
fn eligible(name: Path) bool {
    inline for (.{ "cache", "items", "registry", "certs" }) |tree| if (std.mem.eql(u8, name, tree)) return true;
    return false;
}

// ArtifactCache.get treats a missing published extent as corruption. Until
// journal transactions can retire keys, its entire namespace is indivisible.
fn journaled(io: Io, dir: Io.Dir) !bool {
    inline for (.{ "manifest.head", "manifest.journal" }) |name| {
        if (dir.statFile(io, name, .{ .follow_symlinks = false })) |_| return true else |err| switch (err) {
            error.FileNotFound => {},
            else => return err,
        }
    }
    return false;
}
fn seconds(ts: Io.Timestamp) u64 {
    return @intCast(@max(0, ts.toSeconds()));
}

const Snapshot = struct {
    a: Alloc,
    io: Io,
    now: u64,
    config: Config,
    status: bool,
    used: u64 = 0,
    pinned: u64 = 0,
    count: usize = 0,
    entries: std.ArrayList(Entry) = .empty,
    objects: std.ArrayList(Object) = .empty,

    fn scan(s: *Snapshot, dir: Io.Dir, prefix: Path, allowed: bool, depth: u8) !void {
        if (depth >= 64) return error.StoreTooDeep;
        const mutable = allowed and !try journaled(s.io, dir);
        var it = dir.iterate();
        while (try it.next(s.io)) |e| {
            if (depth == 0 and std.mem.eql(u8, e.name, lease_dir)) continue;
            if (e.kind != .file and e.kind != .directory) continue;

            if (e.kind == .directory) {
                const sub = dir.openDir(s.io, e.name, .{ .iterate = true, .follow_symlinks = false }) catch |err| switch (err) {
                    error.FileNotFound => continue,
                    else => return err,
                };
                defer sub.close(s.io);
                const descend = if (depth == 0) eligible(e.name) else mutable;
                const path = if (descend and !s.status) try std.fs.path.join(s.a, &.{ prefix, e.name }) else "";
                try s.scan(sub, path, descend, depth + 1);
                continue;
            }
            const stat = dir.statFile(s.io, e.name, .{ .follow_symlinks = false }) catch |err| switch (err) {
                error.FileNotFound => continue,
                else => return err,
            };
            if (stat.kind != .file) continue;
            // Legacy stores have neither per-read counters nor measured cost. A read
            // after publication is evidence of reuse. Missing atime stays probationary.
            const created = @max(seconds(stat.mtime), seconds(stat.ctime));
            s.used = try std.math.add(u64, s.used, stat.size);
            s.count += 1;
            if (!mutable or stat.nlink != 1 or s.now -| created < s.config.min_age_secs) {
                s.pinned += stat.size;
                continue;
            }
            if (s.status) continue;
            const path = try std.fs.path.join(s.a, &.{ prefix, e.name });
            const access = seconds(stat.atime orelse stat.mtime);
            const reused = access > created;
            var key: [32]u8 = undefined;
            std.crypto.hash.Blake3.hash(path, &key, .{});
            try s.entries.append(s.a, .{
                .key = key,
                .size_bytes = stat.size,
                .created_sec = created,
                .last_access_sec = @max(access, created),
                .hits = if (reused) 2 else 1,
                .tier = if (reused) .main_protected else .probation_1hit,
            });
            try s.objects.append(s.a, .{ .path = path, .inode = stat.inode, .mtime = stat.mtime, .ctime = stat.ctime });
        }
    }
};

/// Open each component relative to its parent without following links.
/// On the way out prune empty descendants but retain namespace roots.
fn remove(io: Io, root: Io.Dir, dir: Io.Dir, path: Path, obj: Object, size: u64, top: bool) !bool {
    if (!top and try journaled(io, dir)) return false;
    if (std.mem.indexOfScalar(u8, path, std.fs.path.sep)) |i| {
        const name = path[0..i];
        if (top and !eligible(name)) return error.InvalidStoreTree;
        {
            const child = try dir.openDir(io, name, .{ .follow_symlinks = false });
            defer child.close(io);
            if (!try remove(io, root, child, path[i + 1 ..], obj, size, false)) return false;
        }
        if (!top) dir.deleteDir(io, name) catch |err| switch (err) {
            error.DirNotEmpty, error.FileNotFound => {},
            else => return err,
        };
        return true;
    }
    if (top) return error.InvalidStoreTree;
    const before = try dir.statFile(io, path, .{ .follow_symlinks = false });
    if (!matches(obj, before, size) or before.ctime.nanoseconds != obj.ctime.nanoseconds or try leased(io, root, false)) return false;
    var buf: [80]u8 = undefined;
    const quarantine = try std.fmt.bufPrint(&buf, ".gc-{d}-{d}-{d}", .{ processId(), sequence.fetchAdd(1, .monotonic), obj.inode });
    try dir.renamePreserve(path, dir, quarantine, io);
    const after = try dir.statFile(io, quarantine, .{ .follow_symlinks = false });
    if (!matches(obj, after, size) or try leased(io, root, false)) {
        try dir.renamePreserve(quarantine, dir, path, io);
        return false;
    }
    try dir.deleteFile(io, quarantine);
    return true;
}
fn matches(obj: Object, stat: Io.File.Stat, size: u64) bool {
    return stat.kind == .file and stat.nlink == 1 and stat.inode == obj.inode and stat.size == size and stat.mtime.nanoseconds == obj.mtime.nanoseconds;
}

pub const Sweep = struct {
    snapshot: Snapshot,
    root: Io.Dir,
    remaining: []const usize,
    report: Report,
    /// Borrow an iterable root and arena through the last step.
    pub fn prepare(a: Alloc, io: Io, root: Io.Dir, c: Config, action: Action) !Sweep {
        const old = if (action == .live) throttle() else null;
        defer restore(old);
        const disk = try volume(io, root);
        const now = seconds(Io.Timestamp.now(io, .real));
        var s = Snapshot{ .a = a, .io = io, .now = now, .config = c, .status = action == .status or c.mode == .off };
        try s.scan(root, "", false, 0);
        var r = pressure(s.used, disk, c);
        r.entries = s.count;
        const busy = try leased(io, root, action == .live and r.triggered);
        r.pinned_bytes = if (busy) s.used else s.pinned;
        var sweep = Sweep{ .snapshot = s, .root = root, .remaining = &.{}, .report = r };
        if (s.status or busy or !r.triggered) return sweep;
        const p = try select(a, s.entries.items, now, c, r);
        if (action == .dry_run) sweep.report = p.report else sweep.remaining = p.victims;
        return sweep;
    }
    /// A slice yields between atomic file operations. A single filesystem
    /// syscall may exceed the deadline, so never invoke this on a build thread.
    pub fn step(s: *Sweep, budget_ms: ?u64) !bool {
        if (s.remaining.len == 0) return true;
        if (budget_ms == 0) return false;
        const old = throttle();
        defer restore(old);
        const io = s.snapshot.io;
        const start = Io.Timestamp.now(io, .boot);
        while (s.remaining.len != 0) {
            if (budget_ms) |limit| if (Io.Timestamp.now(io, .boot).nanoseconds - start.nanoseconds >= @as(i128, limit) * std.time.ns_per_ms) return false;
            const i = s.remaining[0];
            const obj = s.snapshot.objects.items[i];
            const size = s.snapshot.entries.items[i].size_bytes;
            const removed = remove(io, s.root, s.root, obj.path, obj, size, true) catch |err| switch (err) {
                error.FileNotFound => false,
                else => return err,
            };
            if (removed) {
                s.report.reclaimed_entries += 1;
                s.report.reclaimed_bytes += size;
            }
            s.remaining = s.remaining[1..];
        }
        return true;
    }
};
pub const Action = enum { status, dry_run, live };
pub fn run(a: Alloc, io: Io, path: Path, c: Config, action: Action) !Report {
    const root = Io.Dir.cwd().openDir(io, path, .{ .iterate = true, .follow_symlinks = false }) catch |err| switch (err) {
        // A first-use status or preview must not create the store.
        error.FileNotFound => {
            var ancestor = path;
            while (std.fs.path.dirname(ancestor)) |parent| {
                const dir = Io.Dir.cwd().openDir(io, parent, .{}) catch |cause| switch (cause) {
                    error.FileNotFound => {
                        ancestor = parent;
                        continue;
                    },
                    else => return cause,
                };
                defer dir.close(io);
                return pressure(0, try volume(io, dir), c);
            }
            const cwd = try Io.Dir.cwd().openDir(io, ".", .{});
            defer cwd.close(io);
            return pressure(0, try volume(io, cwd), c);
        },
        else => return err,
    };
    defer root.close(io);
    var sweep = try Sweep.prepare(a, io, root, c, action);
    _ = try sweep.step(null);
    return sweep.report;
}

/// Reclaim an exclusively retired extent, preserving EOF and every byte outside
/// [offset, offset + len). Call only after durable retirement and reader drain.
/// Whole-file Sweep victims still use unlink so outstanding mappings stay valid.
/// Windows requires a synchronous writable handle. Only full allocation units
/// can be returned to the filesystem.
pub fn punchHole(fd: Io.File.Handle, offset: u64, len: u64) !void {
    if (len == 0 or len > std.math.maxInt(i64) or offset > std.math.maxInt(i64) - len)
        return error.InvalidRange;
    const start: i64 = @intCast(offset);
    const size: i64 = @intCast(len);
    if (builtin.os.tag == .windows) {
        const win = std.os.windows;
        const api = struct {
            extern "kernel32" fn DeviceIoControl(handle: win.HANDLE, code: u32, in: ?*const anyopaque, in_size: u32, out: ?*anyopaque, out_size: u32, returned: *u32, overlapped: ?*anyopaque) callconv(.winapi) win.BOOL;
        };
        const FSCTL_SET_SPARSE = 0x900c4;
        const FSCTL_SET_ZERO_DATA = 0x980c8;
        const range = extern struct { FileOffset: i64, BeyondFinalZero: i64 }{ .FileOffset = start, .BeyondFinalZero = start + size };
        var returned: u32 = undefined;
        if (api.DeviceIoControl(fd, FSCTL_SET_SPARSE, null, 0, null, 0, &returned, null) == .FALSE)
            return error.SetSparseFailed;
        if (api.DeviceIoControl(fd, FSCTL_SET_ZERO_DATA, &range, @sizeOf(@TypeOf(range)), null, 0, &returned, null) == .FALSE)
            return error.SetZeroDataFailed;
        return;
    }
    while (true) {
        const err = switch (builtin.os.tag) {
            .macos => blk: {
                const fpunchhole_t = extern struct { flags: u32 = 0, reserved: u32 = 0, offset: i64, length: i64 };
                const range = fpunchhole_t{ .offset = start, .length = size };
                break :blk std.posix.errno(std.c.fcntl(fd, std.c.F.PUNCHHOLE, &range));
            },
            .linux => blk: {
                const linux = std.os.linux;
                break :blk linux.errno(linux.fallocate(fd, linux.FALLOC.FL_PUNCH_HOLE | linux.FALLOC.FL_KEEP_SIZE, start, size));
            },
            else => return error.Unsupported,
        };
        switch (err) {
            .SUCCESS => return,
            .INTR => continue,
            .OPNOTSUPP, .NOSYS => return error.Unsupported,
            .INVAL => return error.InvalidRange,
            .BADF => return error.BadFileDescriptor,
            .PERM, .ACCES => return error.AccessDenied,
            else => return std.posix.unexpectedErrno(err),
        }
    }
}

test "store.store_tests.GC F_PUNCHHOLE releases physical blocks and preserves live bytes in place" {
    if (builtin.os.tag != .macos and builtin.os.tag != .linux and builtin.os.tag != .windows) return error.SkipZigTest;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const file = try tmp.dir.createFile(io, "extents", .{ .read = true });
    defer file.close(io);
    const unit = 64 * 1024;
    const bytes = try std.testing.allocator.alloc(u8, 4 * unit);
    defer std.testing.allocator.free(bytes);
    @memset(bytes[0..unit], 0x11);
    @memset(bytes[unit .. 3 * unit], 0xdd);
    @memset(bytes[3 * unit ..], 0x77);
    try file.writePositionalAll(io, bytes, 0);
    try file.sync(io);
    const blocks = struct {
        fn count(fd: Io.File.Handle) !i64 {
            var st: std.c.Stat = undefined;
            if (std.c.fstat(fd, &st) != 0) return error.StatFailed;
            return st.blocks;
        }
    };
    const before = if (builtin.os.tag == .macos) try blocks.count(file.handle) else 0;
    try std.testing.expectError(error.InvalidRange, punchHole(file.handle, std.math.maxInt(i64), 1));
    try punchHole(file.handle, unit, 2 * unit);
    try file.sync(io);
    if (builtin.os.tag == .macos) try std.testing.expect(try blocks.count(file.handle) < before);
    try std.testing.expectEqual(bytes.len, (try file.stat(io)).size);
    @memset(bytes[unit .. 3 * unit], 0);
    const actual = try std.testing.allocator.alloc(u8, bytes.len);
    defer std.testing.allocator.free(actual);
    try std.testing.expectEqual(bytes.len, try file.readPositionalAll(io, actual, 0));
    try std.testing.expectEqualSlices(u8, bytes, actual);
}
