//! Snapshot policy is pure. Run filesystem operations on a maintenance
//! thread or explicit CLI invocation. Slices borrow the caller's arena.
const std = @import("std");
const images = @import("image_files.zig");
const os_fast = @import("../fast/os_fast.zig");
const builtin = @import("builtin");
const Io = std.Io;
const Alloc = std.mem.Allocator;
const Path = []const u8;
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const fs = std.fs;
const math = std.math;
const mem = std.mem;
const os = std.os;
const testing = std.testing;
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

const Disk = os_fast.Disk;

pub fn volume(io: Io, dir: Io.Dir) !Volume {
    if (builtin.os.tag == .windows) {
        var path: [Io.Dir.max_path_bytes]u8 = undefined;
        const n = try dir.realPath(io, &path);
        var wide: [os.windows.PATH_MAX_WIDE + 1]u16 = undefined;
        const len = try os.windows.wtf8ToWtf16Le(wide[0 .. wide.len - 1], path[0..n]);
        wide[len] = 0;
        var result: Volume = undefined;
        if (Disk.GetDiskFreeSpaceExW(wide[0..len :0], &result.free, &result.total, null) == .FALSE) {
            return error.DiskSpaceQueryFailed;
        }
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
        const process = os_fast.Win.OpenProcess(0x1000, .FALSE, pid) orelse
            return os.windows.GetLastError() == .INVALID_PARAMETER;
        os.windows.CloseHandle(process);
        return false;
    }
    if (pid > math.maxInt(i32)) return error.InvalidLeasePid;
    std.posix.kill(@intCast(pid), @fromBackingInt(0)) catch |err| switch (err) {
        error.ProcessNotFound => return true,
        error.PermissionDenied => return false,
        else => return err,
    };
    return false;
}

pub fn processId() u32 {
    if (builtin.os.tag == .windows) return os.windows.GetCurrentProcessId();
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
        return mem.lessThan(u8, &x.key, &y.key);
    }
};

fn inventory(entries: []const Entry, now: u64, disk: Volume, c: Config) !Report {
    var used: u64 = 0;
    var pinned: u64 = 0;
    for (entries) |e| {
        used = try math.add(u64, used, e.size_bytes);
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
    var ranks: ArrayList(Rank) = .empty;
    for (entries, 0..) |e, i| {
        if (!e.immune(now, c) and e.size_bytes != 0) {
            try ranks.append(arena, .{ .index = i, .density = e.value(now, c) });
        }
    }
    mem.sortUnstable(Rank, ranks.items, entries, Rank.less);
    var victims: ArrayList(usize) = .empty;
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
            const name = try fmt.bufPrint(&l.name, "{d}-{d}", .{ processId(), sequence.fetchAdd(1, .monotonic) });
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
        const dash = mem.indexOfScalar(u8, e.name, '-') orelse return true;
        const pid = fmt.parseInt(u31, e.name[0..dash], 10) catch return true;
        _ = fmt.parseInt(u64, e.name[dash + 1 ..], 10) catch return true;
        if (pid == 0 or !try dead(pid)) {
            active = true;
        } else if (reap) dir.deleteFile(io, e.name) catch |err| switch (err) {
            error.FileNotFound => {},
            else => return err,
        };
    }
    return active;
}

const Object = struct {
    path: Path,
    inode: Io.File.INode,
    mtime: Io.Timestamp,
    ctime: Io.Timestamp,
    image: ?*const Program = null,

    fn sweep(obj: Object, io: Io, root: Io.Dir, size: u64) !u64 {
        if (obj.image) |program| return program.sweep(io, root);
        return if (try remove(io, root, root, obj.path, obj, size, true)) size else 0;
    }

    fn of(path: Path, stat: Io.File.Stat) Object {
        return .{ .path = path, .inode = stat.inode, .mtime = stat.mtime, .ctime = stat.ctime };
    }
};

/// One image and its optional use and checksum records form one eviction candidate.
/// All three start pinned. Only a closed program with no protected files can leave.
const Program = struct {
    pinned: bool = false,
    parts: [images.marks.len]?Part = @splat(null),
    const Part = struct { obj: Object, size: u64, access: u64 };
    const Map = std.StringArrayHashMapUnmanaged(Program);

    fn locked(p: *const Program, io: Io, dir: Io.Dir) !?Io.File {
        const main = p.parts[0] orelse return null;
        const lock = images.exclusive(io, dir, main.obj.path) catch |err| switch (err) {
            error.FileNotFound, error.WouldBlock, error.AccessDenied => return null,
            else => return err,
        };
        errdefer lock.close(io);
        if (matches(main.obj, try lock.stat(io), main.size)) return lock;
        lock.close(io);
        return null;
    }

    fn offer(p: *const Program, s: *Snapshot, dir: Io.Dir) !void {
        const main = p.parts[0] orelse return;
        if (p.pinned) return;
        const lock = try p.locked(s.io, dir) orelse return;
        defer lock.close(s.io);
        var size: u64 = 0;
        // The image manager reads every use record while making room. Only a write shows use.
        var latest = main.access;
        for (p.parts) |part| {
            const file = part orelse continue;
            size += file.size;
            latest = @max(latest, seconds(file.obj.mtime));
        }
        s.pinned -= size;
        if (s.status) return;
        var obj = main.obj;
        obj.image = p;
        try s.append(obj, size, @max(seconds(obj.ctime), seconds(obj.mtime)), latest);
    }

    fn sweep(p: *const Program, io: Io, root: Io.Dir) !u64 {
        const main = p.parts[0] orelse return 0;
        const dir = try root.openDir(io, images.directory, .{ .follow_symlinks = false });
        defer dir.close(io);
        const lock = try p.locked(io, dir) orelse return 0;
        defer lock.close(io);
        for (p.parts, images.marks) |part, end| {
            var buf: [128]u8 = undefined;
            const path = try fmt.bufPrint(&buf, "{s}{s}", .{ main.obj.path, end });
            const stat = dir.statFile(io, path, .{ .follow_symlinks = false }) catch |err| switch (err) {
                error.FileNotFound => if (part == null) continue else return 0,
                else => return err,
            };
            const file = part orelse return 0;
            if (!matches(file.obj, stat, file.size) or file.obj.ctime.nanoseconds != stat.ctime.nanoseconds) return 0;
        }
        var freed: u64 = 0;
        for (p.parts) |part| {
            const file = part orelse continue;
            if (!try remove(io, root, dir, file.obj.path, file.obj, file.size, false)) break;
            freed += file.size;
        }
        return freed;
    }
};

fn eligible(name: Path) bool {
    // Each file here stands alone. Program images need their reader lock.
    // Host records and extents can refer to other files.
    inline for (.{
        "cache",    "items",            "registry",  "certs",       "jit",
        "bodies-1", "checked-bodies-1", "settled-1", "instances-1", "native-1",
        "opt-1",
    }) |tree| {
        if (mem.eql(u8, name, tree)) return true;
    }
    return false;
}

// ArtifactCache.get treats a missing published extent as corruption. Until
// journal transactions can retire keys, its entire namespace is indivisible.
fn journaled(io: Io, dir: Io.Dir) !bool {
    _ = dir.statFile(io, @import("journal.zig").log, .{ .follow_symlinks = false }) catch |err| switch (err) {
        error.FileNotFound => return false,
        else => return err,
    };
    return true;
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
    entries: ArrayList(Entry) = .empty,
    objects: ArrayList(Object) = .empty,

    fn append(s: *Snapshot, obj: Object, size: u64, created: u64, access: u64) !void {
        const reused = access > created;
        try s.entries.append(s.a, .{
            .key = @import("../cas.zig").hashRaw(obj.path),
            .size_bytes = size,
            .created_sec = created,
            .last_access_sec = @max(access, created),
            .hits = if (reused) 2 else 1,
            .tier = if (reused) .main_protected else .probation_1hit,
        });
        try s.objects.append(s.a, obj);
    }

    fn scan(s: *Snapshot, dir: Io.Dir, prefix: Path, allowed: bool, depth: u8) !void {
        if (depth >= 64) return error.StoreTooDeep;
        const mutable = allowed and !try journaled(s.io, dir);
        const program_dir = depth == 1 and mem.eql(u8, prefix, images.directory) and !try journaled(s.io, dir);
        var programs: Program.Map = .empty;
        var it = dir.iterate();
        while (try it.next(s.io)) |e| {
            if (depth == 0 and mem.eql(u8, e.name, lease_dir)) continue;
            if (e.kind != .file and e.kind != .directory) continue;

            if (e.kind == .directory) {
                const sub = dir.openDir(s.io, e.name, .{
                    .iterate = true,
                    .follow_symlinks = false,
                }) catch |err| switch (err) {
                    error.FileNotFound => continue,
                    else => return err,
                };
                defer sub.close(s.io);
                const descend = if (depth == 0) eligible(e.name) else mutable;
                const path = if (depth == 0 and mem.eql(u8, e.name, images.directory))
                    images.directory
                else if (descend and !s.status)
                    try fs.path.join(s.a, &.{ prefix, e.name })
                else
                    "";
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
            s.used = try math.add(u64, s.used, stat.size);
            s.count += 1;
            const access = seconds(stat.atime orelse stat.mtime);
            const protected = stat.nlink != 1 or s.now -| created < s.config.min_age_secs;
            if (program_dir) {
                s.pinned += stat.size;
                const part = images.identify(e.name) orelse continue;
                const name = try s.a.dupe(u8, e.name);
                const item = try programs.getOrPutValue(s.a, name[0..part.name.len], .{});
                if (protected) item.value_ptr.pinned = true;
                item.value_ptr.parts[part.index] = .{ .obj = .of(name, stat), .size = stat.size, .access = access };
                continue;
            }
            const removable = if (depth == 0) mem.eql(u8, e.name, "checked-crates-1") else mutable;
            if (!removable or protected) {
                s.pinned += stat.size;
                continue;
            }
            if (s.status) continue;
            const path = try fs.path.join(s.a, &.{ prefix, e.name });
            try s.append(.of(path, stat), stat.size, created, access);
        }
        for (programs.values()) |*program| try program.offer(s, dir);
    }
};

/// Open each component relative to its parent without following links.
/// On the way out prune empty descendants but retain namespace roots.
fn remove(io: Io, root: Io.Dir, dir: Io.Dir, path: Path, obj: Object, size: u64, top: bool) !bool {
    if (!top and try journaled(io, dir)) return false;
    if (mem.indexOfScalar(u8, path, fs.path.sep)) |i| {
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
    if (top and !mem.eql(u8, path, "checked-crates-1")) return error.InvalidStoreTree;
    const before = try dir.statFile(io, path, .{ .follow_symlinks = false });
    if (!matches(obj, before, size) or
        before.ctime.nanoseconds != obj.ctime.nanoseconds or
        try leased(io, root, false))
    {
        return false;
    }
    var buf: [80]u8 = undefined;
    const quarantine = try fmt.bufPrint(&buf, ".gc-{d}-{d}-{d}", .{
        processId(),
        sequence.fetchAdd(1, .monotonic),
        obj.inode,
    });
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
    return stat.kind == .file and
        stat.nlink == 1 and
        stat.inode == obj.inode and
        stat.size == size and
        stat.mtime.nanoseconds == obj.mtime.nanoseconds;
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
            if (budget_ms) |limit| {
                if (Io.Timestamp.now(
                    io,
                    .boot,
                ).nanoseconds - start.nanoseconds >= @as(i128, limit) * std.time.ns_per_ms) {
                    return false;
                }
            }
            const i = s.remaining[0];
            const obj = s.snapshot.objects.items[i];
            const size = s.snapshot.entries.items[i].size_bytes;
            const reclaimed = obj.sweep(io, s.root, size) catch |err| switch (err) {
                error.FileNotFound => 0,
                else => return err,
            };
            if (reclaimed != 0) {
                s.report.reclaimed_entries += 1;
                s.report.reclaimed_bytes += reclaimed;
            }
            s.remaining = s.remaining[1..];
        }
        return true;
    }
};
pub const Action = enum { status, dry_run, live };

pub fn run(a: Alloc, io: Io, path: Path, c: Config, action: Action) !Report {
    const root = Io.Dir.cwd().openDir(io, path, .{
        .iterate = true,
        .follow_symlinks = false,
    }) catch |err| switch (err) {
        // A first-use status or preview must not create the store.
        error.FileNotFound => {
            var ancestor = path;
            while (fs.path.dirname(ancestor)) |parent| {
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
    if (len == 0 or len > math.maxInt(i64) or offset > math.maxInt(i64) - len)
        return error.InvalidRange;
    const start: i64 = @intCast(offset);
    const size: i64 = @intCast(len);
    if (builtin.os.tag == .windows) {
        const api = os_fast.Win;
        const FSCTL_SET_SPARSE = 0x900c4;
        const FSCTL_SET_ZERO_DATA = 0x980c8;
        const range = extern struct { FileOffset: i64, BeyondFinalZero: i64 }{
            .FileOffset = start,
            .BeyondFinalZero = start + size,
        };
        var returned: u32 = undefined;
        if (api.DeviceIoControl(fd, FSCTL_SET_SPARSE, null, 0, null, 0, &returned, null) == .FALSE)
            return error.SetSparseFailed;
        if (api.DeviceIoControl(
            fd,
            FSCTL_SET_ZERO_DATA,
            &range,
            @sizeOf(@TypeOf(range)),
            null,
            0,
            &returned,
            null,
        ) == .FALSE)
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
                const linux = os.linux;
                break :blk linux.errno(linux.fallocate(
                    fd,
                    linux.FALLOC.FL_PUNCH_HOLE | linux.FALLOC.FL_KEEP_SIZE,
                    start,
                    size,
                ));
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
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const file = try tmp.dir.createFile(io, "extents", .{ .read = true });
    defer file.close(io);
    const unit = 64 * 1024;
    const bytes = try testing.allocator.alloc(u8, 4 * unit);
    defer testing.allocator.free(bytes);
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
    try testing.expectError(error.InvalidRange, punchHole(file.handle, math.maxInt(i64), 1));
    try punchHole(file.handle, unit, 2 * unit);
    try file.sync(io);
    if (builtin.os.tag == .macos) try testing.expect(try blocks.count(file.handle) < before);
    try testing.expectEqual(bytes.len, (try file.stat(io)).size);
    @memset(bytes[unit .. 3 * unit], 0);
    const actual = try testing.allocator.alloc(u8, bytes.len);
    defer testing.allocator.free(actual);
    try testing.expectEqual(bytes.len, try file.readPositionalAll(io, actual, 0));
    try testing.expectEqualSlices(u8, bytes, actual);
}
