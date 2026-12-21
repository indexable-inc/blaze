const std = @import("std");
const os = @import("builtin").os.tag;
const item_slice = @import("item_slice.zig");
const item_store = @import("item_store.zig");
const WorkspaceAstCache = @import("ast_splice.zig").WorkspaceAstCache;
const c = std.c;
const Alloc = std.mem.Allocator;
const limit = 65536;
const VirtualRing = @import("vring.zig").VirtualRing;
const root_op: u8 = 5;

/// Separate invalidation queue. Item queries consume change counts
/// independently and must never clear evidence of a write for a build.
pub const Watcher = struct {
    g: Alloc,
    kq: i32,
    index: [32]u8,
    key: [32]u8,
    value: [32]u8 = undefined,
    fds: std.ArrayList(i32) = .empty,
    collector: ?*@import("exec.zig").Collector = null,

    fn deinit(w: *Watcher) void {
        _ = c.close(w.kq);
        for (w.fds.items) |fd| _ = c.close(fd);
        w.fds.deinit(w.g);
    }
    pub fn watch(w: *Watcher, path: []const u8) !void {
        return w.register(path, false);
    }
    pub fn watchAncestor(w: *Watcher, path: []const u8) !void {
        return w.register(path, true);
    }
    fn register(w: *Watcher, path: []const u8, ancestor: bool) !void {
        if (os != .macos) return error.UnsupportedPlatform;
        if (w.collector) |col| return col.register(path, ancestor);
        if (!std.fs.path.isAbsolute(path)) return error.InvalidRoots;
        var buf: [std.fs.max_path_bytes]u8 = undefined;
        const name = try std.fmt.bufPrintSentinel(&buf, "{s}", .{path}, 0);
        const fd = c.open(name.ptr, .{ .ACCMODE = .RDONLY, .NOFOLLOW = true, .CLOEXEC = true, .NONBLOCK = true });
        if (fd < 0) return error.WatchOpenFailed;
        errdefer _ = c.close(fd);
        const change = [_]c.Kevent{.{ .ident = @intCast(fd), .filter = c.EVFILT.VNODE, .flags = c.EV.ADD | c.EV.CLEAR, .fflags = replaced | c.NOTE.WRITE | c.NOTE.EXTEND | c.NOTE.ATTRIB | c.NOTE.REVOKE | c.NOTE.LINK, .data = 0, .udata = @intFromBool(ancestor) }};
        if (c.kevent(w.kq, &change, 1, &.{}, 0, null) != 0) return error.RegisterFailed;
        try w.fds.append(w.g, fd);
    }
    fn clean(w: *Watcher) bool {
        // EV_CLEAR coalesces the dirty set by vnode. One relevant event
        // invalidates the entire root, including newly added directory entries.
        var events: [16]c.Kevent = undefined;
        const zero = c.timespec{ .sec = 0, .nsec = 0 };
        // An unrelated sibling rename (notably -o in /tmp) only matters
        // if it can change ancestor configuration. Recheck absence on a
        // directory event, never on a clean query.
        for (0..4) |_| {
            const n = c.kevent(w.kq, &.{}, 0, &events, events.len, &zero);
            if (n == 0) return true;
            if (n < 0) return false;
            for (events[0..@intCast(n)]) |e| {
                if (e.udata == 0 or e.flags & c.EV.ERROR != 0 or e.fflags & ~@as(u32, c.NOTE.WRITE | c.NOTE.EXTEND | c.NOTE.LINK) != 0) return false;
                for ([_][:0]const u8{ "Cargo.toml", "Cargo.lock", ".cargo" }) |leaf| {
                    if (c.faccessat(@intCast(e.ident), leaf.ptr, 0, 0) == 0 or std.posix.errno(-1) != .NOENT) return false;
                }
            }
        }
        return false;
    }
};
const replaced = c.NOTE.RENAME | c.NOTE.DELETE;
pub const Op = enum(u8) { ping = 1, query_file = 2, dirty_items = 3, shutdown = 4 };
pub const Status = enum(u8) { ok = 0, not_found = 1, bad_request = 2, internal_error = 3 };
pub const Response = struct { status: Status, sig_changed_count: u32, body_only_changed_count: u32, total_items: u32, elapsed_ns: u64 };
pub const DaemonConfig = struct { workspace_dir: []const u8, store_dir: []const u8, socket_path: []const u8 };
const File = struct {
    path: [:0]u8,
    rel_path: []const u8,
    crate: []const u8,
    fd: i32 = -1,
    total_items: usize = 0,
    pending_sig_changed: u64 = 0,
    pending_body_only_changed: u64 = 0,
    retry: bool = false,
    fn deinit(f: *File, g: Alloc) void {
        if (f.fd >= 0) _ = c.close(f.fd);
        g.free(f.path);
    }
    fn source(f: *File, g: Alloc) ![]u8 {
        if (f.fd < 0) return &.{};
        var st: c.Stat = undefined;
        if (c.fstat(f.fd, &st) != 0) return error.StatFailed;
        const size = std.math.cast(u32, st.size) orelse return error.FileTooBig;
        const b = try g.alloc(u8, size);
        errdefer g.free(b);
        var off: usize = 0;
        while (off < size) {
            const n = c.pread(f.fd, b[off..].ptr, size - off, @intCast(off));
            if (n < 0 and std.posix.errno(n) == .INTR) continue;
            if (n <= 0) return error.ReadFailed;
            off += @intCast(n);
        }
        return b;
    }
};
fn address(path: []const u8) !c.sockaddr.un {
    var addr: c.sockaddr.un = .{ .path = @splat(0) };
    if (path.len >= addr.path.len) return error.NameTooLong;
    if (path.len == 0 or std.mem.indexOfScalar(u8, path, 0) != null) return error.InvalidPath;
    @memcpy(addr.path[0..path.len], path);
    return addr;
}
fn socket() !i32 {
    const fd = c.socket(c.AF.UNIX, c.SOCK.STREAM, 0);
    if (fd < 0) return error.SocketFailed;
    return fd;
}
fn protect(fd: i32) !void {
    if (os == .linux) return;
    const one: i32 = 1;
    if (c.setsockopt(fd, c.SOL.SOCKET, c.SO.NOSIGPIPE, &one, 4) != 0) return error.SocketOptionFailed;
}
fn send(fd: i32, bytes: []const u8) !void {
    var rest = bytes;
    while (rest.len != 0) {
        const n = if (os == .linux) c.send(fd, rest.ptr, rest.len, std.os.linux.MSG.NOSIGNAL) else c.write(fd, rest.ptr, rest.len);
        if (n < 0 and std.posix.errno(n) == .INTR) continue;
        if (n <= 0) return error.WriteFailed;
        rest = rest[@intCast(n)..];
    }
}
fn read(fd: i32, bytes: []u8, wake: ?i32) !void {
    var rest = bytes;
    while (rest.len != 0) {
        if (wake) |w| {
            var p = [_]c.pollfd{ .{ .fd = w, .events = c.POLL.IN, .revents = 0 }, .{ .fd = fd, .events = c.POLL.IN, .revents = 0 } };
            const result = c.poll(&p, 2, 5000);
            if (result < 0 and std.posix.errno(result) == .INTR) continue;
            if (result <= 0) return error.Interrupted;
            if (p[0].revents != 0) return error.Stopping;
        }
        const n = c.read(fd, rest.ptr, rest.len);
        if (n < 0 and std.posix.errno(n) == .INTR) continue;
        if (n <= 0) return error.ReadFailed;
        rest = rest[@intCast(n)..];
    }
}
fn now() !u64 {
    var t: c.timespec = undefined;
    if (c.clock_gettime(.MONOTONIC, &t) != 0) return error.ClockFailed;
    return @intCast(t.sec * 1000000000 + t.nsec);
}
fn reply(fd: i32, r: Response) !void {
    var b: [25]u8 = undefined;
    std.mem.writeInt(u32, b[0..4], 21, .little);
    b[4] = @backingInt(r.status);
    std.mem.writeInt(u32, b[5..9], r.sig_changed_count, .little);
    std.mem.writeInt(u32, b[9..13], r.body_only_changed_count, .little);
    std.mem.writeInt(u32, b[13..17], r.total_items, .little);
    std.mem.writeInt(u64, b[17..25], r.elapsed_ns, .little);
    try send(fd, &b);
}
pub const Client = struct {
    /// The root query has a distinct fixed-width reply. Older daemons return
    /// a 21-byte bad-request frame, which cannot be mistaken for a digest.
    pub fn root(socket_path: []const u8, index: [32]u8, data: []const u8) !?[32]u8 {
        if (os != .macos or data.len == 0 or data.len > limit - 33) return null;
        const addr = try address(socket_path);
        const fd = try socket();
        defer _ = c.close(fd);
        try protect(fd);
        if (c.connect(fd, @ptrCast(&addr), addr.len) != 0) return switch (std.posix.errno(-1)) {
            .NOENT, .CONNREFUSED => try @import("exec.zig").localRoot(socket_path, index, data),
            else => error.ConnectFailed,
        };
        var b: [limit + 4]u8 = undefined;
        std.mem.writeInt(u32, b[0..4], @intCast(data.len + 33), .little);
        b[4] = root_op;
        b[5..37].* = index;
        @memcpy(b[37..][0..data.len], data);
        try send(fd, b[0 .. 37 + data.len]);
        try read(fd, b[0..4], null);
        if (std.mem.readInt(u32, b[0..4], .little) != 33) return null;
        try read(fd, b[4..37], null);
        return if (b[4] == @backingInt(Status.ok)) b[5..37].* else null;
    }
    pub fn request(socket_path: []const u8, op: Op, payload: []const u8) !Response {
        if (os != .macos and os != .linux) return error.UnsupportedPlatform;
        if (payload.len >= limit) return error.RequestTooLarge;
        const addr = try address(socket_path);
        const fd = try socket();
        defer _ = c.close(fd);
        try protect(fd);
        if (c.connect(fd, @ptrCast(&addr), if (os == .linux) @sizeOf(c.sockaddr.un) else addr.len) != 0) return error.ConnectFailed;
        var b: [25]u8 = undefined;
        std.mem.writeInt(u32, b[0..4], @intCast(1 + payload.len), .little);
        b[4] = @backingInt(op);
        try send(fd, b[0..5]);
        try send(fd, payload);
        try read(fd, &b, null);
        if (std.mem.readInt(u32, b[0..4], .little) != 21 or b[4] > @backingInt(Status.internal_error)) return error.InvalidResponse;
        return .{
            .status = @fromBackingInt(@intCast(b[4])),
            .sig_changed_count = std.mem.readInt(u32, b[5..9], .little),
            .body_only_changed_count = std.mem.readInt(u32, b[9..13], .little),
            .total_items = std.mem.readInt(u32, b[13..17], .little),
            .elapsed_ns = std.mem.readInt(u64, b[17..25], .little),
        };
    }
    pub fn ping(socket_path: []const u8) !Response {
        return request(socket_path, .ping, "");
    }
    pub fn queryFile(socket_path: []const u8, path: []const u8) !Response {
        return request(socket_path, .query_file, path);
    }
    pub fn dirtyItems(socket_path: []const u8) !Response {
        return request(socket_path, .dirty_items, "");
    }
    pub fn shutdown(socket_path: []const u8) !Response {
        return request(socket_path, .shutdown, "");
    }
};
/// The daemon protocol exposes file queries, aggregate dirty queries and
/// inventory indices. Learn the first target after an edit, excluding pings.
/// Only the kqueue thread mutates history and deadlines. Paths are immutable
/// until both threads have joined.
const SpeculativePrewarm = struct {
    const Target = union(enum) {
        file: usize,
        inventory: [32]u8,
        dirty,
    };
    const Edge = struct {
        crate: []const u8,
        target: Target,
        count: u32,
    };
    const debounce = 80 * std.time.ns_per_ms;
    history: [64]Edge = undefined,
    len: usize = 0,
    last_edited_crate: ?[]const u8 = null,
    pending: ?usize = null,
    due: u64 = 0,

    // Single latest-wins mailbox. A new generation also revokes work
    // already claimed, even if a client finishes between two worker polls.
    foreground_active: std.atomic.Value(bool) = .init(false),
    mailbox: std.atomic.Value(u64) = .init(idle),
    const idle = std.math.maxInt(u32);
    const shutdown = idle - 1;
    const workspace = idle - 2;

    fn edit(p: *SpeculativePrewarm, crate: []const u8, file: usize, ns: u64) void {
        p.last_edited_crate = crate;
        p.pending = file;
        p.due = ns + debounce;
        p.cancel();
    }
    fn learn(p: *SpeculativePrewarm, target: Target) void {
        const crate = p.last_edited_crate orelse return;
        p.last_edited_crate = null;
        var weakest: usize = 0;
        for (p.history[0..p.len], 0..) |*edge, i| {
            if (std.mem.eql(u8, crate, edge.crate) and std.meta.eql(target, edge.target)) {
                edge.count +|= 1;
                return;
            }
            if (edge.count < p.history[weakest].count) weakest = i;
        }
        if (p.len < p.history.len) {
            weakest = p.len;
            p.len += 1;
        }
        p.history[weakest] = .{ .crate = crate, .target = target, .count = 1 };
    }
    fn take(p: *SpeculativePrewarm, ns: u64) ?Target {
        const file = p.pending orelse return null;
        if (ns < p.due or p.foreground_active.load(.acquire)) return null;
        p.pending = null;
        var best: Target = .{ .file = file };
        var hits: u32 = 0;
        for (p.history[0..p.len]) |edge| {
            if (hits < edge.count and std.mem.eql(u8, edge.crate, p.last_edited_crate.?)) {
                best = edge.target;
                hits = edge.count;
            }
        }
        return best;
    }
    fn post(p: *SpeculativePrewarm, target: u32) void {
        const generation = (p.mailbox.load(.monotonic) >> 32) + 1;
        p.mailbox.store((generation << 32) | target, .release);
    }
    fn cancel(p: *SpeculativePrewarm) void {
        p.post(idle);
    }
    fn foreground(p: *SpeculativePrewarm) void {
        p.foreground_active.store(true, .release);
        p.pending = null;
        p.cancel();
    }
    fn current(p: *SpeculativePrewarm, ticket: u64) bool {
        return !p.foreground_active.load(.acquire) and p.mailbox.load(.acquire) == ticket;
    }
    fn publish(p: *SpeculativePrewarm, target: u32) void {
        p.post(target);
        _ = c.__ulock_wake(.{ .op = .COMPARE_AND_WAIT64, .NO_ERRNO = true }, &p.mailbox.raw, 0);
    }

    // Warm the kernel page cache for the predicted command. No shared
    // allocator, AST, watch descriptors or dirty counters on this thread.
    fn worker(d: *Daemon) void {
        if (c.pthread_set_qos_class_self_np(.UTILITY, 0) != 0) {
            std.log.warn("daemon prewarm: utility QoS unavailable", .{});
            return;
        }
        const p = &d.prewarm;
        var done: u64 = idle;
        while (true) {
            const ticket = p.mailbox.load(.acquire);
            const target: u32 = @truncate(ticket);
            if (target == shutdown) return;
            if (target == idle or ticket == done) {
                _ = c.__ulock_wait(.{ .op = .COMPARE_AND_WAIT64, .NO_ERRNO = true }, &p.mailbox.raw, ticket, 0);
                continue;
            }
            if (!p.current(ticket)) continue;
            const files = if (target == workspace) d.files else d.files[target..][0..1];
            for (files) |*f| {
                if (!p.current(ticket)) break;
                p.warm(f.path, ticket) catch |err| std.log.warn("prewarm {s}: {t}", .{ f.path, err });
            }
            done = ticket;
        }
    }
    fn warm(p: *SpeculativePrewarm, path: [:0]const u8, ticket: u64) !void {
        const fd = c.open(path.ptr, .{ .ACCMODE = .RDONLY, .CLOEXEC = true, .NOFOLLOW = true, .NONBLOCK = true });
        if (fd < 0) {
            if (std.posix.errno(fd) == .NOENT) return;
            return error.OpenFailed;
        }
        defer _ = c.close(fd);
        var buf: [16384]u8 = undefined;
        while (p.current(ticket)) {
            const n = c.read(fd, &buf, buf.len);
            if (n == 0) return;
            if (n < 0 and std.posix.errno(n) != .INTR) return error.ReadFailed;
        }
    }
};

pub const Daemon = struct {
    fn rootDigest(d: *Daemon, payload: []const u8) ![32]u8 {
        if (payload.len <= 32 or payload[payload.len - 1] != 0) return error.InvalidRoots;
        var key: [32]u8 = undefined;
        std.crypto.hash.Blake3.hash(payload, &key, .{});
        if (d.snapshot) |*s| {
            if (std.mem.eql(u8, &s.key, &key) and s.clean()) return s.value;
            s.deinit();
            d.snapshot = null;
        }
        var arena = std.heap.ArenaAllocator.init(d.g);
        defer arena.deinit();
        var threaded = std.Io.Threaded.init(d.g, .{});
        defer threaded.deinit();
        const a = arena.allocator();
        const probe = @import("artifact_cache.zig").Probe{
            .a = a,
            .c = .{ .a = d.g, .io = threaded.io(), .dir = std.Io.Dir.cwd() },
            .started = 0,
            .index = .{ .crate_name = "", .ver = "", .features_hash = @splat(0), .content_blake3 = @splat(0) },
        };
        var w = Watcher{ .g = d.g, .kq = c.kqueue(), .key = key, .index = payload[0..32].* };
        if (w.kq < 0) return error.KqueueFailed;
        errdefer w.deinit();
        const result = try probe.inventory(payload[32..], null, &w);
        // A write while the inventory was being assembled invalidates the
        // entire snapshot, even if the item-level diff happens to be empty.
        if (w.fds.items.len == 0 or !w.clean()) return error.UnstableInput;
        w.value = result.content_blake3;
        d.snapshot = w;
        return w.value;
    }
    g: Alloc,
    store: item_store.ItemStore,
    // Owned exclusively by the notification loop after startup.
    requests: VirtualRing,
    cursor: usize = 0,
    ast: WorkspaceAstCache,
    addr: c.sockaddr.un,
    files: []File,
    kq: i32,
    wake: [2]i32,
    listener: i32,
    thread: std.Thread,
    total: std.atomic.Value(usize) = .init(0),
    dirty_sig_changed: u64 = 0,
    dirty_body_only_changed: u64 = 0,
    retries: usize = 0,
    prewarm: SpeculativePrewarm = .{},
    snapshot: ?Watcher = null,

    // Claim a live handle before dereferencing it. No allocation survives stop.
    next: ?*Daemon = null,
    var live: ?*Daemon = null;
    var locked = std.atomic.Value(bool).init(false);
    fn lock() void {
        while (locked.swap(true, .acquire)) std.atomic.spinLoopHint();
    }
    fn unlock() void {
        locked.store(false, .release);
    }

    pub fn start(gpa: Alloc, cfg: DaemonConfig) !*Daemon {
        if (os != .macos) return error.UnsupportedPlatform;
        const addr = try address(cfg.socket_path);
        const d = try gpa.create(Daemon);
        errdefer gpa.destroy(d);
        d.* = .{
            .g = gpa,
            .addr = addr,
            .requests = undefined,
            .store = try item_store.ItemStore.init(gpa, cfg.store_dir),
            .ast = WorkspaceAstCache.init(gpa),
            .files = undefined,
            .kq = undefined,
            .wake = undefined,
            .listener = undefined,
            .thread = undefined,
        };
        errdefer d.store.deinit(gpa);
        errdefer d.ast.deinit();
        d.requests = try VirtualRing.init(gpa, limit);
        errdefer d.requests.deinit();
        d.kq = c.kqueue();
        if (d.kq < 0) return error.KqueueFailed;
        errdefer _ = c.close(d.kq);
        if (c.pipe(&d.wake) != 0) return error.PipeFailed;
        errdefer {
            for (d.wake) |fd| _ = c.close(fd);
        }
        try d.register(d.wake[0], 1);

        const found = try item_slice.discoverRsFiles(gpa, cfg.workspace_dir);
        defer item_slice.freeDiscoveredFiles(gpa, found);
        if (found.len > SpeculativePrewarm.workspace) return error.TooManyFiles;
        d.files = try gpa.alloc(File, found.len);
        var done: usize = 0;
        errdefer {
            for (d.files[0..done]) |*f| f.deinit(gpa);
            gpa.free(d.files);
        }
        const prefix = std.mem.trimEnd(u8, cfg.workspace_dir, "/").len;
        for (found, d.files, 0..) |entry, *f, i| {
            const path = try gpa.dupeSentinel(u8, entry.path, 0);
            var crate: []const u8 = path[0..prefix];
            var parent = std.fs.path.dirname(path);
            while (parent) |dir| : (parent = std.fs.path.dirname(dir)) {
                if (dir.len <= prefix) break;
                var buf: [std.fs.max_path_bytes]u8 = undefined;
                const manifest = std.fmt.bufPrintSentinel(&buf, "{s}/Cargo.toml", .{dir}, 0) catch break;
                if (c.faccessat(c.AT.FDCWD, manifest.ptr, 0, 0) == 0) {
                    crate = dir;
                    break;
                }
            }
            f.* = .{ .path = path, .crate = crate, .rel_path = std.mem.trimStart(u8, path[prefix..], "/") };
            done += 1;
            try d.refresh(i, true);
        }

        d.listener = try socket();
        errdefer _ = c.close(d.listener);
        const path: [*:0]const u8 = @ptrCast(&d.addr.path);
        var st: c.Stat = undefined;
        if (c.fstatat(c.AT.FDCWD, path, &st, c.AT.SYMLINK_NOFOLLOW) == 0) {
            if (!c.S.ISSOCK(st.mode)) return error.PathOccupied;
            const probe = try socket();
            defer _ = c.close(probe);
            if (c.connect(probe, @ptrCast(&addr), addr.len) == 0 or std.posix.errno(-1) != .CONNREFUSED) return error.AddressInUse;
            if (c.unlink(path) != 0) return error.UnlinkFailed;
        } else if (std.posix.errno(-1) != .NOENT) return error.StatFailed;
        if (c.bind(d.listener, @ptrCast(&addr), addr.len) != 0) return error.BindFailed;
        errdefer _ = c.unlink(path);
        if (c.listen(d.listener, 64) != 0) return error.ListenFailed;
        try d.register(d.listener, 2);
        const utility = try std.Thread.spawn(.{}, SpeculativePrewarm.worker, .{d});
        errdefer {
            d.prewarm.publish(SpeculativePrewarm.shutdown);
            utility.join();
        }
        d.thread = try std.Thread.spawn(.{}, run, .{ d, utility });
        lock();
        d.next = live;
        live = d;
        unlock();
        return d;
    }

    pub fn stop(self: *Daemon) void {
        if (os != .macos) unreachable;
        lock();
        var link = &live;
        while (link.*) |d| {
            if (d == self) {
                link.* = d.next;
                unlock();
                send(d.wake[1], "x") catch |err| std.log.err("daemon wake: {t}", .{err});
                d.thread.join();
                d.requests.deinit();
                if (d.snapshot) |*s| s.deinit();
                _ = c.close(d.listener);
                _ = c.unlink(@ptrCast(&d.addr.path));
                for (d.wake) |fd| _ = c.close(fd);
                _ = c.close(d.kq);
                for (d.files) |*f| f.deinit(d.g);
                d.g.free(d.files);
                d.ast.deinit();
                d.store.deinit(d.g);
                d.g.destroy(d);
                return;
            }
            link = &d.next;
        }
        unlock();
    }

    pub fn watchedFileCount(self: *const Daemon) usize {
        return self.files.len;
    }

    pub fn totalTrackedItems(self: *const Daemon) usize {
        return self.total.load(.acquire);
    }

    fn register(d: *Daemon, fd: i32, tag: usize) !void {
        const watch = tag >= 100;
        const changes = [_]c.Kevent{.{ .ident = @intCast(fd), .filter = if (watch) c.EVFILT.VNODE else c.EVFILT.READ, .flags = if (watch) c.EV.ADD | c.EV.CLEAR else c.EV.ADD, .fflags = if (watch) replaced | c.NOTE.WRITE | c.NOTE.EXTEND else 0, .data = 0, .udata = tag }};
        if (c.kevent(d.kq, &changes, 1, &.{}, 0, null) < 0) return error.RegisterFailed;
    }
    fn refresh(d: *Daemon, i: usize, initial: bool) !void {
        const f = &d.files[i];
        if (f.fd < 0) {
            const fd = c.open(f.path.ptr, .{ .ACCMODE = .RDONLY, .CLOEXEC = true });
            if (fd < 0) {
                if (initial or std.posix.errno(fd) != .NOENT) return error.OpenFailed;
            } else {
                errdefer _ = c.close(fd);
                try d.register(fd, 100 + i);
                f.fd = fd;
            }
        }
        const src = try f.source(d.g);
        defer d.g.free(src);
        // Prime before listening, then re-splice on vnode notifications even
        // without a client. Commit counters only after a successful refresh.
        const edit = try d.ast.applyEdit(f.path, src);
        if (!initial) {
            d.dirty_sig_changed += edit.diff.sig_changed;
            d.dirty_body_only_changed += edit.diff.body_only_changed;
            f.pending_sig_changed += edit.diff.sig_changed;
            f.pending_body_only_changed += edit.diff.body_only_changed;
        }
        d.total.store(d.totalTrackedItems() - f.total_items + edit.total_items, .release);
        f.total_items = edit.total_items;
    }
    // Process every vnode in the returned batch before servicing the listener.
    fn events(d: *Daemon, drain: bool) !bool {
        var batch: [64]c.Kevent = undefined;
        const zero = c.timespec{ .sec = 0, .nsec = 0 };
        while (true) {
            const p = &d.prewarm;
            var wait = zero;
            if (!drain and p.pending != null) wait.nsec = @intCast(p.due -| try now());
            const n = c.kevent(d.kq, &.{}, 0, &batch, batch.len, if (drain or p.pending != null) &wait else null);
            if (!drain and n == 0) {
                if (p.take(try now())) |target| p.publish(switch (target) {
                    .file => |i| @intCast(i),
                    .inventory, .dirty => SpeculativePrewarm.workspace,
                });
                return false;
            }

            if (n < 0) {
                if (std.posix.errno(n) == .INTR) continue;
                return error.KeventFailed;
            }
            var changed = false;
            var ready = false;
            const returned = batch[0..@intCast(n)];
            // Revoke before any synchronous refresh in a mixed batch.
            for (returned) |ev| {
                if (ev.udata == 2 and !drain) {
                    p.foreground();
                    ready = true;
                    break;
                }
            }
            for (returned) |ev| {
                if (ev.udata == 1) return error.Stopping;
                if (ev.udata == 2) continue;
                changed = true;
                const i = ev.udata - 100;
                const f = &d.files[i];
                if (std.mem.endsWith(u8, f.path, ".rs")) {
                    if (drain or ready) p.last_edited_crate = f.crate else p.edit(f.crate, i, try now());
                }
                if (ev.fflags & replaced != 0) {
                    _ = c.close(f.fd);
                    f.fd = -1;
                }
                if (!f.retry) {
                    d.refresh(i, false) catch |err| {
                        std.log.warn("refresh {s}: {t}", .{ f.path, err });
                        f.retry = true;
                    };
                    if (f.fd < 0) f.retry = true;
                    if (f.retry) d.retries += 1;
                }
            }
            // READ is level-triggered, so another waiting client cannot stall a drain.
            if (!drain or !changed) return ready;
        }
    }
    fn run(d: *Daemon, utility: std.Thread) void {
        defer {
            d.prewarm.publish(SpeculativePrewarm.shutdown);
            utility.join();
        }
        while (true) {
            const ready = d.events(false) catch |err| {
                if (err != error.Stopping) std.log.err("daemon: {t}", .{err});
                return;
            };
            if (!ready) continue;
            defer d.prewarm.foreground_active.store(false, .release);
            const fd = c.accept(d.listener, null, null);
            if (fd < 0) {
                std.log.warn("accept: {t}", .{std.posix.errno(fd)});
                continue;
            }
            defer _ = c.close(fd);
            const quit = d.serve(fd) catch |err| {
                if (err == error.Stopping) return;
                std.log.warn("client: {t}", .{err});
                continue;
            };
            if (quit) return;
        }
    }
    fn lookup(d: *Daemon, path: []const u8) ?usize {
        var match: ?usize = null;
        var ambiguous = false;
        for (d.files, 0..) |*f, i| {
            if (std.mem.eql(u8, path, f.path) or std.mem.eql(u8, path, f.rel_path)) return i;
            if (std.mem.eql(u8, path, std.fs.path.basename(f.path))) {
                ambiguous = match != null;
                match = i;
            }
        }
        return if (ambiguous) null else match;
    }
    fn process(d: *Daemon, op: Op, payload: []const u8, r: *Response) !void {
        if (op == .query_file or op == .dirty_items) {
            _ = try d.events(true);
            if (d.retries != 0) {
                for (d.files, 0..) |*f, i| {
                    if (!f.retry) continue;
                    try d.refresh(i, false);
                    if (f.fd >= 0) {
                        f.retry = false;
                        d.retries -= 1;
                    }
                }
            }
        }
        r.total_items = try count(d.totalTrackedItems());
        r.status = .ok;
        switch (op) {
            .ping, .shutdown => {},
            .query_file => {
                const index = d.lookup(payload) orelse {
                    r.status = .not_found;
                    return;
                };
                const f = &d.files[index];
                d.prewarm.learn(.{ .file = index });
                r.total_items = try count(f.total_items);
                r.sig_changed_count = try count(f.pending_sig_changed);
                r.body_only_changed_count = try count(f.pending_body_only_changed);
                d.dirty_sig_changed -|= f.pending_sig_changed;
                d.dirty_body_only_changed -|= f.pending_body_only_changed;
                f.pending_sig_changed = 0;
                f.pending_body_only_changed = 0;
            },
            .dirty_items => {
                d.prewarm.learn(.dirty);
                r.sig_changed_count = try count(d.dirty_sig_changed);
                r.body_only_changed_count = try count(d.dirty_body_only_changed);
                if (payload.len > 0 and payload[0] == 0) return;
                if (d.dirty_sig_changed != 0 or d.dirty_body_only_changed != 0) {
                    for (d.files) |*f| {
                        f.pending_sig_changed = 0;
                        f.pending_body_only_changed = 0;
                    }
                    d.dirty_sig_changed = 0;
                    d.dirty_body_only_changed = 0;
                }
            },
        }
    }
    fn count(n: u64) !u32 {
        return std.math.cast(u32, n) orelse error.CountOverflow;
    }
    fn serve(d: *Daemon, fd: i32) !bool {
        try protect(fd);
        var header: [4]u8 = undefined;
        try read(fd, &header, d.wake[0]);
        const len = std.mem.readInt(u32, &header, .little);
        const valid = len >= 1 and len <= limit;
        // Only one request is borrowed at a time. A linear backing always
        // starts at zero. Aliased pages admit a full frame at any cursor.
        const buf = d.requests.bytes[d.cursor..][0..if (valid) len else 0];
        if (valid) {
            try read(fd, buf, d.wake[0]);
            if (d.requests.aliased) d.cursor = (d.cursor + len) & (limit - 1);
        }
        if (valid and buf[0] == root_op) {
            var frame: [37]u8 = @splat(0);
            std.mem.writeInt(u32, frame[0..4], 33, .little);
            if (d.rootDigest(buf[1..])) |id| {
                d.prewarm.learn(.{ .inventory = buf[1..33].* });
                frame[4] = @backingInt(Status.ok);
                frame[5..37].* = id;
            } else |err| {
                std.log.warn("daemon root scan: {t}", .{err});
                frame[4] = @backingInt(Status.internal_error);
            }
            try send(fd, &frame);
            return false;
        }
        const start_ns = try now();
        var r = Response{ .status = .bad_request, .sig_changed_count = 0, .body_only_changed_count = 0, .total_items = 0, .elapsed_ns = 0 };
        var quit = false;
        if (valid and buf[0] >= 1 and buf[0] <= 4) {
            const op: Op = @fromBackingInt(@intCast(buf[0]));
            quit = op == .shutdown;
            d.process(op, buf[1..], &r) catch |err| {
                if (err == error.Stopping) return err;
                std.log.warn("request: {t}", .{err});
                r.status = .internal_error;
            };
        }
        r.elapsed_ns = try now() - start_ns;
        try reply(fd, r);
        return quit;
    }
};
test "resident daemon watches .bl and .rs replacements" {
    if (os != .macos) return error.SkipZigTest;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try std.fmt.allocPrint(std.testing.allocator, ".zig-cache/tmp/{s}", .{tmp.sub_path});
    defer std.testing.allocator.free(dir);
    const sock = try std.fmt.allocPrint(std.testing.allocator, "{s}/sock", .{dir});
    defer std.testing.allocator.free(sock);
    const io = std.testing.io;
    try tmp.dir.writeFile(io, .{ .sub_path = "a.rs", .data = "fn f(){1}" });
    try tmp.dir.writeFile(io, .{ .sub_path = "b.bl", .data = "fn g(){1}" });
    const cfg = DaemonConfig{ .workspace_dir = dir, .store_dir = dir, .socket_path = sock };
    const d = try Daemon.start(std.testing.allocator, cfg);
    defer d.stop();
    // Leave three bytes before the alias boundary so the path straddles it.
    const padding: [limit - 4]u8 = @splat(0);
    try std.testing.expectEqual(2, (try Client.request(sock, .ping, &padding)).total_items);
    try std.testing.expectEqual(Status.ok, (try Client.queryFile(sock, "a.rs")).status);
    const root_dir = try tmp.dir.realPathFileAlloc(io, ".", std.testing.allocator);
    defer std.testing.allocator.free(root_dir);
    const roots = try std.fmt.allocPrint(std.testing.allocator, "{s}\x00", .{root_dir});
    defer std.testing.allocator.free(roots);
    const index: [32]u8 = @splat(7);
    const baseline = try Client.root(sock, index, roots) orelse return error.MissingDigest;
    try std.testing.expectEqual(baseline, try Client.root(sock, index, roots) orelse return error.MissingDigest);
    try tmp.dir.writeFile(io, .{ .sub_path = "tmp", .data = "fn f(){2}" });
    try tmp.dir.rename("tmp", tmp.dir, "a.rs", io);
    try std.testing.expectEqual(1, (try Client.request(sock, .dirty_items, &.{0})).body_only_changed_count);
    try std.testing.expectEqual(1, (try Client.queryFile(sock, "a.rs")).body_only_changed_count);
    try tmp.dir.writeFile(io, .{ .sub_path = "tmp", .data = "fn g(){2}" });
    try tmp.dir.rename("tmp", tmp.dir, "b.bl", io);
    try std.testing.expectEqual(1, (try Client.queryFile(sock, "b.bl")).body_only_changed_count);
    try std.testing.expectEqual(0, (try Client.dirtyItems(sock)).body_only_changed_count);
    const changed = try Client.root(sock, index, roots) orelse return error.MissingDigest;
    try std.testing.expect(!std.mem.eql(u8, &baseline, &changed));
    const source = try tmp.dir.openFile(io, "a.rs", .{ .mode = .read_write });
    defer source.close(io);
    const stamp = (try source.stat(io)).mtime;
    try source.writePositionalAll(io, "3", "fn f(){".len);
    try source.setTimestamps(io, .{ .modify_timestamp = .{ .new = stamp } });
    const edited = try Client.root(sock, index, roots) orelse return error.MissingDigest;
    try std.testing.expect(!std.mem.eql(u8, &changed, &edited));
    try tmp.dir.writeFile(io, .{ .sub_path = "tmp", .data = "fn f(){ /* trivia */ 3 }" });
    try tmp.dir.rename("tmp", tmp.dir, "a.rs", io);
    // The preceding positional write is still pending. Trivia adds no work.
    const pending = try Client.queryFile(sock, "a.rs");
    try std.testing.expectEqual(1, pending.body_only_changed_count);
    try std.testing.expectEqual(0, pending.sig_changed_count);
    try std.testing.expectEqual(Status.ok, (try Client.shutdown(sock)).status);
    d.stop();
    d.stop();
    const second = try Daemon.start(std.testing.allocator, cfg);
    defer second.stop();
    const fd = try socket();
    defer _ = c.close(fd);
    if (c.connect(fd, @ptrCast(&second.addr), second.addr.len) != 0) return error.ConnectFailed;
    try send(fd, "x");
    second.stop();
}

test "daemon speculative prewarm learns per crate, coalesces and revokes claimed work" {
    const ms = std.time.ns_per_ms;
    var p: SpeculativePrewarm = .{};
    for ([_]usize{ 7, 8, 7 }) |i| {
        p.edit("a", 0, 0);
        p.foreground();
        p.learn(.{ .file = i });
        p.foreground_active.store(false, .release);
    }
    p.edit("b", 3, 0);
    p.foreground();
    p.learn(.dirty);
    p.foreground_active.store(false, .release);
    p.edit("a", 0, 0);
    p.edit("a", 1, 70 * ms);
    try std.testing.expect(p.take(149 * ms) == null);
    const target = p.take(150 * ms) orelse return error.MissingPrediction;
    try std.testing.expectEqual(7, target.file);
    try std.testing.expect(p.take(151 * ms) == null);
    p.post(@intCast(target.file));
    const ticket = p.mailbox.load(.acquire);
    try std.testing.expect(p.current(ticket));
    p.foreground();
    try std.testing.expect(!p.current(ticket));
    p.foreground_active.store(false, .release);
    try std.testing.expect(!p.current(ticket));
    p.edit("b", 3, 160 * ms);
    try std.testing.expect((p.take(240 * ms) orelse return error.MissingPrediction) == .dirty);
    p.edit("a", 0, 250 * ms);
    p.foreground();
    p.foreground_active.store(false, .release);
    try std.testing.expect(p.take(350 * ms) == null);
}
