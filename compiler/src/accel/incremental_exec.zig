const std = @import("std");
const A = std.mem.Allocator;
const Str = []const u8;
const B = std.crypto.hash.Blake3;
const H = B;
pub const ValId = [32]u8;
pub const Digest = ValId;
pub const FnId = u32;
pub const Cap = packed struct(u32) {
    env_read: bool = false,
    fs_read: bool = false,
    clock: bool = false,
    random: bool = false,
    net: bool = false,
    unknown_io: bool = false,
    padding: u26 = 0,
    pub const impureMask: u32 = 0x3c;
    pub fn isImpure(self: Cap) bool {
        return @as(u32, @bitCast(self)) & impureMask != 0;
    }
};
pub const TargetIsa = enum(u8) { aarch64, x86_64, riscv64, wasm32 };
pub const FnNode = struct {
    fn_id: FnId,
    body_val_id: ValId,
    callees: []const FnId = &.{},
    capability_mask: Cap = .{},
    env_reads: []const Str = &.{},
    fs_reads: []const Str = &.{},
};
pub const CallGraph = struct { nodes: []const FnNode, target_isa: TargetIsa };
pub const TransitiveInfo = struct { digest: Digest, transitive_caps: Cap, cacheable: bool, scc_id: u32 };

// Keys and values are borrowed for the lifetime of the input snapshot.
pub const CapInputs = struct {
    a: A,
    env: std.StringHashMapUnmanaged(Str) = .empty,
    files: std.StringHashMapUnmanaged(ValId) = .empty,
    pub fn init(a: A) CapInputs {
        return .{ .a = a };
    }
    pub fn deinit(s: *CapInputs) void {
        s.env.deinit(s.a);
        s.files.deinit(s.a);
    }
    pub fn setEnv(s: *CapInputs, k: Str, v: Str) !void {
        try s.env.put(s.a, k, v);
    }
    pub fn setFile(s: *CapInputs, k: Str, v: ValId) !void {
        try s.files.put(s.a, k, v);
    }
    pub fn getEnv(s: *const CapInputs, k: Str) ?Str {
        return s.env.get(k);
    }
    pub fn getFile(s: *const CapInputs, k: Str) ?ValId {
        return s.files.get(k);
    }
};

fn lessStr(_: void, x: Str, y: Str) bool {
    return std.mem.lessThan(u8, x, y);
}
fn sorted(comptime T: type, a: A, src: []const T) ![]const T {
    const lt = if (T == Str) lessStr else std.sort.asc(T);
    if (src.len < 2 or std.sort.isSorted(T, src, {}, lt)) return src;
    const tmp = try a.dupe(T, src);
    std.mem.sort(T, tmp, {}, lt);
    return tmp;
}
fn field(h: *H, v: Str) void {
    h.update(std.mem.asBytes(&@as(u64, v.len)));
    h.update(v);
}
const none: u32 = std.math.maxInt(u32);
const State = struct { index: u32 = 0, low: u32 = 0, local: u32 = none };
const Frame = struct { id: u32, edge: usize = 0 };
pub fn computeAllDigests(a: A, g: CallGraph, inputs: *const CapInputs) ![]TransitiveInfo {
    const n = g.nodes.len;
    if (n > std.math.maxInt(u32)) return error.InvalidFnId;
    const out = try a.alloc(TransitiveInfo, n);
    errdefer a.free(out);
    try computeAllDigestsInto(a, g, inputs, out);
    return out;
}
fn computeAllDigestsInto(a: A, g: CallGraph, inputs: *const CapInputs, out: []TransitiveInfo) !void {
    const n = g.nodes.len;
    if (n > std.math.maxInt(u32)) return error.InvalidFnId;
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const tmp = arena.allocator();
    var state_buf: [2048]State = undefined;
    var dfs_buf: [2048]Frame = undefined;
    var stack_buf: [2048]u32 = undefined;
    const state = if (n <= state_buf.len) state_buf[0..n] else try tmp.alloc(State, n);
    @memset(state, .{});
    const dfs = if (n <= dfs_buf.len) dfs_buf[0..n] else try tmp.alloc(Frame, n);
    const stack = if (n <= stack_buf.len) stack_buf[0..n] else try tmp.alloc(u32, n);
    var top: usize = 0;
    var seq: u32 = 0;
    var component: u32 = 0;
    var h = H.init(.{});
    for (g.nodes, 0..) |root, i| {
        if (root.fn_id != i) return error.InvalidFnId;
        if (state[i].index != 0) continue;
        dfs[0] = .{ .id = root.fn_id };
        var depth: usize = 1;
        while (depth != 0) {
            const frame = &dfs[depth - 1];
            const id = frame.id;
            const st = &state[id];
            if (st.index == 0) {
                seq += 1;
                st.* = .{ .index = seq, .low = seq };
                stack[top] = id;
                top += 1;
            }
            const edges = g.nodes[id].callees;
            if (frame.edge < edges.len) {
                const child = edges[frame.edge];
                frame.edge += 1;
                if (child >= n) return error.InvalidCallee;
                const dst = state[child];
                if (dst.index == 0) {
                    dfs[depth] = .{ .id = child };
                    depth += 1;
                } else if (dst.local == none) st.low = @min(st.low, dst.index);
                continue;
            }
            depth -= 1;
            if (depth != 0) {
                const parent = &state[dfs[depth - 1].id];
                parent.low = @min(parent.low, st.low);
            }
            if (st.index != st.low) continue;
            const end = top;
            top -= 1;
            while (stack[top] != id) top -= 1;
            const members = stack[top..end];
            if (members.len > 1) std.mem.sort(u32, members, {}, std.sort.asc(u32));
            for (members, 0..) |m, j| {
                state[m].local = @intCast(j);
                out[m].scc_id = component;
            }
            var mask: u32 = 0;
            for (members) |m| {
                mask |= @bitCast(g.nodes[m].capability_mask);
                for (g.nodes[m].callees) |to| {
                    if (out[to].scc_id != component) mask |= @bitCast(out[to].transitive_caps);
                }
            }
            const caps: Cap = @bitCast(mask);
            h.reset();
            const raw = std.mem.asBytes;
            h.update(&("BXSC".* ++ [_]u8{@backingInt(g.target_isa)} ++ raw(&mask).* ++ raw(&@as(u32, @intCast(members.len))).*));
            for (members) |m| {
                const node = &g.nodes[m];
                h.update(&(raw(&m).* ++ node.body_val_id));
                inline for (.{ node.env_reads, node.fs_reads }, 0..) |reads, k| {
                    for (try sorted(Str, tmp, reads)) |name| {
                        h.update(&.{k + 2});
                        field(&h, name);
                        const value = if (k == 0) inputs.getEnv(name) else inputs.getFile(name);
                        h.update(&.{@intFromBool(value != null)});
                        if (value) |v| {
                            if (k == 0) field(&h, v) else h.update(&v);
                        }
                    }
                }
                for (try sorted(u32, tmp, node.callees)) |to| {
                    if (out[to].scc_id == component) {
                        h.update(&([_]u8{0} ++ raw(&state[to].local).*));
                    } else {
                        h.update(&([_]u8{1} ++ out[to].digest));
                    }
                }
                h.update(&.{4});
            }
            var group: Digest = undefined;
            h.final(&group);
            if (members.len == 1) {
                out[members[0]] = .{ .digest = group, .transitive_caps = caps, .cacheable = !caps.isImpure(), .scc_id = component };
            } else {
                for (members) |m| {
                    var d: Digest = undefined;
                    h.reset();
                    h.update(&("BXFN".* ++ raw(&m).* ++ group));
                    h.final(&d);
                    out[m] = .{ .digest = d, .transitive_caps = caps, .cacheable = !caps.isImpure(), .scc_id = component };
                }
            }
            component += 1;
        }
    }
}
pub fn computeTransitiveDigest(a: A, g: CallGraph, inputs: *const CapInputs, id: u32) !TransitiveInfo {
    if (id >= g.nodes.len) return error.InvalidFnId;
    const all = try computeAllDigests(a, g, inputs);
    defer a.free(all);
    return all[id];
}
const bytes = std.mem.asBytes;
const c = std.c;
threadlocal var tl_b3: B = B.init(.{});
pub fn hash(data: Str) Digest {
    tl_b3.reset();
    tl_b3.update(data);
    var d: Digest = undefined;
    tl_b3.final(&d);
    return d;
}
fn seal(prefix: Str, data: Str) Digest {
    tl_b3.reset();
    tl_b3.update(prefix);
    tl_b3.update(data);
    var d: Digest = undefined;
    tl_b3.final(&d);
    return d;
}
pub const Verdict = struct { stdout_hash: Digest = @splat(0), duration_ns: u64 = 0, exit_code: i32 = 0 };
const Header = extern struct {
    magic: [4]u8 = "BXEC".*,
    version: u16 = 1,
    flags: u16 = 0,
    verdict_count: u32,
    memo_count: u32,
    memo_blob_bytes: u64,
    total_bytes: u64,
    file_digest: Digest = @splat(0),
};
pub const VerdictEntry = extern struct {
    transitive_digest: Digest,
    stdout_hash: Digest,
    verified_tag: Digest = undefined,
    duration_ns: u64,
    exit_code: i32,
    reserved: u32 = 0,
    fn tag(v: *const VerdictEntry) Digest {
        return hash(&("BXV1".* ++ bytes(v)[0..64].* ++ bytes(v)[96..112].*));
    }
};
pub const MemoEntry = extern struct {
    fn_transitive_digest: Digest,
    input_args_hash: Digest,
    verified_tag: Digest = undefined,
    output_offset: u32,
    output_len: u32,
    fn tag(m: *const MemoEntry, data: Str) Digest {
        return seal(&("BXM1".* ++ bytes(m)[0..64].* ++ bytes(m)[96..104].*), data);
    }
};
const V = VerdictEntry;
const M = MemoEntry;
comptime {
    std.debug.assert(@sizeOf(Header) == 64);
    std.debug.assert(@sizeOf(VerdictEntry) == 112);
    std.debug.assert(@sizeOf(MemoEntry) == 104);
}
fn key(e: anytype) if (@TypeOf(e) == V) Digest else [64]u8 {
    return if (@TypeOf(e) == V) e.transitive_digest else e.fn_transitive_digest ++ e.input_args_hash;
}
fn Order(comptime T: type) type {
    return struct {
        fn less(_: void, x: T, y: T) bool {
            return std.mem.lessThan(u8, &key(x), &key(y));
        }
        fn compare(k: Str, e: T) std.math.Order {
            return std.mem.order(u8, k, &key(e));
        }
    };
}
const bad = error.IntegrityMismatch;
pub const MappedCache = struct {
    mapping: []align(std.heap.page_size_min) const u8,
    vs: []const V,
    ms: []const M,
    blob: Str,
    pub fn deinit(s: MappedCache) void {
        if (@import("builtin").os.tag == .windows) unreachable; // No POSIX mapping can be opened here.
        @import("../store/os_fast.zig").munmap(s.mapping);
    }
    pub fn openAndVerify(path: [*:0]const u8) !MappedCache {
        if (@import("builtin").os.tag == .windows) return error.Unsupported;
        const fd = c.open(path, .{ .ACCMODE = .RDONLY });
        if (fd < 0) return error.OpenFailed;
        defer _ = c.close(fd);
        const len = @import("platform.zig").mappingSize(fd) catch return error.StatFailed;
        if (len < 64) return bad;
        const buf = try @import("../store/os_fast.zig").mmap(null, @intCast(len), .{ .READ = true }, .{ .TYPE = .PRIVATE }, fd, 0);
        errdefer @import("../store/os_fast.zig").munmap(buf);
        const h = std.mem.bytesAsValue(Header, buf[0..64]);
        if (!std.mem.eql(u8, &h.magic, "BXEC") or h.version != 1 or h.flags != 0 or h.total_bytes != buf.len or !std.mem.eql(u8, &seal(buf[0..32], buf[64..]), &h.file_digest)) return bad;
        const mid = 64 + @as(u64, h.verdict_count) * @sizeOf(V);
        const end = mid + @as(u64, h.memo_count) * @sizeOf(M);
        if (end > buf.len or h.memo_blob_bytes != buf.len - end) return bad;
        const s = MappedCache{ .mapping = buf, .vs = std.mem.bytesAsSlice(V, @as([]align(8) const u8, @alignCast(buf[64..mid]))), .ms = @alignCast(std.mem.bytesAsSlice(M, buf[mid..end])), .blob = buf[end..] };
        inline for (.{ s.vs, s.ms }) |entries| for (entries, 0..) |e, i| {
            if (i != 0 and !Order(@TypeOf(e)).less({}, entries[i - 1], e)) return bad;
            if (@TypeOf(e) == M and @as(u64, e.output_offset) + e.output_len > s.blob.len) return bad;
        };
        return s;
    }
    pub fn lookupVerdict(s: MappedCache, d: Digest) ?Verdict {
        const v = s.vs[std.sort.binarySearch(V, s.vs, @as(Str, &d), Order(V).compare) orelse return null];
        if (!std.mem.eql(u8, &v.tag(), &v.verified_tag)) return null;
        return .{ .stdout_hash = v.stdout_hash, .duration_ns = v.duration_ns, .exit_code = v.exit_code };
    }
    pub fn lookupMemo(s: MappedCache, d: Digest, k: Digest) ?Str {
        const m = s.ms[std.sort.binarySearch(M, s.ms, @as(Str, &(d ++ k)), Order(M).compare) orelse return null];
        if (@as(u64, m.output_offset) + m.output_len > s.blob.len) return null;
        const data = s.blob[m.output_offset..][0..m.output_len];
        return if (std.mem.eql(u8, &m.tag(data), &m.verified_tag)) data else null;
    }
};

pub const CacheStore = struct {
    a: A,
    mapped: ?MappedCache = null,
    vs: std.AutoHashMapUnmanaged(Digest, Verdict) = .empty,
    ms: std.AutoHashMapUnmanaged([64]u8, Str) = .empty,
    pub fn init(a: A) CacheStore {
        return .{ .a = a };
    }
    pub fn deinit(s: *CacheStore) void {
        if (s.mapped) |m| m.deinit();
        var it = s.ms.valueIterator();
        while (it.next()) |v| s.a.free(v.*);
        s.ms.deinit(s.a);
        s.vs.deinit(s.a);
    }
    pub fn reloadMapped(s: *CacheStore, path: [*:0]const u8) !void {
        const m = try MappedCache.openAndVerify(path);
        const a = s.a;
        s.deinit();
        s.* = .{ .a = a, .mapped = m };
    }
    pub fn putVerdict(s: *CacheStore, d: Digest, v: Verdict) !void {
        try s.vs.put(s.a, d, v);
    }
    pub fn putMemo(s: *CacheStore, d: Digest, k: Digest, data: Str) !void {
        const copy = try s.a.dupe(u8, data);
        errdefer s.a.free(copy);
        if (try s.ms.fetchPut(s.a, d ++ k, copy)) |old| s.a.free(old.value);
    }
    pub fn lookupVerdict(s: *const CacheStore, d: Digest) ?Verdict {
        return s.vs.get(d) orelse (s.mapped orelse return null).lookupVerdict(d);
    }
    pub fn lookupMemo(s: *const CacheStore, d: Digest, k: Digest) ?Str {
        return s.ms.get(d ++ k) orelse (s.mapped orelse return null).lookupMemo(d, k);
    }
    pub fn saveAtomic(s: *CacheStore, path: [*:0]const u8) !void {
        if (@import("builtin").os.tag == .windows) return error.Unsupported;
        var arena = std.heap.ArenaAllocator.init(s.a);
        defer arena.deinit();
        const a = arena.allocator();
        var vs = try s.vs.clone(a);
        var ms = try s.ms.clone(a);
        if (s.mapped) |m| {
            for (m.vs) |v| if (!vs.contains(key(v))) {
                try vs.put(a, key(v), m.lookupVerdict(key(v)) orelse return bad);
            };
            for (m.ms) |e| if (!ms.contains(key(e))) {
                try ms.put(a, key(e), m.lookupMemo(e.fn_transitive_digest, e.input_args_hash) orelse return bad);
            };
        }
        var len: u32 = 0;
        var values = ms.valueIterator();
        while (values.next()) |v| {
            const vlen = std.math.cast(u32, v.len) orelse return error.CacheTooLarge;
            len = std.math.add(u32, len, vlen) catch return error.CacheTooLarge;
        }
        const mid = 64 + @as(usize, vs.count()) * @sizeOf(V);
        const end = mid + @as(usize, ms.count()) * @sizeOf(M);
        const buf = try a.alignedAlloc(u8, .@"8", end + len);
        const h = std.mem.bytesAsValue(Header, buf[0..64]);
        h.* = .{ .verdict_count = vs.count(), .memo_count = ms.count(), .memo_blob_bytes = len, .total_bytes = buf.len };
        const verdicts = std.mem.bytesAsSlice(V, buf[64..mid]);
        var vi = vs.iterator();
        for (verdicts) |*v| {
            const item = vi.next().?;
            v.* = .{ .transitive_digest = item.key_ptr.*, .stdout_hash = item.value_ptr.stdout_hash, .duration_ns = item.value_ptr.duration_ns, .exit_code = item.value_ptr.exit_code };
            v.verified_tag = v.tag();
        }
        std.mem.sort(V, verdicts, {}, Order(V).less);
        const memos: []M = @alignCast(std.mem.bytesAsSlice(M, buf[mid..end]));
        var mi = ms.iterator();
        var pos: u32 = 0;
        for (memos) |*e| {
            const item = mi.next().?;
            const data = item.value_ptr.*;
            e.* = .{ .fn_transitive_digest = item.key_ptr[0..32].*, .input_args_hash = item.key_ptr[32..64].*, .output_offset = pos, .output_len = @intCast(data.len) };
            e.verified_tag = e.tag(data);
            @memcpy(buf[end + pos ..][0..data.len], data);
            pos += e.output_len;
        }
        std.mem.sort(M, memos, {}, Order(M).less);
        h.file_digest = seal(buf[0..32], buf[64..]);
        var name: [4096]u8 = undefined;
        const temp = try std.fmt.bufPrintSentinel(&name, "{s}.{d}.{d}", .{ std.mem.span(path), c.getpid(), now() }, 0);
        const fd = c.open(temp, .{ .ACCMODE = .WRONLY, .CREAT = true, .EXCL = true }, @as(c_uint, 0o600));
        if (fd < 0) return error.CreateFailed;
        errdefer _ = c.unlink(temp);
        {
            defer _ = c.close(fd);
            var rest: Str = buf;
            while (rest.len != 0) {
                const n = c.write(fd, rest.ptr, @min(rest.len, 1 << 30));
                if (n < 0 and c.errno(n) == .INTR) continue;
                if (n <= 0) return error.WriteFailed;
                rest = rest[@intCast(n)..];
            }
            if (c.fsync(fd) != 0) return error.SyncFailed;
        }
        if (c.rename(temp, path) != 0) return error.RenameFailed;
    }
};
pub const now = @import("platform.zig").now;
pub const SuiteReport = struct {
    total_tests: usize,
    executed_tests: usize,
    cache_hits: usize,
    impure_forced: usize,
    executed_ids: []FnId,
    elapsed_ns: u64,
    pub fn deinit(r: SuiteReport, a: A) void {
        a.free(r.executed_ids);
    }
};
pub const MemoEvalResult = struct { output: Str, cache_hit: bool };
pub const IncrementalExecEngine = struct {
    store: CacheStore,
    pub fn init(a: A) IncrementalExecEngine {
        return .{ .store = CacheStore.init(a) };
    }
    pub fn deinit(s: *IncrementalExecEngine) void {
        s.store.deinit();
    }
    pub fn runSuite(s: *IncrementalExecEngine, g: CallGraph, inputs: *const CapInputs, ids: []const FnId, ctx: anytype, execFn: anytype) !SuiteReport {
        const start = now();
        const a = s.store.a;
        var out_buf: [2048]TransitiveInfo = undefined;
        const all = if (g.nodes.len <= out_buf.len) out_buf[0..g.nodes.len] else try a.alloc(TransitiveInfo, g.nodes.len);
        defer if (g.nodes.len > out_buf.len) a.free(all);
        try computeAllDigestsInto(a, g, inputs, all);
        var ran: std.ArrayList(FnId) = .empty;
        defer ran.deinit(a);
        var forced: usize = 0;
        for (ids) |id| {
            if (id >= all.len) return error.InvalidFnId;
            const info = all[id];
            if (info.cacheable and s.store.lookupVerdict(info.digest) != null) continue;
            if (!info.cacheable) forced += 1;
            try ran.append(a, id);
            const v = try execFn(ctx, id);
            if (info.cacheable) try s.store.putVerdict(info.digest, v);
        }
        const list = try ran.toOwnedSlice(a);
        return .{ .total_tests = ids.len, .executed_tests = list.len, .cache_hits = ids.len - list.len, .impure_forced = forced, .executed_ids = list, .elapsed_ns = now() - start };
    }
    pub fn evalPureMemo(s: *IncrementalExecEngine, info: TransitiveInfo, args: Str, ctx: anytype, computeFn: anytype) !MemoEvalResult {
        if (!info.cacheable or info.transitive_caps.isImpure()) return .{ .output = try computeFn(ctx, args), .cache_hit = false };
        const k = hash(args);
        if (s.store.lookupMemo(info.digest, k)) |v| return .{ .output = v, .cache_hit = true };
        try s.store.putMemo(info.digest, k, try computeFn(ctx, args));
        return .{ .output = s.store.lookupMemo(info.digest, k).?, .cache_hit = false };
    }
};
