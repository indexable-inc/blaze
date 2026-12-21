const supported = @import("builtin").os.tag == .macos and @import("builtin").cpu.arch == .aarch64;
const std = @import("std");
const Allocator = std.mem.Allocator;
extern "c" fn pthread_jit_write_protect_np(enabled: c_int) void;
extern "c" fn sys_icache_invalidate(start: *anyopaque, len: usize) void;
extern "c" fn clock_gettime_nsec_np(clock: std.c.clockid_t) u64;
extern "c" fn sysctlbyname(name: [*:0]const u8, oldp: ?*anyopaque, oldlenp: *usize, newp: ?*const anyopaque, newlen: usize) c_int;

pub const Enc = struct {
    pub const smstart_sm: u32 = 0xD503437F;
    pub const rdsvl_x0_1: u32 = 0x04BF5820;
    pub const smstop_sm: u32 = 0xD503427F;
    pub const ret: u32 = 0xD65F03C0;
    fn regs(d: u5, n: u5, m: u5) u32 {
        return d | (@as(u32, n) << 5) | (@as(u32, m) << 16);
    }
    fn pair(t: u5, t2: u5, n: u5, b: i11) u32 {
        const k: u7 = @bitCast(@as(i7, @intCast(@divExact(b, 16))));
        return regs(t, n, 0) | (@as(u32, t2) << 10) | (@as(u32, k) << 15);
    }
    pub fn ldnpQ(rt: u5, rt2: u5, rn: u5, imm_bytes: i11) u32 {
        return 0xAC400000 | pair(rt, rt2, rn, imm_bytes);
    }
    pub fn ldpQ(rt: u5, rt2: u5, rn: u5, imm_bytes: i11) u32 {
        return 0xAD400000 | pair(rt, rt2, rn, imm_bytes);
    }
    pub fn prfmPldl1Strm(rn: u5, imm_bytes: u15) u32 {
        return 0xF9800001 | regs(0, rn, 0) | (@as(u32, @divExact(imm_bytes, 8)) << 10);
    }
    pub fn dup16b(d: u5, n: u5) u32 {
        return 0x4E010C00 | regs(d, n, 0);
    }
    pub fn cmeq16b(vd: u5, vn: u5, vm: u5) u32 {
        return 0x6E208C00 | regs(vd, vn, vm);
    }
    pub fn orr16b(vd: u5, vn: u5, vm: u5) u32 {
        return 0x4EA01C00 | regs(vd, vn, vm);
    }
    pub fn umaxp16b(vd: u5, vn: u5, vm: u5) u32 {
        return 0x6E20A400 | regs(vd, vn, vm);
    }
    pub fn fmovXd(d: u5, n: u5) u32 {
        return 0x9E660000 | regs(d, n, 0);
    }
    pub fn csel(rd: u5, rn: u5, rm: u5, cond: u4) u32 {
        return 0x9A800000 | regs(rd, rn, rm) | (@as(u32, cond) << 12);
    }
    pub fn csinc(rd: u5, rn: u5, rm: u5, cond: u4) u32 {
        return 0x9A800400 | regs(rd, rn, rm) | (@as(u32, cond) << 12);
    }
    pub fn udot4s(vd: u5, vn: u5, vm: u5) u32 {
        return 0x6E809400 | regs(vd, vn, vm);
    }
    fn branch(op: u32, delta: i19) u32 {
        return op | (@as(u32, @as(u19, @bitCast(delta))) << 5);
    }
    fn add(d: u5, n: u5, k: u12) u32 {
        return 0x91000000 | regs(d, n, 0) | (@as(u32, k) << 10);
    }
    fn bytePost(d: u5, n: u5) u32 {
        return 0x38401400 | regs(d, n, 0);
    }
};
const E = Enc;

pub const JitCode = struct {
    mem: []align(std.heap.page_size_min) u8,
    pub fn init(words: []const u32) !JitCode {
        if (!supported) return error.UnsupportedPlatform;
        const bytes = std.mem.sliceAsBytes(words);
        const mem = try std.posix.mmap(null, bytes.len, .{ .READ = true, .WRITE = true, .EXEC = true }, .{ .TYPE = .PRIVATE, .ANONYMOUS = true, .JIT = true }, -1, 0);
        pthread_jit_write_protect_np(0);
        @memcpy(mem, bytes);
        pthread_jit_write_protect_np(1);
        sys_icache_invalidate(mem.ptr, mem.len);
        return .{ .mem = mem };
    }
    pub fn deinit(self: JitCode) void {
        if (!supported) return;
        std.posix.munmap(self.mem);
    }
    pub fn fnPtr(self: JitCode, comptime F: type) F {
        return @ptrCast(self.mem.ptr);
    }
};

pub const HwFeatures = struct {
    feat_sme: bool,
    feat_sme2: bool,
    feat_dotprod: bool,
    feat_i8mm: bool,
    l1d_bytes: u64,
    l1i_bytes: u64,
    cacheline_bytes: u64,
    sme_svl_bytes: u64,
};
fn query(name: [*:0]const u8) u64 {
    if (!supported) return 0;
    var value: u64 = 0;
    var len: usize = 8;
    return if (sysctlbyname(name, &value, &len, null, 0) == 0) value else 0;
}
pub fn probeHwFeatures() HwFeatures {
    const arm = "hw.optional.arm.FEAT_";
    var hw = HwFeatures{
        .feat_sme = query(arm ++ "SME") == 1,
        .feat_sme2 = query(arm ++ "SME2") == 1,
        .feat_dotprod = query(arm ++ "DotProd") == 1,
        .feat_i8mm = query(arm ++ "I8MM") == 1,
        .l1d_bytes = query("hw.l1dcachesize"),
        .l1i_bytes = query("hw.l1icachesize"),
        .cacheline_bytes = query("hw.cachelinesize"),
        .sme_svl_bytes = 0,
    };
    if (hw.feat_sme and hw.feat_sme2) {
        const code = JitCode.init(&.{ E.smstart_sm, E.rdsvl_x0_1, E.smstop_sm, E.ret }) catch return hw;
        defer code.deinit();
        hw.sme_svl_bytes = code.fnPtr(*const fn () callconv(.c) u64)();
    }
    return hw;
}

// Branch displacements count words from the branch itself.
fn scan(comptime temporal: bool) [29]u32 {
    const load = if (temporal) E.ldpQ else E.ldnpQ;
    return .{
        0xaa0003e3, // save start in x3
        E.dup16b(4, 1),
        0xf101005f, // cmp x2,64
        E.branch(0x54000003, 17), // lo -> tail
        load(0, 1, 0, 0),
        load(2, 3, 0, 32),
        if (temporal) E.prfmPldl1Strm(0, 256) else 0xd503201f,
        E.cmeq16b(0, 0, 4),
        E.cmeq16b(1, 1, 4),
        E.cmeq16b(2, 2, 4),
        E.cmeq16b(3, 3, 4),
        E.orr16b(0, 0, 1),
        E.orr16b(2, 2, 3),
        E.orr16b(0, 0, 2),
        E.umaxp16b(0, 0, 0),
        E.fmovXd(4, 0),
        E.branch(0xb5000004, 4), // resolve first hit in address order
        E.add(0, 0, 64),         0xd1010042, 0x17ffffef, // sub x2,64; b -17
        E.branch(0xb4000002, 7),
        0x39400004, // ldrb w4,[x0]
        0x6b01009f,
        E.branch(0x54000000, 4),
        E.add(0, 0, 1),
        0xf1000442,
        E.branch(0x54000001, -5),
        0xcb030000,
        E.ret,
    };
}

// Keep the last candidate <= key. Both halves retain ceil(count/2) entries.
const search = [_]u32{
    0xaa1f03e3,               0xaa0103e4, // base=0, count=len
    E.branch(0xb4000001, 11),
    0xd341fc85, E.regs(6, 3, 5) | 0x8b000000, // half, mid
    0xf8667807,         0xeb0200ff, // ldr x7,[x0,x6,lsl 3]; cmp x7,x2
    E.csel(3, 6, 3, 9), 0xcb050084,
    0xf100049f,         E.branch(0x54000008, -7),
    0xf8637807,         0xeb0200ff,
    E.csel(0, 3, 1, 0), E.ret,
};

// Before each store out <= i < len. The discarded suffix is scratch.
const filter = [_]u32{
    0xaa1f03e4, E.branch(0xb4000002, 7),
    0xb8404405, 0x6b0300bf, // ldr w5,[x0],4; cmp w5,w3
    0xb8247825, E.csinc(4, 4, 4, 9),
    0xf1000442, E.branch(0x54000001, -5),
    0xaa0403e0, E.ret,
};

// Accumulate 4 independent UDOT.4S accumulators over 4096-iter (256 KiB) chunks
// before widening to u64 (max per lane = 4096 * 4 * 255^2 < 2^32, zero wrap).
const dot = [_]u32{
    0xd2800003, // mov x3, #0
    0xf101005f, // cmp x2, #64
    E.branch(0x54000003, 35), // b.lo tail
    0xd346fc44, // lsr x4, x2, #6
    0xd2820005, // mov x5, #4096
    0xeb05009f, // cmp x4, x5
    E.csel(4, 5, 4, 8), // csel x4, x5, x4, hi
    0xcb041842, // sub x2, x2, x4, lsl #6
    0x4f000400,          0x4f000401,           0x4f000402,            0x4f000403, // movi v0..v3.4s, #0
    E.ldnpQ(4, 5, 0, 0), E.ldnpQ(6, 7, 0, 32), E.ldnpQ(16, 17, 1, 0), E.ldnpQ(18, 19, 1, 32),
    E.udot4s(0, 4, 16),  E.udot4s(1, 5, 17),   E.udot4s(2, 6, 18),    E.udot4s(3, 7, 19),
    E.add(0, 0, 64),     E.add(1, 1, 64),
    0xf1000484, E.branch(0x54000001, -11), // subs x4,1; b.ne inner
    0x6eb03804,     0x6eb03825,     0x6eb03846,     0x6eb03867, // uaddlv d4..d7, v0..v3.4s
    E.fmovXd(4, 4), E.fmovXd(5, 5), E.fmovXd(6, 6), E.fmovXd(7, 7),
    0x8b050084, 0x8b0700c6, 0x8b040063, 0x8b060063, // reduce into x3
    0x17ffffdd, // b outer
    E.branch(0xb4000002, 6), // cbz x2, done
    E.bytePost(4, 0), E.bytePost(5, 1),         0x9ba50c83, // umaddl x3, w4, w5, x3
    0xf1000442,       E.branch(0x54000001, -4), 0xaa0303e0,
    E.ret,
};
const Scan = *const fn ([*]const u8, u8, usize) callconv(.c) usize;
pub const KernelSuite = struct {
    code: JitCode,
    memchrLdnp: Scan,
    memchrTemporal: Scan,
    bsearchBranchless: *const fn ([*]const u64, usize, u64) callconv(.c) usize,
    /// dst has capacity len, including when every element passes.
    filterGtBranchless: *const fn ([*]const u32, [*]u32, usize, u32) callconv(.c) usize,
    dotProdWide4Acc: *const fn ([*]const u8, [*]const u8, usize) callconv(.c) u64,
    has_dotprod: bool,
    pub fn init() !KernelSuite {
        if (!supported) return error.UnsupportedPlatform;
        const a = scan(false);
        const b = a ++ scan(true);
        const c = b ++ search;
        const d = c ++ filter;
        const has = probeHwFeatures().feat_dotprod;
        const code = try JitCode.init(if (has) &(d ++ dot) else &d);
        const p: [*]const u32 = @ptrCast(code.mem.ptr);
        return .{
            .code = code,
            .memchrLdnp = code.fnPtr(Scan),
            .memchrTemporal = @ptrCast(p + a.len),
            .bsearchBranchless = @ptrCast(p + b.len),
            .filterGtBranchless = @ptrCast(p + c.len),
            .has_dotprod = has,
            .dotProdWide4Acc = if (has) @ptrCast(p + d.len) else dotProdScalar,
        };
    }
    pub fn deinit(self: KernelSuite) void {
        self.code.deinit();
    }
};

pub fn memchrScalar(p: [*]const u8, k: u8, n: usize) callconv(.c) usize {
    for (p[0..n], 0..) |x, i| if (x == k) return i;
    return n;
}
pub fn bsearchBranchy(p: [*]const u64, n: usize, k: u64) callconv(.c) usize {
    var lo: usize = 0;
    var hi = n;
    while (lo < hi) {
        const mid = lo + (hi - lo) / 2;
        const v = p[mid];
        if (v == k) return mid;
        if (v < k) lo = mid + 1 else hi = mid;
    }
    return n;
}
pub fn filterGtScalar(p: [*]const u32, d: [*]u32, n: usize, k: u32) usize {
    var count: usize = 0;
    for (p[0..n]) |x| {
        if (x > k) {
            d[count] = x;
            count += 1;
        }
    }
    return count;
}
pub fn dotProdScalar(a: [*]const u8, b: [*]const u8, n: usize) callconv(.c) u64 {
    var sum: u64 = 0;
    for (a[0..n], b[0..n]) |x, y| sum +%= @as(u64, x) * y;
    return sum;
}
test "live kernels" {
    const s = try KernelSuite.init();
    defer s.deinit();
    var a = @as([193]u8, @splat(255));
    var b: [193]u8 = undefined;
    var keys: [193]u64 = undefined;
    var src: [193]u32 = undefined;
    var dst: [193]u32 = undefined;
    var ref: [193]u32 = undefined;
    for (0..193) |i| {
        b[i] = @intCast(i);
        keys[i] = i / 2 * 2;
        src[i] = @truncate(i *% 0x98765431);
    }
    for (0..194) |n| {
        try std.testing.expectEqual(dotProdScalar(&a, &b, n), s.dotProdWide4Acc(&a, &b, n));
        for (0..n + 1) |i| {
            if (i < n) a[i] = 33;
            inline for (.{ s.memchrLdnp, s.memchrTemporal }) |f| try std.testing.expectEqual(memchrScalar(&a, 33, n), f(&a, 33, n));
            if (i < n) a[i] = 255;
            const got = s.bsearchBranchless(&keys, n, i);
            const ref_idx = bsearchBranchy(&keys, n, i);
            if (ref_idx == n) {
                try std.testing.expectEqual(n, got);
            } else {
                try std.testing.expect(got < n and keys[got] == i);
            }
        }
        for ([_]u32{ 0, 0x80000000, 0xffffffff }) |k| {
            const m = filterGtScalar(&src, &ref, n, k);
            try std.testing.expectEqual(m, s.filterGtBranchless(&src, &dst, n, k));
            try std.testing.expectEqualSlices(u32, ref[0..m], dst[0..m]);
        }
    }
}

const mib = 1 << 20;
fn now() u64 {
    return clock_gettime_nsec_np(.UPTIME_RAW);
}
fn float(n: u64) f64 {
    return @floatFromInt(n);
}
pub const StreamBenchResult = struct {
    ldnp_gb_s: f64,
    temporal_gb_s: f64,
    scalar_gb_s: f64,
    hot_baseline_ns: f64,
    reprobe_after_ldnp_ns: f64,
    reprobe_after_temporal_ns: f64,
    reprobe_after_scalar_ns: f64,
};
// Mean ns per dependent load across one full lap of the 64 KiB hot table (no warm-lap dilution).
noinline fn chase(table: []const u64) f64 {
    var idx: u64 = 0;
    const start = now();
    for (0..table.len) |_| idx = table[idx];
    std.mem.doNotOptimizeAway(idx);
    return float(now() - start) / float(table.len);
}
const StreamSample = struct { rate: f64, reprobe: f64 };
fn measureScan(f: Scan, data: []const u8, table: []const u64) !StreamSample {
    // Warm up pages once, then take best of 3 raw 32 MiB scans.
    if (f(data.ptr, 255, data.len) != data.len) return error.UnexpectedMatch;
    var best_ns: u64 = std.math.maxInt(u64);
    for (0..3) |_| {
        const start = now();
        const end = f(data.ptr, 255, data.len);
        const elapsed = now() - start;
        if (end != data.len) return error.UnexpectedMatch;
        best_ns = @min(best_ns, elapsed);
    }
    // Warm the 64 KiB hot table into L1D, run a 16 MiB streaming scan, then immediately reprobe.
    var best_reprobe: f64 = 1e9;
    for (0..3) |_| {
        std.mem.doNotOptimizeAway(chase(table));
        std.mem.doNotOptimizeAway(chase(table));
        const half = f(data.ptr, 255, 16 * mib);
        const ns = chase(table);
        if (half != 16 * mib) return error.UnexpectedMatch;
        best_reprobe = @min(best_reprobe, ns);
    }
    return .{ .rate = float(data.len) / float(best_ns), .reprobe = best_reprobe };
}
pub fn benchmarkStreamingAndL1D(allocator: Allocator, suite: KernelSuite) !StreamBenchResult {
    if (!supported) return error.UnsupportedPlatform;
    const data = try allocator.alloc(u8, 32 * mib);
    defer allocator.free(data);
    @memset(data, 17);
    const table = try allocator.alloc(u64, 8192);
    defer allocator.free(table);
    var rng = std.Random.DefaultPrng.init(42);
    // Insert each new node after a uniformly chosen existing node.
    table[0] = 0;
    for (1..table.len) |i| {
        const j = rng.random().uintLessThan(usize, i);
        table[i] = table[j];
        table[j] = i;
    }
    std.mem.doNotOptimizeAway(chase(table));
    const hot = chase(table);
    const a = try measureScan(suite.memchrLdnp, data, table);
    const b = try measureScan(suite.memchrTemporal, data, table);
    const c = try measureScan(memchrScalar, data, table);
    return .{
        .ldnp_gb_s = a.rate,
        .temporal_gb_s = b.rate,
        .scalar_gb_s = c.rate,
        .hot_baseline_ns = hot,
        .reprobe_after_ldnp_ns = a.reprobe,
        .reprobe_after_temporal_ns = b.reprobe,
        .reprobe_after_scalar_ns = c.reprobe,
    };
}

pub const BsearchBenchResult = struct {
    branchless_ns: f64,
    branchy_ns: f64,
    speedup: f64,
    checksum_match: bool,
};
const Sample = struct { ns: f64, sum: u64 };
fn lookups(f: @TypeOf(&bsearchBranchy), data: []const u64, keys: []const u64) Sample {
    var sum: u64 = 0;
    const start = now();
    for (keys) |k| sum += f(data.ptr, data.len, k);
    std.mem.doNotOptimizeAway(sum);
    return .{ .ns = float(now() - start) / float(keys.len), .sum = sum };
}
/// Times are ns per lookup, with equal hit and miss probability.
pub fn benchmarkBranchlessBsearch(allocator: Allocator, suite: KernelSuite) !BsearchBenchResult {
    if (!supported) return error.UnsupportedPlatform;
    const data = try allocator.alloc(u64, 1_000_000);
    defer allocator.free(data);
    const keys = try allocator.alloc(u64, data.len);
    defer allocator.free(keys);
    var rng = std.Random.DefaultPrng.init(43);
    for (data, keys, 0..) |*x, *k, i| {
        x.* = 2 * i;
        k.* = rng.random().uintLessThan(u64, 2 * data.len);
    }
    const a = lookups(suite.bsearchBranchless, data, keys);
    const b = lookups(bsearchBranchy, data, keys);
    return .{ .branchless_ns = a.ns, .branchy_ns = b.ns, .speedup = b.ns / a.ns, .checksum_match = a.sum == b.sum };
}

pub const DotProdBenchResult = struct {
    udot_ns: f64,
    scalar_ns: f64,
    udot_gb_s: f64,
    speedup: f64,
    exact_match: bool,
};
/// Total ns per dot product. Bandwidth counts both input streams.
pub fn benchmarkWideDotProd(allocator: Allocator, suite: KernelSuite) !DotProdBenchResult {
    if (!supported) return error.UnsupportedPlatform;
    if (!suite.has_dotprod) return error.DotProdUnavailable;
    const a = try allocator.alloc(u8, 16 * mib);
    defer allocator.free(a);
    const b = try allocator.alloc(u8, a.len);
    defer allocator.free(b);
    var rng = std.Random.DefaultPrng.init(44);
    rng.random().bytes(a);
    rng.random().bytes(b);
    const start = now();
    const x = suite.dotProdWide4Acc(a.ptr, b.ptr, a.len);
    std.mem.doNotOptimizeAway(x);
    const mid = now();
    const y = dotProdScalar(a.ptr, b.ptr, a.len);
    std.mem.doNotOptimizeAway(y);
    const end = now();
    const fast = float(mid - start);
    const scalar = float(end - mid);
    return .{ .udot_ns = fast, .scalar_ns = scalar, .udot_gb_s = float(2 * a.len) / fast, .speedup = scalar / fast, .exact_match = x == y };
}

test "instruction words" {
    const eq = std.testing.expectEqual;
    try eq(0xac400400, E.ldnpQ(0, 1, 0, 0));
    try eq(0xac410c02, E.ldnpQ(2, 3, 0, 32));
    try eq(0xad400400, E.ldpQ(0, 1, 0, 0));
    try eq(0xad410c02, E.ldpQ(2, 3, 0, 32));
    try eq(0xf9808001, E.prfmPldl1Strm(0, 256));
    try eq(0x4e010c24, E.dup16b(4, 1));
    try eq(0x6e248c00, E.cmeq16b(0, 0, 4));
}
test "benchmark workloads" {
    const s = try KernelSuite.init();
    defer s.deinit();
    const alloc = std.testing.allocator;
    const stream = try benchmarkStreamingAndL1D(alloc, s);
    try std.testing.expect(stream.hot_baseline_ns > 0);
    try std.testing.expect((try benchmarkBranchlessBsearch(alloc, s)).checksum_match);
    if (s.has_dotprod) try std.testing.expect((try benchmarkWideDotProd(alloc, s)).exact_match);
}
