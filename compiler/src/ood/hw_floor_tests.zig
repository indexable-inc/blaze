const std = @import("std");
const builtin = @import("builtin");
pub const ldnp = @import("ldnp_branchless_sme2.zig");
pub const ptr32 = @import("ptr32_soa.zig");

const alloc = std.testing.allocator;
const expect = std.testing.expect;
const equal = std.testing.expectEqual;
const print = std.debug.print;

test "include both hardware modules" {
    std.testing.refAllDecls(ldnp);
    std.testing.refAllDecls(ptr32);
}

test "AArch64 instruction words" {
    const E = ldnp.Enc;
    try equal(0xAC7F8861, E.ldnpQ(1, 2, 3, -16));
    try equal(0xAD7F8861, E.ldpQ(1, 2, 3, -16));
    try equal(0xF9802041, E.prfmPldl1Strm(2, 64));
    try equal(0x4E010C41, E.dup16b(1, 2));
    try equal(0x6E238C41, E.cmeq16b(1, 2, 3));
    try equal(0x4EA31C41, E.orr16b(1, 2, 3));
    try equal(0x6E23A441, E.umaxp16b(1, 2, 3));
    try equal(0x9E660041, E.fmovXd(1, 2));
    try equal(0x9A838041, E.csel(1, 2, 3, 8));
    try equal(0x9A838441, E.csinc(1, 2, 3, 8));
    try equal(0x6E839441, E.udot4s(1, 2, 3));
    try equal(0xD503437F, E.smstart_sm);
    try equal(0x04BF5820, E.rdsvl_x0_1);
    try equal(0xD503427F, E.smstop_sm);
    try equal(0xD65F03C0, E.ret);
}

test "Apple Silicon hardware features" {
    const h = ldnp.probeHwFeatures();
    print("\nApple Silicon  L1D {d} B  L1I {d} B  line {d} B\n", .{
        h.l1d_bytes, h.l1i_bytes, h.cacheline_bytes,
    });
    print("SME {}  SME2 {}  SVL {d} B  DotProd {}  I8MM {}\n", .{
        h.feat_sme, h.feat_sme2, h.sme_svl_bytes, h.feat_dotprod, h.feat_i8mm,
    });
    try expect(h.cacheline_bytes >= 64);
    try expect(h.l1d_bytes >= 16384);
    if (h.feat_sme and h.feat_sme2) {
        try expect(h.sme_svl_bytes >= 64);
        try expect(std.math.isPowerOfTwo(h.sme_svl_bytes));
    }
}

test "MAP_JIT kernels on offset slices and chunk boundaries" {
    const s = try ldnp.KernelSuite.init();
    defer s.deinit();

    // Keep natural alignment for typed loads while crossing SIMD boundaries.
    var bytes: [4102]u8 align(64) = @splat(255);
    var other: [4103]u8 align(64) = undefined;
    var keys: [4101]u64 align(64) = undefined;
    var words: [4101]u32 align(64) = undefined;
    var output: [4102]u32 align(64) = undefined;
    var reference: [4100]u32 = undefined;
    const a = bytes[1..];
    const b = other[3..];
    const data = keys[1..];
    const src = words[1..];
    const dst = output[1..];
    for (data, src, b, 0..) |*key, *word, *byte, i| {
        key.* = 2 * i + 1;
        word.* = @truncate(i *% 0x9e3779b9);
        byte.* = @truncate(i);
    }

    for ([_]usize{ 0, 1, 15, 16, 31, 32, 63, 64, 65, 127, 128, 129, 4100 }) |n| {
        // A match just past the end must be ignored.
        for ([_]usize{ n, n / 2, n -| 1, 0 }) |pos| {
            a[pos] = 7;
            const index = ldnp.memchrScalar(a.ptr, 7, n);
            try equal(index, s.memchrLdnp(a.ptr, 7, n));
            try equal(index, s.memchrTemporal(a.ptr, 7, n));
            a[pos] = 255;
        }
        for ([_]u64{ 0, 1, n, 2 * n -| 1, 2 * n + 1 }) |key| {
            try equal(ldnp.bsearchBranchy(data.ptr, n, key), s.bsearchBranchless(data.ptr, n, key));
        }
        for ([_]u32{ 0, 0x7fffffff, 0xffffffff }) |threshold| {
            dst[n] = 0xdeadbeef;
            const count = ldnp.filterGtScalar(src.ptr, &reference, n, threshold);
            try equal(count, s.filterGtBranchless(src.ptr, dst.ptr, n, threshold));
            try std.testing.expectEqualSlices(u32, reference[0..count], dst[0..count]);
            try equal(0xdeadbeef, dst[n]);
        }
        try equal(ldnp.dotProdScalar(a.ptr, b.ptr, n), s.dotProdWide4Acc(a.ptr, b.ptr, n));
    }

    // Maximal products force a wide sum across the 256 KiB restart.
    const n = 300_000;
    const storage = try alloc.alloc(u8, n + 3);
    defer alloc.free(storage);
    @memset(storage, 255);
    try equal(@as(u64, n) * 255 * 255, s.dotProdWide4Acc(storage[1..].ptr, storage[3..].ptr, n));
}

test "32 MiB streaming and 64 KiB hot table after 16 MiB scan" {
    const s = try ldnp.KernelSuite.init();
    defer s.deinit();
    const r = try ldnp.benchmarkStreamingAndL1D(alloc, s);
    print("\n32 MiB scan (GB/s)    64 KiB reprobe after 16 MiB (ns/load)\n", .{});
    print("Hot baseline                       {d:.3}\n", .{r.hot_baseline_ns});
    print("LDNP Q              {d:.2}        {d:.3}\n", .{ r.ldnp_gb_s, r.reprobe_after_ldnp_ns });
    print("LDP Q + PLDL1STRM   {d:.2}        {d:.3}\n", .{ r.temporal_gb_s, r.reprobe_after_temporal_ns });
    print("Scalar              {d:.2}        {d:.3}\n", .{ r.scalar_gb_s, r.reprobe_after_scalar_ns });
}

extern "c" fn clock_gettime_nsec_np(clock: std.c.clockid_t) u64;

fn now() u64 {
    return clock_gettime_nsec_np(.UPTIME_RAW);
}

fn ratio(base: u64, optimized: u64) f64 {
    return @as(f64, @floatFromInt(base)) / @as(f64, @floatFromInt(optimized));
}

const million = 1_000_000;

const Timing = struct {
    optimized_ns: u64,
    baseline_ns: u64,
    speedup: f64,

    fn report(label: []const u8, start: u64, mid: u64, end: u64) Timing {
        const speedup = ratio(end - mid, mid - start);
        print("\n{s}  {d} vs {d} ns  {d:.3}x\n", .{
            label, mid - start, end - mid, speedup,
        });
        return .{
            .optimized_ns = mid - start,
            .baseline_ns = end - mid,
            .speedup = speedup,
        };
    }
};

// Retain every result so opposing index errors cannot cancel in a checksum.
fn measureSearch(s: ldnp.KernelSuite, rng: std.Random) !Timing {
    const data = try alloc.alloc(u64, million);
    defer alloc.free(data);
    const queries = try alloc.alloc(u64, million);
    defer alloc.free(queries);
    const actual = try alloc.alloc(usize, million);
    defer alloc.free(actual);
    const expected = try alloc.alloc(usize, million);
    defer alloc.free(expected);
    for (data, queries, 0..) |*item, *query, i| {
        item.* = 2 * i;
        query.* = rng.uintLessThan(u64, 2 * million);
    }
    @memset(actual, 0);
    @memset(expected, 0);
    const start = now();
    for (queries, actual) |q, *out| out.* = s.bsearchBranchless(data.ptr, data.len, q);
    const mid = now();
    for (queries, expected) |q, *out| out.* = ldnp.bsearchBranchy(data.ptr, data.len, q);
    const end = now();
    try std.testing.expectEqualSlices(usize, expected, actual);
    return Timing.report("1M lookups over 1M u64 (CSEL vs branchy)", start, mid, end);
}

test "CSEL binary search and predicated filter" {
    const s = try ldnp.KernelSuite.init();
    defer s.deinit();
    var prng = std.Random.DefaultPrng.init(43);
    const rng = prng.random();
    const bsearch = try measureSearch(s, rng);
    print("CSEL {d:.6} vs branchy {d:.6} ns/lookup\n", .{
        ratio(bsearch.optimized_ns, million), ratio(bsearch.baseline_ns, million),
    });

    const src = try alloc.alloc(u32, million);
    defer alloc.free(src);
    const actual = try alloc.alloc(u32, million);
    defer alloc.free(actual);
    const expected = try alloc.alloc(u32, million);
    defer alloc.free(expected);
    // Randomize low bits and shuffle a balanced set of predicate outcomes.
    const threshold = 0x7fffffff;
    for (src, 0..) |*word, i| {
        word.* = rng.int(u31);
        if (i < million / 2) word.* |= 0x80000000;
    }
    rng.shuffle(u32, src);
    @memset(actual, 0);
    @memset(expected, 0);
    const start = now();
    const count = s.filterGtBranchless(src.ptr, actual.ptr, src.len, threshold);
    const mid = now();
    const ref_count = ldnp.filterGtScalar(src.ptr, expected.ptr, src.len, threshold);
    const end = now();
    try equal(million / 2, count);
    try equal(ref_count, count);
    try std.testing.expectEqualSlices(u32, expected[0..count], actual[0..count]);
    _ = Timing.report("1M u32 filter at 50% (predicated vs scalar)", start, mid, end);
    if (builtin.mode == .fast) try expect(bsearch.speedup >= 1.3);
}

test "four-accumulator UDOT.4S on two 16 MiB vectors" {
    const s = try ldnp.KernelSuite.init();
    defer s.deinit();
    if (!s.has_dotprod) return error.SkipZigTest;
    const r = try ldnp.benchmarkWideDotProd(alloc, s);
    try expect(r.exact_match);
    print("\nUDOT.4S {d:.0} ns ({d:.2} GB/s)  scalar {d:.0} ns ({d:.2} GB/s)  {d:.2}x\n", .{
        r.udot_ns, r.udot_gb_s, r.scalar_ns, (32 * 1024 * 1024) / r.scalar_ns, r.speedup,
    });
}

test "SfiArena32 and PgoSoaTransposer on one million records" {
    try equal(4, @sizeOf(ptr32.Ptr32(ptr32.ColdRecord)));
    try equal(8, @sizeOf(ptr32.Slice32(u32)));
    try equal(64, @sizeOf(ptr32.FatRecord));
    try equal(48, @sizeOf(ptr32.ColdRecord));
    const r = try ptr32.benchmarkOneMillionRecords(alloc);
    try equal(million, r.count);
    try expect(r.agg_exact_match);
    try expect(r.chase_exact_match);
    try equal(8.0, r.bytes_reduction);
    print("\n1M records  transpose {d} ns  48 B cold records with 4 B links\n", .{r.transpose_ns});
    print("AoS (64 B)  {d} ns  {d:.2} GB/s  {d} B read\n", .{ r.aos_ns, r.aos_gb_s, r.aos_bytes_touched });
    print("SoA (8 B)   {d} ns  {d:.2} GB/s  {d} B read\n", .{ r.soa_ns, r.soa_gb_s, r.soa_bytes_touched });
    print("Aggregate {d:.2}x  bytes reduced {d:.1}x\n", .{ r.speedup, r.bytes_reduction });
    print("Pointer chase  native {d} ns  Ptr32 {d} ns  {d:.2}x\n", .{
        r.ptr_chase_aos_ns, r.ptr_chase_ptr32_ns, ratio(r.ptr_chase_aos_ns, r.ptr_chase_ptr32_ns),
    });
    if (builtin.mode == .fast) try expect(r.speedup >= 1.8);
}
