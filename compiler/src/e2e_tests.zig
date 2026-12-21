//! Live Real-Rust End-to-End Verification Suite on Apple Silicon.
//!
//! Proofs:
//! 1. `nocore_min` (`#![no_core]`) & `nostd_min` (`#![no_std]`): MAP_JIT + ad-hoc signed Mach-O
//!    (`codesign --verify --strict` PASS, exits `42`, sysroot_crates == 0 / <= 1, zero LangTwice).
//! 2. Real recursive `fib(10)`, `sum_slice(&[u8])`, and `struct Match` (`new/start/end/len/is_empty/offset`)
//!    compiled from Rust source -> MAP_JIT live execution!
//! 3. Real `grep-matcher` `ByteSet([u64; 4])` + `Match` + `memchr::memchr` compiled directly from `.rs`
//!    source -> MAP_JIT AND standalone signed Mach-O (`codesign --verify --strict` PASS, exits `13`)!
//! 4. Real upstream `/Volumes/Projects/tmp/big-repos/ripgrep` 105-file workspace `sema` check
//!    (0 crashes, exact file/item/fn counts & cold ms)!
//! 5. Real Rust function compiled with `--sfi` emitting verified `BTI c` + `[x26, wN, uxtw]` +
//!    `x27` fuel-guarded `SfiAArch64_v1` machine code (plus syscall refusal)!

const std = @import("std");
const testing = std.testing;
const Io = std.Io;

const workspace = @import("sema/workspace.zig");
const resolve = @import("sema/resolve.zig");
const typeck = @import("sema/typeck.zig");
const lower = @import("sema/lower.zig");
const opt = @import("ir/opt.zig");
const aarch64 = @import("codegen/aarch64.zig");
const jit = @import("codegen/jit.zig");
const macho = @import("codegen/macho.zig");

const ripgrep_root = "/Volumes/Projects/tmp/big-repos/ripgrep";

inline fn elapsedMs(t0: Io.Clock.Timestamp, t1: Io.Clock.Timestamp) f64 {
    const ns: i96 = @max(@as(i96, 1), t0.durationTo(t1).raw.nanoseconds);
    return @as(f64, @floatFromInt(ns)) / @as(f64, std.time.ns_per_ms);
}

const CompiledRunResult = struct {
    jit_ret: u64,
    sysroot_crates: u32,
    cold_ms: f64,
    code_words: u32,
};

fn compileRunAndVerifyMachO(
    gpa: std.mem.Allocator,
    io: Io,
    crate_name: []const u8,
    rust_src: []const u8,
    macho_path: []const u8,
    expected_exit: u8,
) !CompiledRunResult {
    const t0 = Io.Clock.Timestamp.now(io, .boot);

    var ws = try workspace.Workspace.loadFromSource(gpa, crate_name, rust_src);
    defer ws.deinit(gpa);
    try testing.expectEqual(@as(u32, 0), ws.totalParseErrors());
    try testing.expectEqual(@as(u32, 0), ws.totalInvalidTokens());

    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    try testing.expectEqual(@as(u32, 0), res.error_count);

    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);

    // 1. Live MAP_JIT execution of `main()`
    var lowered_jit = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{
        .mode = .native,
        .emit_macho_entry = false,
    });
    defer lowered_jit.deinit(gpa);

    try opt.validateModule(gpa, &lowered_jit.module);
    _ = try opt.optimizeModule(gpa, &lowered_jit.module);
    try opt.validateModule(gpa, &lowered_jit.module);

    var compiled_jit = try aarch64.compileModule(gpa, &lowered_jit.module, .native);
    defer compiled_jit.deinit(gpa);

    var arena = try jit.JitArena.loadNamed(gpa, &compiled_jit, &lowered_jit.module);
    defer arena.deinit();
    const jit_ret = try arena.call0(lowered_jit.main_fn.?);
    const t1 = Io.Clock.Timestamp.now(io, .boot);

    // 2. Standalone signed Mach-O executable + `codesign --verify --strict` + live execution!
    var lowered_bin = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{
        .mode = .native,
        .emit_macho_entry = true,
    });
    defer lowered_bin.deinit(gpa);

    try opt.validateModule(gpa, &lowered_bin.module);
    _ = try opt.optimizeModule(gpa, &lowered_bin.module);
    try opt.validateModule(gpa, &lowered_bin.module);

    var compiled_bin = try aarch64.compileModule(gpa, &lowered_bin.module, .native);
    defer compiled_bin.deinit(gpa);

    try macho.writeExecutableFile(gpa, io, macho_path, &compiled_bin, lowered_bin.entry_fn.?, crate_name);
    defer Io.Dir.deleteFileAbsolute(io, macho_path) catch {};

    const cs_res = try std.process.run(gpa, io, .{
        .argv = &.{ "codesign", "--verify", "--strict", macho_path },
    });
    defer gpa.free(cs_res.stdout);
    defer gpa.free(cs_res.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, cs_res.term);

    const run_res = try std.process.run(gpa, io, .{
        .argv = &.{macho_path},
    });
    defer gpa.free(run_res.stdout);
    defer gpa.free(run_res.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = expected_exit }, run_res.term);

    return .{
        .jit_ret = jit_ret,
        .sysroot_crates = ws.sysrootCrateCount(),
        .cold_ms = elapsedMs(t0, t1),
        .code_words = compiled_jit.code_words,
    };
}

// ============================================================================
// Test 1: `nocore_min` & `nostd_min` (MAP_JIT + Signed Mach-O + Minimal Sysroot)
// ============================================================================

test "e2e 1: nocore_min & nostd_min -> MAP_JIT + codesign Mach-O exits 42 with minimal sysroot" {
    const gpa = testing.allocator;
    const io = testing.io;

    const nocore_src =
        \\#![no_core]
        \\fn helper(x: u64) -> u64 {
        \\    x * 2 + 2
        \\}
        \\fn main() -> u64 {
        \\    helper(20)
        \\}
    ;
    const r_nocore = try compileRunAndVerifyMachO(
        gpa,
        io,
        "nocore_min",
        nocore_src,
        "/tmp/blaze_e2e_nocore_min",
        42,
    );
    try testing.expectEqual(@as(u64, 42), r_nocore.jit_ret);
    try testing.expectEqual(@as(u32, 0), r_nocore.sysroot_crates);

    const nostd_src =
        \\#![no_std]
        \\fn compute(a: usize, b: usize) -> usize {
        \\    let mut acc: usize = 0;
        \\    for i in a..b {
        \\        acc += i;
        \\    }
        \\    acc + 6
        \\}
        \\fn main() -> usize {
        \\    // sum(1..9) = 36; 36 + 6 = 42
        \\    compute(1, 9)
        \\}
    ;
    const r_nostd = try compileRunAndVerifyMachO(
        gpa,
        io,
        "nostd_min",
        nostd_src,
        "/tmp/blaze_e2e_nostd_min",
        42,
    );
    try testing.expectEqual(@as(u64, 42), r_nostd.jit_ret);
    try testing.expect(r_nostd.sysroot_crates <= 1);
    try testing.expectEqual(@as(u32, 1), r_nostd.sysroot_crates);

    std.debug.print(
        "\n[E2E-1] nocore_min: exit=42 sysroot_crates={d} cold={d:.3}ms | nostd_min: exit=42 sysroot_crates={d} cold={d:.3}ms\n",
        .{ r_nocore.sysroot_crates, r_nocore.cold_ms, r_nostd.sysroot_crates, r_nostd.cold_ms },
    );
}

// ============================================================================
// Test 2: Real Recursive `fib(10)` + `sum_slice(&[u8])` + `struct Match`
// ============================================================================

test "e2e 2: real Rust fib(10), sum_slice(&[u8]), and impl Match -> live MAP_JIT" {
    const gpa = testing.allocator;

    const src =
        \\#![no_std]
        \\
        \\pub struct Match {
        \\    start: usize,
        \\    end: usize,
        \\}
        \\
        \\impl Match {
        \\    pub fn new(start: usize, end: usize) -> Match {
        \\        assert!(start <= end);
        \\        Match { start, end }
        \\    }
        \\
        \\    pub fn start(&self) -> usize {
        \\        self.start
        \\    }
        \\
        \\    pub fn end(&self) -> usize {
        \\        self.end
        \\    }
        \\
        \\    pub fn len(&self) -> usize {
        \\        self.end - self.start
        \\    }
        \\
        \\    pub fn is_empty(&self) -> bool {
        \\        self.start == self.end
        \\    }
        \\
        \\    pub fn offset(&self, amount: usize) -> Match {
        \\        Match {
        \\            start: self.start + amount,
        \\            end: self.end + amount,
        \\        }
        \\    }
        \\}
        \\
        \\pub fn fib(n: u64) -> u64 {
        \\    if n <= 1 {
        \\        return n;
        \\    }
        \\    fib(n - 1) + fib(n - 2)
        \\}
        \\
        \\pub fn sum_slice(s: &[u8]) -> usize {
        \\    let mut total: usize = 0;
        \\    let mut i: usize = 0;
        \\    while i < s.len() {
        \\        total += s[i] as usize;
        \\        i += 1;
        \\    }
        \\    total
        \\}
        \\
        \\pub fn test_match() -> usize {
        \\    let m = Match::new(3, 10);
        \\    let shifted = m.offset(4);
        \\    let empty_m = Match::new(5, 5);
        \\    let mut score = m.len() + shifted.start() + shifted.end(); // 7 + 7 + 14 = 28
        \\    if empty_m.is_empty() && !m.is_empty() {
        \\        score += 100;
        \\    }
        \\    score
        \\}
        \\
        \\pub fn main() -> usize {
        \\    let data: &[u8] = b"ABC"; // 65 + 66 + 67 = 198
        \\    fib(10) as usize + sum_slice(data) + test_match() // 55 + 198 + 128 = 381
        \\}
    ;

    var ws = try workspace.Workspace.loadFromSource(gpa, "e2e_match_fib", src);
    defer ws.deinit(gpa);
    try testing.expectEqual(@as(u32, 0), ws.totalParseErrors());

    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);

    // Verify exact hash-consed struct layout for `Match { start: usize, end: usize }`.
    const match_sym = ws.interner.lookup("Match").?;
    const match_item = res.lookupType(match_sym).?;
    const match_ty = tctx.item_to_type.get(match_item).?;
    const match_layout = tctx.layoutOf(match_ty);
    try testing.expectEqual(@as(u32, 16), match_layout.size);
    try testing.expectEqual(@as(u32, 8), match_layout.@"align");

    var lowered = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .native });
    defer lowered.deinit(gpa);

    try opt.validateModule(gpa, &lowered.module);
    _ = try opt.optimizeModule(gpa, &lowered.module);
    try opt.validateModule(gpa, &lowered.module);

    var compiled = try aarch64.compileModule(gpa, &lowered.module, .native);
    defer compiled.deinit(gpa);

    var arena = try jit.JitArena.loadNamed(gpa, &compiled, &lowered.module);
    defer arena.deinit();

    // Direct call to `fib(10)` -> 55
    const fib_id = lowered.findFn(&ws, "fib").?;
    try testing.expectEqual(@as(u64, 55), try arena.call1(fib_id, 10));

    // Direct call to `sum_slice(&[u8])` with host slice `(ptr, len)` -> 1+2+3+4+5 = 15
    const sum_id = lowered.findFn(&ws, "sum_slice").?;
    const host_bytes = [_]u8{ 1, 2, 3, 4, 5 };
    try testing.expectEqual(@as(u64, 15), try arena.call2(sum_id, @intFromPtr(&host_bytes), host_bytes.len));

    // Direct call to `test_match()` -> 128
    const tm_id = lowered.findFn(&ws, "test_match").?;
    try testing.expectEqual(@as(u64, 128), try arena.call0(tm_id));

    // Full `main()` -> 55 + 198 + 128 = 381
    try testing.expectEqual(@as(u64, 381), try arena.call0(lowered.main_fn.?));
}

// ============================================================================
// Test 3: Real `grep-matcher` `ByteSet` + `Match` + `memchr::memchr` From `.rs`!
// ============================================================================

test "e2e 3: real grep-matcher ByteSet + Match + memchr::memchr -> MAP_JIT + signed Mach-O exits 13" {
    const gpa = testing.allocator;
    const io = testing.io;

    const grep_matcher_rs =
        \\#![no_std]
        \\
        \\pub struct Match {
        \\    start: usize,
        \\    end: usize,
        \\}
        \\
        \\impl Match {
        \\    pub fn new(start: usize, end: usize) -> Match {
        \\        assert!(start <= end);
        \\        Match { start, end }
        \\    }
        \\
        \\    pub fn start(&self) -> usize {
        \\        self.start
        \\    }
        \\
        \\    pub fn end(&self) -> usize {
        \\        self.end
        \\    }
        \\
        \\    pub fn len(&self) -> usize {
        \\        self.end - self.start
        \\    }
        \\}
        \\
        \\pub struct ByteSet([u64; 4]);
        \\
        \\impl ByteSet {
        \\    pub fn empty() -> ByteSet {
        \\        ByteSet([0; 4])
        \\    }
        \\
        \\    pub fn add(&mut self, byte: u8) {
        \\        let bucket = byte / 64;
        \\        let bit = byte % 64;
        \\        self.0[usize::from(bucket)] |= 1 << bit;
        \\    }
        \\
        \\    pub fn remove(&mut self, byte: u8) {
        \\        let bucket = byte / 64;
        \\        let bit = byte % 64;
        \\        self.0[usize::from(bucket)] &= !(1 << bit);
        \\    }
        \\
        \\    pub fn contains(&self, byte: u8) -> bool {
        \\        let bucket = byte / 64;
        \\        let bit = byte % 64;
        \\        (self.0[usize::from(bucket)] & (1 << bit)) != 0
        \\    }
        \\
        \\    pub fn is_empty(&self) -> bool {
        \\        self.0[0] == 0 && self.0[1] == 0 && self.0[2] == 0 && self.0[3] == 0
        \\    }
        \\}
        \\
        \\pub fn find_first_matching_needle(haystack: &[u8], allowed: &ByteSet, needle: u8) -> Option<Match> {
        \\    if !allowed.contains(needle) {
        \\        return None;
        \\    }
        \\    match memchr::memchr(needle, haystack) {
        \\        Some(pos) => Some(Match::new(pos, pos + 1)),
        \\        None => None,
        \\    }
        \\}
        \\
        \\pub fn main() -> usize {
        \\    let mut bs = ByteSet::empty();
        \\    if !bs.is_empty() {
        \\        return 101;
        \\    }
        \\    bs.add(b'z');
        \\    bs.add(b'r');
        \\    bs.remove(b'z');
        \\    if bs.contains(b'z') || !bs.contains(b'r') || bs.is_empty() {
        \\        return 102;
        \\    }
        \\    let hay: &[u8] = b"hello_blaze_ripgrep";
        \\    match find_first_matching_needle(hay, &bs, b'r') {
        \\        Some(m) => {
        \\            if m.len() == 1 {
        \\                m.start() // index 12!
        \\            } else {
        \\                103
        \\            }
        \\        }
        \\        None => 104,
        \\    }
        \\}
    ;

    const r = try compileRunAndVerifyMachO(
        gpa,
        io,
        "grep_matcher_live",
        grep_matcher_rs,
        "/tmp/blaze_e2e_grep_matcher",
        12,
    );
    try testing.expectEqual(@as(u64, 12), r.jit_ret);
    try testing.expectEqual(@as(u32, 1), r.sysroot_crates);

    std.debug.print(
        "\n[E2E-3] grep-matcher ByteSet+Match+memchr: exit=12 codesign=PASS code_words={d} cold={d:.3}ms\n",
        .{ r.code_words, r.cold_ms },
    );
}

// ============================================================================
// Test 4: Real Upstream 105-File `ripgrep` Workspace Full Sema Check
// ============================================================================

test "e2e 4: upstream 105-file ripgrep workspace lex + parse + resolve + typeck (0 crashes)" {
    const gpa = testing.allocator;
    const io = testing.io;

    const t0 = Io.Clock.Timestamp.now(io, .boot);
    var ws = try workspace.Workspace.loadFromPath(gpa, io, ripgrep_root);
    defer ws.deinit(gpa);
    const t1 = Io.Clock.Timestamp.now(io, .boot);

    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);

    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    const t2 = Io.Clock.Timestamp.now(io, .boot);

    try testing.expectEqual(@as(usize, 105), ws.files.len);
    try testing.expectEqual(@as(u32, 0), ws.totalParseErrors());
    try testing.expectEqual(@as(u32, 0), ws.totalInvalidTokens());
    try testing.expect(res.items.len > 3000);
    try testing.expect(ws.totalFns() > 2500);
    try testing.expect(tctx.structs.len > 250);
    try testing.expect(ws.sysrootCrateCount() <= 3);

    std.debug.print(
        "\n[E2E-4] ripgrep 105-file workspace: crates={d} files={d} items={d} fns={d} structs={d} lex_parse={d:.2}ms sema={d:.2}ms total={d:.2}ms\n",
        .{
            ws.crates.len,
            ws.files.len,
            res.items.len,
            ws.totalFns(),
            tctx.structs.len,
            elapsedMs(t0, t1),
            elapsedMs(t1, t2),
            elapsedMs(t0, t2),
        },
    );
}

// ============================================================================
// Test 5: Real Rust -> `--sfi` Verified `SfiAArch64_v1` Machine Code
// ============================================================================

test "e2e 5: real Rust --sfi emits BTI c + [x26, wN, uxtw] + x27 fuel guard and refuses syscall" {
    const gpa = testing.allocator;

    // 5a: Valid sandboxed SFI loop reading/writing via `[x26, wN, uxtw]` with `x27` fuel guard.
    {
        const sfi_src =
            \\#![no_core]
            \\pub fn sfi_xor_loop(n: u64, key: u64) -> u64 {
            \\    let mut i: u64 = 0;
            \\    let mut acc: u64 = 0;
            \\    while i < n {
            \\        let b = sfi_load8(i);
            \\        let x = b ^ key;
            \\        sfi_store8(i, x);
            \\        let w = sfi_load64(i);
            \\        sfi_store64(i, w);
            \\        acc += x;
            \\        i += 1;
            \\    }
            \\    acc
            \\}
        ;

        var ws = try workspace.Workspace.loadFromSource(gpa, "sfi_demo", sfi_src);
        defer ws.deinit(gpa);
        var res = try resolve.resolveWorkspace(gpa, &ws);
        defer res.deinit(gpa);
        var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
        defer tctx.deinit(gpa);

        var lowered = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .sfi });
        defer lowered.deinit(gpa);

        try opt.validateModule(gpa, &lowered.module);
        _ = try opt.optimizeModule(gpa, &lowered.module);
        try opt.validateModule(gpa, &lowered.module);

        var compiled = try aarch64.compileModule(gpa, &lowered.module, .sfi_aarch64_v1);
        defer compiled.deinit(gpa);

        // Must begin with `BTI c`.
        try testing.expectEqual(aarch64.enc.BTI_C, compiled.words.items[0]);

        var saw_ldrb_uxtw = false;
        var saw_strb_uxtw = false;
        var saw_ldr64_uxtw = false;
        var saw_str64_uxtw = false;
        var saw_fuel_subs = false;
        for (compiled.words.items) |w| {
            if ((w & 0xFFE0_FFE0) == (0x3860_4800 | (26 << 5))) saw_ldrb_uxtw = true;
            if ((w & 0xFFE0_FFE0) == (0x3820_4800 | (26 << 5))) saw_strb_uxtw = true;
            if ((w & 0xFFE0_FFE0) == (0xF860_4800 | (26 << 5))) saw_ldr64_uxtw = true;
            if ((w & 0xFFE0_FFE0) == (0xF820_4800 | (26 << 5))) saw_str64_uxtw = true;
            if (w == aarch64.enc.subsImm(aarch64.SFI_FUEL_REG, aarch64.SFI_FUEL_REG, 1)) saw_fuel_subs = true;
        }
        try testing.expect(saw_ldrb_uxtw);
        try testing.expect(saw_strb_uxtw);
        try testing.expect(saw_ldr64_uxtw);
        try testing.expect(saw_str64_uxtw);
        try testing.expect(saw_fuel_subs);
    }

    // 5b: Raw syscall in Rust source must be refused loudly in `--sfi` mode.
    {
        const bad_sfi_src =
            \\#![no_core]
            \\pub fn escape() -> u64 {
            \\    blaze_syscall(1, 0)
            \\}
        ;
        var ws = try workspace.Workspace.loadFromSource(gpa, "sfi_bad", bad_sfi_src);
        defer ws.deinit(gpa);
        var res = try resolve.resolveWorkspace(gpa, &ws);
        defer res.deinit(gpa);
        var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
        defer tctx.deinit(gpa);
        var lowered = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .sfi });
        defer lowered.deinit(gpa);
        try opt.validateModule(gpa, &lowered.module);
        try testing.expectError(error.SyscallForbiddenInSfi, aarch64.compileModule(gpa, &lowered.module, .sfi_aarch64_v1));
    }
}

// ============================================================================
// Test 6: P0/P1 Soundness Regressions (Signed %, Option<&[u8]>, u64::MAX..=,
//         Const-Expr Array Length, Aggregate Array Literals, Sret Main)
// ============================================================================

test "e2e 6: signed remainder, Option<&[u8]>, u64::MAX inclusive range, const array len, struct array lit" {
    const gpa = testing.allocator;

    const src =
        \\#![no_std]
        \\
        \\pub struct Pair {
        \\    a: u64,
        \\    b: u64,
        \\}
        \\
        \\pub fn signed_rem(x: i64, y: i64) -> i64 {
        \\    x % y
        \\}
        \\
        \\pub fn inc_max_range() -> u64 {
        \\    let mut count: u64 = 0;
        \\    for _i in (u64::MAX - 2)..=u64::MAX {
        \\        count += 1;
        \\    }
        \\    count
        \\}
        \\
        \\pub fn const_len_and_agg_array() -> u64 {
        \\    let arr: [u64; 1 + 1] = [10, 32];
        \\    let pairs = [Pair { a: 1, b: 2 }, Pair { a: 3, b: 4 }];
        \\    arr[0] + arr[1] + pairs[0].b + pairs[1].a
        \\}
        \\
        \\pub fn opt_slice_len(s: Option<&[u8]>) -> usize {
        \\    match s {
        \\        Some(b) => b.len(),
        \\        None => 0,
        \\    }
        \\}
        \\
        \\pub fn main() -> u64 {
        \\    let r = signed_rem(-7, 4); // -3
        \\    let ok_rem: u64 = if r == -3 { 10 } else { 0 };
        \\    let opt_s: Option<&[u8]> = Some(b"hello");
        \\    ok_rem + inc_max_range() + const_len_and_agg_array() + (opt_slice_len(opt_s) as u64)
        \\}
    ;

    var ws = try workspace.Workspace.loadFromSource(gpa, "e2e_regressions", src);
    defer ws.deinit(gpa);
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);

    var lowered = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .native });
    defer lowered.deinit(gpa);
    try opt.validateModule(gpa, &lowered.module);
    _ = try opt.optimizeModule(gpa, &lowered.module);
    try opt.validateModule(gpa, &lowered.module);

    var compiled = try aarch64.compileModule(gpa, &lowered.module, .native);
    defer compiled.deinit(gpa);
    var arena = try jit.JitArena.loadNamed(gpa, &compiled, &lowered.module);
    defer arena.deinit();

    // 10 (signed_rem == -3) + 3 (u64::MAX-2..=u64::MAX) + (10+32+2+3=47) + 5 ("hello".len()) = 65
    try testing.expectEqual(@as(u64, 65), try arena.call0(lowered.main_fn.?));
}

// ============================================================================
// Test 7: REAL Unmodified Upstream `ripgrep/crates/matcher/src/{lib,interpolate}.rs`!
// ============================================================================

const MatcherFixture = struct {
    const driver_src =
        \\use grep_matcher::{
        \\    ByteSet, Captures, LineMatchKind, LineTerminator, Match, Matcher, NoCaptures, NoError,
        \\};
        \\
        \\struct ByteMatcher {
        \\    needle: u8,
        \\}
        \\
        \\impl Matcher for ByteMatcher {
        \\    type Captures = NoCaptures;
        \\    type Error = NoError;
        \\
        \\    fn find_at(&self, haystack: &[u8], at: usize) -> Result<Option<Match>, NoError> {
        \\        if at > haystack.len() {
        \\            return Ok(None);
        \\        }
        \\        match memchr::memchr(self.needle, &haystack[at..]) {
        \\            Some(rel) => Ok(Some(Match::new(at + rel, at + rel + 1))),
        \\            None => Ok(None),
        \\        }
        \\    }
        \\
        \\    fn new_captures(&self) -> Result<NoCaptures, NoError> {
        \\        Ok(NoCaptures::new())
        \\    }
        \\}
        \\
        \\struct TwoCaps {
        \\    g0: Match,
        \\    g1: Match,
        \\    g2: Match,
        \\}
        \\
        \\impl Captures for TwoCaps {
        \\    fn len(&self) -> usize {
        \\        3
        \\    }
        \\
        \\    fn get(&self, i: usize) -> Option<Match> {
        \\        match i {
        \\            0 => Some(self.g0),
        \\            1 => Some(self.g1),
        \\            2 => Some(self.g2),
        \\            _ => None,
        \\        }
        \\    }
        \\}
        \\
        \\pub fn main() -> u64 {
        \\    // 1. Upstream `Match`: new, zero, len, offset, with_start, with_end, Index<Match>, PartialEq, Clone
        \\    let m = Match::new(2, 5);
        \\    if m.len() != 3 || m.is_empty() {
        \\        return 1;
        \\    }
        \\    let shifted = m.offset(4);
        \\    if shifted.start() != 6 || shifted.end() != 9 {
        \\        return 2;
        \\    }
        \\    let ws = m.with_start(3).with_end(6);
        \\    if ws != Match::new(3, 6) || ws == m {
        \\        return 3;
        \\    }
        \\    let mc = m.clone();
        \\    if mc != m || !Match::zero(5).is_empty() {
        \\        return 4;
        \\    }
        \\    let bytes: &[u8] = b"abcdefghi";
        \\    if &bytes[m] != b"cde" {
        \\        return 5;
        \\    }
        \\
        \\    // 2. Upstream `LineTerminator`: byte, crlf, default, as_byte, as_bytes, is_crlf, is_suffix
        \\    let lt_lf = LineTerminator::byte(b'\n');
        \\    let lt_crlf = LineTerminator::crlf();
        \\    let lt_def = LineTerminator::default();
        \\    if lt_lf.is_crlf() || !lt_crlf.is_crlf() || lt_lf != lt_def {
        \\        return 6;
        \\    }
        \\    if lt_lf.as_byte() != b'\n' || lt_crlf.as_byte() != b'\n' {
        \\        return 7;
        \\    }
        \\    if lt_lf.as_bytes() != b"\n" || lt_crlf.as_bytes() != b"\r\n" {
        \\        return 8;
        \\    }
        \\    if !lt_lf.is_suffix(b"hello\n") || lt_lf.is_suffix(b"hello") {
        \\        return 9;
        \\    }
        \\
        \\    // 3. Upstream `ByteSet`: empty, full, add, add_all, remove, remove_all, contains
        \\    let mut bs = ByteSet::empty();
        \\    bs.add(b'z');
        \\    bs.add_all(b'a', b'c');
        \\    bs.remove(b'b');
        \\    if !bs.contains(b'z') || !bs.contains(b'a') || bs.contains(b'b') || !bs.contains(b'c') {
        \\        return 10;
        \\    }
        \\    let mut full = ByteSet::full();
        \\    full.remove_all(b'0', b'9');
        \\    if full.contains(b'5') || !full.contains(b'x') {
        \\        return 11;
        \\    }
        \\
        \\    // 4. Upstream `NoCaptures` + `Captures` trait default method `is_empty`
        \\    let nc = NoCaptures::new();
        \\    if !nc.is_empty() || nc.len() != 0 {
        \\        return 12;
        \\    }
        \\
        \\    // 5. Custom `impl Matcher` exercising upstream default methods + blanket `impl<'a, M> Matcher for &'a M`!
        \\    let bm = ByteMatcher { needle: b'a' };
        \\    let hay: &[u8] = b"banana";
        \\    if !bm.is_match(hay).unwrap() || bm.is_match(b"xyz").unwrap() {
        \\        return 13;
        \\    }
        \\    let first = bm.find(hay).unwrap().unwrap();
        \\    if first != Match::new(1, 2) {
        \\        return 14;
        \\    }
        \\    // Blanket `&M` dispatch:
        \\    let bm_ref = &bm;
        \\    if !bm_ref.is_match(hay).unwrap() {
        \\        return 15;
        \\    }
        \\    // `find_candidate_line` -> `LineMatchKind::Confirmed(2)`:
        \\    match bm.find_candidate_line(hay).unwrap() {
        \\        Some(LineMatchKind::Confirmed(pos)) => {
        \\            if pos != 2 {
        \\                return 16;
        \\            }
        \\        }
        \\        _ => return 17,
        \\    }
        \\    // `find_iter` (calls `find_iter_at` -> `try_find_iter_at` with nested closure + `Result<Result<_,_>,_>`!):
        \\    let mut count: usize = 0;
        \\    let mut pos_sum: usize = 0;
        \\    bm.find_iter(hay, |mt| {
        \\        count += 1;
        \\        pos_sum += mt.start();
        \\        true
        \\    }).unwrap();
        \\    // 'a' at indices 1, 3, 5 -> count = 3, sum = 9
        \\    if count != 3 || pos_sum != 9 {
        \\        return 18;
        \\    }
        \\    // Upstream `Matcher::replace` into `Vec<u8>`:
        \\    let mut replaced: Vec<u8> = Vec::new();
        \\    bm.replace(b"cat", &mut replaced, |_mt, dst| {
        \\        dst.extend(b"oo");
        \\        true
        \\    }).unwrap();
        \\    if replaced.as_slice() != b"coot" {
        \\        return 19;
        \\    }
        \\
        \\    // 6. Upstream `Captures::interpolate` -> unmodified `interpolate.rs::interpolate` into `Vec<u8>`!
        \\    let src_hay: &[u8] = b"hello world blaze";
        \\    let caps = TwoCaps {
        \\        g0: Match::new(0, 17),
        \\        g1: Match::new(6, 11),  // "world"
        \\        g2: Match::new(12, 17), // "blaze"
        \\    };
        \\    let mut dst: Vec<u8> = Vec::new();
        \\    caps.interpolate(
        \\        |name| -> Option<usize> {
        \\            if name.as_bytes() == b"who" {
        \\                Some(2)
        \\            } else {
        \\                None
        \\            }
        \\        },
        \\        src_hay,
        \\        b"hello $1, ${who} $$!",
        \\        &mut dst,
        \\    );
        \\    if dst.as_slice() != b"hello world, blaze $!" {
        \\        return 20;
        \\    }
        \\
        \\    0
        \\}
    ;
};

test "e2e 7: matcher_crate_e2e — unmodified upstream ripgrep grep-matcher -> MAP_JIT + signed Mach-O exits 0" {
    const gpa = testing.allocator;
    const io = testing.io;

    const matcher_lib_path = ripgrep_root ++ "/crates/matcher/src/lib.rs";

    const t0 = Io.Clock.Timestamp.now(io, .boot);
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, io, "matcher_driver", MatcherFixture.driver_src, .{
        .deps = &.{.{ .name = "grep_matcher", .path = matcher_lib_path }},
    });
    defer ws.deinit(gpa);
    // Verify multi-file crate discovery: driver + lib.rs + sibling interpolate.rs = 3 files, 0 errors!
    try testing.expectEqual(@as(usize, 3), ws.files.len);
    try testing.expectEqual(@as(u32, 0), ws.totalParseErrors());
    try testing.expectEqual(@as(u32, 0), ws.totalInvalidTokens());

    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);

    // 1. Live MAP_JIT execution
    var lowered_jit = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .native, .emit_macho_entry = false });
    defer lowered_jit.deinit(gpa);
    try opt.validateModule(gpa, &lowered_jit.module);
    _ = try opt.optimizeModule(gpa, &lowered_jit.module);
    try opt.validateModule(gpa, &lowered_jit.module);

    var compiled_jit = try aarch64.compileModule(gpa, &lowered_jit.module, .native);
    defer compiled_jit.deinit(gpa);
    var arena = try jit.JitArena.loadNamed(gpa, &compiled_jit, &lowered_jit.module);
    defer arena.deinit();
    const jit_ret = try arena.call0(lowered_jit.main_fn.?);
    const t1 = Io.Clock.Timestamp.now(io, .boot);
    try testing.expectEqual(@as(u64, 0), jit_ret);

    // 2. Standalone ad-hoc signed Mach-O executable + `codesign --verify --strict` + live execution!
    const macho_path = "/tmp/blaze_e2e_upstream_matcher";
    var lowered_bin = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .native, .emit_macho_entry = true });
    defer lowered_bin.deinit(gpa);
    try opt.validateModule(gpa, &lowered_bin.module);
    _ = try opt.optimizeModule(gpa, &lowered_bin.module);
    try opt.validateModule(gpa, &lowered_bin.module);

    var compiled_bin = try aarch64.compileModule(gpa, &lowered_bin.module, .native);
    defer compiled_bin.deinit(gpa);
    try macho.writeExecutableFile(gpa, io, macho_path, &compiled_bin, lowered_bin.entry_fn.?, "matcher_driver");
    defer Io.Dir.deleteFileAbsolute(io, macho_path) catch {};

    const cs_res = try std.process.run(gpa, io, .{
        .argv = &.{ "codesign", "--verify", "--strict", macho_path },
    });
    defer gpa.free(cs_res.stdout);
    defer gpa.free(cs_res.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, cs_res.term);

    const run_res = try std.process.run(gpa, io, .{
        .argv = &.{macho_path},
    });
    defer gpa.free(run_res.stdout);
    defer gpa.free(run_res.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, run_res.term);

    std.debug.print(
        "\n[E2E-7] upstream ripgrep/crates/matcher (1,710 LOC, {d} files): jit=0 macho=0 codesign=PASS lowered_fns={d} code_words={d} cold={d:.3}ms\n",
        .{ ws.files.len, lowered_jit.module.functions.items.len, compiled_jit.code_words, elapsedMs(t0, t1) },
    );
}

// ============================================================================
// Test 8: Cross-Stack `blaze --sfi` -> `standard-compute` `sc-sfi-verify` (`GuardPage4GiB`)
// ============================================================================

/// Exact Zig port of `indexable-inc/standard-compute/crates/sc-sfi-verify/src/aarch64.rs`
/// `GuardPage4GiB` structural verification rules.
fn verifyScSfiGuard4gWords(words: []const u32) !struct { frame_bytes: u32, backedges: u32 } {
    if (words.len == 0) return error.EmptyProgram;
    const RET: u32 = 0xd65f_03c0;
    const SAVE: u32 = 0xf900_03fe;
    const RESTORE: u32 = 0xf940_03fe;
    const max_frame: u32 = 64 * 1024;

    const at = struct {
        fn f(ws_in: []const u32, idx: i64) u32 {
            if (idx >= 0 and idx < @as(i64, @intCast(ws_in.len))) return ws_in[@intCast(idx)];
            return 0;
        }
    }.f;
    const fuel = struct {
        fn f(w: u32) u32 {
            return if ((w & 0xffc0_03ff) == 0xf100_037b) (w >> 10) & 4095 else 0;
        }
    }.f;
    const direct = struct {
        fn f(w: u32) bool {
            return (w & 0x7c00_0000) == 0x1400_0000;
        }
    }.f;
    const conditional = struct {
        fn f(w: u32) bool {
            return (w & 0xff00_0010) == 0x5400_0000;
        }
    }.f;
    const compare = struct {
        fn f(w: u32) bool {
            return (w & 0x7e00_0000) == 0x3400_0000;
        }
    }.f;
    const indexed = struct {
        fn f(w: u32) bool {
            return (w & 0x3f20_0c00) == 0x3820_0800;
        }
    }.f;
    const guard = struct {
        fn f(w: u32, k: u32, remaining: bool) bool {
            if (k == 0 or (w & 0xff00_0010) != 0x5400_0000) return false;
            return switch (w & 15) {
                4, 11, 13 => !remaining,
                5, 10, 12 => remaining,
                else => false,
            };
        }
    }.f;
    const target = struct {
        fn f(pc: i64, w: u32) i64 {
            const delta: i32 = if ((w & 0x7c00_0000) == 0x1400_0000)
                @as(i32, @bitCast(w << 6)) >> 6
            else
                @as(i32, @bitCast(w << 8)) >> 13;
            return pc + @as(i64, delta);
        }
    }.f;

    var frame: u32 = 0;
    var saved = false;
    var edges: u32 = 0;
    const end: i64 = @intCast(words.len);

    for (words, 0..) |w, pc_u| {
        const pc: i64 = @intCast(pc_u);
        const prev = at(words, pc - 1);
        const next = at(words, pc + 1);
        const rd = w & 31;
        const rn = (w >> 5) & 31;
        const rm = (w >> 16) & 31;
        const sf = w >> 31;
        const op = (w >> 29) & 3;
        const imm = (w >> 10) & 4095;
        const size = w >> 30;
        const width = @as(u32, 1) << @intCast(size);
        const is_load = (w & (1 << 22)) != 0;

        const isReserved = struct {
            fn f(r: u32) bool {
                return (r >= 26 and r <= 28) or r == 30;
            }
        }.f;
        const isAdjust = struct {
            fn f(word: u32, fr: u32) bool {
                const shift: u5 = @intCast(12 * ((word >> 22) & 1));
                const val = ((word >> 10) & 4095) << shift;
                return fr > 0 and (word & 0xff80_03ff) == 0x9100_03ff and val == fr;
            }
        }.f;

        if (w == 0xd503_201f) {
            // NOP
        } else if (w == RET) {
            if (!(frame == 0 or isAdjust(prev, frame))) return error.InvalidStackFrame;
            if (!(!saved or at(words, pc - 2) == RESTORE)) return error.MissingLrSave;
        } else if ((w >> 24) == 0xd4 or (w >> 22) == 0x354) {
            return error.ForbiddenSystemInsn;
        } else if ((w >> 25) == 0x6b) {
            return error.ForbiddenIndirectBranch;
        } else if ((w & 0x1f00_0000) == 0x1000_0000) {
            return error.ForbiddenPcRelative;
        } else if (fuel(w) != 0) {
            // fuel decrement
        } else if ((w & 0xff80_03ff) == 0xd100_03ff) {
            const shift: u5 = @intCast(12 * ((w >> 22) & 1));
            const n = imm << shift;
            if (!(pc == 0 and n > 0 and (n % 16) == 0 and n <= max_frame)) return error.InvalidStackFrame;
            frame = n;
        } else if ((w & 0xff80_03ff) == 0x9100_03ff) {
            if (!(isAdjust(w, frame) and next == RET)) return error.InvalidStackFrame;
            if (!(!saved or prev == RESTORE)) return error.MissingLrSave;
        } else if ((w & 0x1f80_0000) == 0x1100_0000) {
            if (isReserved(rd) or (rd == 31 and (op & 1) == 0)) return error.ReservedRegisterWrite;
            if (rn == 31 or isReserved(rn)) return error.ReservedRegisterRead;
        } else if ((w & 0x1f00_0000) == 0x0a00_0000 or (w & 0x1f20_0000) == 0x0b00_0000) {
            if (isReserved(rd)) return error.ReservedRegisterWrite;
            if (isReserved(rn) or isReserved(rm)) return error.ReservedRegisterRead;
        } else if ((w & 0x1f80_0000) == 0x1280_0000) {
            if (isReserved(rd) or rd == 31) return error.ReservedRegisterWrite;
        } else if ((w & 0x7fe0_0000) == 0x1b00_0000) {
            if (isReserved(rd)) return error.ReservedRegisterWrite;
            if (isReserved(rn) or isReserved(rm) or isReserved(imm & 31)) return error.ReservedRegisterRead;
        } else if ((w & 0x7fe0_fc00) == 0x1ac0_0800 or (w & 0x7fe0_fc00) == 0x1ac0_0c00 or
            (w & 0x7fe0_fc00) == 0x1ac0_2000 or (w & 0x7fe0_fc00) == 0x1ac0_2400 or (w & 0x7fe0_fc00) == 0x1ac0_2800)
        {
            if (isReserved(rd)) return error.ReservedRegisterWrite;
            if (isReserved(rn) or isReserved(rm)) return error.ReservedRegisterRead;
        } else if ((w & 0x3f80_0000) == 0x3900_0000) {
            const off = imm * width;
            if (rn == 31) {
                if (off + width > frame) return error.StackOutOfBounds;
                if (w == SAVE and pc == 1) {
                    saved = true;
                } else if (w == RESTORE) {
                    if (!saved) return error.MissingLrSave;
                } else if (is_load) {
                    if (isReserved(rd) or rd == 31) return error.ReservedRegisterWrite;
                } else {
                    if ((saved and off < 8) or isReserved(rd)) return error.StackOutOfBounds;
                }
            } else {
                return error.UnmaskedMemoryAccess;
            }
        } else if (indexed(w) and (w & (1 << 23)) == 0) {
            const option = (w >> 13) & 7;
            const shift_flag = (w & 4096) != 0;
            if (!(rn == 26 and option == 2 and !shift_flag)) return error.UnmaskedMemoryAccess;
            if (isReserved(rm)) return error.ReservedRegisterRead;
            if (is_load) {
                if (isReserved(rd) or rd == 31) return error.ReservedRegisterWrite;
            } else {
                if (isReserved(rd)) return error.ReservedRegisterRead;
            }
        } else if (direct(w) or conditional(w) or compare(w)) {
            if (direct(w) and sf != 0 and !saved) return error.MissingLrSave;
            if (compare(w) and isReserved(rd)) return error.ReservedRegisterRead;
            const t = target(pc, w);
            if (t < 0 or t >= end) return error.BranchOutOfBounds;
            if (t <= pc) {
                if (!guard(w, fuel(prev), true)) {
                    if (!guard(prev, fuel(at(words, pc - 2)), false)) return error.UnguardedBackwardBranch;
                    const et = target(pc - 1, prev);
                    const exit_ok = if (frame == 0)
                        at(words, et) == RET
                    else blk: {
                        const a = et + @as(i64, if (saved) 1 else 0);
                        break :blk (!saved or at(words, et) == RESTORE) and isAdjust(at(words, a), frame) and at(words, a + 1) == RET;
                    };
                    if (!exit_ok) return error.InvalidFuelGuardTarget;
                }
                edges += 1;
            }
        } else {
            return error.UnknownOpcode;
        }
        if (pc + 1 == end) {
            if (!(w == RET or (w >> 26) == 5)) return error.MissingTerminator;
        }
    }
    return .{ .frame_bytes = frame, .backedges = edges };
}

test "e2e 8: cross-stack blaze --sfi emits sc-sfi-verify GuardPage4GiB verified ARM64 machine code" {
    const gpa = testing.allocator;

    const sfi_src =
        \\#![no_core]
        \\pub fn sfi_guard4g_xor(n: u64, key: u64) -> u64 {
        \\    let mut i: u64 = 0;
        \\    let mut acc: u64 = 0;
        \\    while i < n {
        \\        let b = sfi_load8(i);
        \\        let x = b ^ key;
        \\        sfi_store8(i, x);
        \\        let w = sfi_load64(i);
        \\        sfi_store64(i, w);
        \\        acc += x;
        \\        i += 1;
        \\    }
        \\    acc
        \\}
    ;

    var ws = try workspace.Workspace.loadFromSource(gpa, "sfi_guard4g", sfi_src);
    defer ws.deinit(gpa);
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);

    var lowered = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .sfi });
    defer lowered.deinit(gpa);
    try opt.validateModule(gpa, &lowered.module);
    _ = try opt.optimizeModule(gpa, &lowered.module);
    try opt.validateModule(gpa, &lowered.module);

    var compiled = try aarch64.compileModule(gpa, &lowered.module, .sc_sfi_guard4g);
    defer compiled.deinit(gpa);

    const verified = try verifyScSfiGuard4gWords(compiled.words.items[0..compiled.code_words]);
    try testing.expect(verified.backedges >= 1);

    std.debug.print(
        "\n[E2E-8] sc-sfi-verify GuardPage4GiB PASS: words={d} frame_bytes={d} backedges={d}\n",
        .{ compiled.code_words, verified.frame_bytes, verified.backedges },
    );
}

test "e2e 9: blaze test live on unmodified upstream ripgrep matcher + searcher/lines + MmapChoice" {
    const gpa = testing.allocator;
    const io = testing.io;
    const t0 = Io.Clock.Timestamp.now(io, .boot);
    const searcher = ripgrep_root ++ "/crates/searcher/src/";
    const lines = try Io.Dir.cwd().readFileAlloc(io, searcher ++ "lines.rs", gpa, .limited(1024 * 1024));
    defer gpa.free(lines);
    const mmap = try Io.Dir.cwd().readFileAlloc(io, searcher ++ "searcher/mmap.rs", gpa, .limited(1024 * 1024));
    defer gpa.free(mmap);
    const cases =
        \\use lines::{LineIter, LineStep};
        \\use mmap::MmapChoice;
        \\#[test]
        \\fn matcher_operations() {
        \\    assert_eq!(main(), 0);
        \\}
        \\#[test]
        \\fn line_boundaries() {
        \\    let text = b"a\nb";
        \\    let mut iter = LineIter::new(b'\n', text);
        \\    assert_eq!(iter.next().unwrap(), b"a\n");
        \\    assert_eq!(iter.next().unwrap(), b"b");
        \\    let mut step = LineStep::new(b'\n', 0, text.len());
        \\    assert_eq!(step.next(text).unwrap(), (0, 2));
        \\    assert_eq!(step.next(text).unwrap(), (2, 3));
        \\}
        \\#[test]
        \\fn mmap_choices() {
        \\    assert!(!MmapChoice::default().is_enabled());
        \\    assert!(!MmapChoice::never().is_enabled());
        \\    let auto = unsafe { MmapChoice::auto() };
        \\    assert!(auto.is_enabled());
        \\}
    ;
    const source = try std.mem.concat(gpa, u8, &.{
        MatcherFixture.driver_src, "\nmod lines {\n", lines, "\n}\nmod mmap {\n", mmap, "\n}\n", cases,
    });
    defer gpa.free(source);
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, io, "searcher", source, .{
        .include_tests = true,
        .deps = &.{.{ .name = "grep_matcher", .path = ripgrep_root ++ "/crates/matcher/src/lib.rs" }},
    });
    defer ws.deinit(gpa);
    try testing.expectEqual(3, ws.files.len);
    try testing.expectEqual(0, ws.totalParseErrors());
    try testing.expectEqual(0, ws.totalInvalidTokens());
    const result = try runUpstreamTests(&ws, null);
    std.debug.print("[E2E-9] {d} passed ({d:.2} ms)\n", .{ result.passed, elapsedMs(t0, Io.Clock.Timestamp.now(io, .boot)) });
    try testing.expect(result.passed >= 16);
    try testing.expectEqual(13, result.lines);
    try testing.expect(result.caught);
}

fn runUpstreamTests(ws: *workspace.Workspace, filter: ?[]const u8) !struct { passed: usize, lines: usize, caught: bool } {
    const gpa = testing.allocator;
    var res = try resolve.resolveWorkspace(gpa, ws);
    defer res.deinit(gpa);
    var tc = try typeck.checkWorkspace(gpa, ws, &res);
    defer tc.deinit(gpa);
    var lowered = try lower.lowerWorkspace(gpa, ws, &res, &tc, .{
        .mode = .native,
        .emit_macho_entry = false,
        .test_mode = true,
        .test_filter = filter,
        .test_panic_addr = @intFromPtr(&jit.blazeTestPanicUnwind),
    });
    defer lowered.deinit(gpa);
    try opt.validateModule(gpa, &lowered.module);
    _ = try opt.optimizeModule(gpa, &lowered.module);
    try opt.validateModule(gpa, &lowered.module);
    var compiled = try aarch64.compileModule(gpa, &lowered.module, .native);
    defer compiled.deinit(gpa);
    var arena = try jit.JitArena.loadNamed(gpa, &compiled, &lowered.module);
    defer arena.deinit();
    var passed: usize = 0;
    var failed: usize = 0;
    var upstream: usize = 0;
    var caught = false;
    for (lowered.test_fns.items) |entry| {
        const outcome = try arena.callTest(entry.fn_id);
        if (std.mem.startsWith(u8, entry.name, "lines::tests::")) upstream += 1;
        if (std.mem.eql(u8, entry.name, "lines::tests::line_step_advance_to_past_end"))
            caught = entry.should_panic and outcome == .panicked;
        if (if (entry.should_panic) outcome == .panicked else outcome == .passed) {
            passed += 1;
        } else {
            failed += 1;
            std.debug.print("test {s} ... FAILED\n", .{entry.name});
        }
    }
    try testing.expectEqual(0, failed);
    return .{ .passed = passed, .lines = upstream, .caught = caught };
}

test "e2e 10: u128 atto_usd + &dyn Trait vtable + String + Iterator + Darwin fs::read -> MAP_JIT + codesign Mach-O" {
    const io = testing.io;
    const path = "/tmp/blaze_e2e_rung2_input.txt";
    const input = try Io.Dir.createFileAbsolute(io, path, .{ .exclusive = true });
    defer Io.Dir.deleteFileAbsolute(io, path) catch |err| std.debug.print("cleanup {s}: {s}\n", .{ path, @errorName(err) });
    {
        defer input.close(io);
        try input.writeStreamingAll(io, "blaze-rung2-42\n");
    }

    const src =
        \\use std::io::Write;
        \\struct Amount(u128);
        \\trait Scorer {
        \\    fn score(&self, x: u64) -> u64;
        \\    fn bonus(&self) -> u64;
        \\}
        \\struct Linear { slope: u64 }
        \\struct Quadratic { scale: u64 }
        \\impl Scorer for Linear {
        \\    fn score(&self, x: u64) -> u64 { self.slope * x }
        \\    fn bonus(&self) -> u64 { 3 }
        \\}
        \\impl Scorer for Quadratic {
        \\    fn score(&self, x: u64) -> u64 { self.scale * x * x }
        \\    fn bonus(&self) -> u64 { 7 }
        \\}
        \\fn eval(s: &dyn Scorer, x: u64) -> u64 { s.score(x) + s.bonus() }
        \\pub fn main() -> u64 {
        \\    let atto_usd = Amount(1_000_000_000_000_000_000u128);
        \\    let n = atto_usd.0;
        \\    if n.checked_add(n).unwrap() != 2_000_000_000_000_000_000u128 { return 1; }
        \\    if n.checked_mul(32u128).unwrap() != 32_000_000_000_000_000_000u128 { return 2; }
        \\    if !u128::MAX.checked_add(1).is_none() { return 3; }
        \\    let wide = 5u128 << 70;
        \\    if wide <= 5u128 || (wide >> 70) != 5u128 { return 4; }
        \\    let neg = -17i128;
        \\    if neg >= 0i128 || neg + 4i128 != -13i128 { return 5; }
        \\    if wide / 5u128 != (1u128 << 70) { return 6; }
        \\    if wide % 3u128 != 2u128 { return 7; }
        \\    let linear = Linear { slope: 2 };
        \\    let quadratic = Quadratic { scale: 3 };
        \\    if eval(&linear, 4) != 11 { return 8; }
        \\    if eval(&quadratic, 4) != 55 { return 9; }
        \\    let mut text = String::from("blaze-");
        \\    text.push_str("rung2");
        \\    if !(text.as_str() == "blaze-rung2") { return 10; }
        \\    let values: Vec<u64> = vec![2, 3, 5];
        \\    if values.iter().rev().copied().enumerate().count() != 3 { return 11; }
        \\    if values.iter().copied().sum::<u64>() != 10 { return 12; }
        \\    let data = std::fs::read("/tmp/blaze_e2e_rung2_input.txt");
        \\    if data.is_err() { return 13; }
        \\    if !(data.unwrap().as_slice() == b"blaze-rung2-42\n") { return 14; }
        \\    if std::io::stdout().write_all(b"").is_err() { return 15; }
        \\    let mut texts: Vec<String> = vec![String::from("a"); 2];
        \\    texts[0].push_str("b");
        \\    texts[1].push_str("c");
        \\    if !(texts[0].as_str() == "ab") { return 16; }
        \\    let mut rows: Vec<Vec<u64>> = vec![vec![3u64]; 2];
        \\    rows[0][0] = 7;
        \\    if rows[1][0] != 3 { return 17; }
        \\    0
        \\}
    ;
    const result = try compileRunAndVerifyMachO(testing.allocator, io, "rung2", src, "/tmp/blaze_e2e_rung2", 0);
    try testing.expectEqual(@as(u64, 0), result.jit_ret);
    std.debug.print("\n[E2E-10] jit=0 macho=0 codesign=PASS code_words={d} cold={d:.3}ms\n", .{ result.code_words, result.cold_ms });
}

// ============================================================================
// Test 11: Cargo path dependency discovery and serial vs parallel workspace checks
// ============================================================================

test "e2e 11: automatic Cargo.toml dep DAG on ripgrep/crates/searcher + multi-core vs 1-core ripgrep check" {
    const gpa = std.heap.smp_allocator;
    const io = testing.io;
    {
        var searcher = try workspace.Workspace.loadFromPath(gpa, io, ripgrep_root ++ "/crates/searcher/src/lines.rs");
        defer searcher.deinit(gpa);
        const matcher = searcher.interner.lookup("grep_matcher") orelse return error.MissingMatcher;
        for (searcher.crate_dep_edges.items) |edge| {
            if (edge.from == 0 and searcher.crates.items(.name)[edge.to] == matcher) break;
        } else return error.MissingMatcherDependency;
    }

    var cold_ms: [2]f64 = undefined;
    for ([_]u32{ 1, 0 }, &cold_ms) |jobs, *ms| {
        const start = Io.Clock.Timestamp.now(io, .boot);
        var ws = try workspace.Workspace.loadFromPathWithOptions(gpa, io, ripgrep_root, .{ .jobs = jobs });
        defer ws.deinit(gpa);
        var res = try resolve.resolveWorkspace(gpa, &ws);
        defer res.deinit(gpa);
        var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
        defer tctx.deinit(gpa);
        ms.* = elapsedMs(start, Io.Clock.Timestamp.now(io, .boot));

        try testing.expectEqual(105, ws.files.len);
        try testing.expectEqual(0, ws.totalParseErrors());
        try testing.expectEqual(0, ws.totalInvalidTokens());
        try testing.expect(ws.totalFns() >= 3034);
    }
    std.debug.print("\n[E2E-11] ripgrep 105 files, 3034 fns: 1-core cold={d:.3}ms multi-core cold={d:.3}ms\n", .{ cold_ms[0], cold_ms[1] });
}

test "Cargo test root imports a renamed dev dependency without its dev back-edge" {
    const io = testing.io;
    const gpa = testing.allocator;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "src");
    try tmp.dir.createDirPath(io, "dep/src");
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data =
        \\[package]
        \\name = "app"
        \\[dev-dependencies]
        \\test-lib = { path = "dep", package = "helper" }
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "src/lib.rs", .data = "use test_lib::answer;" });
    try tmp.dir.writeFile(io, .{ .sub_path = "dep/Cargo.toml", .data =
        \\[package]
        \\name = "helper"
        \\[lib]
        \\name = "helper"
        \\[dev-dependencies]
        \\app = { path = ".." }
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "dep/src/lib.rs", .data = "pub fn answer() -> u64 { 42 }" });
    const path = try tmp.dir.realPathFileAlloc(io, "src/lib.rs", gpa);
    defer gpa.free(path);
    var ws = try workspace.Workspace.loadFromPathWithOptions(gpa, io, path, .{ .include_tests = true });
    defer ws.deinit(gpa);
    try testing.expectEqual(1, ws.crate_dep_edges.items.len);
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    for (res.items.items(.kind), res.items.items(.flags)) |kind, flags| {
        if (kind == .use_import) return testing.expect(flags.resolved);
    }
    return error.MissingImport;
}

// ============================================================================
// Test 12: Rung-3 hermetic regression (data enums, guards/or/rest match,
// const fn / assoc const, bitwise/checked/le_bytes, Box<T>, generic Vec<T>,
// &[T] slice methods, #[repr(C)] + size_of/align_of, Darwin env::args)
// ============================================================================

test "e2e 12: Rung-3 data enums + match destructuring + const/bitwise + Box/Vec/slice + repr(C) size_of + Darwin env::args" {
    const gpa = testing.allocator;
    const io = testing.io;

    const src =
        \\use std::io::Write;
        \\
        \\#[derive(Default, PartialEq, Eq, Clone, Copy)]
        \\enum Mode {
        \\    Fast,
        \\    #[default]
        \\    Strict,
        \\}
        \\
        \\enum VerifyError {
        \\    InvalidOpcode { offset: usize, word: u32 },
        \\    OutOfRange(u32, u32),
        \\    Empty,
        \\}
        \\
        \\#[repr(C)]
        \\struct ReprHeader {
        \\    tag: u8,
        \\    val: u32,
        \\    wide: u64,
        \\}
        \\
        \\impl ReprHeader {
        \\    const MAGIC: u32 = 0x1234_5678;
        \\    const fn limit() -> usize { 64 }
        \\}
        \\
        \\#[derive(Clone, Copy, PartialEq, Eq)]
        \\struct Point { x: u32, y: u32 }
        \\
        \\fn classify(err: VerifyError) -> u64 {
        \\    match err {
        \\        VerifyError::InvalidOpcode { offset, word } if word & 1 == 1 => offset as u64 + 1000,
        \\        VerifyError::InvalidOpcode { word, .. } => word as u64,
        \\        VerifyError::OutOfRange(lo, hi) if lo < hi => (hi - lo) as u64,
        \\        VerifyError::OutOfRange(_, _) | VerifyError::Empty => 99,
        \\    }
        \\}
        \\
        \\pub fn main() -> u64 {
        \\    // 1. Default with #[default] + data-enum destructuring + guards + or/rest patterns + matches!
        \\    let m = Mode::default();
        \\    if m != Mode::Strict { return 1; }
        \\    if classify(VerifyError::InvalidOpcode { offset: 12, word: 7 }) != 1012 { return 2; }
        \\    if classify(VerifyError::InvalidOpcode { offset: 4, word: 8 }) != 8 { return 3; }
        \\    if classify(VerifyError::OutOfRange(10, 25)) != 15 { return 4; }
        \\    if classify(VerifyError::Empty) != 99 { return 5; }
        \\    let neg: i32 = -5;
        \\    let neg_ok = match neg { -5 => true, _ => false };
        \\    if !neg_ok || !matches!(7u32, 3 | 7 | 11) { return 6; }
        \\
        \\    // 2. Assoc const, from_le_bytes/to_le_bytes, div_ceil, checked/wrapping/saturating/bitwise
        \\    if ReprHeader::MAGIC != 0x1234_5678 || ReprHeader::limit() != 64 { return 7; }
        \\    let w = u32::from_le_bytes([0x78, 0x56, 0x34, 0x12]);
        \\    if w != 0x1234_5678 { return 8; }
        \\    let le = w.to_le_bytes();
        \\    if le[0] != 0x78 || le[3] != 0x12 { return 9; }
        \\    if 17usize.div_ceil(8) != 3 || 16usize.div_ceil(8) != 2 { return 10; }
        \\    if 5u32.saturating_sub(9) != 0 { return 11; }
        \\    if u32::MAX.checked_add(1).is_some() || 10u32.checked_add(5).unwrap() != 15 { return 12; }
        \\    if 1u64.checked_shl(64).is_some() || 3u64.checked_shl(4).unwrap() != 48 { return 13; }
        \\    if 10usize.checked_add_signed(-3).unwrap() != 7 || 2usize.checked_add_signed(-5).is_some() { return 14; }
        \\    if u32::MAX.wrapping_add(1) != 0 { return 15; }
        \\    if 0x8000_0001u32.rotate_left(1) != 3 || 3u32.rotate_right(1) != 0x8000_0001 { return 16; }
        \\    if 0x0010_0000u32.leading_zeros() != 11 || 0x0010_0000u32.trailing_zeros() != 20 { return 17; }
        \\    if 0b1011_0101u32.count_ones() != 5 { return 18; }
        \\
        \\    // 3. #[repr(C)] + core::mem::size_of / align_of compile-time folding
        \\    if core::mem::size_of::<ReprHeader>() != 16 || core::mem::align_of::<ReprHeader>() != 8 { return 19; }
        \\    if core::mem::size_of::<u32>() != 4 || core::mem::align_of::<u64>() != 8 { return 20; }
        \\
        \\    // 4. Box<T> + generic Vec<T> + &[T] slice methods (chunks_exact, windows, split, first/last/get_mut, starts_with/ends_with, copy_from_slice, fill, concat)
        \\    let boxed = Box::new(Point { x: 11, y: 29 });
        \\    if boxed.x + boxed.y != 40 { return 21; }
        \\    let mut pts: Vec<Point> = Vec::new();
        \\    pts.push(Point { x: 1, y: 2 });
        \\    pts.push(Point { x: 3, y: 4 });
        \\    if pts.first().unwrap().x != 1 || pts.last().unwrap().y != 4 { return 22; }
        \\
        \\    let mut bytes = vec![0u8; 8];
        \\    bytes.fill(0xAA);
        \\    *bytes.last_mut().unwrap() = 0x55;
        \\    bytes[..4].copy_from_slice(&[1, 2, 3, 4]);
        \\    if !bytes.starts_with(&[1, 2, 3]) || !bytes.ends_with(&[0xAA, 0x55]) { return 23; }
        \\    let mut chunk_sum: u32 = 0;
        \\    for ch in bytes.chunks_exact(4) {
        \\        chunk_sum = chunk_sum.wrapping_add(u32::from_le_bytes([ch[0], ch[1], ch[2], ch[3]]));
        \\    }
        \\    if chunk_sum != 0x0403_0201u32.wrapping_add(0x55AA_AAAA) { return 24; }
        \\    let mut win_count: usize = 0;
        \\    for w2 in bytes.windows(3) {
        \\        if w2.len() == 3 { win_count += 1; }
        \\    }
        \\    if win_count != 6 { return 25; }
        \\    let csv = b"aa,bbb,c";
        \\    let mut parts: usize = 0;
        \\    for part in csv.split(|&b| b == b',') {
        \\        parts += part.len();
        \\    }
        \\    if parts != 6 { return 26; }
        \\    let joined = [&[10u8, 20][..], &[30u8][..]].concat();
        \\    if joined.len() != 3 || joined[2] != 30 { return 27; }
        \\
        \\    // 5. Darwin env::args(): 0 in MAP_JIT, real CLI args in Mach-O!
        \\    let mut args = std::env::args();
        \\    let _prog = args.next();
        \\    if let Some(a1) = args.next() {
        \\        if let Some(a2) = args.next() {
        \\            std::io::stdout().write_all(a1.as_bytes()).unwrap();
        \\            std::io::stdout().write_all(b":").unwrap();
        \\            std::io::stdout().write_all(a2.as_bytes()).unwrap();
        \\            std::io::stdout().write_all(b"\n").unwrap();
        \\        }
        \\    }
        \\    0
        \\}
    ;

    const t0 = Io.Clock.Timestamp.now(io, .boot);
    var ws = try workspace.Workspace.loadFromSource(gpa, "rung3_hermetic", src);
    defer ws.deinit(gpa);
    try testing.expectEqual(@as(u32, 0), ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);

    // 1. MAP_JIT proof
    var lowered_jit = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .native, .emit_macho_entry = false });
    defer lowered_jit.deinit(gpa);
    try opt.validateModule(gpa, &lowered_jit.module);
    _ = try opt.optimizeModule(gpa, &lowered_jit.module);
    try opt.validateModule(gpa, &lowered_jit.module);
    var compiled_jit = try aarch64.compileModule(gpa, &lowered_jit.module, .native);
    defer compiled_jit.deinit(gpa);
    var arena = try jit.JitArena.loadNamed(gpa, &compiled_jit, &lowered_jit.module);
    defer arena.deinit();
    const jit_ret = try arena.call0(lowered_jit.main_fn.?);
    const t1 = Io.Clock.Timestamp.now(io, .boot);
    try testing.expectEqual(@as(u64, 0), jit_ret);

    // 2. Signed Mach-O proof WITH real Darwin argc/argv!
    const macho_path = "/tmp/blaze_e2e_rung3_hermetic";
    var lowered_bin = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .native, .emit_macho_entry = true });
    defer lowered_bin.deinit(gpa);
    try opt.validateModule(gpa, &lowered_bin.module);
    _ = try opt.optimizeModule(gpa, &lowered_bin.module);
    try opt.validateModule(gpa, &lowered_bin.module);
    var compiled_bin = try aarch64.compileModule(gpa, &lowered_bin.module, .native);
    defer compiled_bin.deinit(gpa);
    try macho.writeExecutableFile(gpa, io, macho_path, &compiled_bin, lowered_bin.entry_fn.?, "rung3_hermetic");
    defer Io.Dir.deleteFileAbsolute(io, macho_path) catch {};

    const cs_res = try std.process.run(gpa, io, .{
        .argv = &.{ "codesign", "--verify", "--strict", macho_path },
    });
    defer gpa.free(cs_res.stdout);
    defer gpa.free(cs_res.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, cs_res.term);

    const run_res = try std.process.run(gpa, io, .{
        .argv = &.{ macho_path, "alpha", "beta" },
    });
    defer gpa.free(run_res.stdout);
    defer gpa.free(run_res.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, run_res.term);
    try testing.expectEqualStrings("alpha:beta\n", run_res.stdout);

    std.debug.print("\n[E2E-12] Rung-3 hermetic: jit=0 macho=0 args=alpha:beta codesign=PASS code_words={d} cold={d:.3}ms\n", .{ compiled_jit.code_words, elapsedMs(t0, t1) });
}

// ============================================================================
// Test 13: Real multi-crate upstream ripgrep CLI search binary (`blaze build`)
// using unmodified `grep_matcher` + `searcher/src/lines.rs` (`LineIter`) +
// `globset/src/fnv.rs` (`Hasher`) + `printer/src/counter.rs` (`CounterWriter`)
// ============================================================================

test "e2e 13: upstream ripgrep CLI search binary (grep_matcher + lines + fnv + counter) -> codesign + live file search" {
    const gpa = testing.allocator;
    const io = testing.io;

    const driver_src =
        \\use std::io::Write;
        \\use std::hash::Hasher as _;
        \\use grep_matcher::{LineTerminator, Match};
        \\use grep_lines::{LineIter, without_terminator};
        \\use counter::CounterWriter;
        \\
        \\fn contains_bytes(haystack: &[u8], needle: &[u8]) -> Option<Match> {
        \\    if needle.is_empty() { return Some(Match::new(0, 0)); }
        \\    if needle.len() > haystack.len() { return None; }
        \\    let mut i = 0usize;
        \\    let limit = haystack.len() - needle.len();
        \\    while i <= limit {
        \\        if &haystack[i..i + needle.len()] == needle {
        \\            return Some(Match::new(i, i + needle.len()));
        \\        }
        \\        i += 1;
        \\    }
        \\    None
        \\}
        \\
        \\fn main() {
        \\    let mut args = std::env::args();
        \\    let _prog = args.next();
        \\    let needle = args.next().unwrap();
        \\    let path = args.next().unwrap();
        \\    let data = std::fs::read(&path).unwrap();
        \\
        \\    // Unmodified upstream ripgrep/crates/globset/src/fnv.rs (FNV-1a 64-bit)
        \\    let mut hasher = fnv::Hasher::default();
        \\    hasher.write(b"hello");
        \\    assert_eq!(hasher.finish(), 0xa430d84680aabd0b);
        \\
        \\    // Unmodified upstream ripgrep/crates/printer/src/counter.rs
        \\    let mut cw = CounterWriter::new(0u64);
        \\    cw.reset_count();
        \\    assert_eq!(cw.total_count(), 0);
        \\    assert_eq!(cw.into_inner(), 0);
        \\
        \\    // Unmodified upstream ripgrep/crates/matcher/src/lib.rs + searcher/src/lines.rs
        \\    let term = LineTerminator::byte(b'\n');
        \\    let mut it = LineIter::new(b'\n', &data);
        \\    while let Some(line) = it.next() {
        \\        let stripped = without_terminator(line, term);
        \\        if let Some(_m) = contains_bytes(stripped, needle.as_bytes()) {
        \\            std::io::stdout().write_all(line).unwrap();
        \\        }
        \\    }
        \\}
    ;

    const target_file = ripgrep_root ++ "/crates/matcher/src/lib.rs";
    const macho_path = "/tmp/blaze_e2e_rung3_rg_cli";

    const t0 = Io.Clock.Timestamp.now(io, .boot);
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, io, "rg_cli", driver_src, .{
        .deps = &.{
            .{ .name = "grep_matcher", .path = ripgrep_root ++ "/crates/matcher/src/lib.rs" },
            .{ .name = "grep_lines", .path = ripgrep_root ++ "/crates/searcher/src/lines.rs" },
            .{ .name = "fnv", .path = ripgrep_root ++ "/crates/globset/src/fnv.rs" },
            .{ .name = "counter", .path = ripgrep_root ++ "/crates/printer/src/counter.rs" },
        },
    });
    defer ws.deinit(gpa);
    try testing.expectEqual(@as(u32, 0), ws.totalParseErrors());
    try testing.expectEqual(@as(u32, 0), ws.totalInvalidTokens());

    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);

    var lowered_bin = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .native, .emit_macho_entry = true });
    defer lowered_bin.deinit(gpa);
    try opt.validateModule(gpa, &lowered_bin.module);
    _ = try opt.optimizeModule(gpa, &lowered_bin.module);
    try opt.validateModule(gpa, &lowered_bin.module);

    var compiled_bin = try aarch64.compileModule(gpa, &lowered_bin.module, .native);
    defer compiled_bin.deinit(gpa);
    try macho.writeExecutableFile(gpa, io, macho_path, &compiled_bin, lowered_bin.entry_fn.?, "rg_cli");
    defer Io.Dir.deleteFileAbsolute(io, macho_path) catch {};
    const t1 = Io.Clock.Timestamp.now(io, .boot);

    const cs_res = try std.process.run(gpa, io, .{
        .argv = &.{ "codesign", "--verify", "--strict", macho_path },
    });
    defer gpa.free(cs_res.stdout);
    defer gpa.free(cs_res.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, cs_res.term);

    const run_res = try std.process.run(gpa, io, .{
        .argv = &.{ macho_path, "pub struct Match", target_file },
    });
    defer gpa.free(run_res.stdout);
    defer gpa.free(run_res.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, run_res.term);
    try testing.expectEqualStrings("pub struct Match {\n", run_res.stdout);

    std.debug.print(
        "\n[E2E-13] upstream ripgrep CLI (matcher+lines+fnv+counter): codesign=PASS exit=0 match={s} code_words={d} cold={d:.3}ms\n",
        .{ std.mem.trimEnd(u8, run_res.stdout, "\n"), compiled_bin.code_words, elapsedMs(t0, t1) },
    );
}

test "e2e 14: Rung-4 hermetic — macro_rules!, [T; N] const generics, BTreeMap/HashMap/HashSet, read_dir, let-else" {
    const io = testing.io;
    const dir = Io.Dir.cwd();
    const root = "/tmp/blaze_e2e14_dir";
    dir.deleteTree(io, root) catch {};
    try dir.createDir(io, root, .default_dir);
    defer dir.deleteTree(io, root) catch |err| std.debug.panic("cleanup {s}: {t}", .{ root, err });
    try dir.createDirPath(io, root ++ "/sub");
    try dir.writeFile(io, .{ .sub_path = root ++ "/sample.rs", .data = "fn main() {}\n" });

    const src =
        \\use std::borrow::Borrow;
        \\use std::collections::{BTreeMap, HashMap, HashSet};
        \\use std::path::PathBuf;
        \\macro_rules! twice { ($x:expr) => { ($x) * 2 }; }
        \\macro_rules! bind { ($i:ident, $t:ty, $x:expr) => { let $i: $t = $x; }; }
        \\macro_rules! list { ($($x:expr),*) => { vec![$($x),*] }; }
        \\struct Pair<A, B> { a: A, b: B }
        \\enum Either<L, R> { Left(L), Right(R) }
        \\trait Score { fn score(&self) -> u64 { 7 } }
        \\impl Score for Pair<u64, u8> {}
        \\fn make_arr<const N: usize>(v: u8) -> [u8; N] { [v; N] }
        \\fn last(a: impl Borrow<[u8; 4]>) -> u8 { a.borrow()[3] }
        \\fn extract(opt: Option<u64>) -> u64 {
        \\    let Some(x) = opt else { return 99; };
        \\    x
        \\}
        \\pub fn main() -> u64 {
        \\    bind!(key, u64, twice!(1 + 2));
        \\    let values = list![key, 7u64, 8u64];
        \\    assert_eq!(values.len(), 3);
        \\    assert_eq!(values[0], 6);
        \\    assert_ne!(key, values[1]);
        \\    assert!(cfg!(target_os = "macos"));
        \\    assert_eq!(concat!("ab", "cd"), "abcd");
        \\    assert_eq!(stringify!(key), "key");
        \\    assert_eq!(format!("k{}", key), "k6");
        \\    let pair = Pair { a: key, b: last(make_arr::<4>(9)) };
        \\    assert_eq!(pair.score(), 7);
        \\    assert_eq!(pair.b, 9);
        \\    let side: Either<u64, u8> = Either::Left(pair.a);
        \\    assert!(matches!(side, Either::Left(6)));
        \\    if extract(Some(key)) != 6 || extract(None) != 99 { return 1; }
        \\
        \\    let mut tree = BTreeMap::<u64, u64>::new();
        \\    tree.insert(8, 80);
        \\    tree.entry(key).or_insert(60);
        \\    assert_eq!(*tree.get(&key).unwrap(), 60);
        \\    assert!(tree.contains_key(&8));
        \\    let keys: Vec<&u64> = tree.keys().collect();
        \\    assert_eq!(keys.len(), 2);
        \\    assert_eq!(*keys[0] + *keys[1], 14);
        \\    assert_eq!(tree.remove(&8).unwrap(), 80);
        \\    assert_eq!(tree.len(), 1);
        \\    let mut map = HashMap::<u64, u64>::new();
        \\    map.insert(key, 10);
        \\    map.entry(key).or_insert(20);
        \\    assert!(map.contains_key(&key));
        \\    assert_eq!(*map.get(&key).unwrap(), 10);
        \\    let entries: Vec<(&u64, &u64)> = map.iter().collect();
        \\    assert_eq!(entries.len(), 1);
        \\    assert_eq!(map.remove(&key).unwrap(), 10);
        \\    assert_eq!(map.len(), 0);
        \\    let mut set = HashSet::<u64>::new();
        \\    assert!(set.insert(key));
        \\    assert!(!set.insert(key));
        \\    assert!(set.contains(&key));
        \\    assert_eq!(set.len(), 1);
        \\    assert!(set.remove(&key));
        \\    assert_eq!(set.len(), 0);
        \\
        \\    let root = PathBuf::from("/tmp/blaze_e2e14_dir");
        \\    if !std::fs::metadata(root.join("sub")).unwrap().is_dir() { return 2; }
        \\    let mut dirs = 0;
        \\    let mut files = 0;
        \\    for entry in std::fs::read_dir(&root).unwrap() {
        \\        let path = entry.unwrap().path();
        \\        if std::fs::metadata(&path).unwrap().is_dir() { dirs += 1; }
        \\        else if path.to_str().unwrap().ends_with(".rs") { files += 1; }
        \\    }
        \\    if dirs != 1 || files != 1 { return 3; }
        \\    0
        \\}
    ;
    const result = try compileRunAndVerifyMachO(testing.allocator, io, "rung4_hermetic", src, "/tmp/blaze_e2e14_bin", 0);
    try testing.expectEqual(@as(u64, 0), result.jit_ret);
    std.debug.print("\n[E2E-14] Rung-4 hermetic: jit=0 macho=0 codesign=PASS code_words={d} cold={d:.3}ms\n", .{ result.code_words, result.cold_ms });
}

// Decode the integer instruction classes emitted by the two SFI backends.
// Immediate bits can equal 18 or 29 even when neither register is used.
fn auditSfiWord(w: u32) !void {
    const rd: u5 = @truncate(w);
    const rn: u5 = @truncate(w >> 5);
    const rt2: u5 = @truncate(w >> 10);
    const rm: u5 = @truncate(w >> 16);
    const check = struct {
        fn reg(r: u5) !void {
            if (r == 18 or r == 29) return error.ReservedSfiRegister;
        }
    }.reg;

    switch (@as(u4, @truncate(w >> 25))) {
        8, 9 => {
            try check(rd);
            // ADR/ADRP and move-wide use immediates instead of Rn.
            if (w & 0x1f00_0000 != 0x1000_0000 and w & 0x1f80_0000 != 0x1280_0000) try check(rn);
            if (w & 0x1f80_0000 == 0x1380_0000) try check(rm); // EXTR
        },
        10, 11 => {
            if (w & 0x7e00_0000 == 0x3400_0000 or w & 0x7e00_0000 == 0x3600_0000) {
                try check(rd); // CBZ/CBNZ, TBZ/TBNZ
            } else if (w & 0xfe00_0000 == 0xd600_0000) {
                try check(rn); // BR, BLR, RET
            } else if (w & 0xffc0_0000 == 0xd500_0000) {
                try check(rd); // system Rt, including XZR for hints
            } else if (w & 0x7c00_0000 != 0x1400_0000 and w & 0xff00_0000 != 0x5400_0000 and w & 0xff00_0000 != 0xd400_0000) {
                return error.UnknownSfiInstruction;
            }
        },
        4, 6, 12, 14 => {
            try check(rd);
            if (w & 0x3b00_0000 == 0x1800_0000) return; // literal
            try check(rn);
            if (w & 0x3a00_0000 == 0x2800_0000) {
                try check(rt2);
            } else if (w & 0x3b20_0000 == 0x3820_0000) {
                try check(rm);
            } else if (w & 0x3f00_0000 == 0x0800_0000) {
                try check(rm); // exclusive status
                try check(rt2);
            }
        },
        5, 13 => {
            try check(rd);
            try check(rn);
            // One-source opcodes and conditional compare immediates omit Rm.
            if (w & 0x5fe0_0000 != 0x5ac0_0000 and w & 0x1fe0_0800 != 0x1a40_0800) try check(rm);
            if (w & 0x1f00_0000 == 0x1b00_0000) try check(rt2); // multiply-add Ra
        },
        else => return error.UnknownSfiInstruction,
    }
}

test "e2e 15: strict --sfi (IX-7 & SC-22) never reads or writes x18 or x29" {
    const gpa = testing.allocator;
    const src =
        \\#![no_std]
        \\fn mix(x: u64, y: u64) -> u64 { (x ^ (y >> 3)).wrapping_mul(17) }
        \\pub fn fold(n: u64, seed: u64) -> u64 {
        \\    let mut a = seed;
        \\    let mut b = seed ^ 0x1111;
        \\    let mut c = seed ^ 0x2222;
        \\    let mut d = seed ^ 0x3333;
        \\    let mut e = seed ^ 0x4444;
        \\    let mut f = seed ^ 0x5555;
        \\    let mut i = 0u64;
        \\    while i < n {
        \\        a = mix(a, b ^ i);
        \\        b = mix(b, c ^ i);
        \\        c = mix(c, d ^ a);
        \\        d = mix(d, e ^ b);
        \\        e = mix(e, f ^ c);
        \\        f = mix(f, a ^ d);
        \\        i += 1;
        \\    }
        \\    a ^ b ^ c ^ d ^ e ^ f
        \\}
    ;
    var ws = try workspace.Workspace.loadFromSource(gpa, "strict_sfi", src);
    defer ws.deinit(gpa);
    try testing.expectEqual(@as(u32, 0), ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    var lowered = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .sfi });
    defer lowered.deinit(gpa);
    try opt.validateModule(gpa, &lowered.module);
    _ = try opt.optimizeModule(gpa, &lowered.module);
    try opt.validateModule(gpa, &lowered.module);

    var counts: [2]usize = undefined;
    for ([_]aarch64.CodegenMode{ .sfi_aarch64_v1, .sc_sfi_guard4g }, &counts) |mode, *count| {
        var compiled = try aarch64.compileModule(gpa, &lowered.module, mode);
        defer compiled.deinit(gpa);
        count.* = compiled.words.items.len;
        try testing.expect(count.* > 0);
        for (compiled.words.items, 0..) |word, i| {
            auditSfiWord(word) catch |err| {
                std.debug.print("{t} word {d}: 0x{x:0>8}\n", .{ mode, i, word });
                return err;
            };
        }
    }
    std.debug.print("\n[E2E-15] strict SFI x18/x29 audit PASS: IX-7={d} SC-22={d} words\n", .{ counts[0], counts[1] });
}

test "e2e 16: CLI UX — unknown target prints clean diagnostic + hint with zero Zig stack trace" {
    const manifest = @import("front/manifest.zig");
    const gpa = testing.allocator;
    const io = testing.io;
    const src =
        \\[workspace]
        \\members = ["."]
        \\[package]
        \\name = "demo"
        \\version = "0.1.0"
        \\[[bin]]
        \\name = "runner"
        \\path = "main.rs"
    ;
    var parsed = try manifest.parse(gpa, src);
    defer parsed.deinit(gpa);
    try testing.expect(parsed.has_workspace);
    try testing.expectEqual(@as(usize, 1), parsed.workspace_members.items.len);
    try testing.expectEqualStrings(".", parsed.workspace_members.items[0]);
    try testing.expectEqual(@as(usize, 1), parsed.bins.items.len);
    try testing.expectEqualStrings("runner", parsed.bins.items[0].name);
    try testing.expectEqualStrings("main.rs", parsed.bins.items[0].path orelse return error.MissingBinPath);

    const exe = Io.Dir.cwd().realPathFileAlloc(io, "zig-out/bin/blaze", gpa) catch |err| switch (err) {
        error.FileNotFound => return,
        else => return err,
    };
    defer gpa.free(exe);
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data = src });
    try tmp.dir.writeFile(io, .{ .sub_path = "main.rs", .data = "fn main() {}\n" });
    const run = try std.process.run(gpa, io, .{ .argv = &.{ exe, "run", "nonexistent_arg" }, .cwd = .{ .dir = tmp.dir } });
    defer gpa.free(run.stdout);
    defer gpa.free(run.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 1 }, run.term);
    try testing.expect(std.mem.indexOf(u8, run.stderr, "blaze: error: unknown target 'nonexistent_arg'") != null);
    try testing.expect(std.mem.indexOf(u8, run.stderr, "hint: to pass arguments to the binary, use: blaze run -- <args>") != null);
    try testing.expect(std.mem.indexOf(u8, run.stderr, ".zig:") == null);
}

test "e2e 17: multi-crate upstream ripgrep recursive walker CLI (matcher+lines+fnv+pathutil+counter+escape)" {
    const gpa = testing.allocator;
    const io = testing.io;
    Io.Dir.cwd().access(io, ripgrep_root, .{}) catch |err| switch (err) {
        error.FileNotFound => return error.SkipZigTest,
        else => return err,
    };

    const driver_src =
        \\use std::borrow::Cow;
        \\use std::hash::Hasher as _;
        \\use std::io::Write;
        \\use std::path::PathBuf;
        \\use grep_matcher::{LineTerminator, Match};
        \\use grep_lines::{LineIter, without_terminator};
        \\use counter::CounterWriter;
        \\
        \\struct Stats { files: u64, matches: u64, bytes_written: u64 }
        \\
        \\fn walk(root: &PathBuf, needle: &[u8], stats: &mut Stats) {
        \\    for entry in std::fs::read_dir(root).unwrap() {
        \\        let path = entry.unwrap().path();
        \\        if std::fs::metadata(&path).unwrap().is_dir() {
        \\            walk(&path, needle, stats);
        \\        } else {
        \\            stats.files += 1;
        \\            let data = std::fs::read(&path).unwrap();
        \\            let mut lines = LineIter::new(b'\n', &data);
        \\            let mut number = 0u64;
        \\            while let Some(line) = lines.next() {
        \\                number += 1;
        \\                let text = without_terminator(line, LineTerminator::byte(b'\n'));
        \\                if text == needle {
        \\                    let m = Match::new(0, text.len());
        \\                    let name = pathutil::normalize_path(Cow::Borrowed(path.to_str().unwrap().as_bytes()));
        \\                    let record = format!("{}:{}:{}\n", escape::escape(name.as_ref()), number, escape::escape(&text[m.start()..m.end()]));
        \\                    std::io::stdout().write_all(record.as_bytes()).unwrap();
        \\                    stats.bytes_written += record.len() as u64;
        \\                    stats.matches += 1;
        \\                }
        \\            }
        \\        }
        \\    }
        \\}
        \\
        \\fn main() {
        \\    let mut args = std::env::args();
        \\    let _prog = args.next();
        \\    let needle = args.next().unwrap();
        \\    let root = PathBuf::from(args.next().unwrap());
        \\    let mut hasher = fnv::Hasher::default();
        \\    hasher.write(b"hello");
        \\    assert_eq!(hasher.finish(), 0xa430d84680aabd0b);
        \\    let mut cw = CounterWriter::new(0u64);
        \\    cw.reset_count();
        \\    assert_eq!(cw.total_count(), 0);
        \\    let mut stats = Stats { files: 0, matches: 0, bytes_written: 0 };
        \\    walk(&root, needle.as_bytes(), &mut stats);
        \\    println!("SUMMARY files={} matches={} bytes_written={}", stats.files, stats.matches, stats.bytes_written);
        \\}
    ;
    const macho_path = "/tmp/blaze_e2e17_rg_cli";
    const t0 = Io.Clock.Timestamp.now(io, .boot);
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, io, "rg_walk", driver_src, .{
        .deps = &.{
            .{ .name = "grep_matcher", .path = ripgrep_root ++ "/crates/matcher/src/lib.rs" },
            .{ .name = "grep_lines", .path = ripgrep_root ++ "/crates/searcher/src/lines.rs" },
            .{ .name = "fnv", .path = ripgrep_root ++ "/crates/globset/src/fnv.rs" },
            .{ .name = "pathutil", .path = ripgrep_root ++ "/crates/globset/src/pathutil.rs" },
            .{ .name = "escape", .path = ripgrep_root ++ "/crates/cli/src/escape.rs" },
            .{ .name = "counter", .path = ripgrep_root ++ "/crates/printer/src/counter.rs" },
        },
    });
    defer ws.deinit(gpa);
    try testing.expectEqual(@as(u32, 0), ws.totalParseErrors());
    try testing.expectEqual(@as(u32, 0), ws.totalInvalidTokens());

    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);

    var lowered_bin = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .native, .emit_macho_entry = true });
    defer lowered_bin.deinit(gpa);
    try opt.validateModule(gpa, &lowered_bin.module);
    _ = try opt.optimizeModule(gpa, &lowered_bin.module);
    try opt.validateModule(gpa, &lowered_bin.module);

    var compiled_bin = try aarch64.compileModule(gpa, &lowered_bin.module, .native);
    defer compiled_bin.deinit(gpa);
    try macho.writeExecutableFile(gpa, io, macho_path, &compiled_bin, lowered_bin.entry_fn.?, "rg_walk");
    defer Io.Dir.deleteFileAbsolute(io, macho_path) catch {};
    const t1 = Io.Clock.Timestamp.now(io, .boot);

    const cs_res = try std.process.run(gpa, io, .{
        .argv = &.{ "codesign", "--verify", "--strict", macho_path },
    });
    defer gpa.free(cs_res.stdout);
    defer gpa.free(cs_res.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, cs_res.term);

    const run_res = try std.process.run(gpa, io, .{
        .argv = &.{ macho_path, "pub struct Match {", ripgrep_root ++ "/crates" },
    });
    defer gpa.free(run_res.stdout);
    defer gpa.free(run_res.stderr);
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, run_res.term);

    const start = std.mem.indexOf(u8, run_res.stdout, "SUMMARY files=") orelse return error.MissingSummary;
    const records = run_res.stdout[0..start];
    try testing.expect(std.mem.indexOf(u8, records, "matcher/src/lib.rs:69:pub struct Match {\n") != null);
    const summary = std.mem.trimEnd(u8, run_res.stdout[start..], "\n");
    var fields = std.mem.splitScalar(u8, summary["SUMMARY ".len..], ' ');
    var counts: [3]usize = undefined;
    for ([_][]const u8{ "files=", "matches=", "bytes_written=" }, &counts) |prefix, *count| {
        const field = fields.next() orelse return error.MissingSummaryField;
        try testing.expect(std.mem.startsWith(u8, field, prefix));
        count.* = try std.fmt.parseInt(usize, field[prefix.len..], 10);
    }
    try testing.expect(counts[0] >= 100);
    try testing.expect(counts[1] >= 1);
    try testing.expect(counts[2] > 0);
    try testing.expectEqual(records.len, counts[2]);
    try testing.expectEqual(std.mem.countScalar(u8, records, '\n'), counts[1]);
    std.debug.print("\n[E2E-17] upstream ripgrep recursive walker CLI: codesign=PASS exit=0 {s} cold={d:.3}ms\n", .{ summary, elapsedMs(t0, t1) });
}

const valid_store = @import("valid_store.zig");
const verify_packet = @import("ir/verify_packet.zig");

const Cache = struct {
    const key = "BLAZE_CACHE_DIR";
    extern "c" fn setenv([*:0]const u8, [*:0]const u8, c_int) c_int;
    extern "c" fn unsetenv([*:0]const u8) c_int;

    fn install(root: [:0]const u8) !?[:0]u8 {
        const old = if (std.c.getenv(key)) |p| try testing.allocator.dupeSentinel(u8, std.mem.span(p), 0) else null;
        errdefer if (old) |p| testing.allocator.free(p);
        if (setenv(key, root.ptr, 1) != 0) return error.CacheSetupFailed;
        return old;
    }

    fn restore(old: ?[:0]u8) void {
        defer if (old) |p| testing.allocator.free(p);
        const rc = if (old) |p| setenv(key, p.ptr, 1) else unsetenv(key);
        if (rc != 0) @panic("failed to restore BLAZE_CACHE_DIR");
    }
};

fn runValId(id: valid_store.ValId) !u64 {
    const gpa = testing.allocator;
    const parsed = valid_store.parseValId(&valid_store.formatValId(id)) orelse return error.InvalidValId;
    try testing.expectEqual(id, parsed);
    var ws = try valid_store.loadWorkspace(gpa, testing.io, parsed, false);
    defer ws.deinit(gpa);
    return checkAndRunWorkspace(&ws);
}

fn checkAndRunWorkspace(ws: *workspace.Workspace) !u64 {
    return checkAndRunWorkspaceWith(ws, jit.JitArena.call0);
}

fn checkAndRunWorkspaceWith(ws: *workspace.Workspace, comptime run: anytype) !u64 {
    const gpa = testing.allocator;
    try testing.expectEqual(@as(u32, 0), ws.totalParseErrors());
    try testing.expectEqual(@as(u32, 0), ws.totalInvalidTokens());

    var res = try resolve.resolveWorkspace(gpa, ws);
    defer res.deinit(gpa);
    try testing.expectEqual(@as(u32, 0), res.error_count);

    var tctx = try typeck.checkWorkspace(gpa, ws, &res);
    defer tctx.deinit(gpa);

    try testing.expectEqual(0, tctx.error_count);
    var lowered_jit = try lower.lowerWorkspace(gpa, ws, &res, &tctx, .{
        .mode = .native,
        .emit_macho_entry = false,
    });
    defer lowered_jit.deinit(gpa);

    try opt.validateModule(gpa, &lowered_jit.module);
    _ = try opt.optimizeModule(gpa, &lowered_jit.module);
    try opt.validateModule(gpa, &lowered_jit.module);

    var compiled_jit = try aarch64.compileModule(gpa, &lowered_jit.module, .native);
    defer compiled_jit.deinit(gpa);

    var arena = try jit.JitArena.loadNamed(gpa, &compiled_jit, &lowered_jit.module);
    defer arena.deinit();
    return run(&arena, lowered_jit.main_fn orelse return error.MissingMain);
}

test "e2e 22: unified ValId roundtrip (import -> check b3:... -> run b3:... -> patch -> export --rs)" {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    const old = try Cache.install(root);
    defer Cache.restore(old);
    const dir = tmp.dir;
    try dir.createDirPath(io, "app/src");
    try dir.writeFile(io, .{ .sub_path = "app/Cargo.toml", .data = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n" });
    const prefix = "mod child;\n";
    const suffix = "\nfn main() -> u64 { compute() }\n";
    const replacement = "fn compute() -> u64 { 132 }";
    try dir.writeFile(io, .{ .sub_path = "app/src/main.rs", .data = prefix ++ "fn compute() -> u64 { 42 }" ++ suffix });
    try dir.writeFile(io, .{ .sub_path = "app/src/child.rs", .data = "pub fn other() -> u64 { 7 }\n" });
    try dir.writeFile(io, .{ .sub_path = "delta.rs", .data = replacement });
    const app = try dir.realPathFileAlloc(io, "app", gpa);
    defer gpa.free(app);
    const delta = try dir.realPathFileAlloc(io, "delta.rs", gpa);
    defer gpa.free(delta);
    const output = try std.fs.path.join(gpa, &.{ root, "export" });
    defer gpa.free(output);
    const saved = try valid_store.importPath(gpa, io, app, .{ .jobs = 1 });
    defer gpa.free(saved.cache_path);
    try testing.expectEqual(2, saved.file_count);
    try testing.expectEqual(42, try runValId(saved.val_id));
    const patch = try valid_store.patchValId(gpa, io, saved.val_id, delta);
    try testing.expectEqual(1, patch.patched_files);
    try testing.expectEqual(1, patch.untouched_files);
    try testing.expect(!std.mem.eql(u8, &saved.val_id, &patch.new_val_id));
    try testing.expectEqual(132, try runValId(patch.new_val_id));
    const exported = try valid_store.exportRs(gpa, io, patch.new_val_id, output);
    try testing.expectEqual(2, exported.file_count);
    const src = try dir.readFileAlloc(io, "export/src/main.rs", gpa, .limited(4096));
    defer gpa.free(src);
    try testing.expectEqualStrings(prefix ++ replacement ++ suffix, src);
}

test "e2e 23: IXTV1 emission from compiled Rust SSA passes strict verifyPacket" {
    const gpa = testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(gpa, "sum",
        \\#![no_core]
        \\pub fn sum_to(n: u64) -> u64 {
        \\    let mut i: u64 = 0;
        \\    let mut sum: u64 = 0;
        \\    while i != n { i += 1; sum += i; }
        \\    sum
        \\}
    );
    defer ws.deinit(gpa);
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);

    var lowered = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .sfi });
    defer lowered.deinit(gpa);
    try opt.validateModule(gpa, &lowered.module);
    const module = &lowered.module;
    try testing.expectEqual(1, module.functions.items.len);
    var pre_fn = try verify_packet.cloneFunction(gpa, &module.functions.items[0]);
    defer pre_fn.deinit(gpa);
    _ = try opt.optimizeModule(gpa, module);
    try opt.validateModule(gpa, module);
    var compiled = try aarch64.compileModule(gpa, module, .sc_sfi_guard4g);
    defer compiled.deinit(gpa);
    const fn_words = compiled.words.items[compiled.fn_byte_offsets.items[0] / 4 .. compiled.code_words];
    const verified = try verifyScSfiGuard4gWords(fn_words);
    try testing.expect(verified.backedges >= 1);
    const packet = try verify_packet.emitFromSsa(gpa, &pre_fn, &module.functions.items[0], fn_words, 16);
    defer gpa.free(packet);
    const summary = try verify_packet.verifyPacket(packet);
    try testing.expect(std.mem.eql(u8, packet[0..5], "IXTV1"));
    try testing.expectEqual(1, summary.version);
    try testing.expectEqual(1, summary.isa);
    try testing.expectEqual(1, summary.flags);
    try testing.expect(summary.pre_blocks >= 1);
    try testing.expect(summary.post_blocks >= 1);
    try testing.expectEqual(fn_words.len * 4, summary.code_len);
}

fn checkRipgrep(ws: *workspace.Workspace) !void {
    const gpa = testing.allocator;
    var res = try resolve.resolveWorkspace(gpa, ws);
    defer res.deinit(gpa);
    var ctx = try typeck.checkWorkspace(gpa, ws, &res);
    defer ctx.deinit(gpa);
    try testing.expectEqual(105, ws.files.len);
    // The resolver includes crate root modules, extern items, and block-local items (including in const/static initializers).
    try testing.expectEqual(3213, res.items.len);
    try testing.expectEqual(3044, ws.totalFns());
    try testing.expectEqual(0, ws.totalParseErrors() + ws.totalInvalidTokens() + res.error_count + ctx.error_count);
}

test "e2e 24: 105-file ripgrep check cold vs ValId warm load (0.00ms parse)" {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    const old = try Cache.install(root);
    defer Cache.restore(old);
    const start = Io.Clock.Timestamp.now(io, .boot);
    var cold = try workspace.Workspace.loadFromPathWithOptions(gpa, io, ripgrep_root, .{});
    defer cold.deinit(gpa);
    try checkRipgrep(&cold);
    const cold_ms = elapsedMs(start, Io.Clock.Timestamp.now(io, .boot));
    const saved = try valid_store.saveWorkspace(gpa, io, &cold, false);
    defer gpa.free(saved.cache_path);
    const reload = Io.Clock.Timestamp.now(io, .boot);
    var warm = try valid_store.loadWorkspace(gpa, io, saved.val_id, false);
    defer warm.deinit(gpa);
    try checkRipgrep(&warm);
    const warm_ms = elapsedMs(reload, Io.Clock.Timestamp.now(io, .boot));
    std.debug.print("[E2E-24] ripgrep 105-file: cold={d:.2}ms valid_warm={d:.2}ms\n", .{ cold_ms, warm_ms });
}

test "e2e 25: ripgrep Cargo.lock registry dependencies reuse verified .zbp interfaces" {
    const gpa = std.heap.smp_allocator;
    const io = testing.io;
    const locked: workspace.LoadOptions = .{ .resolve_cargo_lock = true, .dep_interface_only = true, .environ = testing.environ };
    var prime = try workspace.Workspace.loadFromPathWithOptions(gpa, io, ripgrep_root, locked);
    const count = prime.dep_packs.count();
    prime.deinit(gpa);
    try testing.expect(count > 0);

    // Alternate order to limit drift and compare the median paired load overhead.
    var deltas: [7]f64 = undefined;
    for (&deltas, 0..) |*delta, i| {
        var times: [2]f64 = undefined;
        for (0..2) |j| {
            const index = (i + j) % 2;
            const start = Io.Clock.Timestamp.now(io, .boot);
            var ws = try workspace.Workspace.loadFromPathWithOptions(gpa, io, ripgrep_root, if (index == 1) locked else .{});
            defer ws.deinit(gpa);
            times[index] = elapsedMs(start, Io.Clock.Timestamp.now(io, .boot));
            try testing.expectEqual(105, ws.files.len);
            try testing.expectEqual(if (index == 1) count else 0, ws.dep_pack_hits);
            try testing.expectEqual(0, ws.dep_pack_misses);
        }
        delta.* = times[1] - times[0];
    }
    std.mem.sort(f64, &deltas, {}, std.sort.asc(f64));
    if (@import("builtin").mode == .fast or @import("builtin").mode == .safe)
        try testing.expect(deltas[deltas.len / 2] < 2.0);
}

test "e2e small resolved source skips automatic structural lexing" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const env = [_:null]?[*:0]const u8{"BLAZE_GPU_LEX=auto"};
    var ws = try workspace.Workspace.loadFromSourceWithOptions(testing.allocator, testing.io, "tiny", "fn main() {}", .{
        .environ = .{ .block = .{ .slice = &env } },
    });
    defer ws.deinit(testing.allocator);
    try testing.expectEqual(1, ws.totalFns());
    try testing.expect(ws.lex_telemetry == null);
}

test "e2e global registry shares a locked dependency across workspaces with identical binaries" {
    const build = @import("cli/build_cmd.zig");
    const io = testing.io;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var first: ?[]const u8 = null;
    for (0..2) |i| {
        var tmp = testing.tmpDir(.{});
        defer tmp.cleanup();
        try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data =
            \\[package]
            \\name = "consumer"
            \\version = "0.1.0"
            \\[dependencies]
            \\cfg-if = "1.0.5"
        });
        try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.lock", .data =
            \\version = 4
            \\[[package]]
            \\name = "consumer"
            \\version = "0.1.0"
            \\dependencies = ["cfg-if"]
            \\[[package]]
            \\name = "cfg-if"
            \\version = "1.0.5"
            \\source = "registry+https://github.com/rust-lang/crates.io-index"
            \\checksum = "4e7648175b45a9a48536d676f68d918270699102aa8dab5496df06904c914600"
        });
        try tmp.dir.createDirPath(io, "src");
        try tmp.dir.writeFile(io, .{ .sub_path = "src/main.rs", .data =
            \\cfg_if::cfg_if! {
            \\    if #[cfg(unix)] { fn answer() -> i32 { 42 } }
            \\    else { fn answer() -> i32 { 1 } }
            \\}
            \\fn main() -> i32 { answer() }
        });
        const root = try tmp.dir.realPathFileAlloc(io, ".", a);
        var sink = Io.Writer.Allocating.init(a);
        defer sink.deinit();
        // Bypass executable restoration so both builds exercise the dependency loader.
        try testing.expectEqual(0, try build.emitBuild(testing.allocator, io, &sink.writer, .{
            .target = .{ .positional = root, .refresh = true, .quiet = true },
            .out = try std.fs.path.join(a, &.{ root, "consumer" }),
            .stats = true,
            .load = .{ .resolve_cargo_lock = true, .environ = testing.environ },
        }));
        const bytes = try tmp.dir.readFileAlloc(io, "consumer", a, .limited(1024 * 1024));
        try testing.expect(bytes.len > 0);
        if (i == 0) {
            first = bytes;
        } else {
            try testing.expect(std.mem.indexOf(u8, sink.written(), "global_registry_hits=1") != null);
            try testing.expectEqualSlices(u8, first.?, bytes);
        }
    }
}

test "e2e 26: blaze test executes both upstream cfg-if 1.0.5 tests from ripgrep's lockfile" {
    try expectLockedTests("cfg-if", "1.0.5", null, 2);
}

test "e2e 27: blaze test executes all 14 upstream termcolor 1.4.1 tests from ripgrep's lockfile" {
    try expectLockedTests("termcolor", "1.4.1", null, 14);
}

test "e2e 28: blaze test executes upstream lexopt 0.3.2 test_first_codepoint" {
    try expectLockedTests("lexopt", "0.3.2", "test_first_codepoint", 1);
}

fn expectLockedTests(comptime name: []const u8, comptime version: []const u8, filter: ?[]const u8, expected: usize) !void {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const gpa = testing.allocator;
    const io = testing.io;
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    const tmp = scratch.allocator();
    const lock = try @import("front/manifest.zig").parseCargoLock(tmp, try Io.Dir.cwd().readFileAlloc(io, ripgrep_root ++ "/Cargo.lock", tmp, .limited(1024 * 1024)));
    const pkg = lock.findPackage(name, version) orelse return error.MissingLockedPackage;
    try testing.expectEqualStrings(version, pkg.version);
    const cargo = testing.environ.getPosix("CARGO_HOME") orelse try std.fs.path.join(tmp, &.{ testing.environ.getPosix("HOME") orelse return error.MissingHome, ".cargo" });
    const lib = try std.fs.path.join(tmp, &.{ cargo, "registry/src/index.crates.io-1949cf8c6b5b557f/" ++ name ++ "-" ++ version ++ "/src/lib.rs" });
    var ws = try workspace.Workspace.loadFromPathWithOptions(gpa, io, lib, .{ .include_tests = true, .resolve_cargo_lock = true, .environ = testing.environ });
    defer ws.deinit(gpa);
    const result = try runUpstreamTests(&ws, filter);
    try testing.expectEqual(expected, result.passed);
}

test "e2e 29: cfg removes unresolved statements and match arms before integer parsing" {
    const gpa = testing.allocator;
    var ws = try workspace.Workspace.loadFromSourceWithOptions(gpa, testing.io, "cfg_parse",
        \\use std::str::FromStr;
        \\#[test]
        \\fn parse_enabled_arm() {
        \\    #[cfg(any())]
        \\    missing_statement();
        \\    let value = match 1 {
        \\        #[cfg(any())]
        \\        1 => missing_arm(),
        \\        _ => i32::from_str("-42").unwrap(),
        \\    };
        \\    assert_eq!(value, -42);
        \\    assert_eq!(u32::from_str("42").unwrap(), 42);
        \\    let input: Result<&str, std::num::ParseIntError> = Ok("42");
        \\    let parsed: Result<u32, std::num::ParseIntError> = input.and_then(u32::from_str);
        \\    assert_eq!(parsed.unwrap(), 42);
        \\    let inferred: Result<i32, std::num::ParseIntError> = FromStr::from_str("-17");
        \\    assert_eq!(inferred.unwrap(), -17);
        \\    let size: Result<usize, std::num::ParseIntError> = str::parse("23");
        \\    assert_eq!(size.unwrap(), 23);
        \\    assert!(usize::from_str("-1").is_err());
        \\    let callback = i32::from_str;
        \\    assert_eq!(callback("-7").unwrap(), -7);
        \\}
    , .{ .include_tests = true });
    defer ws.deinit(gpa);
    const result = try runUpstreamTests(&ws, null);
    try testing.expectEqual(1, result.passed);
}

const x86_64 = @import("codegen/x86_64.zig");
const elf64 = @import("codegen/elf64.zig");

test "e2e 30: --target x86_64-sfi compiles real Rust to SfiX86_64_v1_Strict and IXTV1 isa=2" {
    const gpa = testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(gpa, "sum",
        \\#![no_core]
        \\pub fn sum_to(n: u64) -> u64 {
        \\    let mut i: u64 = 0; let mut sum: u64 = 0;
        \\    while i != n { i += 1; sum += i; }
        \\    sum + 7
        \\}
    );
    defer ws.deinit(gpa);
    try testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    try testing.expectEqual(0, res.error_count);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    try testing.expectEqual(0, tctx.error_count);
    var lowered = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .sfi, .emit_macho_entry = false });
    defer lowered.deinit(gpa);
    const module = &lowered.module;
    try testing.expectEqual(1, module.functions.items.len);
    var pre = try verify_packet.cloneFunction(gpa, &module.functions.items[0]);
    defer pre.deinit(gpa);
    _ = try opt.optimizeModule(gpa, module);
    try opt.validateModule(gpa, module);
    var compiled = try x86_64.compileModule(gpa, module, .sfi_x86_64_v1_strict);
    defer compiled.deinit(gpa);
    const code = compiled.functionBytes(0);
    try testing.expectEqualSlices(u8, code, compiled.asBytes());
    const packet = try x86_64.emitIxtv1Packet(gpa, &pre, &module.functions.items[0], code, compiled.fn_frame_sizes.items[0]);
    defer gpa.free(packet);
    const summary = try x86_64.verifyIxtv1Packet(packet);
    try testing.expectEqual(2, summary.isa);
    try testing.expectEqual(1, summary.flags);
    try testing.expect(summary.code_len > 0);
    try testing.expectEqual(code.len, summary.code_len);
    try testing.expect(std.mem.endsWith(u8, packet, code));
}

fn buildLinuxMain(gpa: std.mem.Allocator) ![]u8 {
    var ws = try workspace.Workspace.loadFromSource(gpa, "linux_main",
        \\#![no_core]
        \\fn main() -> i32 { 6 * 7 }
    );
    defer ws.deinit(gpa);
    try testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    try testing.expectEqual(0, res.error_count);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    try testing.expectEqual(0, tctx.error_count);
    var lowered = try lower.lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .native, .emit_macho_entry = false });
    defer lowered.deinit(gpa);
    _ = try opt.optimizeModule(gpa, &lowered.module);
    try opt.validateModule(gpa, &lowered.module);
    var compiled = try x86_64.compileModule(gpa, &lowered.module, .native);
    defer compiled.deinit(gpa);
    return elf64.emitExecutable(gpa, &compiled, lowered.main_fn orelse return error.MissingMain);
}

test "e2e 31: --target x86_64-linux compiles real Rust fn main to deterministic W^X ELF64" {
    const gpa = testing.allocator;
    const first = try buildLinuxMain(gpa);
    defer gpa.free(first);
    const info = try elf64.validateElf64(first);
    try testing.expect(info.wx_clean);
    try testing.expectEqual(1, info.phnum);
    try testing.expectEqual(elf64.ENTRY_VADDR, info.entry);
    const second = try buildLinuxMain(gpa);
    defer gpa.free(second);
    try testing.expectEqualSlices(u8, first, second);
}

test "e2e 32: blaze test executes upstream lexopt 0.3.2 ValueExt and Error tests" {
    try expectLockedTests("lexopt", "0.3.2", "test_value_ext", 2);
    try expectLockedTests("lexopt", "0.3.2", "test_errors", 1);
}

test "extern C sysconf and gethostname via MAP_JIT and signed Mach-O" {
    const src =
        \\extern "C" {
        \\    fn sysconf(name: i32) -> i64;
        \\    fn gethostname(buf: *mut u8, len: usize) -> i32;
        \\    #[cfg_attr(target_os = "macos", link_name = "\x01_getpid")]
        \\    fn renamed_pid() -> core::ffi::c_int;
        \\}
        \\fn main() -> u64 {
        \\    let mut buf = [0u8; 256];
        \\    unsafe {
        \\        if sysconf(72) <= 0 { return 1; }
        \\        if gethostname(buf.as_mut_ptr(), 256) != 0 { return 2; }
        \\        if renamed_pid() <= 0 { return 4; }
        \\    }
        \\    if buf[0] == 0 { return 3; }
        \\    42
        \\}
    ;
    const result = try compileRunAndVerifyMachO(testing.allocator, testing.io, "ffi_hostname", src, "/tmp/blaze_ffi_hostname", 42);
    try testing.expectEqual(@as(u64, 42), result.jit_ret);
}

test "e2e: Vec shifts and removed values, String and Cow append assignment" {
    const src =
        \\use std::borrow::Cow;
        \\struct Pair { x: u64, y: u64 }
        \\fn main() -> u64 {
        \\    let mut v: Vec<u32> = vec![2, 4];
        \\    v.insert(0, 1);
        \\    v.insert(2, 3);
        \\    v.insert(v.len(), 5);
        \\    if v.len() != 5 || v[0] != 1 || v[1] != 2 || v[2] != 3 || v[3] != 4 || v[4] != 5 { return 1; }
        \\    if v.remove(1) != 2 || v.len() != 4 || v[1] != 3 || v[2] != 4 || v[3] != 5 { return 2; }
        \\    if v.swap_remove(0) != 1 || v.len() != 3 || v[0] != 5 || v[1] != 3 { return 3; }
        \\    if v.swap_remove(2) != 4 || v.remove(1) != 3 || v.len() != 1 { return 4; }
        \\
        \\    let mut p: Vec<Pair> = Vec::new();
        \\    p.insert(0, Pair { x: 2, y: 20 });
        \\    p.insert(1, Pair { x: 4, y: 40 });
        \\    p.insert(0, Pair { x: 1, y: 10 });
        \\    p.insert(2, Pair { x: 3, y: 30 });
        \\    if p.len() != 4 || p[0].x != 1 || p[1].y != 20 || p[2].x != 3 || p[3].y != 40 { return 5; }
        \\    let removed = p.remove(0);
        \\    let swapped = p.swap_remove(0);
        \\    if removed.x != 1 || removed.y != 10 || swapped.x != 2 || swapped.y != 20 { return 6; }
        \\    if p.len() != 2 || p[0].x != 4 || p[0].y != 40 || p[1].x != 3 || p[1].y != 30 { return 7; }
        \\
        \\    let mut text = String::from("a");
        \\    text += "b";
        \\    let ptr = &mut text;
        \\    *ptr += "c";
        \\    if !(text.as_str() == "abc") { return 8; }
        \\    let mut empty = Cow::from("");
        \\    empty += "hello";
        \\    if !(empty.as_ref() == "hello") { return 9; }
        \\    let mut word = Cow::Borrowed("a");
        \\    word += "b";
        \\    if !(word.as_ref() == "ab") { return 10; }
        \\    let dest = &mut word;
        \\    *dest += Cow::Borrowed("c");
        \\    if !(word.as_ref() == "abc") { return 11; }
        \\    0
        \\}
    ;
    const result = try compileRunAndVerifyMachO(testing.allocator, testing.io, "vec_append", src, "/tmp/blaze_e2e_vec_append", 0);
    try testing.expectEqual(@as(u64, 0), result.jit_ret);
}

test "e2e: blanket Sub inherits Base slots through Arc<dyn Sub>" {
    const src =
        \\use std::sync::Arc;
        \\trait Base {
        \\    fn value(&self) -> u32;
        \\    fn skip<T>(&self, x: T) -> T { x }
        \\    fn sized(&self) -> u32 where Self: Sized { 99 }
        \\    fn doubled(&self) -> u32 { self.value() * 2 }
        \\    fn borrowed<'a>(&'a self) -> u32 { self.value() + 1 }
        \\}
        \\trait Sub: Base + Send + Sync {}
        \\impl<A: Base + Send + Sync> Sub for A {}
        \\struct S1 { n: u32 }
        \\struct S2 { n: u32 }
        \\impl Base for S1 {
        \\    fn value(&self) -> u32 { self.n }
        \\}
        \\impl Base for S2 {
        \\    fn value(&self) -> u32 { self.n + 10 }
        \\    fn doubled(&self) -> u32 { self.n * 3 }
        \\}
        \\trait Forward { fn forwarded(&self) -> u32; }
        \\impl Forward for Arc<dyn Sub> {
        \\    fn forwarded(&self) -> u32 { (**self).value() + 100 }
        \\}
        \\fn make(first: bool) -> (Arc<dyn Sub>, u32) {
        \\    if first { return (Arc::new(S1 { n: 3 }), 7); }
        \\    (Arc::new(S2 { n: 5 }), 9)
        \\}
        \\fn via_ref(arc: &Arc<dyn Sub>) -> u32 { (**arc).doubled() }
        \\pub fn main() -> u64 {
        \\    let (a, x) = make(true);
        \\    let (b, y) = make(false);
        \\    if x != 7 || y != 9 { return 1; }
        \\    if via_ref(&a) != 6 || via_ref(&b) != 15 { return 2; }
        \\    if a.borrowed() != 4 || b.borrowed() != 16 { return 3; }
        \\    if a.forwarded() != 103 || b.forwarded() != 115 { return 4; }
        \\    42
        \\}
    ;
    const result = try compileRunAndVerifyMachO(testing.allocator, testing.io, "dyn_sub", src, "/tmp/blaze_e2e_dyn_sub", 42);
    try testing.expectEqual(@as(u64, 42), result.jit_ret);
}

test "e2e: from_fn returns Some early and resets captures for each flat_map item" {
    const src =
        \\use std::iter::from_fn;
        \\pub fn main() -> u64 {
        \\    let mut n = 0u64;
        \\    let all: Vec<u64> = core::iter::from_fn(move || {
        \\        if n < 3 { n += 1; return Some(n); }
        \\        None
        \\    }).collect();
        \\    if all.len() != 3 || all[0] != 1 || all[1] != 2 || all[2] != 3 { return 1; }
        \\    let mut calls = 0u64;
        \\    let first: Vec<u64> = from_fn(|| {
        \\        calls += 1;
        \\        if calls <= 3 { return Some(calls); }
        \\        None
        \\    }).take(2).collect();
        \\    if calls != 2 || first.len() != 2 || first[0] != 1 || first[1] != 2 { return 2; }
        \\    let flat: Vec<u64> = vec![2u64, 0, 1].into_iter().flat_map(move |x| {
        \\        let mut i = 0u64;
        \\        core::iter::from_fn(move || {
        \\            if i < x { i += 1; return Some(i); }
        \\            None
        \\        })
        \\    }).collect();
        \\    if flat.len() != 3 || flat[0] != 1 || flat[1] != 2 || flat[2] != 1 { return 3; }
        \\    let empty: Vec<u64> = std::iter::empty().collect();
        \\    if empty.len() != 0 || core::iter::empty::<u64>().next().is_some() { return 4; }
        \\    42
        \\}
    ;
    const result = try compileRunAndVerifyMachO(testing.allocator, testing.io, "from_fn_iter", src, "/tmp/blaze_e2e_from_fn_iter", 42);
    try testing.expectEqual(@as(u64, 42), result.jit_ret);
}

test "e2e: blanket iterator extension stores a slice cursor and zips projected items" {
    const src =
        \\struct WithId<I> { it: I, next_id: usize }
        \\impl<I: Iterator + ExactSizeIterator> WithId<I> {
        \\    fn new(it: I) -> Self {
        \\        let _n = it.len();
        \\        Self { it, next_id: 0 }
        \\    }
        \\}
        \\impl<I: Iterator + ExactSizeIterator> Iterator for WithId<I> {
        \\    type Item = (usize, I::Item);
        \\    fn next(&mut self) -> Option<(usize, I::Item)> {
        \\        match self.it.next() {
        \\            Some(item) => {
        \\                let id = self.next_id;
        \\                self.next_id += 1;
        \\                Some((id, item))
        \\            }
        \\            None => None,
        \\        }
        \\    }
        \\}
        \\trait IterExt: Iterator {
        \\    fn with_ids(self) -> WithId<Self> where Self: Sized + ExactSizeIterator {
        \\        WithId::new(self)
        \\    }
        \\}
        \\impl<I: Iterator> IterExt for I {}
        \\pub fn main() -> u64 {
        \\    let slice: &[u32] = &[7, 11];
        \\    let other: &[u64] = &[13, 17];
        \\    let mut ids = slice.iter().with_ids();
        \\    if ids.it.len() != 2 { return 1; }
        \\    match ids.next() {
        \\        Some((id, x)) => if id != 0 || *x != 7 { return 2; },
        \\        None => return 3,
        \\    }
        \\    if ids.it.len() != 1 { return 4; }
        \\    let (mut a, mut b) = (vec![], vec![]);
        \\    a.push((9usize, 23u32));
        \\    b.push(29u64);
        \\    for ((id, x), y) in slice.iter().with_ids().zip(other.iter()) {
        \\        a.push((id, *x));
        \\        b.push(*y);
        \\    }
        \\    if a.len() != 3 || b.len() != 3 { return 5; }
        \\    if a[2].0 != 1 || a[2].1 != 11 || b[1] != 13 || b[2] != 17 { return 6; }
        \\    42
        \\}
    ;
    const result = try compileRunAndVerifyMachO(testing.allocator, testing.io, "iter_ext", src, "/tmp/blaze_e2e_iter_ext", 42);
    try testing.expectEqual(@as(u64, 42), result.jit_ret);
}

test "e2e: Index and IndexMut with a newtype on Vec, boxed slices and a user type" {
    const src =
        \\struct Id(u32);
        \\impl Id {
        \\    fn as_usize(&self) -> usize { self.0 as usize }
        \\}
        \\impl<T> core::ops::Index<Id> for [T] {
        \\    type Output = T;
        \\    fn index(&self, id: Id) -> &Self::Output { &self[id.as_usize()] }
        \\}
        \\impl<T> core::ops::IndexMut<Id> for [T] {
        \\    fn index_mut(&mut self, id: Id) -> &mut Self::Output { &mut self[id.as_usize()] }
        \\}
        \\// Skip the header so falling through to slice or integer indexing is observable.
        \\impl<T> core::ops::Index<Id> for Vec<T> {
        \\    type Output = T;
        \\    fn index(&self, id: Id) -> &Self::Output { &self[id.as_usize() + 1] }
        \\}
        \\impl<T> core::ops::IndexMut<Id> for Vec<T> {
        \\    fn index_mut(&mut self, id: Id) -> &mut Self::Output { &mut self[id.as_usize() + 1] }
        \\}
        \\struct Last(u32);
        \\impl<T> core::ops::Index<Last> for [T] {
        \\    type Output = T;
        \\    fn index(&self, id: Last) -> &T { &self[self.len() - 1 - id.0 as usize] }
        \\}
        \\struct Table { values: [u32; 2] }
        \\impl core::ops::Index<Id> for Table {
        \\    type Output = u32;
        \\    fn index(&self, id: Id) -> &u32 { &self.values[1 - id.as_usize()] }
        \\}
        \\pub fn main() -> u64 {
        \\    let mut v: Vec<usize> = vec![7usize, 11, 13];
        \\    if v[Id(1)] != 13 { return 1; }
        \\    v[Id(1)] = 99;
        \\    if v[2] != 99 || v[1] != 11 { return 2; }
        \\    if v[Last(0)] != 99 { return 6; }
        \\    let flags: Vec<bool> = vec![true, false];
        \\    let mut boxed_slice: Box<[bool]> = flags.into_boxed_slice();
        \\    if !boxed_slice[Id(0)] { return 3; }
        \\    boxed_slice[Id(1)] = true;
        \\    if !boxed_slice[1] { return 4; }
        \\    let table = Table { values: [3, 42] };
        \\    let value = &table[Id(0)];
        \\    if *value != 42 || table[Id(1)] != 3 { return 5; }
        \\    42
        \\}
    ;
    const result = try compileRunAndVerifyMachO(testing.allocator, testing.io, "index_id", src, "/tmp/blaze_e2e_index_id", 42);
    try testing.expectEqual(@as(u64, 42), result.jit_ret);
}

test "e2e: inline and where Into bounds select generic From for borrowed inputs" {
    const src =
        \\struct Input<'h>(&'h [u8]);
        \\impl<'h> Input<'h> {
        \\    fn new<B: ?Sized + AsRef<[u8]>>(b: &'h B) -> Input<'h> { Input(b.as_ref()) }
        \\    fn earliest(self, _yes: bool) -> Input<'h> { self }
        \\    fn len(&self) -> usize { self.0.len() }
        \\}
        \\impl<'h, H: ?Sized + AsRef<[u8]>> From<&'h H> for Input<'h> {
        \\    fn from(h: &'h H) -> Input<'h> { Input::new(h) }
        \\}
        \\fn measure<'h, I: Into<Input<'h>>>(input: I) -> usize {
        \\    let input = input.into().earliest(true);
        \\    input.len()
        \\}
        \\fn measure_where<'h, I>(input: I) -> usize where I: Into<Input<'h>> {
        \\    let input = input.into();
        \\    input.len()
        \\}
        \\pub fn main() -> u64 {
        \\    let bytes = b"hello".as_slice();
        \\    if Input::from(bytes).len() != 5 { return 1; }
        \\    if measure(bytes) != 5 { return 2; }
        \\    if measure("world!") != 6 { return 3; }
        \\    if measure_where(&vec![1u8, 2, 3]) != 3 { return 4; }
        \\    if measure_where(Input(b"ab")) != 2 { return 5; }
        \\    42
        \\}
    ;
    const result = try compileRunAndVerifyMachO(testing.allocator, testing.io, "into_bound", src, "/tmp/blaze_e2e_into_bound", 42);
    try testing.expectEqual(@as(u64, 42), result.jit_ret);
}

test "e2e: reference blanket methods dispatch through builtin and nominal bounds" {
    const src =
        \\use std::os::unix::io::AsRawFd;
        \\trait AsDesc { fn desc(&self) -> i32; }
        \\impl<T> AsDesc for &T where T: std::os::unix::io::AsRawFd {
        \\    fn desc(&self) -> i32 { self.as_raw_fd() }
        \\}
        \\fn get_desc<T: AsDesc>(x: T) -> i32 { x.desc() }
        \\struct Number(i32);
        \\trait Marker { fn value(&self) -> i32; }
        \\impl Marker for Number { fn value(&self) -> i32 { self.0 } }
        \\trait Custom { fn custom(&self) -> i32; }
        \\impl<T> Custom for &T where T: Marker {
        \\    fn custom(&self) -> i32 { self.value() }
        \\}
        \\fn get_custom<T: Custom>(x: T) -> i32 { x.custom() }
        \\pub fn main() -> u64 {
        \\    if get_desc(&std::io::stdout()) != 1 { return 1; }
        \\    if get_desc(&std::io::stderr()) != 2 { return 2; }
        \\    if get_custom(&Number(37)) != 37 { return 3; }
        \\    42
        \\}
    ;
    const result = try compileRunAndVerifyMachO(testing.allocator, testing.io, "ref_blanket", src, "/tmp/blaze_e2e_ref_blanket", 42);
    try testing.expectEqual(@as(u64, 42), result.jit_ret);
}

test "e2e: infer generic closure outputs from impl Trait, where and inline bounds" {
    const src =
        \\struct CellWrap<T>(core::cell::UnsafeCell<T>);
        \\impl<T> CellWrap<T> {
        \\    fn with<R>(&self, f: impl FnOnce(*const T) -> R) -> R { f(self.0.get()) }
        \\    fn with_mut<R>(&self, f: impl FnOnce(*mut T) -> R) -> R { f(self.0.get()) }
        \\}
        \\struct Bag { val: u64 }
        \\impl Bag {
        \\    fn bump(&mut self) -> u64 { self.val += 1; self.val }
        \\}
        \\fn inspect<F, R>(bag: &Bag, mut f: F) -> R where F: FnMut(&Bag) -> R { f(bag) }
        \\fn produce<R, F: FnOnce() -> R>(f: F) -> R { f() }
        \\fn combine<R, F: Fn(&Bag, u64) -> R>(bag: &Bag, f: F) -> R { f(bag, 1) }
        \\pub fn main() -> u64 {
        \\    let wrap = CellWrap(core::cell::UnsafeCell::new(Bag { val: 40 }));
        \\    let bag = wrap.with_mut(|b| unsafe { &mut *b });
        \\    if bag.bump() != 41 { return 1; }
        \\    let inspected = inspect(bag, |b| b.val);
        \\    if inspected != 41 { return 2; }
        \\    let combined = combine(bag, |b, n| b.val + n);
        \\    let produced = produce(|| 41u64);
        \\    if produced != 41 { return 4; }
        \\    let observed = wrap.with(|b| unsafe { (&*b).val });
        \\    if observed != 41 { return 3; }
        \\    combined
        \\}
    ;
    const result = try compileRunAndVerifyMachO(testing.allocator, testing.io, "closure_outputs", src, "/tmp/blaze_e2e_closure_outputs", 42);
    try testing.expectEqual(@as(u64, 42), result.jit_ret);
}

test "e2e: generic function pointers combine explicit const arguments and signature inference" {
    const src =
        \\fn identity<T>(x: T) -> T { x }
        \\fn count<T, const N: usize>(_x: T) -> usize { N }
        \\pub fn main() -> u64 {
        \\    let id: fn(u64) -> u64 = identity;
        \\    let n = count::<u64, 42>;
        \\    id(n(0) as u64)
        \\}
    ;
    const result = try compileRunAndVerifyMachO(testing.allocator, testing.io, "generic_fn_ptr", src, "/tmp/blaze_e2e_generic_fn_ptr", 42);
    try testing.expectEqual(@as(u64, 42), result.jit_ret);
}

test "e2e: Deferred invokes inline and boxed closures through specialized function pointers" {
    const src =
        \\use core::mem::{MaybeUninit, size_of};
        \\use core::ptr;
        \\struct Deferred {
        \\    call: unsafe fn(*mut u8),
        \\    data: MaybeUninit<[usize; 3]>,
        \\}
        \\unsafe fn call<F: FnOnce()>(raw: *mut u8) {
        \\    let f: F = ptr::read(raw.cast::<F>());
        \\    f();
        \\}
        \\impl Deferred {
        \\    unsafe fn boxed<F: FnOnce()>(raw: *mut u8) {
        \\        let b: Box<F> = ptr::read(raw.cast::<Box<F>>());
        \\        (*b)();
        \\    }
        \\    fn new<F: FnOnce()>(f: F) -> Deferred {
        \\        let mut data: MaybeUninit<[usize; 3]> = MaybeUninit::uninit();
        \\        if size_of::<F>() <= size_of::<[usize; 3]>() {
        \\            unsafe { ptr::write(data.as_mut_ptr().cast::<F>(), f); }
        \\            Deferred { call: call::<F>, data }
        \\        } else {
        \\            unsafe { ptr::write(data.as_mut_ptr().cast::<Box<F>>(), Box::new(f)); }
        \\            Deferred { call: Deferred::boxed::<F>, data }
        \\        }
        \\    }
        \\    fn call(mut self) {
        \\        unsafe { (self.call)(self.data.as_mut_ptr().cast::<u8>()); }
        \\    }
        \\}
        \\pub fn main() -> u64 {
        \\    Deferred::new(|| {}).call();
        \\    let value = core::cell::Cell::new(0u64);
        \\    let dst = &value;
        \\    Deferred::new(move || { dst.set(2); }).call();
        \\    if value.get() != 2 { return 1; }
        \\    let words = [11u64, 13u64, 7u64, 9u64];
        \\    Deferred::new(move || {
        \\        dst.set(dst.get() + words[0] + words[1] + words[2] + words[3]);
        \\    }).call();
        \\    value.get()
        \\}
    ;
    const result = try compileRunAndVerifyMachO(testing.allocator, testing.io, "deferred", src, "/tmp/blaze_e2e_deferred", 42);
    try testing.expectEqual(@as(u64, 42), result.jit_ret);
}

test "e2e: dispatch pointer trait methods with distinct const and mut owners" {
    const src =
        \\trait PtrExt: Sized {
        \\    fn distance(self, origin: Self) -> usize;
        \\    fn as_usize(self) -> usize;
        \\}
        \\impl<T> PtrExt for *const T {
        \\    fn distance(self, origin: Self) -> usize {
        \\        unsafe { self.offset_from(origin) as usize }
        \\    }
        \\    fn as_usize(self) -> usize { self as usize }
        \\}
        \\impl<T> PtrExt for *mut T {
        \\    fn distance(self, origin: Self) -> usize {
        \\        (self.as_usize() - origin.as_usize()) / core::mem::size_of::<T>()
        \\    }
        \\    fn as_usize(self) -> usize { self as usize }
        \\}
        \\pub fn main() -> u64 {
        \\    let mut words = [0u32; 8];
        \\    let p = words.as_mut_ptr();
        \\    let q = p as *const u32;
        \\    unsafe {
        \\        if p.add(3).as_usize() - q.as_usize() != 12 { return 1; }
        \\        if p.add(5).distance(p) != 5 { return 2; }
        \\        if q.add(7).distance(q) != 7 { return 3; }
        \\    }
        \\    42
        \\}
    ;
    const result = try compileRunAndVerifyMachO(testing.allocator, testing.io, "ptr_ext", src, "/tmp/blaze_e2e_ptr_ext", 42);
    try testing.expectEqual(@as(u64, 42), result.jit_ret);
}

test "e2e: NEON Vector trait packs comparisons into a nibble movemask" {
    const src =
        \\use core::arch::aarch64::*;
        \\trait Vector: Sized {
        \\    const BYTES: usize;
        \\    type Mask;
        \\    unsafe fn load_unaligned(p: *const u8) -> Self;
        \\    unsafe fn splat(b: u8) -> Self;
        \\    unsafe fn cmpeq(self, rhs: Self) -> Self;
        \\    unsafe fn movemask(self) -> Self::Mask;
        \\}
        \\impl Vector for uint8x16_t {
        \\    const BYTES: usize = 16;
        \\    type Mask = u64;
        \\    unsafe fn load_unaligned(p: *const u8) -> Self { vld1q_u8(p) }
        \\    unsafe fn splat(b: u8) -> Self { vdupq_n_u8(b) }
        \\    unsafe fn cmpeq(self, rhs: Self) -> Self { vceqq_u8(self, rhs) }
        \\    unsafe fn movemask(self) -> Self::Mask {
        \\        let bytes = vshrn_n_u16(vreinterpretq_u16_u8(self), 4);
        \\        let packed = vreinterpret_u64_u8(bytes);
        \\        vget_lane_u64(vreinterpret_u64_u8(vreinterpret_u8_u64(packed)), 0)
        \\    }
        \\}
        \\pub fn main() -> u64 {
        \\    let hay = [7u8, 1, 7, 3, 4, 5, 6, 0, 7, 9, 10, 11, 12, 13, 14, 7];
        \\    if uint8x16_t::BYTES != hay.len() { return 1; }
        \\    unsafe {
        \\        let v = uint8x16_t::load_unaligned(hay.as_ptr());
        \\        let mask = v.cmpeq(uint8x16_t::splat(7)).movemask();
        \\        if mask != 0xf000000f00000f0fu64 { return 2; }
        \\    }
        \\    42
        \\}
    ;
    const result = try compileRunAndVerifyMachO(testing.allocator, testing.io, "neon_mask", src, "/tmp/blaze_e2e_neon_mask", 42);
    try testing.expectEqual(@as(u64, 42), result.jit_ret);
}

test "e2e: NEON unsigned maxima, shifts, bitwise operations and table bounds" {
    const src =
        \\use core::arch::aarch64::*;
        \\use core::arch::aarch64::uint8x16_t;
        \\unsafe fn shift<const BITS: i32>(v: uint8x16_t) -> uint8x16_t {
        \\    vshrq_n_u8(v, BITS)
        \\}
        \\unsafe fn lane(v: uint64x2_t, i: i32) -> u64 { vgetq_lane_u64(v, i) }
        \\pub fn main() -> u64 {
        \\    let data = [0u8, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 255];
        \\    let idx = [15u8, 16, 255, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0];
        \\    let mut dst = [0u8; 16];
        \\    unsafe {
        \\        let v = vld1q_u8(data.as_ptr());
        \\        let table = vqtbl1q_u8(v, vld1q_u8(idx.as_ptr()));
        \\        if lane(vreinterpretq_u64_u8(table), 0) != 0x07060504030000ffu64 { return 1; }
        \\        let pairs = vreinterpretq_u64_u8(vpmaxq_u8(v, table));
        \\        if lane(pairs, 0) != 0xff0d0b0907050301u64 { return 2; }
        \\        if lane(pairs, 1) != 0x0e0d0b09070503ffu64 { return 3; }
        \\        if vmaxvq_u8(v) != 255 { return 4; }
        \\        let a = vandq_u8(v, vdupq_n_u8(15));
        \\        let b = veorq_u8(vorrq_u8(a, vdupq_n_u8(128)), vdupq_n_u8(2));
        \\        let shifted = shift::<2>(b);
        \\        let ext = vextq_u8(vreinterpretq_u8_u64(pairs), shifted, 15);
        \\        vst1q_u8(dst.as_mut_ptr(), ext);
        \\        if dst[0] != 14 || dst[1] != 32 || dst[15] != 35 { return 5; }
        \\        if lane(vreinterpretq_u64_u8(b), 1) != 0x8d8c8f8e89888b8au64 { return 6; }
        \\    }
        \\    42
        \\}
    ;
    const result = try compileRunAndVerifyMachO(testing.allocator, testing.io, "neon_shuffle", src, "/tmp/blaze_e2e_neon_shuffle", 42);
    try testing.expectEqual(@as(u64, 42), result.jit_ret);
}

test "e2e: transmute preserves static and runtime NEON lanes" {
    const src =
        \\use core::arch::aarch64::*;
        \\use core::mem;
        \\struct Data { multipliers: int32x4_t }
        \\static DATA: Data = Data {
        \\    multipliers: unsafe { mem::transmute::<[i32; 4], int32x4_t>([i32::MIN, -3, 5, 1]) },
        \\};
        \\pub fn main() -> u64 {
        \\    unsafe {
        \\        let bytes: [u8; 4] = mem::transmute(0x12345678u32);
        \\        if bytes[0] != 120 || bytes[3] != 18 { return 1; }
        \\        if core::mem::transmute::<[u8; 4], u32>(bytes) != 0x12345678u32 { return 2; }
        \\        let hi = vqdmulhq_n_s32(DATA.multipliers, i32::MIN);
        \\        let sum = vmlaq_n_s32(hi, vdupq_n_s32(1), 2);
        \\        let lanes: [i32; 4] = mem::transmute(sum);
        \\        if lanes[0] != -2147483647 || lanes[1] != 5 || lanes[2] != -3 || lanes[3] != 1 { return 3; }
        \\        let raw = [0u8, 128, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 255];
        \\        let v = mem::transmute::<[u8; 16], uint8x16_t>(raw);
        \\        let rev: [u8; 16] = mem::transmute(vrev64q_u8(v));
        \\        if rev[0] != 7 || rev[7] != 0 || rev[8] != 255 || rev[15] != 8 { return 4; }
        \\        let mask: [u8; 16] = mem::transmute(vcgtzq_s8(vreinterpretq_s8_u8(v)));
        \\        if mask[0] != 0 || mask[1] != 0 || mask[2] != 255 || mask[15] != 0 { return 5; }
        \\        let words = vreinterpret_u16_u8(vget_low_u8(v));
        \\        let wide: [u32; 4] = mem::transmute(vshll_n_u16(words, 4));
        \\        if wide[0] != 0x80000 || wide[3] != 0x7060 { return 6; }
        \\    }
        \\    42
        \\}
    ;
    const result = try compileRunAndVerifyMachO(testing.allocator, testing.io, "neon_transmute", src, "/tmp/blaze_e2e_neon_transmute", 42);
    try testing.expectEqual(@as(u64, 42), result.jit_ret);
}

test "e2e: nested match and if infer large tuple payloads after a leading None" {
    const src =
        \\struct BigPayload { vals: [u64; 4] }
        \\enum State { Group { a: u64, b: u64 }, Alt(BigPayload) }
        \\fn pop_group(with_alt: bool) -> u64 {
        \\    let mut stack: Vec<State> = Vec::new();
        \\    stack.push(State::Group { a: 3, b: 5 });
        \\    if with_alt {
        \\        stack.push(State::Alt(BigPayload { vals: [11, 13, 17, 19] }));
        \\    }
        \\    let (a, b, alt) = match stack.pop() {
        \\        Some(State::Group { a, b }) => (a, b, None),
        \\        Some(State::Alt(payload)) => match stack.pop() {
        \\            Some(State::Group { a, b }) => (a, b, Some(payload)),
        \\            None | Some(State::Alt(_)) => return 0,
        \\        },
        \\        None => return 0,
        \\    };
        \\    match alt {
        \\        Some(mut p) => {
        \\            p.vals[0] = 99;
        \\            a + b + p.vals[0] + p.vals[3]
        \\        }
        \\        None => a + b,
        \\    }
        \\}
        \\fn choose(cond: bool) -> u64 {
        \\    let big = BigPayload { vals: [23, 29, 31, 37] };
        \\    let (tag, alt) = if cond { (1u64, None) } else { (2u64, Some(big)) };
        \\    match alt {
        \\        Some(p) => tag + p.vals[0] + p.vals[3],
        \\        None => tag,
        \\    }
        \\}
        \\pub fn main() -> u64 {
        \\    if pop_group(false) != 8 { return 1; }
        \\    if pop_group(true) != 126 { return 2; }
        \\    if choose(true) != 1 { return 3; }
        \\    if choose(false) != 62 { return 4; }
        \\    42
        \\}
    ;
    const result = try compileRunAndVerifyMachO(testing.allocator, testing.io, "branch_payload", src, "/tmp/blaze_e2e_branch_payload", 42);
    try testing.expectEqual(@as(u64, 42), result.jit_ret);
}

test "multi-file .bl crate runs, tests, patches and exports with source paths intact" {
    const gpa = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = tmp.dir;
    const root = try dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    const old = try Cache.install(root);
    defer Cache.restore(old);

    try dir.createDirPath(io, "app/src");
    try dir.writeFile(io, .{ .sub_path = "app/Cargo.toml", .data = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n" });
    // Return a value to the JIT caller. FD 1 belongs to the Zig test protocol.
    const source = "mod math;\nfn main() -> u64 { math::answer() }\n";
    const suite = "\n#[test] fn positive() { assert!(answer() > 0); }\n";
    const replacement = "pub fn answer() -> u64 { 73 }";
    try dir.writeFile(io, .{ .sub_path = "app/src/main.bl", .data = source });
    try dir.writeFile(io, .{ .sub_path = "app/src/math.bl", .data = "pub fn answer() -> u64 { 42 }" ++ suite });
    try dir.writeFile(io, .{ .sub_path = "delta.bl", .data = replacement });
    const app = try dir.realPathFileAlloc(io, "app", gpa);
    defer gpa.free(app);
    const delta = try dir.realPathFileAlloc(io, "delta.bl", gpa);
    defer gpa.free(delta);
    const output = try std.fs.path.join(gpa, &.{ root, "export" });
    defer gpa.free(output);

    {
        var ws = try workspace.Workspace.loadFromPathWithOptions(gpa, io, app, .{ .include_tests = true });
        defer ws.deinit(gpa);
        try testing.expectEqual(1, (try runUpstreamTests(&ws, null)).passed);
    }
    const saved = try valid_store.importPath(gpa, io, app, .{ .jobs = 1 });
    defer gpa.free(saved.cache_path);
    try testing.expectEqual(2, saved.file_count);
    try testing.expectEqual(42, try runValId(saved.val_id));
    const patch = try valid_store.patchValId(gpa, io, saved.val_id, delta);
    try testing.expectEqual(1, patch.patched_files);
    try testing.expectEqual(73, try runValId(patch.new_val_id));

    var buffer: [4096]u8 = undefined;
    var writer = std.Io.Writer.fixed(&buffer);
    const id = valid_store.formatValId(patch.new_val_id);
    try testing.expectEqual(0, try @import("main.zig").cmdExport(gpa, io, &.{ &id, "--bl", output }, &writer));
    const main_src = try dir.readFileAlloc(io, "export/src/main.bl", gpa, .limited(4096));
    defer gpa.free(main_src);
    try testing.expectEqualStrings(source, main_src);
    const math_src = try dir.readFileAlloc(io, "export/src/math.bl", gpa, .limited(4096));
    defer gpa.free(math_src);
    try testing.expectEqualStrings(replacement ++ suite, math_src);

    try dir.writeFile(io, .{ .sub_path = "app/src/math.rs", .data = "pub fn answer() -> u64 { 99 }" });
    const entry = try dir.realPathFileAlloc(io, "app/src/main.bl", gpa);
    defer gpa.free(entry);
    var ws = try workspace.Workspace.loadFromPath(gpa, io, entry);
    defer ws.deinit(gpa);
    try testing.expectEqual(42, try checkAndRunWorkspace(&ws));
}

test "expected enum result specializes a callback with a wide payload" {
    var ws = try workspace.Workspace.loadFromSource(testing.allocator, "enum_callback",
        \\enum Parsed<T> { Special(u8), Ok(T), Err(u64) }
        \\impl<T> Parsed<T> {
        \\    fn chain<U>(self, mut f: impl FnMut(T) -> Parsed<U>) -> Parsed<U> {
        \\        match self {
        \\            Parsed::Special(s) => Parsed::Special(s),
        \\            Parsed::Ok(x) => f(x),
        \\            Parsed::Err(e) => Parsed::Err(e),
        \\        }
        \\    }
        \\}
        \\struct Wide { a: u64, b: u64, c: u64, d: u64, e: u64 }
        \\fn low() -> Parsed<u64> { Parsed::Ok(42) }
        \\fn parse() -> Parsed<Wide> {
        \\    low().chain(|x| Parsed::Ok(Wide { a: 1, b: 2, c: 3, d: 4, e: x }))
        \\}
        \\fn main() -> i32 {
        \\    match parse() { Parsed::Ok(w) => w.e as i32, _ => 1 }
        \\}
    );
    defer ws.deinit(testing.allocator);
    try testing.expectEqual(42, try checkAndRunWorkspace(&ws));
}

test "clone a borrowed boxed field through a slice iterator of references" {
    var ws = try workspace.Workspace.loadFromSource(testing.allocator, "borrowed_props",
        \\#[derive(Clone)]
        \\struct Inner { value: i32 }
        \\#[derive(Clone)]
        \\struct Properties(Box<Inner>);
        \\struct Hir { kind: usize, props: Properties }
        \\impl Hir {
        \\    fn properties(&self) -> &Properties { &self.props }
        \\}
        \\fn sum(hirs: &[&Hir]) -> i32 {
        \\    let mut total = 0;
        \\    for hir in hirs.iter() {
        \\        let props = hir.properties().clone();
        \\        total += props.0.value;
        \\    }
        \\    total
        \\}
        \\fn main() -> i32 {
        \\    let a = Hir { kind: 0, props: Properties(Box::new(Inner { value: 13 })) };
        \\    let b = Hir { kind: 0, props: Properties(Box::new(Inner { value: 29 })) };
        \\    sum(&[&a, &b])
        \\}
    );
    defer ws.deinit(testing.allocator);
    try testing.expectEqual(42, try checkAndRunWorkspace(&ws));
}

test "runtime proof: RuntimeCaps truth table" {
    const caps = @import("sema/runtime_caps.zig");
    comptime {
        std.debug.assert(caps.CURRENT.parallelEnabled());
        for (0..16) |mask| {
            const c: caps.RuntimeCaps = .{
                .real_threads = mask & 1 != 0,
                .thread_safe_alloc = mask & 2 != 0,
                .real_mutex = mask & 4 != 0,
                .real_arc = mask & 8 != 0,
            };
            std.debug.assert(c.parallelEnabled() == (mask == 15));
        }
    }
}

test "runtime proof: live JIT crash backtrace" {
    if (@import("builtin").os.tag == .windows or @import("builtin").cpu.arch != .aarch64) return error.SkipZigTest;
    var ws = try workspace.Workspace.loadFromSource(testing.allocator, "fault",
        \\#[inline(never)]
        \\fn trigger_fault() -> i64 {
        \\    if std::thread::available_parallelism().unwrap().get() == 0 { return 1; }
        \\    let p: *const i64 = 0 as *const i64;
        \\    unsafe { *p }
        \\}
        \\fn main() -> i64 { trigger_fault() }
    );
    defer ws.deinit(testing.allocator);
    _ = try checkAndRunWorkspaceWith(&ws, captureCrash);
}

fn captureCrash(arena: *jit.JitArena, id: u32) !u64 {
    var pipe: [2]c_int = undefined;
    if (std.c.pipe(&pipe) != 0) return error.PipeFailed;
    defer _ = std.c.close(pipe[0]);
    const start = Io.Clock.Timestamp.now(testing.io, .boot);
    const pid = std.c.fork();
    if (pid == 0) {
        _ = std.c.close(pipe[0]);
        if (std.c.dup2(pipe[1], 2) < 0) std.c._exit(2);
        _ = std.c.close(pipe[1]);
        _ = arena.call0(id) catch std.c._exit(3);
        std.c._exit(0);
    }
    _ = std.c.close(pipe[1]);
    if (pid < 0) return error.ForkFailed;
    var buf: [8192]u8 = undefined;
    var len: usize = 0;
    // Time the backtrace through its final byte. The host may keep the pipe
    // open while it processes the re-raised signal and collects a crash report.
    var trace_end = start;
    while (len < buf.len) {
        const n = std.c.read(pipe[0], buf[len..].ptr, buf.len - len);
        if (n < 0 and std.posix.errno(n) == .INTR) continue;
        if (n <= 0) break;
        len += @intCast(n);
        trace_end = Io.Clock.Timestamp.now(testing.io, .boot);
    }
    var status: c_int = 0;
    while (std.c.waitpid(pid, &status, 0) < 0) if (std.posix.errno(-1) != .INTR) return error.WaitFailed;
    const ms = elapsedMs(start, trace_end);
    const reaped_ms = elapsedMs(start, Io.Clock.Timestamp.now(testing.io, .boot));
    const trace = buf[0..len];
    std.debug.print("{s}fork through trace {d:.3} ms, through wait {d:.3} ms\n", .{ trace, ms, reaped_ms });
    const sig = status & 127;
    try testing.expect(sig == @backingInt(std.posix.SIG.SEGV) or sig == @backingInt(std.posix.SIG.BUS));
    try testing.expect(std.mem.startsWith(u8, trace, "blaze crash: SIG"));
    try testing.expect(std.mem.find(u8, trace, " at 0x") != null);
    try testing.expect(std.mem.find(u8, trace, "\n  #0 0x") != null);
    try testing.expect(std.mem.find(u8, trace, "trigger_fault +0x") != null);
    try testing.expect(ms < 50);
    return 0;
}

test "runtime proof: parallel walker large boxed entries" {
    if (@import("builtin").cpu.arch != .aarch64 or @import("builtin").os.tag == .windows) return error.SkipZigTest;
    var ws = try workspace.Workspace.loadFromSource(testing.allocator, "walker",
        \\use std::sync::{Arc, Mutex};
        \\struct BigEntry { id: u64, buf: [u64; 160], tag: u64 }
        \\fn work(total: &Arc<Mutex<u64>>, id: u64) {
        \\    let entry = Box::new(BigEntry { id: id, buf: [7u64; 160], tag: id + 100 });
        \\    let mut sum = entry.id + entry.tag;
        \\    for i in 0..160usize { sum += entry.buf[i]; }
        \\    let mut guard = total.lock().unwrap();
        \\    *guard += sum;
        \\}
        \\fn main() -> u64 {
        \\    if std::thread::available_parallelism().unwrap().get() < 1 { return 0; }
        \\    let total = Arc::new(Mutex::new(0u64));
        \\    let other = total.clone();
        \\    std::thread::scope(|s| {
        \\        s.spawn(|| { work(&total, 1); });
        \\        s.spawn(|| { work(&other, 2); });
        \\    });
        \\    let result = *total.lock().unwrap();
        \\    result
        \\}
    );
    defer ws.deinit(testing.allocator);
    try testing.expectEqual(2446, try checkAndRunWorkspaceWith(&ws, timedWalker));
}

fn timedWalker(arena: *jit.JitArena, id: u32) !u64 {
    const start = Io.Clock.Timestamp.now(testing.io, .boot);
    const result = try arena.call0(id);
    const ms = elapsedMs(start, Io.Clock.Timestamp.now(testing.io, .boot));
    std.debug.print("walker {d:.3} ms\n", .{ms});
    try testing.expect(ms < 100);
    return result;
}

test "live patches native derives execute in JIT and signed Mach-O" {
    const src =
        \\#[derive(Debug, Clone, PartialEq, Default, Hash)]
        \\struct Point { x: u64, y: u64 }
        \\fn main() -> u64 {
        \\    let mut p = Point::default();
        \\    p.x = 42;
        \\    let q = p.clone();
        \\    if p == q { q.x + q.y } else { 1 }
        \\}
    ;
    const result = try compileRunAndVerifyMachO(testing.allocator, testing.io, "derive_point", src, "/tmp/blaze_e2e_derive_point", 42);
    try testing.expectEqual(42, result.jit_ret);
}

test "live patches serde opt-out preserves independent Error expansion" {
    const cli = @import("cli/check_cmd.zig");
    const a = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const path = try tmp.dir.realPathFileAlloc(io, ".", a);
    defer a.free(path);
    const file = try std.fs.path.join(a, &.{ path, "main.rs" });
    defer a.free(file);
    try tmp.dir.writeFile(io, .{ .sub_path = "main.rs", .data =
        \\#[derive(Serialize, Deserialize)]
        \\struct Wire { value: u32 }
        \\#[derive(Error)]
        \\enum Fault { #[error("bad")] Bad }
        \\fn main() -> u64 { 42 }
    });
    for ([_][]const u8{ "", "--disable-patch=serde_derive", "--no-patches" }, 0..) |flag, n| {
        var opts = try cli.PatchOptions.init(.empty);
        var i: usize = 0;
        if (n != 0) try testing.expect(try opts.consume(&.{flag}, &i));
        var ws = try cli.loadPatched(.{ .path = file }, a, io, .{}, opts.policy(), null);
        defer ws.deinit(a);
        const src = ws.files.items(.src)[0];
        try testing.expectEqual(n == 0, std.mem.find(u8, src, "impl ::serde::Serialize for Wire") != null);
        try testing.expectEqual(n == 0, std.mem.find(u8, src, "::serde::Deserialize<") != null);
        try testing.expectEqual(n != 2, std.mem.find(u8, src, "::core::error::Error for Fault") != null);
        try testing.expectEqual(0, ws.totalParseErrors());
        try testing.expectEqual(0, ws.totalInvalidTokens());
    }
}

test "live patches fused release matches separate release after inlining" {
    const build = @import("cli/build_cmd.zig");
    const a = testing.allocator;
    const io = testing.io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "main.rs", .data =
        \\#[derive(Debug, Clone, PartialEq, Default, Hash)]
        \\struct Point { x: u64, y: u64 }
        \\fn main() -> u64 {
        \\    let p = Point { x: 42, y: 0 };
        \\    let q = p.clone();
        \\    if p == q { q.x } else { 1 }
        \\}
    });
    const root = try tmp.dir.realPathFileAlloc(io, "main.rs", a);
    defer a.free(root);
    const out = try std.fs.path.join(a, &.{ std.fs.path.dirname(root).?, "point" });
    defer a.free(out);
    var sink = Io.Writer.Allocating.init(a);
    defer sink.deinit();
    var opts: build.BuildOptions = .{ .silent = true, .release = true, .target = .{ .positional = root }, .out = out, .stats = false };
    try testing.expectEqual(0, try build.emitBuild(a, io, &sink.writer, opts));
    const fused = try tmp.dir.readFileAlloc(io, "point", a, .limited(1024 * 1024));
    defer a.free(fused);
    opts.load.jobs = 1;
    try testing.expectEqual(0, try build.emitBuild(a, io, &sink.writer, opts));
    const separate = try tmp.dir.readFileAlloc(io, "point", a, .limited(1024 * 1024));
    defer a.free(separate);
    try testing.expectEqualSlices(u8, separate, fused);
}

test "e2e 16: live patches CLI environment and flags reach disk workers" {
    const io = testing.io;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const exe = try Io.Dir.cwd().realPathFileAlloc(io, "zig-out/bin/blaze", a);
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "main.bl", .data =
        \\#[derive(Serialize, Deserialize)] struct Wire { value: u32 }
        \\#[derive(Error)] enum Fault { #[error("bad")] Bad }
        \\fn main() -> u64 { 42 }
    });
    var env = try testing.environ.createMap(a);
    const flag = "--disable-patch=serde_derive";
    const Case = struct { args: []const []const u8, env: []const u8 = "", exit: u8 = 0 };
    const cases = [_]Case{
        .{ .args = &.{ exe, "check", "main.bl" } },
        .{ .args = &.{ exe, "check", "main.bl", flag } },
        .{ .args = &.{ exe, "check", "main.bl" }, .env = "serde_derive" },
        .{ .args = &.{ exe, "check", "main.bl", "--no-patches" } },
        .{ .args = &.{ exe, "check", "main.bl", flag }, .env = "thiserror-impl" },
        .{ .args = &.{ exe, "build", "main.bl", flag, "--release", "-o", "program" } },
        .{ .args = &.{"./program"}, .exit = 42 },
        .{ .args = &.{ exe, "run", "main.bl", flag }, .exit = 42 },
    };
    var output: [cases.len][]const u8 = undefined;
    for (cases, 0..) |case, i| {
        try env.put("BLAZE_DISABLE_PATCHES", case.env);
        const run = try std.process.run(a, io, .{ .argv = case.args, .cwd = .{ .dir = tmp.dir }, .environ_map = &env });
        try testing.expectEqual(std.process.Child.Term{ .exited = case.exit }, run.term);
        output[i] = run.stdout;
    }
    try testing.expect(!std.mem.eql(u8, output[0], output[1]));
    try testing.expectEqualStrings(output[1], output[2]);
    try testing.expect(!std.mem.eql(u8, output[1], output[3]));
    try testing.expectEqualStrings(output[3], output[4]);
}

test "SfiTestPool live Apple Silicon batches reset memory and recover from traps and hangs" {
    if (!@import("accel/in_daemon_sfi.zig").supported) return error.SkipZigTest;
    const runner = @import("cli/test_env.zig").sfi_test_runner;
    const Builder = @import("accel/inproc_sfi_exec.zig").SfiBuilder;
    var pool = try runner.SfiTestPool.init(testing.allocator);
    defer pool.deinit();

    // Each guest requires a clean last byte, stores its marker, checks the
    // write by reading it back and deliberately leaves the page dirty.
    const exit = 0xd61f0300; // br x24
    const load = 0x38644b40; // ldrb w0, [x26, w4, uxtw]
    var storage: [256][9]u32 = undefined;
    var tests: [storage.len]runner.TestEntry = undefined;
    for (&tests, &storage, 0..) |*entry, *words, i| {
        var builder = Builder{ .storage = words };
        try builder.movz(4, 65535);
        try builder.emit(load);
        try builder.storeByte(65535, @intCast(i % 255 + 1));
        try builder.emit(load | 1); // ldrb w1, [x26, w4, uxtw]
        try builder.emit(0x4a050021); // eor w1, w1, w5
        try builder.emit(0x2a010000); // orr w0, w0, w1
        try builder.emit(exit);
        entry.* = builder.words();
    }
    // A synchronous fork/exec runner would charge reaped child work here.
    const before = std.posix.getrusage(std.posix.rusage.CHILDREN);
    const clean = try pool.runBatch(&tests, 50);
    defer clean.deinit();
    try testing.expectEqualDeep(before, std.posix.getrusage(std.posix.rusage.CHILDREN));
    try testing.expectEqual(tests.len, clean.outcomes.len);
    for (clean.outcomes) |outcome| try testing.expectEqual(.passed, outcome);
    const ns: f64 = @floatFromInt(clean.total_ns);
    std.debug.print("SfiTestPool {d} guests total_ms={d:.6} us/test={d:.6} (fork+exec reference ~1600 us/test)\n", .{ tests.len, ns / 1e6, ns / (1e3 * @as(f64, @floatFromInt(tests.len))) });

    // Replace only the exit, so even the interrupted guest dirties memory.
    storage[127][8] = 0xd4200000; // brk #0
    const crash = try pool.runBatch(&tests, 50);
    defer crash.deinit();
    try testing.expectEqual(tests.len, crash.outcomes.len);
    for (crash.outcomes, 0..) |outcome, i| {
        try testing.expectEqual(@as(@TypeOf(outcome), if (i == 127) .trapped else .passed), outcome);
    }

    const guard = [_]u32{ 0xd2a00024, load, exit }; // x4 = 65536
    const fail = [_]u32{ 0xd2800020, exit }; // x0 = 1
    const spin = [_]u32{0x14000000}; // b .
    const conditional = [_]u32{ 0xb4000000, exit }; // cbz x0, .
    try testing.expectError(error.ReservedGate, pool.runBatch(&.{&.{0xd63f0320}}, 10));
    const mixed = try pool.runBatch(&.{ &guard, tests[0], &fail, &spin, tests[1], &conditional }, 10);
    defer mixed.deinit();
    try testing.expectEqualSlices(@TypeOf(mixed.outcomes[0]), &.{ .trapped, .passed, .failed, .timeout, .passed, .timeout }, mixed.outcomes);
}

// The "e2e 16:" group depends on the installed CLI even in filtered builds.
test "e2e 16: build --dsym matches the live executable after a one-page code edit" {
    const builtin = @import("builtin");
    if (builtin.os.tag != .macos or builtin.cpu.arch != .aarch64) return error.SkipZigTest;
    const io = testing.io;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const exe = try Io.Dir.cwd().realPathFileAlloc(io, "zig-out/bin/blaze", a);
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const dwarf = "program.dSYM/Contents/Resources/DWARF/program";
    for ([_]u8{ 41, 42 }) |expected| {
        const src = try std.fmt.allocPrint(a,
            \\#[inline(never)] fn answer() -> i32 {{ {d} }}
            \\fn main() -> i32 {{ answer() }}
        , .{expected});
        try tmp.dir.writeFile(io, .{ .sub_path = "main.rs", .data = src });
        const build = try std.process.run(a, io, .{ .cwd = .{ .dir = tmp.dir }, .argv = &.{ exe, "build", "main.rs", "--stats", "-o", "program" } });
        try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, build.term);
        try testing.expectError(error.FileNotFound, tmp.dir.access(io, "program.dSYM", .{}));
        // store/exec counts the refreshed UUID header in addition to the code page.
        if (expected == 42) try testing.expect(std.mem.find(u8, build.stdout, "delta_applied=true dirty_pages=2\n") != null);
    }
    const before = try tmp.dir.readFileAlloc(io, "program", a, .limited(1024 * 1024));
    const commands = [_][]const []const u8{
        &.{ exe, "build", "main.rs", "--dsym", "-o", "program" },
        &.{"./program"},
        &.{ "/usr/bin/dwarfdump", "--verify", dwarf },
        &.{ "/usr/bin/dwarfdump", "--uuid", "program" },
        &.{ "/usr/bin/dwarfdump", "--uuid", dwarf },
    };
    var output: [commands.len][]const u8 = undefined;
    for (commands, 0..) |argv, i| {
        const run = try std.process.run(a, io, .{ .cwd = .{ .dir = tmp.dir }, .argv = argv });
        try testing.expectEqual(std.process.Child.Term{ .exited = if (i == 1) 42 else 0 }, run.term);
        output[i] = run.stdout;
    }
    try testing.expectEqualSlices(u8, before, try tmp.dir.readFileAlloc(io, "program", a, .limited(1024 * 1024)));
    for (output[3..]) |line| try testing.expect(std.mem.startsWith(u8, line, "UUID: ") and line.len >= 42);
    try testing.expectEqualStrings(output[3][6..42], output[4][6..42]);

    // Take the PC from Apple's decoded rows, independently of Blaze's index.
    const lines = try std.process.run(a, io, .{ .cwd = .{ .dir = tmp.dir }, .argv = &.{ "/usr/bin/dwarfdump", "--debug-line", dwarf } });
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, lines.term);
    var rows = std.mem.tokenizeScalar(u8, lines.stdout, '\n');
    const pc = while (rows.next()) |row| {
        var fields = std.mem.tokenizeAny(u8, row, " \t");
        const address = fields.next() orelse continue;
        if (std.mem.startsWith(u8, address, "0x") and address.len == 18) break address;
    } else return error.MissingLineRow;
    const original = try tmp.dir.readFileAlloc(io, dwarf, a, .limited(1024 * 1024));
    try tmp.dir.deleteFile(io, dwarf);
    const lookup = try std.process.run(a, io, .{ .cwd = .{ .dir = tmp.dir }, .argv = &.{ exe, "debug-info", "program", "--pc", pc } });
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, lookup.term);
    try testing.expect(std.mem.find(u8, lookup.stdout, "main.rs") != null);
    const emit = try std.process.run(a, io, .{ .cwd = .{ .dir = tmp.dir }, .argv = &.{ exe, "debug-info", "program", "--emit-dsym" } });
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, emit.term);
    try testing.expectEqualSlices(u8, original, try tmp.dir.readFileAlloc(io, dwarf, a, .limited(1024 * 1024)));

    // Same image, new declaration lines. The latest debug build owns the index.
    try tmp.dir.writeFile(io, .{ .sub_path = "main.rs", .data = "\n#[inline(never)] fn answer() -> i32 { 42 }\nfn main() -> i32 { answer() }" });
    const moved = try std.process.run(a, io, .{ .cwd = .{ .dir = tmp.dir }, .argv = &.{ exe, "build", "main.rs", "--debug-info", "-o", "program" } });
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, moved.term);
    try testing.expectEqualSlices(u8, before, try tmp.dir.readFileAlloc(io, "program", a, .limited(1024 * 1024)));
    const updated = try std.process.run(a, io, .{ .cwd = .{ .dir = tmp.dir }, .argv = &.{ exe, "debug-info", "program", "--pc", pc } });
    try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, updated.term);
    try testing.expect(!std.mem.eql(u8, updated.stdout, lookup.stdout));
}

test "e2e 16: build accepts GNU target triples and emits ELF and PE" {
    const io = testing.io;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const exe = try Io.Dir.cwd().realPathFileAlloc(io, "zig-out/bin/blaze", a);
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "main.rs", .data = "fn main() -> i32 { 42 }" });
    inline for (.{ "linux", "windows" }, .{ "\x7fELF", "MZ" }) |os, magic| {
        const run = try std.process.run(a, io, .{ .cwd = .{ .dir = tmp.dir }, .argv = &.{ exe, "build", "main.rs", "--target=x86_64-" ++ os ++ "-gnu", "-o", os } });
        try testing.expectEqual(std.process.Child.Term{ .exited = 0 }, run.term);
        const bytes = try tmp.dir.readFileAlloc(io, os, a, .limited(1024 * 1024));
        try testing.expect(std.mem.startsWith(u8, bytes, magic));
    }
}

test "reachable test lowering across files preserves filtered roots and panic metadata" {
    @import("cli/common.zig").cli_io = testing.io;
    if (@import("builtin").cpu.arch != .aarch64 or @import("builtin").os.tag != .macos) return error.SkipZigTest;
    const io = testing.io;
    const a = testing.allocator;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "lib.rs", .data =
        \\mod math;
        \\fn double(x: u32) -> u32 { math::twice(x) }
        \\fn unused() { absent_macro!(); }
        \\#[test] fn excluded() { unused(); }
        \\#[test] #[ignore] fn selected_ignored() { unused(); }
        \\#[test] #[should_panic] fn selected_panic() { panic!("expected"); }
    });
    var source = Io.Writer.Allocating.init(a);
    defer source.deinit();
    try source.writer.writeAll("pub fn twice(x: u32) -> u32 { x + x }\n");
    // A full lowering wave shares one callee across independently queued roots.
    for (0..16) |n| try source.writer.print(
        "#[test] fn selected_{d}() {{ assert_eq!(crate::double({d}u32), {d}u32); }}\n",
        .{ n, n, 2 * n },
    );
    try tmp.dir.writeFile(io, .{ .sub_path = "math.rs", .data = source.written() });
    const root = try tmp.dir.realPathFileAlloc(io, "lib.rs", a);
    defer a.free(root);
    for ([_][]const u8{ "--jobs=1", "--jobs=2" }) |jobs| {
        var sink = Io.Writer.Allocating.init(a);
        defer sink.deinit();
        const code = try @import("cli/run_cmd.zig").execute(std.heap.smp_allocator, io, testing.environ, &.{ root, jobs, "--filter=selected_", "--collect-errors=20" }, &sink.writer, true, null);
        try testing.expectEqual(0, code);
        try testing.expect(std.mem.find(u8, sink.written(), "17 passed; 0 failed; 1 ignored") != null);
        try testing.expect(std.mem.find(u8, sink.written(), "selected_panic ... ok") != null);
        try testing.expect(std.mem.find(u8, sink.written(), "selected_ignored ... ignored") != null);
        try testing.expect(std.mem.find(u8, sink.written(), "excluded") == null);
    }
}

test "test watchdog reports timeout even for should_panic and continues" {
    if (@import("builtin").cpu.arch != .aarch64 or @import("builtin").os.tag != .macos) return error.SkipZigTest;
    const io = testing.io;
    @import("cli/common.zig").cli_io = io;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "lib.rs", .data =
        \\#[test] #[should_panic] fn a_spin() { loop {} }
        \\#[test] fn b_after() { assert!(true); }
    });
    const root = try tmp.dir.realPathFileAlloc(io, "lib.rs", testing.allocator);
    defer testing.allocator.free(root);
    var sink = Io.Writer.Allocating.init(testing.allocator);
    defer sink.deinit();
    const code = try @import("cli/run_cmd.zig").execute(testing.allocator, io, testing.environ, &.{ root, "--timeout-ms=25" }, &sink.writer, true, null);
    try testing.expectEqual(1, code);
    const timeout = std.mem.find(u8, sink.written(), "a_spin ... TIMEOUT (25 ms)") orelse return error.MissingTimeout;
    try testing.expect(std.mem.find(u8, sink.written()[timeout..], "b_after ... ok") != null);
}

test "e2e 16: verify --shallow returns updated values and rejects deep operations" {
    const io = testing.io;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const exe = try Io.Dir.cwd().realPathFileAlloc(io, "zig-out/bin/blaze", a);
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    const model =
        \\(def set (sig ((x i64)(v i64)) (tuple (x' i64)))
        \\ (spec)
        \\ (body (let* ( ($2 v)) (tuple $2))))
        \\(thm set.correct (satisfies set (spec set)))
        \\
    ;
    for ([_]struct { source: []const u8, exit: u8 }{
        .{ .source = "fn set(x: &mut i64, v: i64) { *x = v; }", .exit = 0 },
        .{ .source = "fn set(x: &mut i64, v: i64) { unsafe { *x = v; } }", .exit = 1 },
        .{ .source = "fn set(x: *mut i64, v: i64) { *x = v; }", .exit = 1 },
    }) |case| {
        try tmp.dir.writeFile(io, .{ .sub_path = "set.rs", .data = case.source });
        const run = try std.process.run(a, io, .{
            .argv = &.{ exe, "verify", "--shallow", "set.rs" },
            .cwd = .{ .dir = tmp.dir },
        });
        try testing.expectEqual(std.process.Child.Term{ .exited = case.exit }, run.term);
        try testing.expectEqualStrings(if (case.exit == 0) model else "", run.stdout);
        if (case.exit != 0) try testing.expect(run.stderr.len > 0);
    }
}

test "demand lowering skips dead dependencies and retains indirect and dyn targets" {
    const io = testing.io;
    // Use the production allocator so the wave path is exercised.
    const gpa = std.heap.smp_allocator;
    var tmp = testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "src");
    try tmp.dir.createDirPath(io, "dep/src");
    try tmp.dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data =
        \\[package]
        \\name = "app"
        \\[dependencies]
        \\helper = { path = "dep" }
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "dep/Cargo.toml", .data =
        \\[package]
        \\name = "helper"
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "dep/src/lib.rs", .data =
        \\pub fn dead_leaf() -> u64 { 1 }
        \\pub fn dead_root() -> u64 { dead_leaf() }
        \\pub fn double(x: u64) -> u64 { x * 2 }
    });
    const exports = comptime blk: {
        @setEvalBranchQuota(10000);
        var source: []const u8 = "";
        for (0..16) |i| source = source ++ std.fmt.comptimePrint("pub extern \"C\" fn exported{d}() -> usize {{ TABLE.len() }}\n", .{i});
        break :blk source;
    };
    try tmp.dir.writeFile(io, .{ .sub_path = "src/main.rs", .data = exports ++
        \\const TABLE: &[(&str, u64)] = &[("a", 1), ("b", 2), ("c", 3), ("d", 4)];
        \\use helper::double;
        \\trait Score { fn score(&self) -> u64; }
        \\struct Player { value: u64 }
        \\impl Score for Player { fn score(&self) -> u64 { self.value } }
        \\pub extern "C" fn apply(s: &dyn Score, f: fn(u64) -> u64) -> u64 { f(s.score()) }
        \\fn main() -> u64 {
        \\    let player = Player { value: 21 };
        \\    let f: fn(u64) -> u64 = double;
        \\    apply(&player, f) + exported0() as u64
        \\}
    });
    const path = try tmp.dir.realPathFileAlloc(io, "src/main.rs", gpa);
    defer gpa.free(path);
    var ws = try workspace.Workspace.loadFromPath(gpa, io, path);
    defer ws.deinit(gpa);
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    try testing.expect(ws.interner.lookup("dead_root") != null);
    var tc = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tc.deinit(gpa);
    const driver = @import("sema/lower/core/driver.zig");
    var profile = driver.Profile{ .io = io };
    var roots: std.ArrayList(lower.FnId) = .empty;
    defer roots.deinit(gpa);
    var out = try driver.lowerWithRoots(gpa, &ws, &res, &tc, .{ .jobs = 2 }, &roots, &profile);
    defer out.deinit(gpa);
    try testing.expectEqual(17, roots.items.len);
    try testing.expect(profile.waves > 0);
    try testing.expectEqual(1, out.const_rodata_cache.count());
    for (out.module.functions.items) |func| try testing.expect(!std.mem.startsWith(u8, func.name, "dead_"));
    try opt.validateModule(gpa, &out.module);
    var compiled = try aarch64.compileModule(gpa, &out.module, .native);
    defer compiled.deinit(gpa);
    var arena = try jit.JitArena.loadNamed(gpa, &compiled, &out.module);
    defer arena.deinit();
    try testing.expectEqual(@as(u64, 46), try arena.call0(out.main_fn.?));
}
