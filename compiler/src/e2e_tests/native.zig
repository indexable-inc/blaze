const std = @import("std");
const testing = std.testing;
const workspace = @import("../sema/workspace/mod.zig");
const resolve = @import("../sema/resolve/mod.zig");
const typeck = @import("../sema/typeck.zig");
const lower = @import("../sema/lower.zig");
const jit = @import("../codegen/jit.zig");
const compileRunAndVerifyMachO = @import("../e2e_tests.zig").compileRunAndVerifyMachO;
const checkAndRunWorkspaceWith = @import("../e2e_tests.zig").checkAndRunWorkspaceWith;
const compileNative = @import("../e2e_tests.zig").compileNative;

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
    const Case = struct { name: []const u8, source: []const u8, sysroot: u32 };
    const cases = [_]Case{
        .{ .name = "nocore_min", .source = nocore_src, .sysroot = 0 },
        .{ .name = "nostd_min", .source = nostd_src, .sysroot = 1 },
    };
    var timings: [cases.len]f64 = undefined;
    inline for (cases, 0..) |case, i| {
        errdefer std.debug.print("minimal sysroot case {s}\n", .{case.name});
        const result = try compileRunAndVerifyMachO(gpa, io, case.name, case.source, "/tmp/blaze_e2e_" ++ case.name, 42);
        if (case.sysroot == 1) try testing.expect(result.sysroot_crates <= 1);
        try testing.expectEqual(case.sysroot, result.sysroot_crates);
        timings[i] = result.cold_ms;
    }

    std.debug.print(
        "\n[E2E-1] nocore_min: exit=42 sysroot_crates={d} cold={d:.3}ms | nostd_min: exit=42 sysroot_crates={d} cold={d:.3}ms\n",
        .{ cases[0].sysroot, timings[0], cases[1].sysroot, timings[1] },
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

    var compiled = try compileNative(gpa, &lowered.module);
    defer compiled.deinit(gpa);

    try @import("../e2e_tests.zig").requireArmJit();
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
    var compiled = try compileNative(gpa, &lowered.module);
    defer compiled.deinit(gpa);
    try @import("../e2e_tests.zig").requireArmJit();
    var arena = try jit.JitArena.loadNamed(gpa, &compiled, &lowered.module);
    defer arena.deinit();

    // 10 (signed_rem == -3) + 3 (u64::MAX-2..=u64::MAX) + (10+32+2+3=47) + 5 ("hello".len()) = 65
    try testing.expectEqual(@as(u64, 65), try arena.call0(lowered.main_fn.?));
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
    try testing.expectEqual(42, try checkAndRunWorkspaceWith(&ws, jit.JitArena.call0));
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
    try testing.expectEqual(42, try checkAndRunWorkspaceWith(&ws, jit.JitArena.call0));
}
