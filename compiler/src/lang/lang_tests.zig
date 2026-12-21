//! Standalone source expansion and live driver conformance tests.
const std = @import("std");
const lang = @import("mod.zig");
const t = std.testing;
const a = t.allocator;
const S = []const u8;

fn expanded(src: S, required: []const S, forbidden: []const S) !void {
    const out = (try lang.expandBlazeSource(a, "test.bl", src)) orelse return error.NoExpansion;
    defer a.free(out);
    errdefer std.debug.print("expanded:\n{s}\n", .{out});
    for (required) |part| try t.expect(std.mem.indexOf(u8, out, part) != null);
    for (forbidden) |part| try t.expect(std.mem.indexOf(u8, out, part) == null);
}

test "ordinary sources bypass expansion even with no memory available" {
    var empty = std.heap.FixedBufferAllocator.init(&.{});
    const src =
        \\/* /* using cap */ comptime { 1 } */
        \\fn main() { let c = '}'; let s = r##" " #[blaze::linear] x.do "##; }
        \\// fn bad() -> Bad | Worse {}
        \\fn bits(x: u32) -> u32 { x | 1 }
    ;
    try t.expect(try lang.expandBlazeSource(empty.allocator(), "plain.bl", src) == null);
}

const caps =
    \\fn add(x: i64) -> i64 using bias: i64, n: i64 { x + bias + n }
    \\fn mid() -> i64 using bias: i64, n: i64 { add(4294967296) }
    \\fn main() -> i64 { provide bias = 10, n = 2 {
    \\    let first = mid(); let second = provide bias = 20 { mid() }; first + second
    \\} }
;
test "capability threading, shadowing and empty parameter lists" {
    try expanded(caps, &.{ "__cap_bias", "__cap_n" }, &.{ "using ", "provide ", "mid(," });
    try expanded("fn log(x:i64) using sink:i64 { sink + x; }", &.{"__cap_sink"}, &.{"using"});
}

const parse =
    \\struct ParseErr { code:i64 }
    \\struct RangeErr { limit:i64 }
    \\fn parse(x:i64) -> i64 | ParseErr { if x == 0 { return ParseErr { code: 9 }; } x }
;
const widening = parse ++
    \\fn wide(x:i64) -> i64 | ParseErr | RangeErr { parse(x) }
    \\fn bump(x:i64) -> i64 | ParseErr | RangeErr { let n = parse(x)?; n + 1 }
    \\fn main() -> i64 { let r = bump(0); match r { v:i64 => v, ParseErr { code } => code, RangeErr(e) => e.limit } }
;
test "canonical union declaration, widening and question propagation" {
    try expanded("#![no_std]\n" ++ widening, &.{ "#![no_std]", "enum __BlazeUnion_i64_ParseErr_RangeErr", "V_ParseErr", "V_i64", "V_RangeErr" }, &.{ "parse(x)?", "v:i64 =>" });
    try expanded(parse ++ "fn f() -> i64 { match parse(1) { Ok(v) => v, e: ParseErr => e.code } }", &.{"V_ParseErr"}, &.{"Ok(v)"});
}

const token =
    \\#[blaze::linear] pub struct Token { id:i64 }
    \\impl Token { fn close(self) {} fn read(&self) -> i64 { self.id } }
    \\fn make() -> Token { Token { id:42 } }
    \\fn consume(tok:Token) { tok.close(); }
;
const linear = token ++
    \\fn main() -> i64 { let t = make(); let n = t.read(); let u = t;
    \\if n > 0 { consume(u); } else { u.close(); } n }
;
test "linear transfers, methods, exhaustive joins and returns" {
    try expanded(linear, &.{"struct Token"}, &.{"#[blaze::linear]"});
    try expanded(token ++ "fn pass(t: Token) -> Token { return t; }", &.{"return t"}, &.{"#[blaze::linear]"});
    try expanded(token ++ "fn g(t:Token,x:i64){ match x { 1 => consume(t), _ => t.close() } }", &.{"match x"}, &.{});
}

const reflect =
    \\#[blaze::reflect] struct Point { x:i64, y:i64 }
    \\fn main() -> i64 { let p = Point { x:10, y:20 }; let mut sum:i64 = 0;
    \\inline for field in fields_of::<Point>() { sum += p.{field}; }
    \\inline for i in 0..4 { sum += i; } sum + field_count::<Point>() }
;
test "reflection metadata and generated columns" {
    try expanded(reflect, &.{ "p.x", "p.y" }, &.{ "inline for", "field_count", "blaze::reflect" });
    try expanded("#[blaze::reflect] struct P{x:i64} fn f(){ inline for f in fields_of::<P>() { let n=f.name; let i=f.index; } }", &.{ "\"x\"", "0" }, &.{ "f.index", "f.name" });
    try expanded("#![no_core]\n#[repr(soa)] pub struct Particle { x:i64, y:i64, mass:i64 }", &.{ "pub struct ParticleSoa", "xs_slice", "ys_slice", "masses_slice", "fn push", "fn get", "fn new", "fn len", "fn is_empty" }, &.{"repr(soa)"});
}

const factorial =
    \\comptime fn fact(n:i64) -> i64 { if n <= 1 { return 1; } return n * fact(n-1); }
    \\fn main() -> i64 { fact(5) + comptime { let mut n = 0; for i in 0..4 { n = n + i; } n } }
;
test "recursive folding, iteration, precedence and bounded evaluation" {
    try expanded(factorial, &.{ "120", "6" }, &.{ "comptime", "fact(5)" });
    try expanded("fn f()->i64 { comptime { let mut n=3; while n<9 { n=n+1; } if n==9 && !false { (n << 2) + 2*3 } else { 0 } } }", &.{"42"}, &.{"while"});
}

const region = "fn main() -> i64 { region tmp = Arena::new() { let k = tmp.alloc(42); tmp.get(k) } }";
const machine =
    \\machine fn counter(end:i64) -> i64 { let mut i:i64 = 0; while i < end { yield i; i += 1; } yield 40; }
    \\fn main() -> i64 { let mut c = counter(2); let a = c.do; let b = c.do; let d = c.do; a + b + d }
;
test "region cleanup and resumable machine state" {
    try expanded(region, &.{ "struct __BlazeArena", "tmp.reset()", "__blaze_reg", "fn with_capacity", "fn used" }, &.{"region tmp"});
    try expanded(machine, &.{ "__BlazeMachine_counter", "fn next", "c.next().unwrap()" }, &.{ "yield ", "c.do" });
}

const Bad = struct { err: lang.Error, src: S };
const bad = [_]Bad{
    .{ .err = error.MissingCapability, .src = "fn f() -> i64 using x:i64 { x } fn main()->i64 { f() }" },
    .{ .err = error.DuplicateCapability, .src = "fn f() using x:i64,x:i64 {} fn main(){}" },
    .{ .err = error.UnionMatchNotExhaustive, .src = parse ++ "fn main()->i64 { match parse(1) { i64(v) => v } }" },
    .{ .err = error.UnionTypeMismatch, .src = parse ++ "fn main()->i64 | RangeErr { parse(1) }" },
    .{ .err = error.UnionTypeMismatch, .src = parse ++ "fn main()->i64 | RangeErr { let v=parse(1)?; v }" },
    .{ .err = error.LinearNotConsumed, .src = token ++ "fn main(){ let t=make(); }" },
    .{ .err = error.LinearNotConsumed, .src = token ++ "fn main(){ let t=make(); return; }" },
    .{ .err = error.LinearUsedTwice, .src = token ++ "fn main(){ let t=make(); consume(t); t.read(); }" },
    .{ .err = error.LinearUsedTwice, .src = token ++ "fn main(){ let t=make(); t.close(); let x=t.id; }" },
    .{ .err = error.LinearBranchMismatch, .src = token ++ "fn main(){ let t=make(); if true { consume(t); } }" },
    .{ .err = error.LinearBranchMismatch, .src = token ++ "fn main(){ let t=make(); match 1 { 1 => consume(t), _ => {} } }" },
    .{ .err = error.ReflectUnknownStruct, .src = "fn main(){ inline for field in fields_of::<Missing>() {} }" },
    .{ .err = error.ComptimeEvalError, .src = "fn main(){ comptime { while true {} } }" },
    .{ .err = error.ComptimeEvalError, .src = "fn main(){ comptime { 9223372036854775807 + 1 } }" },
};
test "typed compile failures release intermediate storage" {
    for (bad) |case| {
        errdefer std.debug.print("source: {s}\n", .{case.src});
        const result = lang.expandBlazeSource(a, "bad.bl", case.src);
        defer if (result) |out| {
            if (out) |s| a.free(s);
        } else |_| {};
        try t.expectError(case.err, result);
    }
}

fn binary() !S {
    const ext = if (@import("builtin").os.tag == .windows) ".exe" else "";
    for ([_]S{ "zig-out/bin/blaze" ++ ext, "compiler/zig-out/bin/blaze" ++ ext }) |path| {
        std.Io.Dir.cwd().access(t.io, path, .{}) catch |err| switch (err) {
            error.FileNotFound => continue,
            else => return err,
        };
        return path;
    }
    return error.SkipZigTest;
}

fn live(src: S, expected: lang.Error!u64) !void {
    const exe = try binary();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "main.bl", .data = src });
    const path = try tmp.dir.realPathFileAlloc(t.io, "main.bl", a);
    defer a.free(path);
    const res = try std.process.run(a, t.io, .{ .argv = if (expected) |_| &.{ exe, "run", "--stats", path } else |_| &.{ exe, "check", path } });
    defer a.free(res.stdout);
    defer a.free(res.stderr);
    errdefer std.debug.print("{s}\n{s}\n{s}\n", .{ src, res.stdout, res.stderr });
    try t.expect(res.term == .exited);
    if (expected) |value| {
        const stat = try std.fmt.allocPrint(a, "blaze run: result={d} ", .{value});
        defer a.free(stat);
        try t.expect(std.mem.indexOf(u8, res.stderr, stat) != null);
        try t.expectEqual(@as(u8, @truncate(value)), res.term.exited);
    } else |err| {
        try t.expectEqual(@as(u8, 1), res.term.exited);
        try t.expect(std.mem.indexOf(u8, res.stderr, @errorName(err)) != null);
    }
}

test "JIT nested capabilities preserve all 64 bits" {
    try live(caps, 8589934626);
}
test "JIT union error payload" {
    try live(widening, 9);
}
test "JIT linear ownership" {
    try live(linear, 42);
}
test "JIT reflection" {
    try live(reflect, 38);
}
test "JIT folded constants" {
    try live(factorial, 126);
}
test "JIT arena" {
    try live(region, 42);
}
test "JIT machine loop" {
    try live(machine, 41);
}
test "driver rejects invalid sources" {
    for (bad) |case| try live(case.src, case.err);
}

fn allPasses(allocator: std.mem.Allocator) !void {
    const src = token ++ parse ++
        \\fn add(x:i64) -> i64 using bias:i64 { x + bias }
        \\fn main() -> i64 {
        \\    let tok = make(); consume(tok);
        \\    provide bias = comptime { 5 + 5 } {
        \\        match parse(32) { i64(v) => add(v), _ => 0 }
        \\    }
        \\}
    ;
    const out = (try lang.expandBlazeSource(allocator, "all.bl", src)) orelse return error.NoExpansion;
    defer allocator.free(out);
    try t.expect(std.mem.indexOf(u8, out, "__cap_bias") != null);
    try t.expect(std.mem.indexOf(u8, out, "V_i64") != null);
}

test "every pipeline allocation can fail without leaking" {
    try t.checkAllAllocationFailures(a, allPasses, .{});
}

test "JIT generated columns preserve row order" {
    try live(
        \\#[repr(soa)] pub struct Particle { x:i64, y:i64, mass:i64 }
        \\fn main() -> i64 {
        \\    let mut particles = ParticleSoa::new();
        \\    particles.push(Particle { x:2, y:4, mass:20 });
        \\    particles.push(Particle { x:3, y:5, mass:40 });
        \\    let p = particles.get(1);
        \\    p.mass + particles.xs_slice()[0]
        \\}
    , 42);
}
