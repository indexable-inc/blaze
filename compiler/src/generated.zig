//! A program is a sequence of typed state transitions. Every transition
//! accepts and returns u32, so deleting any subsequence preserves typing.
const std = @import("std");
const mono = @import("rust/mono/mod.zig");
const opt = @import("ir/opt.zig");
const oracle = @import("ladder/generated.zig");
const A = std.mem.Allocator;
const S = []const u8;
const Form = enum { narrow, signed, wrap, saturate, overflow, float, layout, drop, closure, generic, loop, vector, capability };
const forms = std.enums.values(Form);
const Step = struct {
    form: Form,
    operand: u32,

    fn emit(step: Step, a: A, out: *std.ArrayList(u8), x: u32) !u32 {
        const k = step.operand;
        try out.print(a, "let x={{let k={d}u32;", .{k});
        const expression: S = switch (step.form) {
            .narrow => "x^(((x as u8 as u64)*(k as u16 as u64)) as u32)",
            .signed => "x^((k as i8 as i32) as u32)",
            .wrap => "wrapping_add(x,k)",
            .saturate => "saturating_add(x,k)",
            .overflow => "let r=add_with_overflow(x,k);r.0^(r.1 as u32)",
            .float => "x^(((k as f32)+0.5f32) as u32)",
            .layout => "let v=if x&1==0{E::A(E::A((k as u8,x)))}else{E::A(E::B(k))};match v{E::A(E::A((a,b)))=>a as u32^b,E::A(E::B(c))=>c,E::B(d)=>d}",
            .drop => "let mut y=x;{let d=D(&mut y,k);if x&1==0{consume(d);}}y",
            .closure => "let f=move |v:u32|v^k;f(x)",
            .generic => "id::<u32>(x^k)",
            .loop => "let mut i=0u32;let mut y=x;while i<(k&7){y=(y<<1)^(y>>31);i=i+1;}y",
            .vector => "unsafe(contract | transmute){let v=simd_add(V([x,k,x,k]),V([k,x,k,x]));let a:[u32;4]=transmute(v);a[2]}",
            .capability => "with mask=Mask(k){apply(x)}",
        };
        try out.appendSlice(a, expression);
        try out.appendSlice(a, "};\n");
        return switch (step.form) {
            .narrow => x ^ ((x & 255) * (k & 65535)),
            .signed => x ^ @as(u32, @bitCast(@as(i32, @as(i8, @bitCast(@as(u8, @truncate(k))))))),
            .wrap, .vector => x +% k,
            .saturate => x +| k,
            .overflow => (x +% k) ^ @as(u32, @intFromBool(x +% k < x)),
            .float => floatMix(x, k),
            .layout => if (x & 1 == 0) x ^ (k & 255) else k,
            .drop, .closure, .generic, .capability => x ^ k,
            .loop => std.math.rotl(u32, x, k & 7),
        };
    }

    fn floatMix(x: u32, k: u32) u32 {
        const y: f32 = @as(f32, @floatFromInt(k)) + 0.5;
        return x ^ (if (y >= 4294967296.0) @as(u32, 0xffffffff) else @as(u32, @intFromFloat(y)));
    }
};

const header = mono.closure_fixture[0..std.mem.find(u8, mono.closure_fixture, "#[unsafe(no_mangle)]").?] ++
    \\impl Duplicable for u32 {} impl Duplicable for bool {}
    \\#[lang="drop"] trait Drop{fn drop(&mut self);}
    \\#[lang="drop_glue"] fn glue<T>(_:&mut T){}
    \\#[rustc_intrinsic] const fn wrapping_add<T>(x:T,y:T)->T;
    \\#[rustc_intrinsic] const fn saturating_add<T>(x:T,y:T)->T;
    \\#[rustc_intrinsic] const fn add_with_overflow<T>(x:T,y:T)->(T,bool);
    \\
;
const portable =
    \\fn wrapping_add(x:u32,y:u32)->u32{x.wrapping_add(y)}
    \\fn saturating_add(x:u32,y:u32)->u32{x.saturating_add(y)}
    \\fn add_with_overflow(x:u32,y:u32)->(u32,bool){x.overflowing_add(y)}
    \\
;
const vector =
    \\#[lang="panic_bounds_check"] fn bounds(i:usize,n:usize)->!{loop{}}
    \\#[repr(simd)] struct V([u32;4]); impl Duplicable for V {}
    \\#[rustc_intrinsic] const unsafe(transmute) fn transmute<T,U>(x:T)->U;
    \\#[rustc_intrinsic] const unsafe(contract) fn simd_add<T>(x:T,y:T)->T;
    \\
;
const edges = [_]u32{ 0, 1, 127, 128, 255, 256, 65535, 65536, 16777215, 16777217, 0x7fffffff, 0x80000000, 0xffffffff };
const Program = struct {
    seed: u64,
    input: u32,
    steps: [12]Step = undefined,
    count: usize = 0,

    fn draw(seed: u64) Program {
        var random = std.Random.SplitMix64.init(seed);
        var p: Program = .{ .seed = seed, .input = @truncate(random.next()) };
        // Four bits per production. Half the draws disable it, the rest
        // assign exponentially spaced frequencies. Smith can mutate one
        // frequency without changing the stream of operands.
        var total: u32 = 0;
        var ends: [forms.len]u32 = undefined;
        for (&ends, 0..) |*end, i| {
            const nibble: u4 = @truncate(seed >> @intCast(i * 4));
            if (nibble < 8) total += @as(u32, 1) << @intCast(nibble);
            end.* = total;
        }
        if (total == 0) return p;
        p.count = 1 + random.next() % p.steps.len;
        for (p.steps[0..p.count]) |*step| {
            const ticket = random.next() % total;
            const value = random.next();
            for (ends, forms) |end, form| {
                if (ticket >= end) continue;
                step.* = .{ .form = form, .operand = if (value & 1 == 0) edges[(value >> 1) % edges.len] else @truncate(value >> 1) };
                break;
            } else unreachable;
        }
        return p;
    }

    fn has(p: *const Program, form: Form) bool {
        for (p.steps[0..p.count]) |step| if (step.form == form) return true;
        return false;
    }

    fn render(p: *const Program, a: A, rustc: bool) !oracle.Case {
        var out: std.ArrayList(u8) = .empty;
        try out.appendSlice(a, if (rustc) portable else header);
        if (p.has(.vector)) try out.appendSlice(a, vector);
        if (p.has(.capability)) try out.appendSlice(a, "struct Mask(u32);fn apply(x:u32)->u32 using mask:&Mask{x^mask.0}");
        if (p.has(.generic)) try out.appendSlice(a, "fn id<T>(x:T)->T{x}");
        if (p.has(.layout)) try out.appendSlice(a, "enum E<T>{A(T),B(u32)}");
        if (p.has(.drop)) {
            try out.appendSlice(a, "struct D(*mut u32,u32);impl Drop for D{fn drop(&mut self){unsafe");
            if (p.has(.capability)) try out.appendSlice(a, "(ptr)");
            try out.appendSlice(a, "{*self.0=*self.0^self.1;}}}fn consume(d:D){}");
        }
        try out.appendSlice(a, "fn checksum(x:u32)->u32{\n");
        var state = p.input;
        for (p.steps[0..p.count]) |step| state = try step.emit(a, &out, state);
        try out.appendSlice(a, "x}");
        return .{ .seed = p.seed, .input = p.input, .source = out.items, .expected = state };
    }
};

const native = @import("codegen/native.zig");
const ssa = @import("ir/ssa/mod.zig");
const Module = ssa.Module;
const Stage = enum { source, plain, build, size, speed, dev, release, diagnostics };
const Finding = struct {
    stage: Stage = .source,
    cause: anyerror = error.Unexpected,
    fault: [96]u8 = @splat(0),
    actual: u32 = 0,
    mismatch: Mismatch = .{},

    fn same(lhs: Finding, rhs: Finding) bool {
        return lhs.stage == rhs.stage and lhs.cause == rhs.cause and std.mem.eql(u8, lhs.mismatch.pass, rhs.mismatch.pass) and std.mem.eql(u8, &lhs.fault, &rhs.fault);
    }
};

fn execute(a: A, module: *const Module, row: oracle.Case, finding: *Finding) !void {
    try opt.validateModule(a, module);
    var image = try @import("rust/code/native_test.zig").publish(a, module);
    defer image.deinit();
    const run = try image.getFn(*const fn (u32) callconv(.c) u32, 0);
    finding.actual = run(row.input);
    if (finding.actual != row.expected) return error.WrongChecksum;
}

fn compare(p: *const Program, finding: *Finding) !void {
    var memory = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer memory.deinit();
    const row = try p.render(memory.allocator(), false);
    const a = memory.allocator();
    const edition: @import("rust/ids.zig").Edition = if (p.has(.capability)) .blaze else .rust2024;
    var product: mono.Product = .{ .roots = &.{.{ .name = "checksum", .signature = .{ .uniform = .{ .scalar = .u32, .arity = 1 } } }} };
    @import("rust/compile.zig").singleEdition(a, row.source, null, &product, edition) catch |err| {
        if (product.fault) |fault| {
            const len = @min(fault.len, finding.fault.len);
            @memcpy(finding.fault[0..len], fault[0..len]);
        }
        return err;
    };
    finding.stage = .plain;
    try execute(a, &product.module, row, finding);
    // Native goals already preserve the input columns. The raw optimizer
    // mutates them, so give each level its own copy of each function.
    for (std.enums.values(native.Goal)) |goal| {
        finding.stage = switch (goal) {
            .build => .build,
            .size => .size,
            .speed => .speed,
        };
        var phase = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer phase.deinit();
        const view = try native.optimized(phase.allocator(), std.heap.page_allocator, &product.module, goal);
        try execute(phase.allocator(), &view, row, finding);
    }
    for (std.enums.values(opt.OptLevel)) |level| {
        finding.stage = switch (level) {
            .dev => .dev,
            .release => .release,
        };
        var phase = std.heap.ArenaAllocator.init(std.heap.page_allocator);
        defer phase.deinit();
        const scratch = phase.allocator();
        var view = product.module;
        view.functions = try product.module.functions.clone(scratch);
        for (view.functions.items) |*f| f.* = try @import("ir/verify_packet.zig").cloneFunction(scratch, f);
        _ = try comparePasses(scratch, &view, level, row.input, row.expected, &finding.mismatch);
        try execute(scratch, &view, row, finding);
    }
    finding.stage = .diagnostics;
    try @import("rust/generated_errors.zig").check(a, row.source, p.seed, edition);
}

fn inspect(p: *const Program) ?Finding {
    var finding: Finding = .{};
    compare(p, &finding) catch |err| {
        finding.cause = err;
        return finding;
    };
    return null;
}

// At most one additional compile pair per original step. Keep the same
// failure, even when another bug is easier to reproduce.
fn report(original: Program, first: Finding) !void {
    var p = original;
    var finding = first;
    var i = p.count;
    while (i > 0) {
        i -= 1;
        var candidate = p;
        candidate.count -= 1;
        for (i..candidate.count) |j| candidate.steps[j] = p.steps[j + 1];
        const next = inspect(&candidate) orelse continue;
        if (!next.same(first)) continue;
        p = candidate;
        finding = next;
    }
    var memory = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer memory.deinit();
    const row = try p.render(memory.allocator(), false);
    if (finding.mismatch.pass.len != 0) std.debug.print("after {s} SSA returned {d}\n", .{ finding.mismatch.pass, finding.mismatch.actual });
    std.debug.print("seed {d} stage {t} cause {t} {s} input {d} expected {d} last native {d}\n{s}\n", .{ p.seed, finding.stage, finding.cause, std.mem.sliceTo(&finding.fault, 0), p.input, row.expected, finding.actual, row.source });
}

fn one(_: void, smith: *std.testing.Smith) !void {
    const p = Program.draw(smith.value(u64));
    if (inspect(&p)) |finding| {
        try report(p, finding);
        return finding.cause;
    }
}

test "swarm typed checksums" {
    try std.testing.fuzz({}, one, .{
        .corpus = &.{
            "abcdefgh",
            "\xff\xff\xff\xff\xff\xff\xff\xff",
            "\x02\x00\x06\x03\x00\x08\x08\x00",
            "\x01\x00\x00\x00\x00\x00\x00\x00", // Drop with a capability.
            "\x44\x00\x00\x00\x00\x00\x00\x00", // SIMD with a capability.
            "\x37\x00\x00\x00\x00\x00\x00\x00", // A shift constant hoisted during scalar rewriting.
        },
    });
}

test "generated program campaign" {
    const t = std.testing;
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const replay = t.environ.getPosix("BLAZE_SWARM_SEED");
    const run = t.environ.getPosix("GITHUB_RUN_ID");
    const reference = t.environ.getPosix("BLAZE_ORACLE") != null and @import("builtin").os.tag == .macos;
    if (replay == null and run == null and !reference) return error.SkipZigTest;
    var random = std.Random.SplitMix64.init(try std.fmt.parseInt(u64, run orelse "0", 10));
    var memory = std.heap.ArenaAllocator.init(std.heap.page_allocator);
    defer memory.deinit();
    const a = memory.allocator();
    var rows: std.ArrayList(oracle.Case) = .empty;
    var groups: std.ArrayList(Finding) = .empty;
    var refused: usize = 0;
    const count: usize = if (replay != null) 1 else 256;
    for (0..count) |_| {
        const p = Program.draw(if (replay) |seed| try std.fmt.parseInt(u64, seed, 10) else random.next());
        if (reference and !p.has(.vector) and !p.has(.capability)) try rows.append(a, try p.render(a, true));
        const finding = inspect(&p) orelse continue;
        if (finding.cause == error.SkipZigTest) return error.SkipZigTest;
        if (finding.cause == error.ValidProgramRefused or finding.stage == .source) refused += 1;
        for (groups.items) |group| {
            if (group.same(finding)) break;
        } else {
            try groups.append(a, finding);
            try report(p, finding);
        }
    }
    if (groups.items.len > 0) std.debug.print("{d} causes, {d}/{d} valid programs refused\n", .{ groups.items.len, refused, count });
    if (rows.items.len != 0) try oracle.compare(a, t.io, rows.items);
    try t.expectEqual(0, groups.items.len);
}

/// Check a u32 -> u32 entry at index zero. A path can become interpretable
/// after inlining or promotion even if lowering used memory or opaque calls.
pub fn comparePasses(a: std.mem.Allocator, module: *ssa.Module, level: opt.OptLevel, input: u32, expected: u32, mismatch: *Mismatch) !opt.OptStats {
    const check: Comparison = .{ .module = module, .input = input, .expected = expected, .mismatch = mismatch };
    try Comparison.after(&check, "lowering");
    const traces = try a.alloc(@import("ir/explain.zig").Trace, module.functions.items.len + native.extra_symbols);
    defer a.free(traces);
    @memset(traces, .{ .enabled = false });
    traces[0].enabled = true;
    defer traces[0].arena.deinit();
    std.debug.assert(module.traces == null);
    module.traces = traces;
    defer module.traces = null;
    const stats = try opt.optimizeModuleWithOptions(a, module, .{ .level = level, .jobs = 1 });
    // Replay entry snapshots against the final callees, including new specializations.
    const entry = &module.functions.items[0];
    const final = entry.*;
    defer entry.* = final;
    for (traces[0].states.items) |state| {
        // Scalar logs carry aliases and hoisted constants outside the blocks.
        // Compaction materializes them in the next executable snapshot.
        if (state.scalar != null) continue;
        entry.* = state.f;
        try check.after(state.pass);
    }
    entry.* = final;
    try check.after("final");
    return stats;
}

pub const Mismatch = struct { pass: []const u8 = "", actual: u32 = 0 };

const Comparison = struct {
    module: *const ssa.Module,
    input: u32,
    expected: u32,
    mismatch: *Mismatch,

    fn after(self: *const Comparison, name: []const u8) error{PassMismatch}!void {
        std.debug.assert(self.module.functions.items.len > 0);
        var fuel: u32 = 4096;
        const result = self.run(0, &.{self.input}, &fuel, 0) orelse return;
        const checksum: u32 = @truncate(result);
        if (checksum == self.expected) return;
        self.mismatch.* = .{ .pass = name, .actual = checksum };
        return error.PassMismatch;
    }

    // The instruction budget is shared by every call and loop iteration.
    fn run(self: Comparison, id: u32, args: []const u64, fuel: *u32, depth: u8) ?u64 {
        if (depth == 8 or id >= self.module.functions.items.len) return null;
        const f = &self.module.functions.items[id];
        var values: [512]u64 = undefined;
        var incoming: [512]u64 = undefined;
        if (f.insts.len > values.len or f.blocks.items.len == 0) return null;
        var previous: u32 = ssa.NONE;
        var current: u32 = 0;
        while (fuel.* > 0) {
            const block = f.blocks.items[current];
            const start = block.inst_start;
            const count = block.inst_end - start;
            if (count == 0 or count > fuel.*) return null;
            fuel.* -= count;
            // Read all incoming edges before overwriting any loop-carried value.
            for (start..block.inst_end) |i| {
                if (f.insts.items(.op)[i] != .phi) continue;
                for (f.phiArgsOf(i)) |edge| {
                    if (edge.block != previous) continue;
                    incoming[i] = values[edge.value];
                    break;
                } else return null;
            }
            previous = current;
            for (start..block.inst_end) |i| {
                const v = f.insts.get(i);
                if (v.op == .block or v.op == .nop) continue;
                if (v.op == .ret) return if (v.lhs == ssa.NONE) null else values[v.lhs];
                if (v.op == .jump or v.op == .branch) {
                    current = if (v.op == .branch and values[v.lhs] != 0) v.rhs else v.aux;
                    break;
                }
                if (v.op == .call) {
                    const ids = f.callArgsOf(i);
                    var params: [16]u64 = undefined;
                    if (ids.len > params.len) return null;
                    for (ids, 0..) |arg, k| params[k] = values[arg];
                    values[i] = self.run(v.aux, params[0..ids.len], fuel, depth + 1) orelse return null;
                } else if (v.op == .phi) {
                    values[i] = incoming[i];
                } else values[i] = scalar(v, values[0..f.insts.len], args) orelse return null;
            } else return null;
        }
        return null;
    }

    fn scalar(v: ssa.Inst, values: []const u64, args: []const u64) ?u64 {
        // SSA integer arithmetic is word-sized. Lowering emits the masks.
        return switch (v.op) {
            .param => if (v.aux < args.len) args[v.aux] else null,
            .const_u64 => v.constVal(),
            .copy, .reinterpret => values[v.lhs],
            .select => values[if (values[v.lhs] != 0) v.rhs else v.aux],
            .add,
            .sub,
            .mul,
            .umulh,
            .smulh,
            .adds_c,
            .subs_b,
            .bit_and,
            .bit_or,
            .bit_xor,
            .shl,
            .lsr,
            .asr,
            .cmp_eq,
            .cmp_ne,
            .cmp_lt,
            .cmp_le,
            .cmp_ult,
            .cmp_ule,
            .udiv,
            .urem,
            .sdiv,
            => @import("ir/opt/const_fold.zig").foldBinop(v.op, values[v.lhs], values[v.rhs]),
            .block, .nop, .phi, .call, .jump, .branch, .ret => unreachable,
            .str_ptr,
            .stack_alloc,
            .load8,
            .load16,
            .load32,
            .load64,
            .load128,
            .store128,
            .store8,
            .store16,
            .store32,
            .store64,
            .gep,
            .syscall,
            .memchr,
            .sfi_load8,
            .sfi_store8,
            .sfi_load64,
            .sfi_store64,
            .fn_ptr,
            .call_indirect,
            .global_addr,
            .fadd,
            .fsub,
            .fmul,
            .fdiv,
            .fcmp_eq,
            .fcmp_ne,
            .fcmp_lt,
            .fcmp_le,
            .fneg,
            .fsqrt,
            .u64_to_f64,
            .i64_to_f64,
            .f64_to_u64,
            .f64_to_i64,
            .extern_addr,
            .atomic_load,
            .atomic_store,
            .atomic_rmw_add,
            .atomic_rmw_sub,
            .atomic_rmw_xchg,
            .atomic_rmw_and,
            .atomic_rmw_or,
            .atomic_rmw_xor,
            .atomic_cas,
            .atomic_fence,
            .float_resize,
            .argument_area,
            .trap,
            .thread_addr,
            .unwind,
            .caught,
            .vector,
            .v128,
            => null,
        };
    }
};

test "compare passes follows a call before inlining and observes the same sum after" {
    const a = std.testing.allocator;
    var module: ssa.Module = .{};
    defer module.deinit(a);
    for (0..2) |id| {
        var b = try ssa.SsaBuilder.init(a, "word", &.{.u32}, .u32);
        defer b.deinit();
        b.switchToBlock(try b.createBlock());
        const x = try b.param(0);
        try b.ret(if (id == 0) try b.call(1, .u32, &.{x}) else try b.binop(.add, .u32, x, try b.constTyped(.u32, 7)));
        var f = try b.finish();
        errdefer f.deinit(a);
        _ = try module.addFunction(a, f);
    }
    var mismatch: Mismatch = .{};
    const check: Comparison = .{ .module = &module, .input = 35, .expected = 42, .mismatch = &mismatch };
    var fuel: u32 = 1;
    try std.testing.expect(check.run(0, &.{check.input}, &fuel, 0) == null);
    fuel = 128;
    try std.testing.expectEqual(@as(?u64, 42), check.run(0, &.{check.input}, &fuel, 0));
    try std.testing.expectError(error.PassMismatch, comparePasses(a, &module, .release, check.input, 43, &mismatch));
    try std.testing.expectEqualStrings("lowering", mismatch.pass);
    _ = try comparePasses(a, &module, .release, check.input, check.expected, &mismatch);
    try std.testing.expectEqual(@as(?u64, 42), check.run(0, &.{check.input}, &fuel, 0));
}
