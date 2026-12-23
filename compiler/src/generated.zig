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
            .vector => "unsafe{let v=simd_add(V([x,k,x,k]),V([k,x,k,x]));let a:[u32;4]=transmute(v);a[2]}",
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

const header = mono.closure_fixture[0..std.mem.indexOf(u8, mono.closure_fixture, "#[unsafe(no_mangle)]").?] ++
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
    \\#[rustc_intrinsic] const unsafe fn transmute<T,U>(x:T)->U;
    \\#[rustc_intrinsic] const unsafe fn simd_add<T>(x:T,y:T)->T;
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
        if (p.has(.drop)) try out.appendSlice(a, "struct D(*mut u32,u32);impl Drop for D{fn drop(&mut self){unsafe{*self.0=*self.0^self.1;}}}fn consume(d:D){}");
        try out.appendSlice(a, "fn checksum(x:u32)->u32{\n");
        var state = p.input;
        for (p.steps[0..p.count]) |step| state = try step.emit(a, &out, state);
        try out.appendSlice(a, "x}");
        return .{ .seed = p.seed, .input = p.input, .source = out.items, .expected = state };
    }
};
