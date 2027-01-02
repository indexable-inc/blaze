//! Programs that panic, run on the SSA itself, for every system. `caught` in mono/programs.zig runs on the processor.
//! `Machine` unwinds as the system's unwinder does: a call without an edge is passed over.
const std = @import("std");
const mono = @import("../mono/mod.zig");
const compile = @import("../compile.zig");
const ssa = @import("../../ir/ssa/mod.zig");
const opt = @import("../../ir/opt.zig");
const debug = std.debug;
const mem = std.mem;
const testing = std.testing;

const Machine = struct {
    a: mem.Allocator,
    m: *const ssa.Module,
    fuel: u32 = 100_000,
    /// The exception under way after `error.Unwinding`.
    object: u64 = 0,

    const code = 1 << 60;
    const foreign = 1 << 61;
    const Error = error{
        OutOfMemory,
        Unwinding,
        Stopped,
        InCleanup,
        Trapped,
        OutOfFuel,
        UnknownInstruction,
        UnknownFunction,
        ExceptionLost,
    };

    fn call(s: *Machine, id: u64, args: []const u64) Error!u64 {
        if (id & foreign != 0) {
            const name = s.m.extern_syms.items[@intCast(id & ~@as(u64, foreign))];
            if (mem.eql(u8, name, "throw")) {
                s.object = 0x1234;
                return error.Unwinding;
            }
            if (mem.eql(u8, name, "_Unwind_Resume")) {
                return if (args[0] == s.object) error.Unwinding else error.ExceptionLost;
            }
            if (mem.eql(u8, name, "stop")) return error.Stopped;
            if (mem.eql(u8, name, "stop_cleanup")) return error.InCleanup;
            return error.UnknownFunction;
        }
        const f = &s.m.functions.items[@intCast(id & ~@as(u64, code))];
        // Multiword calls pass the caller's result slot before the parameters.
        // Only a normal return writes it, never an unwind.
        const parts = f.ret_type.parts();
        const params = args[@intFromBool(parts != 0)..];
        const v = try s.a.alloc(u64, f.insts.len);
        var from: ssa.BlockId = 0;
        var at: ssa.BlockId = 0;
        while (true) {
            const block = f.blocks.items[at];
            var next: ssa.BlockId = undefined;
            var left: enum { no, returned, unwound } = .no;
            // Phis read their inputs at once.
            var held: std.ArrayList([2]u64) = .empty;
            for (block.inst_start..block.inst_end) |i| {
                if (f.insts.items(.op)[i] == .phi) {
                    for (f.phiArgsOf(i)) |in| if (in.block == from) try held.append(s.a, .{ i, v[in.value] });
                }
            }
            for (held.items) |x| v[@intCast(x[0])] = x[1];
            for (block.inst_start..block.inst_end) |i| {
                if (s.fuel == 0) return error.OutOfFuel;
                s.fuel -= 1;
                const x = f.insts.get(i);
                const n = f.insts.len;
                const l = if (x.lhs < n) v[x.lhs] else 0;
                const r = if (x.rhs < n) v[x.rhs] else 0;
                switch (x.op) {
                    .block, .nop, .phi => {},
                    .const_u64 => v[i] = x.constVal(),
                    .param => v[i] = params[x.aux],
                    .fn_ptr => v[i] = code | @as(u64, x.aux),
                    .extern_addr => v[i] = foreign | @as(u64, x.lhs),
                    .copy, .reinterpret => v[i] = l,
                    .add => v[i] = l +% r,
                    .sub => v[i] = l -% r,
                    .mul => v[i] = l *% r,
                    .bit_and => v[i] = l & r,
                    .bit_or => v[i] = l | r,
                    .bit_xor => v[i] = l ^ r,
                    .shl => v[i] = l << @truncate(r),
                    .lsr => v[i] = l >> @truncate(r),
                    .asr => v[i] = @bitCast(@as(i64, @bitCast(l)) >> @truncate(r)),
                    .cmp_eq => v[i] = @intFromBool(l == r),
                    .cmp_ne => v[i] = @intFromBool(l != r),
                    .cmp_ult => v[i] = @intFromBool(l < r),
                    .cmp_ule => v[i] = @intFromBool(l <= r),
                    .cmp_lt => v[i] = @intFromBool(@as(i64, @bitCast(l)) < @as(i64, @bitCast(r))),
                    .cmp_le => v[i] = @intFromBool(@as(i64, @bitCast(l)) <= @as(i64, @bitCast(r))),
                    .select => v[i] = if (l != 0) r else v[x.aux],
                    .stack_alloc => v[i] = @intFromPtr((try s.a.alignedAlloc(u8, .@"16", x.lhs)).ptr),
                    .load8 => v[i] = at8(u8, l, x.rhs).*,
                    .load16 => v[i] = at8(u16, l, x.rhs).*,
                    .load32 => v[i] = at8(u32, l, x.rhs).*,
                    .load64 => v[i] = at8(u64, l, x.rhs).*,
                    .store8 => at8(u8, l, x.aux).* = @truncate(r),
                    .store16 => at8(u16, l, x.aux).* = @truncate(r),
                    .store32 => at8(u32, l, x.aux).* = @truncate(r),
                    .store64 => at8(u64, l, x.aux).* = r,
                    .call, .call_indirect => {
                        const passed = try s.a.alloc(u64, x.rhs);
                        for (f.callArgsOf(i), passed) |arg, *p| p.* = v[arg];
                        left = .returned;
                        v[i] = s.call(
                            if (x.op == .call) code | @as(u64, x.aux) else v[x.aux],
                            passed,
                        ) catch |err| blk: {
                            if (err != error.Unwinding or !f.unwinds(i)) return err;
                            left = .unwound;
                            break :blk 0;
                        };
                    },
                    .unwind => next = if (left == .unwound) x.rhs else x.aux,
                    .caught => v[i] = s.object,
                    .jump => next = x.aux,
                    .branch => next = if (l != 0) x.rhs else x.aux,
                    .ret => {
                        if (parts == 0) return l;
                        for (0..parts) |word| {
                            const offset: u32 = @intCast(word * @sizeOf(u64));
                            at8(u64, args[0], offset).* = at8(u64, l, offset).*;
                        }
                        return args[0];
                    },
                    .trap => return error.Trapped,
                    else => {
                        debug.print("unknown instruction {t}\n", .{x.op});
                        return error.UnknownInstruction;
                    },
                }
            }
            from = at;
            at = next;
        }
    }

    fn at8(comptime T: type, base: u64, offset: u32) *align(1) T {
        return @ptrFromInt(base + offset);
    }
};

/// Windows raises structured exceptions, so no landing pad is made there.
pub const no_runtime = @import("builtin").os.tag == .windows;

pub const prelude = mono.closure_fixture[0..mem.indexOf(u8, mono.closure_fixture, "#[unsafe(no_mangle)]").?] ++
    \\#[lang="drop"] trait Dispose {fn drop(&mut self);} #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {}
    \\#[lang="clone"] trait Dup:Sized {fn clone(&self)->Self;}
    \\#[lang="panic_bounds_check"] fn bounds(i:usize,n:usize)->!{raise()}
    \\#[lang="panic_cannot_unwind"] fn cannot()->!{unsafe{stop()}}
    \\#[lang="panic_in_cleanup"] fn twice()->!{unsafe{stop_cleanup()}}
    \\#[rustc_intrinsic] unsafe fn catch_unwind<D>(f:unsafe fn(*mut D),d:*mut D,c:unsafe fn(*mut D,*mut u8))->bool;
    \\unsafe extern "C" {fn throw()->!; fn stop()->!; fn stop_cleanup()->!;}
    \\fn raise()->!{unsafe{throw()}}
    \\struct D(*mut i32,i32); impl Dispose for D{fn drop(&mut self){unsafe{*self.0=*self.0*10+self.1}}}
    \\struct Bomb(*mut i32); impl Dispose for Bomb{fn drop(&mut self){unsafe{*self.0=*self.0*10+9} raise()}}
    \\fn log(p:*mut i32,n:i32){unsafe{*p=*p*10+n}}
    \\fn keep(_:*mut i32,_:*mut u8){}
    \\
;

const contextual =
    "#[blaze::drop_with] trait With<C>{#[blaze::consumes] fn end(self,c:C);} struct H(*mut i32); impl Dispose for H{fn drop(&mut self){log(self.0,5)}} #[blaze::linear] struct Buf(i32); impl With<&mut H> for Buf{fn end(self,h:&mut H){let Buf(n)=self; log(h.0,n)}} fn eat(_h:H){} fn step(p:*mut i32,i:i32){log(p,i); if i==2 {raise()}} ";

pub const walks =
    \\enum Option<T>{#[lang="None"] None,#[lang="Some"] Some(T)}
    \\#[lang="iterator"] trait Iterator{type Item; #[lang="next"] fn next(&mut self)->Option<Self::Item>;}
    \\trait IntoIterator{type Item; type IntoIter:Iterator<Item=Self::Item>; #[lang="into_iter"] fn into_iter(self)->Self::IntoIter;}
    \\impl<I:Iterator> IntoIterator for I{type Item=I::Item; type IntoIter=I; fn into_iter(self)->I{self}}
    \\#[lang="panic_const_gen_fn_none_panic"] fn none_after()->!{raise()}
    \\
;

test "rust.code a panic runs the cleanups on its way to the frame that catches it" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var failed: usize = 0;
    // What `run` logs, digit by digit, and 1000000 more if the panic was caught. rustc agrees on each.
    for ([_]struct { []const u8, Machine.Error!i32 }{
        .{ "fn run(p:*mut i32){let a=D(p,1); let b=D(p,2); log(p,3);}", 321 },
        .{ "fn run(p:*mut i32){let a=D(p,1); let b=D(p,2); raise();}", 1000021 },
        // The cleanup reads what the variable holds at the call.
        .{
            "fn run(p:*mut i32){let mut a=D(p,1); a.1=7; let mut i=0; while i<3 {i=i+1; a.1=i; step(p,i);}} fn step(p:*mut i32,i:i32){log(p,i); if i==2 {raise()}}",
            1000122,
        },
        // The callee owns its argument, and a value that moved out is not dropped again.
        .{
            "fn take(d:D){log(d.0,5); raise()} fn run(p:*mut i32){let a=D(p,1); let b=D(p,2); take(b); log(p,8);}",
            1000521,
        },
        .{
            "fn run(p:*mut i32){let a=D(p,1); let b=D(p,2); maybe(p,true,b); let c=D(p,3); raise();} fn maybe(p:*mut i32,b:bool,d:D){if b {let e=d; log(p,4);} log(p,6);}",
            1042631,
        },
        // A destructor that panics does not stop the others.
        .{ "fn run(p:*mut i32){let a=D(p,1); let b=Bomb(p); let c=D(p,2);}", 1000291 },
        .{ "struct Both(Bomb,D,D); fn run(p:*mut i32){let a=Both(Bomb(p),D(p,1),D(p,2));}", 1000912 },
        .{
            "fn run(p:*mut i32){let mut x=D(p,1); x=D(p,2); let c=[1,2]; let i=pick(); let y=c[i]; log(p,y);} fn pick()->usize{5}",
            1000012,
        },
        // A value that takes a loop to copy comes in on the way out too, and the same exception goes on.
        .{
            "struct Once(*mut i32,i32); impl Dispose for Once{fn drop(&mut self){log(self.0,self.1); if self.1==1 {raise()}}} fn run(p:*mut i32){let mut x=(Once(p,1),[0;64]); x=(Once(p,2),[0;64]);}",
            1000012,
        },
        // The callee returns its result only if it returns.
        .{
            "fn make(p:*mut i32)->D{let d=D(p,4); raise(); d} fn run(p:*mut i32){let a=D(p,1); let b=make(p);}",
            1000041,
        },
        // Bodies that no source text defines clean up too.
        .{
            "struct N(*mut i32,i32); impl Dispose for N{fn drop(&mut self){log(self.0,self.1)}} impl Dup for N{fn clone(&self)->N{if self.1==3 {raise()} N(self.0,self.1+5)}} fn copy<T:Dup>(t:&T)->T{t.clone()} fn run(p:*mut i32){let t=(N(p,1),N(p,2),N(p,3)); let u=copy(&t);}",
            1076123,
        },
        .{
            "fn once<F:FnOnce()>(f:F){f()} fn run(p:*mut i32){let d=D(p,6); let c=move||{let k=&d; log(k.0,k.1+1); raise()}; once(c)}",
            1000076,
        },
        // A second panic, or one that would leave C's convention, ends the program.
        .{ "fn run(p:*mut i32){let a=Bomb(p); raise();}", error.InCleanup },
        .{ "extern \"C\" fn wall(p:*mut i32){let a=D(p,1); raise();} fn run(p:*mut i32){wall(p)}", error.Stopped },
        // One catch inside another.
        .{
            "fn inner(p:*mut i32){let a=D(p,2); raise()} fn run(p:*mut i32){let a=D(p,1); if unsafe{catch_unwind(inner,p,keep)} {log(p,3)} raise()}",
            1000231,
        },
        // A value that a binding ends is ended by the panics that find it, and by no other. Only blaze has these.
        .{
            contextual ++
                "fn run(p:*mut i32){let mut h=H(p); let b=Buf(4); step(p,2); b.end(&mut h); eat(h); step(p,1);}",
            1000245,
        },
        .{
            contextual ++
                "fn run(p:*mut i32){let mut h=H(p); let b=Buf(4); step(p,1); b.end(&mut h); eat(h); step(p,2);}",
            1001452,
        },
        // A panic in the body of a loop ends what its walk owns there, and one in the walk what it owns by then.
        .{
            walks ++
                "gen fn g(p:*mut i32)->i32{let a=D(p,1); yield 5; let b=D(p,2); yield 6; log(p,7);} fn run(p:*mut i32){for x in g(p) {let c=D(p,3); log(p,x); if x==6 {raise()}}}",
            1536321,
        },
        .{
            walks ++
                "gen fn g(p:*mut i32)->i32{let a=D(p,1); yield 5; let b=D(p,2); raise(); yield 6;} fn run(p:*mut i32){let d=D(p,4); for x in g(p) {log(p,x);}}",
            1005214,
        },
        // The same for a walk that runs another: the body's value, what the inner walk owns, then the outer one's.
        .{
            walks ++
                "gen fn g(p:*mut i32)->i32{let a=D(p,1); yield 5; let b=D(p,2); yield 6; log(p,7);} gen fn thru<I:Iterator<Item=i32>>(w:I,k:D)->i32{for x in w {yield x;}} fn run(p:*mut i32){for x in thru(g(p),D(p,8)) {let c=D(p,3); log(p,x); if x==6 {raise()}}}",
            6363218,
        },
        // A destructor that panics while the loop is left stops neither the walk's others nor the caller's.
        .{
            walks ++
                "gen fn g(p:*mut i32)->i32{let a=D(p,1); let b=Bomb(p); let c=D(p,2); yield 5;} fn run(p:*mut i32){let d=D(p,4); for x in g(p) {log(p,x); break;}}",
            1052914,
        },
        // The same where the walk is the second field of three and the first one's destructor panics.
        .{
            walks ++
                "struct Held<A,I,B>(A,I,B); gen fn g(p:*mut i32)->i32{let a=D(p,1); yield 5;} fn run(p:*mut i32){let d=D(p,4); let mut h=Held(Bomb(p),g(p),D(p,8)); if let Option::Some(x)=h.1.next() {log(p,x)}}",
            1059184,
        },
        .{
            walks ++ "gen fn g(p:*mut i32)->i32{let b=Bomb(p); yield 5;} fn run(p:*mut i32){for x in g(p) {raise()}}",
            error.InCleanup,
        },
    }) |case| {
        for ([_]bool{ false, true }) |optimized| {
            run(a, case[0], case[1], optimized) catch |err| {
                debug.print("{t}, optimized {}: {s}\n", .{ err, optimized, case[0] });
                failed += 1;
            };
        }
    }
    try testing.expectEqual(0, failed);
    if (!no_runtime) try @import("../flow/drops/audit.zig").expect(.{ .drop_with = 4 });
}

pub fn run(a: mem.Allocator, case: []const u8, want: Machine.Error!i32, optimized: bool) !void {
    // The exception that `catch_unwind` hands over is the one thrown.
    const entry =
        "fn got(p:*mut i32,e:*mut u8){if e as usize==0x1234 {unsafe{*p=*p+1000000}}} #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{let mut n=0; unsafe{if catch_unwind(run,&raw mut n,got) {if n<1000000 {n=-1}}} n}";
    var product: mono.Product = .{ .cfg = &.{.{ .key = "panic", .value = "unwind" }} };
    errdefer debug.print("fault {?s}\n", .{product.said.fault});
    const compiled = compile.single(a, try mem.concat(a, u8, &.{ prelude, case, entry }), null, &product);
    if (no_runtime) {
        // How many bodies came before the refusal does not matter.
        @import("../flow/drops/audit.zig").allow(.drop_with);
        return testing.expectError(error.GapUnwindRuntime, compiled);
    }
    try compiled;
    try ssa.validateModule(a, &product.module);
    if (optimized) {
        // This machine has no vectors.
        _ = try opt.optimizeModuleWithOptions(a, &product.module, .{ .vectors = false });
        try ssa.validateModule(a, &product.module);
    }
    var machine: Machine = .{ .a = a, .m = &product.module };
    const got = machine.call(product.entry, &.{});
    if (want) |n| {
        try testing.expectEqual(n, @as(i32, @truncate(@as(i64, @bitCast(try got)))));
    } else |err| try testing.expectError(err, got);
}

test "rust.code an image whose frames have cleanups needs unwind tables" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    for ([_][]const u8{ "unwind", "abort" }) |panic| {
        var product: mono.Product = .{ .cfg = &.{.{ .key = "panic", .value = panic }} };
        const compiled = compile.single(
            a,
            prelude ++
                "fn run(p:*mut i32){let a=D(p,1); log(p,2);} #[unsafe(no_mangle)] pub extern \"C\" fn main()->i32{let mut n=0; unsafe{if catch_unwind(run,&raw mut n,keep) {return 1;}} n}",
            null,
            &product,
        );
        if (no_runtime and panic[0] == 'u') {
            try testing.expectError(error.GapUnwindRuntime, compiled);
            continue;
        }
        try compiled;
        const image = @import("../../codegen/tests/calling.zig").publish(a, &product.module);
        if (panic[0] == 'u') {
            try testing.expectError(error.NoUnwindTables, image);
            continue;
        }
        var jit = try image;
        defer jit.deinit();
        try testing.expectEqual(21, (try jit.getFn(*const fn () callconv(.c) i32, 0))());
    }
}

const panicSupport =
    \\#[lang="panic_cannot_unwind"] fn cannot()->!{unsafe{stop()}}
    \\#[lang="panic_in_cleanup"] fn twice()->!{unsafe{stop_cleanup()}}
    \\#[rustc_intrinsic] unsafe fn catch_unwind<D>(f:unsafe fn(*mut D),d:*mut D,c:unsafe fn(*mut D,*mut u8))->bool;
    \\unsafe extern "C" {fn throw()->!; fn stop()->!; fn stop_cleanup()->!;}
    \\pub fn raise()->! {unsafe{throw()}}
    \\fn caught(p:*mut i32,_:*mut u8){record(p,4)}
    \\pub fn invoke(f:fn(*mut i32))->i32 {
    \\    let mut n=0;
    \\    unsafe { catch_unwind(f,&raw mut n,caught); }
    \\    n
    \\}
;

test "rust.ownership panic abandons End values in reverse order" {
    const fixtures = @import("ownership.zig");
    const library = fixtures.ending ++ panicSupport;
    const src = fixtures.guard ++
        \\fn work(move p:*mut i32)->Result<(),i32> {
        \\    let a=Guard(p,1,true);
        \\    let b=Guard(p,2,true);
        \\    raise()
        \\}
        \\fn run(move p:*mut i32) { let _result=work(p); }
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32 { invoke(run) }
    ;
    try checkEnd(library, src, 764);
}

fn checkEnd(library: []const u8, src: []const u8, want: u64) !void {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var session = try @import("../session.zig").Session.init(a, &.{});
    var product: mono.Product = .{ .cfg = &.{.{ .key = "panic", .value = "unwind" }} };
    const dep = try compile.add(&session, library, &product, .rust2024, &.{});
    const compiled = compile.onTop(a, &session, src, null, &product, .blaze2027, &.{.{ .name = "dep", .crate = dep }});
    if (no_runtime) return testing.expectError(error.GapUnwindRuntime, compiled);
    try compiled;
    try ssa.validateModule(a, &product.module);
    compiled catch |err| {
        debug.print("{?s}\n", .{product.said.fault});
        return err;
    };
    try ssa.validateModule(a, &product.module);
    var machine: Machine = .{ .a = a, .m = &product.module };
    try testing.expectEqual(want, try machine.call(product.entry, &.{}));
}

test "rust.ownership a one-slot list in another uses the End provider at the brace, return and panic" {
    // Two one-slot allocations in a stack arena. Only the lists own the
    // initialized slots. The allocator records one digit per returned slot.
    // The outer one ends its item by hand, and knows the type of it: `flow/drop-with.md` says why.
    const library = @import("ownership.zig").provided ++ panicSupport ++
        \\#[rustc_intrinsic] unsafe fn read_via_copy<T>(p:*const T)->T;
        \\#[rustc_intrinsic] unsafe fn write_via_move<T>(p:*mut T,v:T);
        \\pub unsafe fn put<T>(p:*mut T,x:T){unsafe{write_via_move(p,x)}}
        \\pub unsafe fn take<T>(p:*mut T)->T{unsafe{read_via_copy(p)}}
    ;
    const src =
        \\#![no_main] use dep::*;
        \\type One(*mut i32,usize,usize)
        \\impl End for One {
        \\    type With=*mut i32;
        \\    fn end(move self,move a:*mut i32)->Result<(),!>{record(a,1);Ok(())}
        \\    fn abandon(move self,move a:*mut i32){record(a,2);}
        \\}
        \\type Nest(*mut One,usize,usize)
        \\impl End for Nest {
        \\    type With=*mut i32;
        \\    fn end(move self,move a:*mut i32)->Result<(),!>{
        \\        let item=unsafe(contract){take(self.0)};
        \\        match move item.end(a){Ok(())=>{},Err(e)=>e}
        \\        record(a,1); Ok(())
        \\    }
        \\    fn abandon(move self,move a:*mut i32){
        \\        let item=unsafe(contract){take(self.0)};
        \\        match move item.end(a){Ok(())=>{},Err(e)=>e}
        \\        record(a,2);
        \\    }
        \\}
        \\fn work(move a:*mut i32,move route:i32){
        \\    let mut cell=7i32;
        \\    let mut storage=(0usize,0usize,0usize);
        \\    let slot=&raw mut storage as *mut One;
        \\    let inner=One(&raw mut cell,1,1);
        \\    unsafe(contract){put(slot,move inner);}
        \\    let outer=Nest(slot,1,1);
        \\    if route==1 {return;}
        \\    if route==2 {raise()}
        \\    record(a,3);
        \\}
        \\fn run(move a:*mut i32){work(a,0);work(a,1);work(a,2);}
        \\#[unsafe(no_mangle)] pub extern "C" fn main()->i32 {invoke(run)}
    ;
    // The inner vector ends normally inside abandon, then the catch logs 4.
    try checkEnd(library, src, 31111124);
}
