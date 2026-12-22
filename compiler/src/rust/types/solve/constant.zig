//! When a constant in a type has a value. The value always comes from the
//! evaluator that code generation uses, over the checked body.
const ty = @import("../ty.zig");
const fold = @import("../fold.zig");
const Def = @import("../../ids.zig").Def;
const Error = @import("../../items/query.zig").Error;
const cache = @import("../../items/cache.zig");
const Worker = @import("../../session.zig").Database.Worker;
const Queue = @import("../../mono/mod.zig").Queue;

pub const Answer = union(enum) {
    value: ty.Term,
    /// The body needs a parameter that has no argument yet.
    open,
    cycle,
    fault: @import("../../state.zig").Reason,
};

/// Null while the value depends on a parameter or an inference variable.
pub fn value(q: anytype, term: ty.Term, ts: ty.Types) !?ty.Term {
    if (comptime @TypeOf(q.*) != Worker) return null;
    const v = ts.get(term).ct_unevaluated;
    const parent = q.parent(v.def);
    const chosen = q.kind(v.def) == .assoc_const and parent != null and q.kind(parent.?) == .trait;
    // Most constants need none of the arguments in scope. One answer then
    // serves every use, also where the arguments are still open.
    if (!chosen) if (try settle(q, v.def, try written(q, v.def))) |t| return t;
    if (v.args == ty.Term.no_args) return null;
    const args = try fold.erase(ts, v.args);
    const f = ts.flags(args);
    if (f.has_infer or f.has_param or f.has_placeholder or f.has_err) return null;
    return settle(q, v.def, try (try Queue.evaluator(q)).constant(v.def, args));
}

fn settle(q: *Worker, d: Def, answer: Answer) Error!?ty.Term {
    return switch (answer) {
        .value => |t| t,
        .open => null,
        .cycle => error.Cycle,
        .fault => |f| q.report(d, f.state, f.text),
    };
}

fn written(q: *Worker, d: Def) Error!Answer {
    if (q.stack.items.len >= 96) return q.gap(d, "constant definition depth");
    return (try cache.ask(q, d, .scalar, Answer, compute)).*;
}

fn compute(q: *Worker, d: Def) Error!Answer {
    const args = fold.erase(q.types, try q.identity(d)) catch |err| return if (err == error.OutOfMemory) error.OutOfMemory else q.failed(d, err);
    const queue = Queue.evaluator(q) catch return error.OutOfMemory;
    const answer = try queue.constant(d, args);
    return if (answer == .cycle) error.Cycle else answer;
}

test "rust.types.solve a constant in a type has the value its checked body returns" {
    const std = @import("std");
    const t = std.testing;
    const Code = @import("../../body/typed.zig").Code;
    const check = @import("source_test.zig").check;
    const defs = " #[lang=\"drop\"] trait Drop{} #[lang=\"sized\"] trait S{} #[lang=\"copy\"] trait Copy{} impl Copy for usize{} #[rustc_intrinsic] const fn size_of<T>()->usize; " ++
        "trait P:S{const SIZE:usize=size_of::<Self>(); const N:usize=1;} impl<T> P for T{} trait Q{const N:usize=1;} impl Q for u8{const N:usize=3;} impl Q for u16{} " ++
        "const fn twice(n:usize)->usize{if n==0{0}else{2+twice(n-1)}} const M:usize=(N+1)*N; const N:usize=2; const fn bytes<T>()->usize{<T as P>::SIZE} struct W<T>(T); impl<T> W<T>{const L:usize=bytes::<T>()/2;}";
    const cases = [_]struct { []const u8, ?Code }{
        .{ "fn f()->[u8;{2*3}]{[0;6]}", null },
        .{ "fn f()->[u8;{2*3}]{[0;5]}", .mismatched_types },
        .{ "fn f()->[u8;M]{[0;6]}", null },
        .{ "fn f()->[u8;{twice(4)}]{[0;8]}", null },
        .{ "fn f()->[u8;<u8 as Q>::N]{[0;3]}", null },
        .{ "fn f()->[u8;<u16 as Q>::N]{[0;<u16 as Q>::N]}", null },
        .{ "fn f()->[u8;<u8 as Q>::N]{[0;1]}", .mismatched_types },
        .{ "fn f()->[u8;{bytes::<u32>()/bytes::<u16>()}]{[0;2]}", null },
        .{ "fn f()->[u8;W::<u64>::L]{[0;4]}", null },
        // Every level is a new instance, so a body is made only when its call runs.
        .{ "const fn grow<T>(n:usize)->usize{if n==0{0}else{1+grow::<W<T>>(n-1)}} fn f()->[u8;{grow::<u8>(3)}]{[0;3]}", null },
        .{ "fn f()->[u8;{get(T)}]{[0;3]} const T:&[u8;3]=&[1,2,3]; const fn get(x:&[u8;3])->usize{x[2] as usize}", null },
        // A struct, tuple, array or enum argument is its fields, so equal values are one type.
        .{ "fn f(x:(K<L>,u8))->(K<{E::B(8+8)}>,u8){x} enum E{A,B(usize)} struct K<const M:E>; const L:E=E::B(16);", null },
        .{ "fn f(x:(K<L>,u8))->(K<{E::B(17)}>,u8){x} enum E{A,B(usize)} struct K<const M:E>; const L:E=E::B(16);", .mismatched_types },
        .{ "fn f(x:(K<{E::A}>,u8))->(K<{E::B(0)}>,u8){x} enum E{A,B(usize)} struct K<const M:E>;", .mismatched_types },
        .{ "fn f(x:(K<L>,u8))->(K<{R{b:(2,[3,4]),a:1}}>,u8){x} struct R{a:u8,b:(usize,[u8;2])} struct K<const M:R>; const L:R=R{a:1,b:(2,[3,4])};", null },
        .{ "fn f(x:(K<L>,u8))->(K<{R{b:(2,[3,5]),a:1}}>,u8){x} struct R{a:u8,b:(usize,[u8;2])} struct K<const M:R>; const L:R=R{a:1,b:(2,[3,4])};", .mismatched_types },
        // Needs no argument, so it has a value where `T` is still open.
        .{ "fn f<T>(x:&T)->[u8;{M+70000}]{[0;70006]}", null },
    };
    inline for (cases) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        try t.expectEqual(case[1], try check(case[0] ++ defs));
    }
    try t.expectError(error.Reported, check("fn f()->[u8;M]{[0;1]} const M:usize=1/0;"));
    try t.expectError(error.Cycle, check("fn f()->[u8;M]{[0;1]} const M:usize=M+1;"));
}
