const std = @import("std");
const testing = std.testing;

test "rust.ext_types member match reaches the held value" {
    const lib =
        " #[lang=\"sized\"] trait S{} #[lang=\"copy\"] trait Cp{} #[lang=\"drop\"] trait Dr{fn drop(&mut self);} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {}" ++
        " #[lang=\"error_union\"] struct U<M:Ms>(M::Repr); trait Ms{type Repr;}" ++
        " enum Of2<X,Y>{A(X),B(Y)} enum Of3<X,Y,Z>{A(X),B(Y),C(Z)}" ++
        " impl<X,Y> Ms for (X,Y){type Repr=Of2<X,Y>;} impl<X,Y,Z> Ms for (X,Y,Z){type Repr=Of3<X,Y,Z>;}" ++
        " #[lang=\"error_union_from\"] trait Fits<T>{type P;} #[lang=\"error_union_widen\"] fn widen<X,Y:Fits<X>>(x:X)->Y{loop{}}" ++
        " struct A(u8); struct B(u8); struct C(u8); struct D(u8); impl Dr for C{fn drop(&mut self){}} enum M{P,Q(u8)}";
    // Source, discriminants read, calls to `widen` and drops.
    const Case = struct { []const u8, usize, usize };
    for ([_]Case{
        .{ "fn f(x:A|B)->u8{match x{A(v)=>v,B(v)=>v}}", 2, 0 },
        .{ "fn f(x:&(A|B))->u8{match x{A(v)=>*v,B(v)=>*v}}", 2, 0 },
        .{ "fn f(x:A|M)->u8{match x{A(v)=>v,M::P=>0,M::Q(v)=>v}}", 5, 0 },
        .{ "fn f(x:A|B)->B{match x{A(_)=>loop{},b=>b}}", 1, 0 },
        .{ "fn f(x:&(A|B))->&B{match x{A(_)=>loop{},b=>b}}", 1, 0 },
        .{ "fn f(x:A|B|D)->B|D{match x{A(_)=>loop{},rest=>rest}}", 2, 2 },
        // Nothing unwinds while `x` is live, so it has only its normal drop. The drop function reads the member.
        .{ "fn f(x:A|C)->u8{match x{A(v)=>v,C(v)=>v}}", 2, 1 },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const r = try @import("../flow.zig").single(a, try std.mem.concat(a, u8, &.{ case[0], lib }));
        const result = try r.out;
        try testing.expect(result == .body);
        const out = result.body;
        var tags: usize = 0;
        for (out.statements) |st| {
            if (st == .assign and st.assign.value == .discriminant) {
                tags += 1;
            }
        }
        var calls: usize = 0;
        for (out.blocks) |b| {
            if (b.terminator == .call or b.terminator == .drop) {
                calls += 1;
            }
        }
        try testing.expectEqual(case[1], tags);
        try testing.expectEqual(case[2], calls);
    }
}
