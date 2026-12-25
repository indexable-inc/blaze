const std = @import("std");
const h = @import("../../body/hir.zig");
const mod = @import("../../body/lower/mod.zig");
const A = std.mem.Allocator;
const crate = @import("../../names/crate.zig");

fn fixture(a: A, comptime source: []const u8) !h.Body {
    return inspect(a, source, null);
}

fn inspect(a: A, comptime source: []const u8, comptime verify: anytype) !h.Body {
    const Fixture = struct {
        fn read(_: A, _: []const u8) anyerror![]const u8 {
            return source;
        }
    };
    const Symbols = @import("../../symbols.zig").Symbols;
    const symbols = try a.create(Symbols);
    try symbols.init(a);
    const names = try crate.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "expanded.rs",
        .read = Fixture.read,
        .edition = .rust2024,
    });
    for (names.faults()) |fault| std.debug.print("{s} {s}\n", .{ @tagName(fault.code), fault.text });
    try std.testing.expectEqual(0, names.faults().len);
    for (names.children(names.table.root)) |d| {
        const row = names.row(d);
        if (row.kind == .fn_ and std.mem.eql(u8, names.text(row.name), "example")) {
            const body = try mod.lower(a, &names, d, symbols);
            if (comptime @TypeOf(verify) != @TypeOf(null)) try verify(a, &names, &body);
            return body;
        }
    }
    return error.MissingTestDefinition;
}

fn tail(body: h.Body) h.Node {
    const block = body.exprs[@backingInt(body.value)].block;
    return body.exprs[@backingInt(block.tail.unwrap().?)];
}

fn typed(a: A, names: *const crate.Crate, body: *const h.Body) !void {
    _ = try checked(a, names, body);
}

fn borrowing(a: A, names: *const crate.Crate, body: *const h.Body) !void {
    const closures = (try checked(a, names, body)).closures;
    try std.testing.expectEqual(1, closures.len);
    try std.testing.expect(closures[0].captures[0].mode == .by_ref);
}

fn checked(a: A, names: *const crate.Crate, body: *const h.Body) !@import("../../body/typed.zig").Typed {
    const ty = @import("../../types/ty.zig");
    const rust = @import("../../mod.zig");
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    var db = try rust.items.Database(rust.names.Crate).init(
        a,
        names.symbols,
        ts.global,
        &.{names},
        &.{names.rows.len},
        1,
        &rust.mono.above,
    );
    var q = db.worker(a, 0);
    try q.buildIndex();
    const result = try @import("../../body/check/mod.zig").check(a, ts, &q, body);
    for (result.faults) |fault| std.debug.print("builtin fault {s}\n", .{@tagName(fault.code)});
    try std.testing.expectEqual(0, result.faults.len);
    try std.testing.expectEqual(body.exprs.len, result.expr_ty.len);
    for (result.expr_ty) |v| try std.testing.expect(v != ty.Term.err and !ts.flags(v).has_region);
    return result;
}

test "rust.body resolved assembly aliases, split outputs and local operands" {
    const testing = std.testing;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const declaration =
        \\#[rustc_builtin_macro(asm)] macro_rules! emit {()=>{}}
        \\fn marker(){}
        \\const N:u32 = 3;
        \\
    ;
    const body = try fixture(a, declaration ++
        \\fn example(mut x:u32,mut y:u32) {
        \\    emit!("{0:e} {1} {2} {3} {4} {5}",
        \\        in(reg) x, inlateout(reg) x => y, inout(reg) x,
        \\        sym marker, const N, lateout(reg) _, options(nostack))
        \\}
    );
    const result = tail(body).asm_;
    try testing.expect(result.options.nostack);
    try testing.expectEqual('e', result.template[0].operand.modifier.?);
    try testing.expectEqual(6, result.operands.len);
    const input = result.operands[0].in.value;
    const split = result.operands[1].in_out;
    try testing.expect(split.late);
    try testing.expectEqual(body.exprs[@backingInt(input)].local, body.exprs[@backingInt(split.value)].local);
    try testing.expect(body.exprs[@backingInt(split.place.unwrap().?)].local != body.exprs[@backingInt(input)].local);
    const tied = result.operands[2].in_out;
    try testing.expectEqual(tied.value, tied.place.unwrap().?);
    try testing.expect(result.operands[3].sym.base.res == .def);
    try testing.expect(result.operands[4] == .const_);
    try testing.expect(result.operands[5].out.place == .none);
    _ = try inspect(a, declaration ++
        \\fn example(mut x:u32,y:u32) {
        \\    unsafe { emit!("{} {} {} {}", in(reg) y, inout(reg) x, const 7, const 2u32 + 3, options(nostack)); }
        \\}
    , typed);
    const vectors =
        "#[lang=\"sized\"] trait Limit {} #[lang=\"copy\"] trait Same {} impl Same for u64 {} #[repr(simd)] struct V([i32; 4]); impl Same for V {} #[repr(simd)] struct U([u32; 4]); impl Same for U {} #[repr(simd)] struct F([f32; 4]); impl Same for F {} " ++
        "#[repr(simd)] struct Only([i32; 4]); #[repr(simd)] struct Odd([i32; 3]); impl Same for Odd {} #[lang=\"maybe_uninit\"] union Raw<X> { none: (), some: X } struct Pair(u64); ";
    inline for ([_]struct { []const u8, ?anyerror }{
        .{ "(x: V, y: U)", null },
        .{ "(x: V, y: F)", error.AssemblyRegisterWidth },
        .{ "(x: Only, y: Only)", error.AssemblyOperandNotCopy },
        .{ "(x: Odd, y: Odd)", error.AssemblyRegisterClass },
        .{ "(x: Pair, y: Pair)", error.AssemblyOperandType },
        .{ "(x: Raw<V>, y: V)", null },
        .{ "(x: Raw<Pair>, y: Pair)", error.AssemblyOperandType },
        .{ "(x: u64, y: *const u8)", null },
        // Only a value that is read turns from a reference into a pointer.
        .{ "(x: &Pair, y: u64)", null },
        .{ "(x: u64, y: &Pair)", error.AssemblyOperandType },
        .{ "(x: Raw<&u64>, y: u64)", error.AssemblyOperandType },
        .{ "(x: &[u8], y: u64)", error.AssemblyPointerMetadata },
        .{ "(x: u64, y: f64)", error.AssemblyRegisterWidth },
        .{ "(x: u128, y: u128)", error.AssemblyRegisterClass },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        const source = declaration ++
            vectors ++
            "fn example" ++
            case[0] ++
            " { let mut to = y; unsafe { emit!(\"{0}\", inout(vreg) x => to); } }";
        if (case[1]) |err| {
            try testing.expectError(err, inspect(a, source, typed));
        } else {
            _ = try inspect(a, source, typed);
        }
    }
    const branch = try fixture(a, declaration ++
        \\fn example() { emit!("{}",label {loop {}},options(noreturn)) }
    );
    const target = tail(branch).asm_.operands[0].label;
    try testing.expect(branch.exprs[@backingInt(target)] == .block);
    const literal = try fixture(a, declaration ++
        \\fn example() { emit!("{}",const 7) }
    );
    try testing.expect(tail(literal).asm_.operands[0] == .const_);
}

test "rust.body formatting operands retain captures, counts and constructor identity" {
    const testing = std.testing;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const declaration =
        \\#[rustc_builtin_macro(format_args)] macro_rules! render {()=>{}}
        \\
    ;
    const constructors =
        \\#[lang="format_argument"] struct Slot<'a>(&'a u8);
        \\#[lang="sized"] trait Limit {}
        \\trait First {} trait Second {}
        \\impl<'a> Slot<'a> {
        \\    fn new_display<T:First>(x:&T)->Slot<'_>{loop{}}
        \\    fn new_debug<T:Second>(x:&T)->Slot<'_>{loop{}}
        \\    fn new_lower_hex<T:Second>(x:&T)->Slot<'_>{loop{}}
        \\}
        \\
    ;
    const body = try fixture(a, declaration ++ constructors ++
        \\fn example(n:usize, v:u32) {
        \\    render!("{v:n$} {0:x?} {v}", n+1)
        \\}
    );
    const result = tail(body).format;
    try testing.expectEqual(3, result.args.len);
    try testing.expectEqual(7, result.pieces.len);
    const display = result.pieces[1].arg;
    const debug = result.pieces[3].arg;
    const repeat = result.pieces[5].arg;
    try testing.expectEqual(display.index, repeat.index);
    try testing.expectEqual(display.constructor, repeat.constructor);
    try testing.expect(display.constructor != debug.constructor);
    try testing.expect(debug.options.debug_hex == .lower);
    try testing.expectEqual(0, debug.index);
    const width = result.args[display.options.width.arg];
    try testing.expect(body.exprs[@backingInt(width)].local !=
        body.exprs[@backingInt(result.args[display.index])].local);
    try testing.expect(body.exprs[@backingInt(result.args[debug.index])] == .binary);
    _ = try inspect(a, declaration ++ constructors ++
        \\#[lang="format_arguments"] struct Packet<'a>(&'a u8);
        \\impl First for u32 {}
        \\impl Second for u32 {}
        \\fn example(n:usize, v:u32) { render!("{v:n$} {0:?} {v:x}", v); }
        \\fn lent(n:&&usize, v:u32) { render!("{v:n$.n$}"); }
    , typed);
    // Text that names a value only looks at it.
    _ = try inspect(a, declaration ++ constructors ++
        \\#[lang="format_arguments"] struct Packet<'a>(&'a u8);
        \\#[lang="copy"] trait Copied {}
        \\struct V; impl First for V {}
        \\fn example(v:V) { || {render!("{v}");}; }
    , borrowing);
    const empty = try fixture(a, declaration ++
        \\fn example() { render!("literal") }
    );
    try testing.expectEqual(0, tail(empty).format.args.len);
    try testing.expect(!tail(empty).format.written);
    const offset = try inspect(a,
        \\struct R { f: (u8,u8) }
        \\fn example() -> usize { builtin # offset_of(R, f.1) }
    , typed);
    const value = tail(offset).offset_of;
    try testing.expectEqual(2, offset.list(value.fields).len);
    try testing.expectEqual(1, offset.ty_nodes.len);
}

test "rust.body formatting folds literals and nested formats where rustc does" {
    const testing = std.testing;
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Case = struct { []const u8, usize, usize, []const u8 };
    // Arguments and placeholders that stay, and the first text. Oracle: rustc -Zunpretty=hir.
    inline for ([_]Case{
        .{ "\"A {} {} {}\", 3, 0xffu8, r\"raw\"", 0, 0, "A 3 255 raw" },
        .{ "\"{} {}\", -1, 'c'", 2, 2, "" },
        .{ "\"{:?} {:5} {}\", 3, 3, 1.5", 3, 3, "" },
        .{ "\"E {0} {0:?} {0}\", 7", 1, 1, "E 7 " },
        .{ "\"{} {}\", &mut 8, (&(&\"z\"))", 0, 0, "8 z" },
        .{ "\"{}\", {8}", 1, 1, "" },
        .{ "\"{} {}\", 2147483647, 18446744073709551615u64", 0, 0, "2147483647 18446744073709551615" },
        .{ "\"{} {} {} {}\", 2147483648, 300u8, 128i8, 5f32", 4, 4, "" },
        .{ "\"{1} {0:1$}\", v, 5", 2, 1, "5 " },
        .{ "\"I {} {:?} {:9}\", render!(\"n{}{v}\", v), &render!(\"m{}\", 4), render!(\"{:1$}\", v, v)", 4, 3, "I n" },
        .{ "\"{0} {0}\", render!(\"n{}\", v)", 1, 2, "" },
    }) |case| {
        const body = try inspect(a,
            \\#[rustc_builtin_macro(format_args)] macro_rules! render {()=>{}}
            \\fn example(v:usize) { render!(
        ++ case[0] ++ ") }", struct {
            fn verify(_: A, names: *const crate.Crate, body: *const h.Body) !void {
                if (case[3].len != 0) {
                    try testing.expectEqualStrings(case[3], names.text(tail(body.*).format.pieces[0].text));
                }
            }
        }.verify);
        const f = tail(body).format;
        errdefer std.debug.print("{s}\n", .{case[0]});
        try testing.expect(f.written);
        try testing.expectEqual(case[1], f.args.len);
        try testing.expectEqual(2 * case[2] + 1, f.pieces.len);
        for (f.pieces, 0..) |piece, k| {
            try testing.expectEqual(k % 2 == 0, piece == .text);
            if (piece == .arg) try testing.expect(piece.arg.index < f.args.len);
        }
        // No node of a folded operand stays behind.
        var formats: usize = 0;
        for (body.exprs) |e| formats += @intFromBool(e == .format);
        try testing.expectEqual(@as(usize, if (case[2] > case[1]) 2 else 1), formats);
    }
}
