const std = @import("std");
const rust = @import("../mod.zig");
const effect = @import("../effect.zig");
const Edition = @import("../ids.zig").Edition;
const mono = rust.mono;
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;
const effects = @import("../mono/effects/mod.zig");
const header = mono.fixture[0..mem.indexOf(u8, mono.fixture, "fn leaf").?];
/// With closures, and a block of assembly.
const closures = mono.closure_fixture[0..mem.find(u8, mono.closure_fixture, "#[unsafe(no_mangle)]").?] ++
    "#[lang=\"drop\"] trait Dispose { fn drop(&mut self); } #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} " ++
    "#[rustc_builtin_macro] macro_rules! asm{()=>{}} unsafe extern \"C\" { fn leaf()->u32; } ";
const entry = "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 ";
const leaf = "unsafe extern \"C\" { fn leaf()->i32; } fn bridge()->i32 { unsafe(ffi) {leaf()} } ";

test "rust.ext_effects instances and witnesses" {
    const cases = [_]struct { []const u8, ?[]const u8 }{
        .{ "#[blaze::pure] " ++ entry ++ "{ 3 }", null },
        .{
            leaf ++ "#[blaze::noalloc] " ++ entry ++ "{ bridge() }",
            "Forbidden effect alloc in main -> bridge -> leaf",
        },
        .{
            leaf ++ "#[blaze::nonblocking] " ++ entry ++ "{ bridge() }",
            "Forbidden effect block in main -> bridge -> leaf",
        },
        .{
            leaf ++ "#[blaze::nopanic] " ++ entry ++ "{ bridge() }",
            "Forbidden effect panic in main -> bridge -> leaf",
        },
        .{ leaf ++ "#[blaze::sans_io] " ++ entry ++ "{ bridge() }", "Forbidden effect io in main -> bridge -> leaf" },
        .{ leaf ++ entry ++ "/ { alloc } { bridge() }", "Forbidden effect panic in main -> bridge -> leaf" },
        .{ "fn f()->i32 {g()} fn g()->i32 {f()} " ++ entry ++ "/ {} { f() }", "Forbidden effect diverge in main -> f" },
        .{ "unsafe extern \"C\" { fn leaf()->i32 / {io}; } " ++ entry ++ "/ {io} {unsafe(ffi) {leaf()}}", null },
        .{ "fn f()->i32 {loop{}} " ++ entry ++ "/ {diverge} { f() }", "Forbidden effect unbounded in main -> f" },
        .{ "fn f()->i32 {g()} fn g()->i32 {f()} " ++ entry ++ "/ {diverge,unbounded} { f() }", null },
        .{
            "unsafe extern \"C\" { fn leaf()->i32 / {positions}; } " ++ entry ++ "/ {} {unsafe(ffi) {leaf()}}",
            "Forbidden effect positions in main -> leaf",
        },
        .{
            "unsafe extern \"C\" { fn leaf()->i32 / {suspend}; } " ++ entry ++ "/ {} {unsafe(ffi) {leaf()}}",
            "Forbidden effect suspend in main -> leaf",
        },
        .{ "fn apply(f:fn()->i32)->i32 {f()} fn g()->i32 {3} #[blaze::nopanic] " ++ entry ++ "{ apply(g) }", null },
        .{
            leaf ++ "fn apply(f:fn()->i32)->i32 {f()} #[blaze::nopanic] " ++ entry ++ "{ apply(bridge) }",
            "Forbidden effect panic in main -> bridge -> leaf",
        },
        // What a constant of each instance decides: the library asserts so that a type has a size.
        .{
            leaf ++
                "trait K{const N:i32;} impl K for i32{const N:i32=4;} fn d<T:K>()->i32 { if const { 0 < T::N } {3} else { bridge() } } #[blaze::nopanic] " ++
                entry ++
                "{ d::<i32>() }",
            null,
        },
        .{
            leaf ++
                "trait K{const N:i32;} impl K for i32{const N:i32=0;} fn d<T:K>()->i32 { if const { 0 < T::N } {3} else { bridge() } } #[blaze::nopanic] " ++
                entry ++
                "{ d::<i32>() }",
            "Forbidden effect panic in main -> d -> bridge -> leaf",
        },
    };
    for (cases) |case| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{};
        const src = try mem.concat(a, u8, &.{ header, case[0] });
        const result = if (mem.indexOf(u8, src, "/ {") != null)
            rust.compile.singleEdition(a, src, null, &out, .blaze)
        else
            rust.compile.single(a, src, null, &out);
        errdefer debug.print("{s} {s}\n", .{ case[0], out.said.fault orelse "" });
        if (case[1]) |expected| {
            try testing.expectError(error.EffectViolation, result);
            try testing.expectEqualStrings(expected, out.said.fault.?);
        } else try result;
    }
}

test "rust.ext_effects all three-function graphs agree with transitive closure" {
    const graph = @import("../mono/effects/graph.zig");
    for (0..512) |pattern| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        var edges: [9]u32 = undefined;
        var starts: [4]usize = undefined;
        var reach: [3][3]bool = undefined;
        var n: usize = 0;
        for (0..3) |i| {
            starts[i] = n;
            for (0..3) |j| {
                reach[i][j] = pattern & (@as(usize, 1) << @intCast(3 * i + j)) != 0;
                if (!reach[i][j]) continue;
                edges[n] = @intCast(j);
                n += 1;
            }
        }
        starts[3] = n;
        for (0..3) |k| {
            for (0..3) |i| {
                for (0..3) |j| {
                    reach[i][j] = reach[i][j] or (reach[i][k] and reach[k][j]);
                }
            }
        }
        const seeds = [_]effect.Row{ effect.bit(.io), effect.bit(.alloc), effect.bit(.panic) };
        var local = seeds;
        const actual = try graph.settle(
            effect.Row,
            arena.allocator(),
            &starts,
            edges[0..n],
            &local,
            effect.cycle,
        );
        for (0..3) |i| {
            var expected = seeds[i];
            for (0..3) |j| {
                if (reach[i][j]) {
                    expected |= seeds[j];
                    if (reach[j][j]) expected |= effect.cycle;
                }
            }
            try testing.expectEqual(expected, actual[i]);
        }
    }
}

test "rust.ext_effects a bounds assertion panics, and what the panic does on its way does not count" {
    for ([_]struct { []const u8, ?[]const u8 }{
        .{ "#[blaze::noalloc]", null },
        .{ "#[blaze::nonblocking] #[blaze::sans_io]", null },
        .{ "#[blaze::nopanic]", "Forbidden effect panic in get" },
    }) |case| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{};
        const src = try mem.replaceOwned(
            u8,
            a,
            mono.bounds_fixture,
            "fn get(",
            try mem.concat(a, u8, &.{ case[0], " fn get(" }),
        );
        errdefer debug.print("{s} {s}\n", .{ case[0], out.said.fault orelse "" });
        const result = rust.compile.single(a, src, null, &out);
        if (case[1]) |expected| {
            try testing.expectError(error.EffectViolation, result);
            try testing.expectEqualStrings(expected, out.said.fault.?);
        } else try result;
    }
}

test "rust.ext_effects trust stops just the promised effects at the caller boundary" {
    for ([_][]const u8{ "nopanic", "nonblocking", "noalloc", "pure" }) |mark| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{};
        const src = try mem.concat(
            a,
            u8,
            &.{
                header,
                leaf,
                "#[blaze::",
                mark,
                "(trusted = \"vtable contract\")] fn safe()->i32 {bridge()} #[blaze::",
                mark,
                "] ",
                entry,
                "{safe()}",
            },
        );
        try rust.compile.single(a, src, null, &out);
    }
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    var out: mono.Product = .{};
    const src = header ++
        leaf ++
        "#[blaze::nopanic(trusted = \"vtable contract\")] fn safe()->i32 {bridge()} #[blaze::noalloc] " ++
        entry ++
        "{safe()}";
    try testing.expectError(error.EffectViolation, rust.compile.single(arena.allocator(), src, null, &out));
    try testing.expectEqualStrings("Forbidden effect alloc in main -> safe -> bridge -> leaf", out.said.fault.?);
}

test "rust.ext_effects trust requires one nonempty reason" {
    for ([_][]const u8{
        "",                "trusted",              "trusted = 1",   "trusted = \"\"",
        "trusted = r\"\"", "trusted = \"x\", foo", "other = \"x\"",
    }) |args| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const src = try mem.concat(a, u8, &.{ header, "#[blaze::nopanic(", args, ")] ", entry, "{3}" });
        var out: mono.Product = .{};
        try testing.expectError(error.GapEffectArguments, rust.compile.single(a, src, null, &out));
    }
}

test "rust.ext_effects a trusted edge in a cycle leaves other paths visible" {
    const graph = @import("../mono/effects/graph.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    // 0 calls both 1 and 2. 1 and 2 call each other and 3.
    const starts = [_]usize{ 0, 2, 4, 6, 6 };
    const edges = [_]u32{ 1, 2, 2, 3, 1, 3 };
    const panic = effect.bit(.panic);
    const alloc = effect.bit(.alloc);
    var local = [_]effect.Row{ 0, 0, 0, panic | alloc };
    const rows = try graph.settleMasked(effect.Row, a, &starts, &edges, &local, effect.cycle, &.{ 0, panic, 0, 0 });
    try testing.expectEqualSlices(
        effect.Row,
        &.{ panic | alloc | effect.cycle, alloc | effect.cycle, panic | alloc | effect.cycle, panic | alloc },
        rows,
    );
    try testing.expectEqualSlices(u32, &.{ 0, 2, 3 }, try graph.witness(a, &starts, &edges, &local, rows, 0, panic));
    // A panic that allocates and an allocation that panics are no cycle of the program, since both are trusted for the
    // rest.
    var ends = [_]effect.Row{ 0, panic, alloc };
    const settled = try graph.settleMasked(
        effect.Row,
        a,
        &.{ 0, 1, 2, 3 },
        &.{ 1, 2, 1 },
        &ends,
        effect.cycle,
        &.{ 0, ~panic, ~alloc },
    );
    try testing.expectEqualSlices(effect.Row, &.{ panic, panic, alloc }, settled);
}

test "rust.ext_effects pure pointers check targets and widen only to ordinary pointers" {
    const prelude = mono.closure_fixture[0..comptime mem.indexOf(u8, mono.closure_fixture, "#[unsafe(no_mangle)]").?] ++
        "#[lang=\"drop\"] trait Dispose {} #[lang=\"drop_glue\"] fn drop_glue<T>(_: &mut T) {} " ++
        "fn apply(p:pure fn()->i32)->i32 / {} {p()} fn three()->i32{3} ";
    const Outcome = enum { accepted, effect, mismatch };
    for ([_]struct { []const u8, Outcome }{
        .{ entry ++ "/ {} {apply(three)}", .accepted },
        .{ "const P:pure fn()->i32=three; " ++ entry ++ "/ {} {apply(P)}", .accepted },
        .{ "static P:pure fn()->i32=three; " ++ entry ++ "{apply(P)}", .accepted },
        .{
            "fn spin()->i32{loop{}} fn wrap()->i32{spin()} const P:pure fn()->i32=wrap; " ++ entry ++ "{apply(P)}",
            .effect,
        },
        .{ "fn spin()->i32{loop{}} static P:pure fn()->i32=spin; " ++ entry ++ "{apply(P)}", .effect },
        .{ entry ++ "/ {} {apply(||3)}", .accepted },
        .{
            "pure fn id(x:&i32)->i32{*x} type P<T> = pure fn(&T)->T; " ++ entry ++ "/ {} {let p:P<i32> = id; p(&3)}",
            .accepted,
        },
        .{ entry ++ "/ {} {let p:pure fn()->i32=three; let _q:fn()->i32=p; 3}", .accepted },
        .{
            entry ++ "/ {} {let p:pure fn()->i32=three; let q:fn()->i32=three; let _r=if true {p} else {q}; 3}",
            .accepted,
        },
        .{ entry ++ "{let p:fn()->i32=three; apply(p)}", .mismatch },
        .{ "fn spin()->i32{loop{}} " ++ entry ++ "{apply(spin)}", .effect },
        .{ "fn spin()->i32{loop{}} " ++ entry ++ "{apply(||spin())}", .effect },
        .{ "pure fn spin()->i32{loop{}} " ++ entry ++ "{spin()}", .effect },
    }) |case| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{};
        const src = try mem.concat(a, u8, &.{ prelude, case[0] });
        errdefer debug.print("{s} {s}\n", .{ case[0], out.said.fault orelse "" });
        const result = rust.compile.singleEdition(a, src, null, &out, .blaze);
        switch (case[1]) {
            .accepted => try result,
            .effect => {
                try testing.expectError(error.EffectViolation, result);
                try testing.expect(mem.startsWith(u8, out.said.fault.?, "Forbidden effect diverge"));
            },
            .mismatch => {
                if (result) |_| {
                    return error.Accepted;
                } else |err| if (!mem.startsWith(u8, out.said.fault orelse "", "mismatched_types")) {
                    return err;
                }
            },
        }
    }
}

test "rust.ext_effects a cast that only reads plain values is pure, and one that can write or reach a cell is not" {
    const state = "Forbidden effect state in main -> f";
    const atomic =
        "trait Primitive { type Storage; } #[repr(C,align(1))] struct Align1<T>(T); #[repr(C,align(8))] struct Align8<T>(T); #[repr(transparent)] struct Cell<T>(T); " ++
        "impl Primitive for bool { type Storage = Align1<u8>; } impl<T> Primitive for *mut T { type Storage = Align8<*mut T>; } #[repr(C)] struct Atomic<T: Primitive> { v: Cell<T::Storage> } ";
    const turn = "#[rustc_intrinsic] const unsafe(transmute) fn transmute<A,B>(a:A)->B; ";
    const refined = "#[rustc_builtin_macro(pattern_type)] macro_rules! refined {($($t:tt)*)=>{}} ";
    for ([_]struct { []const u8, ?[]const u8 }{
        .{
            turn ++
                refined ++
                "struct Count(refined!(usize is 1..)); fn f(n:usize)->i32{ let x: Count = unsafe(transmute) { transmute(n) }; let y: usize = unsafe(transmute) { transmute(x) }; y as i32 } " ++
                entry ++
                "/ {} { f(3) }",
            null,
        },
        .{
            turn ++
                refined ++
                "struct Address(refined!(*const u8 is !null)); fn f(p:Address)->i32 / {} { let x: usize = unsafe(transmute) { transmute(p) }; 3 } " ++
                entry ++
                "{ f(unsafe(transmute) {transmute(&1u8)}) }",
            "Forbidden effect state in f",
        },
        .{
            turn ++
                "fn f(n:u24)->i32{ let x: i24 = unsafe(transmute) { transmute(n) }; x as i32 } " ++
                entry ++
                "/ {} { f(3) }",
            null,
        },
        .{ "fn f(s:&str)->i32{ let p = s as *const str as *const u8; 3 } " ++ entry ++ "/ {} { f(\"a\") }", null },
        .{
            "fn f(s:&[u8;2])->i32{ let p = s as *const [u8;2] as *const [i8;2]; 3 } " ++ entry ++ "/ {} { f(&[1,2]) }",
            null,
        },
        .{
            "fn f<T>(a:*const T,b:*const T)->i32{ (a as *const () == b as *const ()) as i32 } " ++
                entry ++
                "/ {} { f::<u8>(&1,&2) }",
            null,
        },
        .{ "fn f(p:*const ())->i32{ let q = p as *const u8; 3 } " ++ entry ++ "/ {} { f(&()) }", state },
        .{ "fn f(p:*const u8)->i32{ let q = p as *mut (); 3 } " ++ entry ++ "/ {} { f(&1) }", state },
        .{ "fn f(p:*mut u8)->i32{ let q = p as *mut (); 3 } " ++ entry ++ "/ {} { let mut n = 1; f(&mut n) }", state },
        .{
            "fn f(p:*mut u8)->i32{ let q = p as *const (); 3 } " ++ entry ++ "/ {} { let mut n = 1; f(&mut n) }",
            state,
        },
        .{ "fn f(p:*const u8)->i32{ let q = p as *const () as *mut (); 3 } " ++ entry ++ "/ {} { f(&1) }", state },
        .{ "fn f(n:usize)->i32{ let q = n as *const (); 3 } " ++ entry ++ "/ {} { f(0) }", state },
        .{
            "#[lang=\"non_null\"] struct N<T>(*const T); #[rustc_intrinsic] const unsafe(transmute) fn transmute<A,B>(a:A)->B; " ++
                "fn f(s:*mut u8)->i32{ let n: N<u8> = unsafe(transmute) { transmute(s) }; let p: *mut u8 = unsafe(transmute) { transmute(n) }; 3 } " ++ entry ++ "/ {} { let mut x = 1u8; f(&mut x) }",
            null,
        },
        // The text of a message is behind a pointer that could write, in a field that only its own functions see.
        .{
            "#[lang=\"non_null\"] struct N<T>(*const T); #[lang=\"format_arguments\"] struct Said<'a>{ n: N<u8>, a: &'a u8 } " ++ turn ++
                "impl<'a> Said<'a> { fn of(s:*const u8, a:&'a u8)->Said<'a>{ Said { n: unsafe(transmute) { transmute(s) }, a } } } fn f(s:&u8)->i32{ Said::of(s, s); 3 } " ++ entry ++ "/ {} { f(&1) }",
            null,
        },
        .{ "#[lang=\"non_null\"] struct N<T>(*const T); struct Said<'a>{ n: N<u8>, a: &'a u8 } " ++ turn ++
            "impl<'a> Said<'a> { fn of(s:*const u8, a:&'a u8)->Said<'a>{ Said { n: unsafe(transmute) { transmute(s) }, a } } } fn f(s:&u8)->i32{ Said::of(s, s); 3 } " ++ entry ++ "/ {} { f(&1) }", "Forbidden effect state in main -> f -> of" },
        .{
            "#[lang=\"non_null\"] struct N<T>(*const T); #[lang=\"format_arguments\"] struct Said<'a>{ n: N<u8>, a: &'a u8 } " ++ turn ++
                "trait Make<'a> { fn of(s:*const u8, a:&'a u8)->Said<'a>; } impl<'a> Make<'a> for Said<'a> { fn of(s:*const u8, a:&'a u8)->Said<'a>{ Said { n: unsafe(transmute) { transmute(s) }, a } } } fn f(s:&u8)->i32{ Said::of(s, s); 3 } " ++ entry ++ "/ {} { f(&1) }",
            "Forbidden effect state in main -> f -> of",
        },
        .{ "struct N<T>(*const T); #[rustc_intrinsic] const unsafe(transmute) fn transmute<A,B>(a:A)->B; " ++
            "fn f(s:*const u8)->i32{ let n = N(s); let p: *mut u8 = unsafe(transmute) { transmute(n) }; 3 } " ++
            entry ++
            "/ {} { f(&1) }", state },
        .{ "#[rustc_intrinsic] const unsafe(ptr) fn compare_bytes(a:*const u8,b:*const u8,n:usize)->i32; " ++
            "fn f(s:&u8)->i32{ unsafe(ptr) { compare_bytes(s, s, 1) } } " ++ entry ++ "/ {} { f(&1) }", null },
        .{ "fn f(s:&u8)->i32{ let p = s as *const u8 as *mut u8; 3 } " ++ entry ++ "/ {} { f(&1) }", state },
        .{
            "struct Cell(u8); fn f(s:&u8)->i32{ let p = s as *const u8 as *const Cell; 3 } " ++
                entry ++
                "/ {} { f(&1) }",
            state,
        },
        .{
            "struct Cell(u8); #[lang=\"manually_drop\"] #[repr(transparent)] struct M<T>(T); fn f(s:&M<Cell>)->i32{ let p = s as *const M<Cell> as *const Cell; 3 } " ++ entry ++ "/ {} { f(&M(Cell(1))) }",
            null,
        },
        .{
            "struct Cell(u8); #[lang=\"manually_drop\"] #[repr(transparent)] struct M<T>(T); fn f(s:&M<Cell>)->i32{ let p = s as *const M<Cell> as *const u8; 3 } " ++ entry ++ "/ {} { f(&M(Cell(1))) }",
            state,
        },
        .{
            turn ++
                "struct Cell(u8); struct Slot<T>{ x: [T; 2] } fn f(b:[bool;2])->i32{ let c: Slot<Cell> = unsafe(transmute) { transmute(b) }; 3 } " ++
                entry ++
                "/ {} { f([true, false]) }",
            null,
        },
        .{
            turn ++
                "enum E { A(u8), B } fn f(b:u16)->i32{ let c: E = unsafe(transmute) { transmute(b) }; 3 } " ++
                entry ++
                "/ {} { f(0) }",
            null,
        },
        .{
            turn ++
                "enum E { A(usize), B(&'static u8) } fn f(b:E)->i32{ let c: [usize; 2] = unsafe(transmute) { transmute(b) }; 3 } " ++
                entry ++
                "/ {} { f(E::A(1)) }",
            state,
        },
        .{
            turn ++
                "struct Held { at: *const u8 } fn f(b:usize)->i32{ let c: Held = unsafe(transmute) { transmute(b) }; 3 } " ++
                entry ++
                "/ {} { f(1) }",
            state,
        },
        .{
            turn ++
                "struct Held { at: *const u8 } fn f(b:&u8)->i32{ let c: Held = unsafe(transmute) { transmute(b) }; 3 } " ++
                entry ++
                "/ {} { f(&1) }",
            state,
        },
        .{
            turn ++
                "union U { a: usize, b: *const u8 } fn f(b:usize)->i32{ let c: U = unsafe(transmute) { transmute(b) }; 3 } " ++
                entry ++
                "/ {} { f(1) }",
            state,
        },
        .{
            turn ++
                "union U { a: usize, b: u8 } fn f(b:usize)->i32{ let c: U = unsafe(transmute) { transmute(b) }; 3 } " ++
                entry ++
                "/ {} { f(1) }",
            null,
        },
        // An unaligned read of a word and a borrowed view over bytes.
        .{
            "#[repr(packed)] struct Word<T>(T); fn f(s:&u32)->i32{ let p = s as *const u32 as *const Word<u32>; 3 } " ++
                entry ++
                "/ {} { f(&1) }",
            null,
        },
        .{
            "#[repr(packed)] struct Words(u32, *const u8); fn f(s:&u32)->i32{ let p = s as *const u32 as *const Words; 3 } " ++ entry ++ "/ {} { f(&1) }",
            state,
        },
        .{
            "#[repr(packed)] struct Word<T>(T); fn f(s:&usize)->i32{ let p = s as *const usize as *const Word<*const u8>; 3 } " ++ entry ++ "/ {} { f(&1) }",
            state,
        },
        .{
            "#[repr(simd, packed)] struct Bytes([u8;16]); #[repr(simd)] struct Lanes([u8;16]); fn f(s:*const Bytes)->i32{ let p = s as *const Lanes; 3 } " ++ entry ++ "/ {} { f(&Bytes([1;16])) }",
            null,
        },
        .{
            "#[repr(simd)] struct Lanes([u8;16]); fn f(s:*mut [u8;16])->i32{ let p = s as *mut Lanes; 3 } " ++
                entry ++
                "/ {} { let mut a = [0;16]; f(&mut a) }",
            state,
        },
        .{
            "#[repr(simd)] struct Pointers([*const u8;4]); fn f(s:*const [usize;4])->i32{ let p = s as *const Pointers; 3 } " ++ entry ++ "/ {} { f(&[0;4]) }",
            state,
        },
        .{
            "#[repr(transparent)] struct Name { b: [u8] } #[repr(transparent)] struct Path(Name); fn f(s:&[u8])->i32{ let p = s as *const [u8] as *const Name as *const Path; 3 } " ++ entry ++ "/ {} { f(&[1,2]) }",
            null,
        },
        .{
            "#[repr(transparent)] struct Name { b: [u8] } fn f(s:&[u8])->i32{ let p = s as *const [u8] as *mut Name; 3 } " ++ entry ++ "/ {} { f(&[1,2]) }",
            state,
        },
        .{
            "#[repr(transparent)] struct Word(u8); fn f(s:&mut u8)->i32{ let p = s as *mut u8 as *mut Word; 3 } " ++
                entry ++
                "/ {} { let mut x=1; f(&mut x) }",
            state,
        },
        .{
            "#[repr(transparent)] struct Inner(*const u8); fn f(s:&*const u8)->i32{ let p = s as *const *const u8 as *const Inner; 3 } " ++ entry ++ "/ {} { let x = &1u8 as *const u8; f(&x) }",
            state,
        },
        .{
            "struct Cell(u8); #[repr(transparent)] struct Name(Cell); fn f(s:&u8)->i32{ let p = s as *const u8 as *const Name; 3 } " ++ entry ++ "/ {} { f(&1) }",
            state,
        },
        .{
            "#[lang=\"unsafe_cell\"] #[repr(transparent)] struct UnsafeCell<T>{value:T} #[repr(transparent)] struct Name(UnsafeCell<u8>); fn f(s:&u8)->i32{ let p = s as *const u8 as *const Name; 3 } " ++ entry ++ "/ {} { f(&1) }",
            state,
        },
        // A static is state only where a program may write to it.
        .{ "static T:[u8;4]=[1,2,3,4]; fn f(n:usize)->i32{ T[n & 3] as i32 } " ++ entry ++ "/ {panic} { f(1) }", null },
        .{
            "struct Row { name: &'static str, next: Option<&'static Row> } enum Option<T>{None,Some(T)} static R:Row=Row{name:\"a\",next:Option::None}; static S:Row=Row{name:\"b\",next:Option::Some(&R)}; fn f()->i32{ let s = &S; let n = s.name; 3 } " ++ entry ++ "/ {} { f() }",
            null,
        },
        .{
            "#[lang=\"unsafe_cell\"] struct UnsafeCell<T>{value:T} #[lang=\"freeze\"] unsafe auto trait Freeze{} impl<T> !Freeze for UnsafeCell<T>{} struct Held(UnsafeCell<u8>); static C:Held=Held(UnsafeCell{value:1}); fn f()->i32{ let c = &C; 3 } " ++ entry ++ "/ {} { f() }",
            state,
        },
        .{
            "#[lang=\"unsafe_cell\"] struct UnsafeCell<T>{value:T} #[lang=\"freeze\"] unsafe auto trait Freeze{} impl<T> !Freeze for UnsafeCell<T>{} struct Two<T>(u8,T); static C:Two<UnsafeCell<u8>>=Two(1,UnsafeCell{value:1}); fn f()->i32{ let c = &C; 3 } " ++ entry ++ "/ {} { f() }",
            state,
        },
        .{
            "#[lang=\"unsafe_cell\"] struct UnsafeCell<T>{value:T} #[lang=\"freeze\"] unsafe auto trait Freeze{} impl<T> !Freeze for UnsafeCell<T>{} struct Held(UnsafeCell<u8>); static C:Held=Held(UnsafeCell{value:1}); static R:[&'static Held;1]=[&C]; fn f()->i32{ let c = &R; 3 } " ++ entry ++ "/ {} { f() }",
            state,
        },
        .{ "static mut M:u8=1; fn f()->i32{ let p = &raw const M; 3 } " ++ entry ++ "/ {} { f() }", state },
        .{
            "struct Held(*mut u8); static mut M:u8=1; static P:Held=Held(&raw mut M); fn f()->i32{ let p = &P; 3 } " ++
                entry ++
                "/ {} { f() }",
            state,
        },
        .{
            "unsafe extern \"C\" { static X:u8; } fn f()->i32{ let p = &raw const X; 3 } " ++ entry ++ "/ {} { f() }",
            state,
        },
        // As `core` has `AtomicBool::new` and `AtomicPtr::new`.
        .{
            turn ++
                atomic ++
                "fn f(b:bool)->i32{ let c: Atomic<bool> = unsafe(transmute) { transmute(b) }; 3 } " ++
                entry ++
                "/ {} { f(true) }",
            null,
        },
        .{
            turn ++
                atomic ++
                "fn f(b:*mut u8)->i32{ let c: Atomic<*mut u8> = unsafe(transmute) { transmute(b) }; 3 } " ++
                entry ++
                "/ {} { let mut x = 1u8; f(&mut x) }",
            state,
        },
        .{
            "struct Cell(u8); struct M<T>(T); fn f(s:&M<Cell>)->i32{ let p = s as *const M<Cell> as *const Cell; 3 } " ++ entry ++ "/ {} { f(&M(Cell(1))) }",
            state,
        },
    }) |case| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{};
        errdefer debug.print("{s} {s}\n", .{ case[0], out.said.fault orelse "" });
        const result = rust.compile.singleEdition(
            a,
            try mem.concat(
                a,
                u8,
                &.{
                    header,
                    "#[lang=\"copy\"] trait Copy {} #[lang=\"drop\"] trait Drop { fn drop(&mut self); } ",
                    case[0],
                },
            ),
            null,
            &out,
            .blaze,
        );
        if (case[1]) |expected| {
            try testing.expectError(error.EffectViolation, result);
            try testing.expectEqualStrings(expected, out.said.fault.?);
        } else try result;
    }
}

const Assembled = struct {
    head: []const u8,
    value: []const u8 = "x",
    call: []const u8,

    const plain: Assembled = .{ .head = "fn f()->u32", .call = "f()" };
    /// The definition of a generic function has no code, so there the text is all that says what it does.
    const generic: Assembled = .{
        .head = "fn f<G:Fn()->u32>(g:G)->u32",
        .value = "g() ^ x",
        .call = "f(|| unsafe {leaf()})",
    };
    const with_number: Assembled = .{
        .head = "fn f<G:Fn()->u32,const N:u32>(g:G)->u32",
        .value = "g() ^ x",
        .call = "f::<_,208>(|| unsafe {leaf()})",
    };

    /// Compiles this function with a `limit` and `text` as its block, and says whether the block broke it.
    fn breaks(
        f: Assembled,
        a: mem.Allocator,
        out: *mono.Product,
        before: []const u8,
        limit: []const u8,
        text: []const u8,
    ) !bool {
        out.cfg = &.{.{ .key = "target_arch", .value = "x86_64" }};
        errdefer debug.print("{s} {s} {s}\n", .{ f.head, text, out.said.fault orelse "" });
        const source = try mem.concat(a, u8, &.{
            closures, before, "#[blaze::limit(", limit, ")] ",         f.head, " { let x: u32; unsafe { ",
            text,     " } ",  f.value,           " } ", entry ++ "{ ", f.call, " as i32 }",
        });
        rust.compile.single(a, source, null, out) catch |err| {
            if (err != error.EffectViolation) return err;
            const fault = try mem.concat(a, u8, &.{ "Forbidden effect ", limit, " in f" });
            try testing.expect(mem.startsWith(u8, out.said.fault.?, fault));
            return true;
        };
        return false;
    }
};

const Does = enum { moves, asks, declared, anything };

/// Checks what a block of assembly counts as, alone and in a generic definition.
fn does(before: []const u8, text: []const u8, want: Does) !void {
    for ([_]@import("../../ir/ssa/mod.zig").convention.Target{ .sysv, .win64 }) |target| {
        for ([_]Assembled{ .plain, .generic }, 0..) |f, calls_leaf| {
            for ([_][]const u8{ "io", "state" }) |limit| {
                var arena = heap.ArenaAllocator.init(testing.allocator);
                defer arena.deinit();
                var out: mono.Product = .{ .target = target, .audit_caps = true };
                const broken = try f.breaks(arena.allocator(), &out, before, limit, text);
                errdefer debug.print("{s} {s} {s}\n", .{ f.head, limit, text });
                try testing.expectEqual(switch (want) {
                    .asks => mem.eql(u8, limit, "state"),
                    .moves, .declared => false,
                    .anything => true,
                }, broken);
                if (broken) continue;
                // Who asks what a program may reach hears of code that nobody checked. The closure calls such code too.
                var unchecked = false;
                for (out.capabilities) |x| unchecked = unchecked or x & effects.opaque_call != 0;
                try testing.expectEqual(calls_leaf == 1 or want == .declared, unchecked);
            }
        }
    }
}

test "rust.ext_effects assembly does what its bytes say, then what its author says, and else anything" {
    // The last byte of `xgetbv`.
    const last = "const LAST: u32 = 208; ";
    for ([_]struct { []const u8, Does }{
        // As in `core::arch`: rbx is not for a text to name as an operand.
        .{
            "asm!(\"mov {0:r}, rbx\", \"cpuid\", \"xchg {0:r}, rbx\", out(reg) x, inout(\"eax\") 7u32 => _, inout(\"ecx\") 0u32 => _, out(\"edx\") _);",
            .asks,
        },
        .{ "asm!(\"xgetbv\", out(\"eax\") x, in(\"ecx\") 0u32, out(\"edx\") _);", .asks },
        .{ "asm!(\"syscall\", inout(\"eax\") 39u32 => x, out(\"rcx\") _, out(\"r11\") _);", .anything },
        .{ "asm!(\"cpuid\", \"syscall\", inout(\"eax\") 39u32 => x, out(\"rcx\") _, out(\"r11\") _);", .anything },
        .{ "asm!(\"rdtsc\", out(\"eax\") x, out(\"edx\") _);", .anything },
        .{ "asm!(\"shl {0:e}, 3\", inout(reg) 39u32 => x, options(pure, nomem, nostack));", .moves },
        .{ "asm!(\"mov {0:e}, {1:e}\", out(reg) x, in(reg) 39u32);", .moves },
        // The bytes decide, not the words of the text.
        .{ "asm!(\".byte 0x0f, 0x01, 0xd0\", out(\"eax\") x, in(\"ecx\") 0u32, out(\"edx\") _);", .asks },
        .{ "asm!(\".byte 0x0f, 0x05\", inout(\"eax\") 39u32 => x, out(\"rcx\") _, out(\"r11\") _);", .anything },
        // Nor does the word of the author, where they answer.
        .{
            "asm!(\"xgetbv\", out(\"eax\") x, in(\"ecx\") 0u32, out(\"edx\") _, options(pure, nomem, nostack));",
            .asks,
        },
        .{ "asm!(\"add {0:e}, 1\", inout(reg) 39u32 => x, options(pure, nomem, nostack));", .declared },
        .{
            "asm!(\"2:\", \"dec {0:e}\", \"jnz 2b\", inout(reg) 39u32 => x, options(pure, nomem, nostack));",
            .declared,
        },
        .{ "asm!(\"add {0:e}, 1\", inout(reg) 39u32 => x, options(nomem, nostack));", .anything },
        .{ "asm!(\"add {0:e}, 1\", inout(reg) 39u32 => x, options(pure, readonly, nostack));", .anything },
        // A number that names no parameter is known in the definition too.
        .{ "asm!(\"add {0:e}, {1}\", inout(reg) 39u32 => x, const 4, options(pure, nomem, nostack));", .declared },
        .{
            "asm!(\"add {0:e}, {1}\", inout(reg) 39u32 => x, const LAST - 5, options(pure, nomem, nostack));",
            .declared,
        },
        .{
            "asm!(\".byte 0x0f, 0x01, {n}\", n = const LAST, out(\"eax\") x, in(\"ecx\") 0u32, out(\"edx\") _);",
            .asks,
        },
        .{
            "asm!(\".byte 0x0f, {n}\", n = const 5u32, inout(\"eax\") 39u32 => x, out(\"rcx\") _, out(\"r11\") _);",
            .anything,
        },
        // One that may unwind does what its instructions say, but the author's word is not taken for it.
        .{
            "asm!(\"xgetbv\", out(\"eax\") x, in(\"ecx\") 0u32, out(\"edx\") _, options(may_unwind));",
            .asks,
        },
        .{ "asm!(\"shl {0:e}, 3\", inout(reg) 39u32 => x, options(may_unwind));", .moves },
        .{
            "asm!(\"add {0:e}, 1\", inout(reg) 39u32 => x, options(pure, nomem, may_unwind));",
            .anything,
        },
    }) |case| try does(last, case[0], case[1]);
}

test "rust.ext_effects assembly that names a function or a static counts as anything" {
    // An exported function is part of every program, and so is what it calls.
    const outside = "#[rustc_builtin_macro] macro_rules! global_asm{()=>{}} " ++
        "global_asm!(\".globl outside\", \"outside:\", \"syscall\", \"ret\"); #[unsafe(no_mangle)] extern \"C\" fn named()->u32 { unsafe {leaf()}; 3 } ";
    for ([_][]const u8{
        "asm!(\"call {g}\", g = sym named, out(\"eax\") x, options(pure, nomem));",
        "asm!(\"call named\", out(\"eax\") x, options(pure, nomem));",
        "asm!(\"call outside\", out(\"eax\") x, options(pure, nomem));",
        "asm!(\"lea {0:r}, [rip + named]\", \"call {0:r}\", out(reg) _, out(\"eax\") x, options(pure, nomem));",
    }) |text| try does(outside, text, .anything);
}

test "rust.ext_effects assembly with a number that only the instance knows counts as anything in the definition" {
    // `xgetbv`, and with another number `syscall`.
    inline for (.{ "N", "{ N + 1 - 1 }" }) |number| {
        inline for (.{ "", ", options(pure, nomem, nostack)" }) |options| {
            for ([_][]const u8{ "io", "state" }) |limit| {
                var arena = heap.ArenaAllocator.init(testing.allocator);
                defer arena.deinit();
                var out: mono.Product = .{ .target = .sysv };
                const text = "asm!(\".byte 0x0f, 0x01, {n}\", n = const " ++ number ++
                    ", out(\"eax\") x, in(\"ecx\") 0u32, out(\"edx\") _" ++ options ++ ");";
                try testing.expect(try Assembled.with_number.breaks(arena.allocator(), &out, "", limit, text));
            }
        }
    }
}

test "rust.ext_effects a test footprint requires one known fact and a reason" {
    for ([_][]const u8{
        "#[blaze::footprint]",
        "#[blaze::footprint(hidden)]",
        "#[blaze::footprint(hidden, trusted = \"\")]",
        "#[blaze::footprint(unknown, trusted = \"reason\")]",
        "#[blaze::footprint(clock, trusted = \"timer\")] #[blaze::footprint(hidden, trusted = \"discarded\")]",
    }) |attr| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const src = try mem.concat(a, u8, &.{ header, attr, entry, "{3}" });
        var out: mono.Product = .{};
        try testing.expectError(error.GapEffectArguments, rust.compile.single(a, src, null, &out));
    }
}

test "rust.ext_effects a module limits private functions and may only lifts inherited bits" {
    const prefix = "#![blaze::limit(alloc, block)]\n" ++ header ++ "unsafe extern \"C\" { fn leaf()->i32; } ";
    for ([_]struct { []const u8, ?[]const u8 }{
        .{ "", "Forbidden effect alloc in bridge -> leaf" },
        .{ "#[blaze::may(alloc)]", "Forbidden effect block in bridge -> leaf" },
        .{ "#[blaze::may(alloc, block)]", null },
        .{ "#[blaze::may(alloc, block)] #[blaze::limit(state)]", "Forbidden effect state in bridge -> leaf" },
    }) |case| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const src = try mem.concat(
            a,
            u8,
            &.{
                prefix,
                case[0],
                " fn bridge()->i32 {unsafe(ffi){leaf()}} #[blaze::may(alloc, block)] ",
                entry,
                "{bridge()}",
            },
        );
        var out: mono.Product = .{};
        const result = rust.compile.singleEdition(a, src, null, &out, .blaze2027);
        if (case[1]) |expected| {
            try testing.expectError(error.EffectViolation, result);
            try testing.expect(mem.startsWith(u8, out.said.fault.?, expected));
            try testing.expect(mem.indexOf(u8, out.said.fault.?, "limit at ") != null);
        } else try result;
    }
}

test "rust.ext_effects the limit of a file or a package leaves what a derive makes to its callers" {
    const prefix = header ++
        "#[lang=\"copy\"] trait Duplicable {} #[lang=\"drop\"] trait Dispose { fn drop(&mut self); } " ++
        "#[lang=\"clone\"] #[rustc_diagnostic_item=\"Clone\"] trait Clone { fn clone(&self)->Self; } " ++
        "#[rustc_builtin_macro] macro Clone($i:item) {} unsafe extern \"C\" { fn leaf()->i32; } struct Deep(i32); " ++
        // The name in front of `may` is a word, not a path that the crate can take.
        "mod blaze { pub mod may {} } " ++
        "impl Clone for Deep { #[blaze::may(alloc, block)] fn clone(&self)->Deep {Deep(unsafe {leaf()})} } ";
    const by_hand = "impl Clone for S {fn clone(&self)->S {S(self.0.clone())}} ";
    const calls = "#[blaze::may(alloc, block)] " ++ entry ++ "{S(Deep(1)).clone().0.0}";
    const refused = "Forbidden effect alloc in clone -> clone -> leaf (limit at ";
    const bits = effect.bit(.alloc) | effect.bit(.block);
    for ([_]struct { []const u8, ?[]const u8 }{
        .{ "#[derive(Clone)] struct S(Deep); " ++ calls, null },
        // Nobody else gets the exception without a word: not who says that something derived an impl.
        .{ "struct S(Deep); #[automatically_derived] " ++ by_hand ++ calls, refused },
        .{
            "macro_rules! made {($s:ident) => {#[automatically_derived] impl Clone for $s {fn clone(&self)->$s {$s(self.0.clone())}}}} struct S(Deep); made!(S); " ++ calls,
            refused,
        },
        .{
            "#[derive(Clone)] struct S(Deep); fn twice(s:&S)->S {s.clone().clone()} #[blaze::may(alloc, block)] " ++
                entry ++
                "{twice(&S(Deep(1))).0.0}",
            "Forbidden effect alloc in twice -> clone -> clone -> leaf (limit at ",
        },
    }) |case| {
        for ([_]Edition{ .rust2015, .rust2018, .rust2021, .rust2024, .blaze }) |edition| {
            for ([_]effect.PackageLimit{ .{}, .{ .bits = bits, .file = "package.bl", .line = 7 } }) |limit| {
                var arena = heap.ArenaAllocator.init(testing.allocator);
                defer arena.deinit();
                const a = arena.allocator();
                const inner = if (limit.bits == 0) "#![blaze::limit(alloc, block)]\n" else "";
                var src = try mem.concat(a, u8, &.{ inner, prefix, case[0] });
                if (edition == .blaze) src = try mem.replaceOwned(u8, a, src, "unsafe {", "unsafe(ffi) {");
                var out: mono.Product = .{ .limit = limit };
                errdefer debug.print("{s} {d} {s}: {s}\n", .{
                    @tagName(edition),
                    limit.bits,
                    case[0],
                    out.said.fault orelse "",
                });
                const result = rust.compile.singleEdition(a, src, null, &out, edition);
                if (case[1]) |expected| {
                    try testing.expectError(error.EffectViolation, result);
                    try testing.expect(mem.startsWith(u8, out.said.fault.?, expected));
                    if (limit.bits != 0) try testing.expect(mem.endsWith(u8, out.said.fault.?, "package.bl:7)"));
                } else try result;
            }
        }
    }
}

test "rust.ext_effects a generic function answers for its walk and not for what its caller gave" {
    const fixture = @import("unwinding.zig");
    const far =
        "unsafe extern \"C\" { fn leaf(n:i32); } fn far(n:i32) {unsafe{leaf(n)}} struct K(i32); impl Dispose for K {fn drop(&mut self) {far(self.0)}} ";
    const each = "#[blaze::limit(io)] fn each<F:FnMut(i32)>(mut f:F) {for x in walk() {f(x)}} ";
    const next =
        "#[blaze::limit(io)] fn each<F:FnMut(i32)>(mut f:F) {let mut w=walk(); if let Option::Some(x)=w.next() {f(x)}} ";
    const holds = "#[blaze::limit(io)] fn each<F:FnMut(i32)>(mut f:F) {let w=walk(); f(1)} ";
    // The loop takes the walk in place, so the program has no function for it, and only its source says what it does.
    for ([_]struct { []const u8, []const u8, bool }{
        .{ "gen fn walk()->i32 {yield 1; yield 2;} ", each, true },
        .{ "gen fn walk()->i32 {far(3); yield 1;} ", each, false },
        .{ "gen fn walk()->i32 {let k=K(3); yield 1;} ", each, false },
        .{ "gen fn walk()->i32 {yield 1; yield 2;} ", next, true },
        .{ "gen fn walk()->i32 {far(3); yield 1;} ", next, false },
        // A walk that ends early ends what it holds.
        .{ "gen fn walk()->i32 {yield 1; yield 2;} ", holds, true },
        .{ "gen fn made(k:K)->i32 {yield 1;} fn walk()->impl Iterator<Item=i32> {made(K(3))} ", holds, false },
        .{
            "gen fn thru<I:Iterator<Item=i32>>(i:I)->i32 {for x in i {yield x;}} gen fn one()->i32 {yield 1;} fn walk()->impl Iterator<Item=i32> {thru(one())} ",
            each,
            true,
        },
        .{
            "gen fn thru<I:Iterator<Item=i32>>(i:I)->i32 {for x in i {yield x;}} gen fn one()->i32 {far(3); yield 1;} fn walk()->impl Iterator<Item=i32> {thru(one())} ",
            each,
            false,
        },
    }) |case| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{};
        const src = try mem.concat(
            a,
            u8,
            &.{ fixture.prelude, fixture.walks, far, case[0], case[1], entry, "{each(|x| far(x)); 0}" },
        );
        errdefer debug.print("{s}{s}: {s}\n", .{ case[0], case[1], out.said.fault orelse "" });
        const result = rust.compile.single(a, src, null, &out);
        if (case[2]) {
            try result;
        } else {
            try testing.expectError(error.EffectViolation, result);
            try testing.expect(mem.startsWith(u8, out.said.fault.?, "Forbidden effect io in each -> "));
        }
    }
}

test "rust.ext_effects changing a leaf invalidates its recursive callers only" {
    const graph = @import("../mono/effects/graph.zig");
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const starts = [_]usize{ 0, 1, 3, 3, 4, 4 };
    const edges = [_]u32{ 1, 0, 2, 4 };
    var local = [_]effect.Row{ 0, 0, effect.bit(.alloc), 0, effect.bit(.io) };
    const first = try graph.settle(effect.Row, a, &starts, &edges, &local, effect.cycle);
    var old: [5]?graph.Previous = undefined;
    for (&old, first, local) |*x, r, l| x.* = .{ .row = r, .recursive = l & effect.cycle };
    old[2] = null;
    local = .{ 0, 0, effect.bit(.panic), 0, effect.bit(.io) };
    var fresh = local;
    const result = try graph.solve(effect.Row, a, &starts, &edges, &local, effect.cycle, null, &old);
    try testing.expectEqualSlices(
        effect.Row,
        try graph.settle(effect.Row, a, &starts, &edges, &fresh, effect.cycle),
        result,
    );
    for (old, 0..) |x, i| try testing.expectEqual(i >= 3, x != null);
}

test "rust.ext_effects source line query follows a call result" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const src = header ++
        "fn leaf()->i32 { 3 } fn pass(x:i32)->i32 { x }\n" ++
        entry ++
        "{\nlet x = leaf();\npass(x)\n}";
    var query: mono.OrderQuery = .{ .function = 0, .file = "entry.rs", .left = 9, .right = 10 };
    var product: mono.Product = .{ .order = &query };
    try rust.compile.single(arena.allocator(), src, null, &product);
    const answer = try @import("../../ir/opt.zig").explainOrder(
        arena.allocator(),
        &product.module,
        &query.traced.?,
        query.lines,
        query.left,
        query.right,
        .{
            .rows = product.effects,
            .capabilities = product.capabilities,
        },
    );
    try testing.expect(answer == .ordered);
    const path = answer.ordered;
    try testing.expectEqual(9, query.lines[path[0].before]);
    try testing.expectEqual(10, query.lines[path[path.len - 1].after]);
}
