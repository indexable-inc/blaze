const std = @import("std");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const defs = @import("defs.zig");
const known = @import("../symbols.zig").known;
const Crate = @import("crate.zig").Crate;
const Walk = @import("late.zig").Walk;
const Sample = @import("sample.zig").Sample;
const ArrayList = std.ArrayList;
const Place = defs.Place;
const Str = []const u8;
const testing = std.testing;
const debug = std.debug;

/// Only in ordinary scope can a bare name in a pattern stand for a const parameter.
pub const Scope = enum { ordinary, standalone, discriminant };

const Rule = enum {
    standalone,
    min_const_items,
    direct,
    unrestricted,

    fn forType(c: *const Crate, at: Place) Rule {
        const token = c.ast(at.buffer).token(at.node);
        if (c.view(at.buffer).tokens.editionAt(@backingInt(token)).isBlaze() or
            c.enables(known("generic_const_exprs"))) return .unrestricted;
        if (!c.enables(known("gca_min_const_items"))) return .standalone;
        return if (c.enables(known("gca_macroless_args"))) .direct else .min_const_items;
    }

    fn allowsGrouping(rule: Rule) bool {
        return rule == .direct or rule == .unrestricted;
    }
};

/// Walks a constant that is part of a type. One that is a const parameter has that as the answer of its place, for
/// `items/lower.zig`.
pub fn inType(w: *Walk, n: tree.Index, context: defs.ConstContext) anyerror!void {
    if (n == .none) return;
    // A discriminant forbids every reference, even in a type or repeat count inside it.
    if (w.constant_scope == .discriminant) return w.constant(n, context);
    const at: Place = .{ .buffer = w.at.buffer, .node = n };
    const rule = Rule.forType(w.c, at);
    const first = try walk(w, n, context, if (rule == .standalone) .standalone else .ordinary);
    if (w.parameter_uses.items.len == first) return;
    if (try lone(w.c, at, rule)) |it| return switch (it) {
        .parameter => |param| w.c.record(at, .{ .res = .{ .def = param } }),
        .direct => {},
    };
    if (rule == .unrestricted) return;
    const keep_types = context == .repeat_count and rule == .standalone;
    try refuseAndRetainForOuter(w, first, .generic_operation, if (keep_types) .type_parameters else .none);
}

pub fn discriminant(w: *Walk, n: tree.Index) anyerror!void {
    const first = try walk(w, n, .argument, .discriminant);
    try refuseAndRetainForOuter(w, first, .generic_discriminant, .none);
}

fn walk(w: *Walk, n: tree.Index, context: defs.ConstContext, scope: Scope) anyerror!usize {
    const first = w.parameter_uses.items.len;
    const outer = w.constant_scope;
    defer w.constant_scope = outer;
    if (scope != .ordinary) w.constant_scope = scope;
    try w.constant(n, context);
    return first;
}

/// Whether `r` is a generic parameter that is no lifetime. `Self` is one in a trait.
pub fn isParameter(c: *const Crate, r: defs.Res) bool {
    return switch (r) {
        .def => |x| switch (c.column(x, .kind)) {
            .param_type, .param_const => true,
            else => false,
        },
        .self_type => |x| switch (c.column(x, .kind)) {
            .trait, .trait_alias => true,
            else => false,
        },
        else => false,
    };
}

fn refuseAndRetainForOuter(w: *Walk, first: usize, code: defs.Code, retain: enum { type_parameters, none }) !void {
    var retained = first;
    for (w.parameter_uses.items[first..]) |use| {
        const p = use.place;
        const res = w.c.path(p).?.res;
        if (retain == .type_parameters and (res != .def or w.c.column(res.def, .kind) != .param_const)) {
            w.parameter_uses.items[retained] = use;
            retained += 1;
            continue;
        }
        try w.c.fault(p, code, w.c.text(w.c.symbol(p, use.token)));
        try w.c.record(p, .{ .res = .err });
    }
    w.parameter_uses.shrinkRetainingCapacity(retained);
}

const Lone = union(enum) { parameter: ids.Def, direct };

fn lone(c: *Crate, start: Place, initial: Rule) !?Lone {
    var at = start;
    var rule = initial;
    var in_block = false;
    // Ends: each step goes to a child, or to what a macro gave, and macros nest only so deep.
    while (true) {
        const t = c.ast(at.buffer);
        switch (t.get(at.node)) {
            .expr_path => |x| {
                const path = t.as(.path, x.path);
                const other: ?Lone = if (rule == .direct) .direct else null;
                if (path.segments.len != 1) return other;
                const r = c.path(.{ .buffer = at.buffer, .node = x.path }) orelse return null;
                if (r.res != .def or c.column(r.res.def, .kind) != .param_const) return other;
                if (t.as(.segment, t.list(path.segments)[0]).args != .none) return null;
                return .{ .parameter = r.res.def };
            },
            .expr_builtin => |x| {
                const name: ids.Span = .{ .buffer = at.buffer, .token = @backingInt(x.name) };
                if (!c.builtins.diagnostics.direct_constants.contains(name)) return null;
                at = c.output(at) orelse return null;
                rule = .direct;
            },
            .expr_attrs => |x| at.node = x.value,
            .expr_macro => at = c.output(at) orelse return null,
            .expr_paren => |x| at.node = if (rule.allowsGrouping())
                x.value
            else
                t.captured(c.view(at.buffer).tokens.tags, at.node) orelse return null,
            .block => |x| {
                if (x.kind != .plain and x.kind != .unsafe_) return null;
                if (!rule.allowsGrouping() and (in_block or x.label != .none)) return null;
                in_block = true;
                at = try tail(c, at.buffer, x.stmts) orelse return null;
            },
            else => return null,
        }
    }
}

fn tail(c: *Crate, buffer: ids.Buffer, stmts: tree.List) !?Place {
    const mark = c.scratch.mark();
    defer c.scratch.rewind(mark);
    const a = c.scratch.allocator();
    var left: ArrayList(Place) = .empty;
    for (c.ast(buffer).list(stmts)) |n| try left.append(a, .{ .buffer = buffer, .node = n });
    var found: ?Place = null;
    while (left.pop()) |at| {
        if (!c.active(at)) continue;
        switch (c.ast(at.buffer).get(at.node)) {
            .stmt_expr => |x| {
                if (found != null or x.semi == .yes) return null;
                found = .{ .buffer = at.buffer, .node = x.value };
            },
            .stmt_macro => |x| {
                const given = c.output(at) orelse return null;
                const t = c.ast(given.buffer);
                if (x.semi == .yes or t.tag(given.node) != .block) return null;
                for (t.list(t.as(.block, given.node).stmts)) |n| {
                    try left.append(a, .{ .buffer = given.buffer, .node = n });
                }
            },
            else => return null,
        }
    }
    return found;
}

test "rust.names a constant in a type can be a const parameter and cannot compute with one" {
    const gca = "#[rustc_builtin_macro(gca)] macro_rules! gca { () => {} } ";
    const min = "#![feature(gca_min_const_items)] ";
    const macroless = "#![feature(gca_macroless_args, gca_min_const_items)] ";
    for ([_]struct { Str, ?defs.Code }{
        .{
            "fn f<const N: usize>(x: [u8; N], y: [u8; { N }], z: [u8; unsafe { N }]) { let _ = ([0u8; N], [0u8; { N }]); }",
            null,
        },
        .{
            "struct S<const N: usize, const M: usize = { N }>; fn f<const N: usize>(x: S<N, N>, y: S<{ N }, { N }>) {}",
            null,
        },
        .{ "fn f<const N: usize>(x: [u8; { #[allow(x)] N }], y: [u8; { #[cfg(any())] let x = 1; N }]) {}", null },
        .{
            "fn f<const N: usize>(x: [u8; { #[cfg(any())] fn g() {} #[cfg(all())] N }], y: [u8; { #[cfg(any())] { 1 } N }]) {}",
            null,
        },
        .{ "fn f<const N: usize>() { const { let _ = [0u8; N]; } }", null },
        .{ "fn f<const N: usize>() { let _ = || [0u8; N]; }", null },
        .{
            "macro_rules! m { ($e:expr) => { ([0u8; $e], [0u8; { $e }]) } } fn f<const N: usize>() { let _ = m!(N); }",
            null,
        },
        .{ "macro_rules! m { ($e:expr) => { [0u8; $e] } } fn f<const N: usize>() { let _ = m!({ N }); }", null },
        .{ "macro_rules! m { ($b:block) => { [0u8; $b] } } fn f<const N: usize>() { let _ = m!({ N }); }", null },
        .{ "macro_rules! m { ($s:stmt) => { [0u8; { $s }] } } fn f<const N: usize>() { let _ = m!(N); }", null },
        .{
            "macro_rules! m { ($i:ident) => { $i } } fn f<const N: usize>(x: [u8; m!(N)], y: [u8; { m!(N) }], z: [u8; { m! { N } }]) {}",
            null,
        },
        .{ "macro_rules! m { ($i:ident) => { { $i } } } fn f<const N: usize>(x: [u8; m!(N)]) {}", null },
        .{ "fn f(x: [u8; { struct A<const N: usize>([u8; N]); 1 }]) {}", null },
        .{ "struct T; impl T { const L: usize = 1; fn f(x: [u8; Self::L]) {} }", null },
        .{ "#![feature(generic_const_exprs)] fn f<const N: usize>(x: [u8; N + 1]) {}", null },
        .{ macroless ++ "fn f<const N: usize>(x: [u8; (N)], y: [u8; { { N } }], z: [u8; 'a: { N }]) {}", null },
        .{
            macroless ++ "#![feature(gca_const_items)] trait R { const L: usize; fn f(x: [u8; Self::L]); }",
            null,
        },
        .{ macroless ++ "type B<const N: usize> = [u8; N + 1];", .generic_operation },
        .{ macroless ++ "fn f<const N: usize>(x: [u8; const { N }]) {}", .generic_operation },
        .{ macroless ++ "fn f<const N: usize>(x: [u8; { let y = 1; N }]) {}", .generic_operation },
        .{ macroless ++ "fn f<const N: usize>() { let _ = [0u8; N * 2]; }", .generic_operation },
        .{
            macroless ++
                "#![feature(adt_const_params)] struct K<const A: (usize, usize)>; fn f<const N: usize>(x: K<{ (N, 1) }>) {}",
            .generic_operation,
        },
        .{ macroless ++ "enum E<const N: isize> { A = N }", .generic_discriminant },
        .{ "#![feature(gca_macroless_args)] fn f<const N: usize>(x: [u8; (N)]) {}", .generic_operation },
        .{
            "#![feature(gca_min_const_items)] const fn size<T>() -> usize { 1 } fn f<T>() { let _ = [0u8; size::<T>()]; }",
            .generic_operation,
        },
        .{ "macro_rules! e { () => {} } fn f<const N: usize>(x: [u8; { e!{} N }]) {}", null },
        .{ "macro_rules! e { () => { #[cfg(any())] let x = 1; } } fn f<const N: usize>(x: [u8; { e!{} N }]) {}", null },
        .{ "macro_rules! e { () => { #[cfg(any())] fn g() {} } } fn f<const N: usize>(x: [u8; { e!{} N }]) {}", null },
        .{
            "macro_rules! n { ($i:ident) => { $i } } macro_rules! m { ($i:ident) => { n!{ $i } } } fn f<const N: usize>(x: [u8; { m!{ N } }]) {}",
            null,
        },
        .{ "macro_rules! e { () => {} } fn f<const N: usize>(x: [u8; { e!(); N }]) {}", .generic_operation },
        .{
            "macro_rules! m { ($i:ident) => { let x = 1; $i } } fn f<const N: usize>(x: [u8; { m!{ N } }]) {}",
            .generic_operation,
        },
        .{
            "macro_rules! m { ($i:ident) => { fn g() {} $i } } fn f<const N: usize>(x: [u8; { m!{ N } }]) {}",
            .generic_operation,
        },
        .{
            "macro_rules! m { ($i:ident) => { ; $i } } fn f<const N: usize>(x: [u8; { m!{ N } }]) {}",
            .generic_operation,
        },
        .{
            "macro_rules! m { ($i:ident) => { { $i } } } fn f<const N: usize>(x: [u8; { m!(N) }]) {}",
            .generic_operation,
        },
        .{ "macro_rules! m { ($i:ident) => { $i } } fn f<const N: usize>(x: [u8; { m!(N); }]) {}", .generic_operation },
        .{ "fn f<const N: usize>(x: [u8; { macro_rules! k { () => {} } N }]) {}", .generic_operation },
        .{ "fn f<const N: usize>(x: [u8; N + 1]) {}", .generic_operation },
        .{ "fn f<const N: usize>(x: [u8; N::<u8>]) {}", .generic_operation },
        .{ "fn f<const N: usize>(x: [u8; { { N } }]) {}", .generic_operation },
        .{ "fn f<const N: usize>(x: [u8; { ; N }]) {}", .generic_operation },
        .{ "fn f<const N: usize>(x: [u8; const { N }]) {}", .generic_operation },
        .{ "fn f<const N: usize>(x: [u8; { #[cfg(all())] let x = 1; N }]) {}", .generic_operation },
        .{ "fn f<const N: usize>(x: [u8; { let N = 1; N }]) {}", null },
        .{ "fn f<const N: usize>(x: [u8; { match 3 { N => N } }]) {}", null },
        .{ "fn f<const N: usize>(x: [u8; { let N = N; N }]) {}", .generic_operation },
        .{ min ++ "fn f<const N: usize>(x: [u8; { let N = 1; 1 }]) {}", .generic_operation },
        .{ macroless ++ "fn f<const N: usize>(x: [u8; { match 3 { N => 2 } }]) {}", .generic_operation },
        .{ "fn f<const N: usize>() { let _ = [0u8; { let mut N = 1; N += 1; N }]; }", null },
        .{ "enum E<const N: isize> { A = { let N = 1; N } }", null },
        .{ "fn f<const N: usize>(x: [u8; 'a: { N }]) {}", .generic_operation },
        .{ "fn f<const N: usize>() { let _ = [0u8; if N == 1 { 1 } else { 2 }]; }", .generic_operation },
        .{ "fn f<const N: usize>() { const { let _ = [0u8; N + 1]; } }", .generic_operation },
        .{ "struct S<const N: usize>; fn f<const N: usize>(x: S<{ N + 1 }>) {}", .generic_operation },
        .{ "struct S<const N: usize>; fn f<const N: usize>() { let _: S<{ (N) }>; }", .generic_operation },
        .{ "struct S<const N: usize>; fn f<const N: usize>(x: [u8; { let _: S<N>; 1 }]) {}", .generic_operation },
        .{ "struct S<const N: usize, const M: usize = { N + 1 }>;", .generic_operation },
        .{ "fn g<const N: usize>() {} fn f<const N: usize>() { g::<{ N + 1 }>() }", .generic_operation },
        .{ "fn f<T>(x: [u8; { let _: T; 1 }]) {}", .generic_operation },
        .{ "trait R { const L: usize; fn f<T: R>(x: [u8; T::L]); }", .generic_operation },
        .{ "trait R { const L: usize; fn f(x: [u8; Self::L]); }", .generic_operation },
        .{ "macro_rules! m { ($e:expr) => { [u8; $e] } } fn f<const N: usize>(x: m!((N))) {}", .generic_operation },
        .{
            "macro_rules! m { ($e:expr) => { [u8; { $e }] } } fn f<const N: usize>(x: m!({ N })) {}",
            .generic_operation,
        },
        .{ "macro_rules! m { ($i:ident) => { ($i) } } fn f<const N: usize>(x: [u8; m!(N)]) {}", .generic_operation },
        .{ "const fn size<T>() -> usize { 1 } fn f<T>(x: [u8; size::<T>()]) {}", .generic_operation },
        .{ "struct S<const A: usize = { B + 1 }, const B: usize = 3>;", .later_parameter },
        .{ "struct S<const A: usize = { B }, const B: usize = 3>;", .later_parameter },
        .{ "struct S<const A: usize = { A + 1 }>;", .later_parameter },
        .{ min ++ "struct S<const A: usize = { let B = 1; B }, const B: usize = 2>;", null },
        .{ min ++ "struct S<const A: usize = { let mut A = 1; A }>;", null },
        .{ min ++ "struct S<const A: usize = { let B = B; B }, const B: usize = 2>;", .later_parameter },
        .{ min ++ "struct S<const A: usize, const B: usize = { let A = 1; 1 }>;", .generic_operation },
        .{ min ++ "#![feature(adt_const_params)] struct S<const N: usize, const A: [u8; { let N = 1; N }]>;", null },
        .{
            min ++ "#![feature(adt_const_params)] struct S<const N: usize, const A: [u8; { let N = N; N }]>;",
            .dependent_parameter,
        },
        .{ "struct S<T = U, U = ()>(T,U);", .later_parameter },
        .{ "struct K<const N:usize>; struct S<T = K<N>, const N:usize = 2>(T);", .later_parameter },
        .{ "#![feature(generic_const_exprs)] struct S<T = [u8; { let N = 1; N }], const N: usize = 2>(T);", null },
        .{ "struct S<T = [u8; { N + 1 }], const N: usize = 3>(T);", .later_parameter },
        .{ "const fn size<T>() -> usize { 1 } struct S<T = [u8; { size::<T>() }]>(T);", .later_parameter },
        .{ "struct S<const N: usize = 3, T = [u8; { N + 1 }]>(T);", .generic_operation },
        .{ "struct S<const A: usize = { fn g<const B: usize>() -> [u8; B] { loop {} } 1 }>;", null },
        .{
            "struct S<T>(T); impl<T> S<T> { const L: usize = 4; } fn f<T>() { let _ = [0u8; S::<T>::L]; }",
            null,
        },
        .{ "const fn size<T>() -> usize { 1 } trait R { fn f() { let _ = [0u8; size::<&Self>()]; } }", null },
        .{
            "const fn size<T>() -> usize { 1 } fn f<T, const N: usize>() { let _ = [0u8; size::<(T, [u8; N])>()]; }",
            .generic_operation,
        },
        .{
            "const fn size<T>() -> usize { 1 } fn f<T>(x: [u8; { let _ = [0u8; size::<T>()]; 1 }]) {}",
            .generic_operation,
        },
        .{
            "const fn size<T>() -> usize { 1 } fn f<T>() { let _ = [0u8; { let _: [u8; size::<T>()]; 1 }]; }",
            .generic_operation,
        },
        .{
            gca ++ "fn f<const N: usize>(x: [u8; gca!(N)], y: [u8; { gca!(N) }], z: [u8; unsafe { gca!(N) }]) {}",
            null,
        },
        .{
            gca ++ "struct S<const N: usize>; fn f<const N: usize>(x: S<{ gca!(N) }>) { let _ = [0u8; gca!(N)]; }",
            null,
        },
        .{ gca ++ "fn f<const N: usize>(x: [u8; (gca!(N))]) {}", .generic_operation },
        .{ min ++ gca ++ "fn f<const N: usize>(x: [u8; gca!(const { N + 1 })]) {}", .generic_operation },
        .{ min ++ gca ++ "type B<const N: usize> = [u8; gca!(N + 1)];", .generic_operation },
        .{ min ++ gca ++ "type B<const N: usize> = [u8; gca!(N::<u8>)];", .generic_operation },
        .{ gca ++ "fn f<const N: usize>(x: [u8; gca!(N) + 1]) {}", .generic_operation },
        .{ gca ++ "fn f<const N: usize>(x: [u8; { let _ = [0u8; gca!(N)]; 1 }]) {}", .generic_operation },
        .{ gca ++ "enum E<const N: isize> { A = gca!(N) }", .generic_discriminant },
        .{
            "const fn size<T>() -> usize { 1 } trait B<const N: usize> {} trait A = B<{ size::<Self>() }>;",
            .generic_operation,
        },
        .{ "enum E<const N: isize> { A = N }", .generic_discriminant },
        .{ "enum E<const N: isize> { A = N + 1 }", .generic_discriminant },
        .{ "enum E<const N: isize> { A = { N } }", .generic_discriminant },
        .{ "enum E<const N: usize> { A = [0u8; N + 1].len() as isize }", .generic_discriminant },
        .{ "enum E<const N: usize> { A = { let _: [u8; N + 1]; 0 } }", .generic_discriminant },
        .{ "#![feature(generic_const_exprs)] enum E<const N: isize> { A = N }", .generic_discriminant },
        .{ "fn f(x: [u8; { #[cfg_attr(all(), 1)] let x = 1; 2 }]) {}", .invalid_attribute },
    }) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        var sample: Sample = undefined;
        try sample.init(case[0], .rust2021);
        defer sample.deinit();
        const faults = sample.crate.faults();
        errdefer for (faults) |f| debug.print("{t} {s}\n", .{ f.code, f.text });
        try testing.expectEqual(@intFromBool(case[1] != null), faults.len);
        if (case[1]) |code| try testing.expectEqual(code, faults[0].code);
    }
}

test "rust.names a hidden parameter still leaves its path arguments to check" {
    const stop = "#[rustc_builtin_macro(compile_error)] macro_rules! stop { () => {} } ";
    for ([_]struct { Str, defs.Code }{
        .{ stop ++ "struct K<const N: usize = { T::f::<Missing, stop!(\"other\")>() }, T = ()>(T);", .later_parameter },
        .{ stop ++ "struct K<T, const N: T::Item<Missing, stop!(\"other\")>>(T);", .dependent_parameter },
    }) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        var sample: Sample = undefined;
        try sample.init(case[0], .rust2021);
        defer sample.deinit();
        const faults = sample.crate.faults();
        errdefer for (faults) |f| debug.print("{t} {s}\n", .{ f.code, f.text });
        try testing.expectEqual(3, faults.len);
        try testing.expectEqual(case[1], faults[0].code);
        try testing.expectEqual(.unresolved_path, faults[1].code);
        try testing.expectEqual(.compile_error, faults[2].code);
    }
}

test "rust.names our own editions have the rule for the value of a variant only" {
    for ([_]struct { Str, ?defs.Code }{
        .{ "fn f<const N: usize>(x: [u8; N + 1]) {}", null },
        .{ "enum E<const N: isize> { A = N }", .generic_discriminant },
    }) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        var sample: Sample = undefined;
        try sample.init(case[0], .blaze);
        defer sample.deinit();
        const faults = sample.crate.faults();
        try testing.expectEqual(@intFromBool(case[1] != null), faults.len);
        if (case[1]) |code| try testing.expectEqual(code, faults[0].code);
    }
}

test "rust.names each parameter that a constant in a type computes with is named" {
    for ([_]struct { Str, defs.Code, []const Str }{
        .{ "fn f<const M: usize>() -> [u8; (M)] { [0; (M)] }", .generic_operation, &.{ "M", "M" } },
        .{ "fn f<const M: usize>() -> [u8; { (M) }] { [0; { (M) }] }", .generic_operation, &.{ "M", "M" } },
        .{ "fn f<const N: usize, const M: usize>(x: [u8; N + M]) {}", .generic_operation, &.{ "N", "M" } },
        .{
            "const fn size<T>() -> usize { 1 } fn f<T, const N: usize>(x: [u8; { let _ = [0u8; size::<T>() + N]; 1 }]) {}",
            .generic_operation,
            &.{ "N", "T" },
        },
        .{ "enum E<const N: isize, const M: isize> { A = M - N }", .generic_discriminant, &.{ "M", "N" } },
    }) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        var sample: Sample = undefined;
        try sample.init(case[0], .rust2021);
        defer sample.deinit();
        const faults = sample.crate.faults();
        try testing.expectEqual(case[2].len, faults.len);
        for (case[2], faults) |name, fault| {
            try testing.expectEqual(case[1], fault.code);
            try testing.expectEqualStrings(name, fault.text);
        }
    }
}
