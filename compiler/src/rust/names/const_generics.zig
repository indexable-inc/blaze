//! Which generic parameters a constant can name where the program is still being checked: the length of an array, an
//! argument of a type, the default of a const parameter, the value of a variant. The rules are rustc's:
//! - A const parameter alone is always right, `[u8; N]` or `[u8; { N }]`, also when a macro wrote it.
//! - Without a feature nothing else in the constant names a generic parameter. Only a repeat count can name types.
//! - `gca_min_const_items` adds `gca!(N)`. `gca_macroless_args` also reads the constant itself like what is in `gca!`.
//! - `generic_const_exprs` and our own editions let a constant compute with parameters.
//! - The value of a variant names none, whatever the features are.
//!
//! The walk over names records each use of a parameter in such a constant. When the constant ends, its uses are allowed
//! or refused here, because only then every macro in it is expanded.
const std = @import("std");
const ids = @import("../ids.zig");
const tree = @import("../syntax/tree.zig");
const defs = @import("defs.zig");
const known = @import("../symbols.zig").known;
const Crate = @import("crate.zig").Crate;
const Walk = @import("late.zig").Walk;
const Sample = @import("sample.zig").Sample;
const expectCodes = @import("sample.zig").expectCodes;
const ArrayList = std.ArrayList;
const Place = defs.Place;
const Str = []const u8;
const testing = std.testing;

/// The constant around a place, as far as it decides about parameters.
pub const Scope = enum {
    /// No constant that is judged here, so nobody asks for the uses of parameters.
    unchecked,
    /// Part of a type, under any rule but `Rule.standalone`.
    ordinary,
    /// Part of a type, under `Rule.standalone`.
    standalone,
    /// The value of a variant, which names no parameter at all.
    discriminant,

    /// Whether a bare name in a pattern can mean a const parameter. Elsewhere it binds a new local.
    pub fn matchesParameters(s: Scope) bool {
        return switch (s) {
            .unchecked, .ordinary => true,
            .standalone, .discriminant => false,
        };
    }
};

const Rule = enum {
    /// No feature: a parameter alone, in at most one block.
    standalone,
    /// `gca_min_const_items`: the same, or `gca!` with a direct constant.
    min_const_items,
    /// `gca_macroless_args`, and inside `gca!`: any path, in any number of blocks and parentheses.
    direct,
    /// `generic_const_exprs`, and our own editions.
    unrestricted,

    /// The crate that is checked decides, not the one that a macro in the constant comes from.
    fn forType(c: *const Crate) Rule {
        if (c.options.edition.isBlaze() or c.enables(known("generic_const_exprs"))) return .unrestricted;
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
    defer if (w.constant_scope == .unchecked) w.parameter_uses.clearRetainingCapacity();
    // A discriminant forbids every reference, even in a type or repeat count inside it.
    if (w.constant_scope == .discriminant) return w.constant(n, context);
    const at: Place = .{ .buffer = w.at.buffer, .node = n };
    const rule = Rule.forType(w.c);
    var first = w.parameter_uses.items.len;
    try walk(w, n, context, if (rule == .standalone) .standalone else .ordinary);
    if (w.parameter_uses.items.len == first) return;
    if (try lone(w.c, at, rule)) |it| return switch (it) {
        .parameter => |param| w.c.record(at, .{ .res = .{ .def = param } }),
        .allowed_path => {},
    };
    if (rule == .unrestricted) return;
    // rustc only warns of a type in a repeat count (`const_evaluatable_unchecked`). A constant around it can still
    // refuse the type, so its use stays in the list.
    if (context == .repeat_count and rule == .standalone) first = typesFirst(w, first);
    try refuse(w, first, .generic_operation);
}

pub fn discriminant(w: *Walk, n: tree.Index) anyerror!void {
    const first = w.parameter_uses.items.len;
    try walk(w, n, .argument, .discriminant);
    try refuse(w, first, .generic_discriminant);
}

fn walk(w: *Walk, n: tree.Index, context: defs.ConstContext, scope: Scope) anyerror!void {
    const outer = w.constant_scope;
    defer w.constant_scope = outer;
    // A constant inside a stricter one stays as strict.
    if (scope != .ordinary or outer == .unchecked) w.constant_scope = scope;
    try w.constant(n, context);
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

/// Moves the uses of types before those of const parameters, and gives the first of the latter.
fn typesFirst(w: *Walk, first: usize) usize {
    const uses = w.parameter_uses.items[first..];
    std.mem.sort(defs.Origin, uses, w, struct {
        fn before(walker: *Walk, a: defs.Origin, b: defs.Origin) bool {
            return !constUse(walker, a) and constUse(walker, b);
        }
    }.before);
    for (uses, first..) |use, i| if (constUse(w, use)) return i;
    return first + uses.len;
}

fn constUse(w: *const Walk, use: defs.Origin) bool {
    return w.c.path(use.place).?.constParameter(w.c) != null;
}

fn refuse(w: *Walk, first: usize, code: defs.Code) !void {
    for (w.parameter_uses.items[first..]) |use| {
        try w.c.fault(use.place, code, w.c.text(w.c.symbol(use.place, use.token)));
        try w.c.record(use.place, .{ .res = .err });
    }
    w.parameter_uses.shrinkRetainingCapacity(first);
}

/// `allowed_path` is one that `Rule.direct` allows and that is no const parameter.
const Lone = union(enum) { parameter: ids.Def, allowed_path };

/// What the whole constant is, if its rule allows that. Null: it computes something.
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
                const other: ?Lone = if (rule == .direct) .allowed_path else null;
                if (path.segments.len != 1) return other;
                const r = c.path(.{ .buffer = at.buffer, .node = x.path }) orelse return null;
                const param = r.constParameter(c) orelse return other;
                if (t.as(.segment, t.list(path.segments)[0]).args != .none) return null;
                return .{ .parameter = param };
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
            min ++
                gca ++
                "fn f<const N: usize>(x: [u8; gca!(N)], y: [u8; { gca!(N) }], z: [u8; unsafe { gca!(N) }]) {}",
            null,
        },
        .{
            min ++
                gca ++
                "struct S<const N: usize>; fn f<const N: usize>(x: S<{ gca!(N) }>) { let _ = [0u8; gca!(N)]; }",
            null,
        },
        .{ min ++ gca ++ "fn f<const N: usize>(x: [u8; (gca!(N))]) {}", .generic_operation },
        .{ min ++ gca ++ "fn f<const N: usize>(x: [u8; gca!(const { N + 1 })]) {}", .generic_operation },
        .{ min ++ gca ++ "type B<const N: usize> = [u8; gca!(N + 1)];", .generic_operation },
        .{ min ++ gca ++ "type B<const N: usize> = [u8; gca!(N::<u8>)];", .generic_operation },
        .{ min ++ gca ++ "fn f<const N: usize>(x: [u8; gca!(N) + 1]) {}", .generic_operation },
        .{ min ++ gca ++ "fn f<const N: usize>(x: [u8; { let _ = [0u8; gca!(N)]; 1 }]) {}", .generic_operation },
        .{ min ++ gca ++ "enum E<const N: isize> { A = gca!(N) }", .generic_discriminant },
        .{ gca ++ "fn f<const N: usize>(x: [u8; gca!(N)]) {}", .feature_gate },
        .{ gca ++ "struct S<const N: usize>; fn f<const N: usize>(x: S<{ gca!(N) }>) {}", .feature_gate },
        .{ gca ++ "fn f<const N: usize>() { let _ = [0u8; gca!(N)]; }", .feature_gate },
        .{ gca ++ "fn f() -> usize { gca!(3) }", .feature_gate },
        .{ "#![feature(generic_const_exprs)] " ++ gca ++ "fn f<const N: usize>(x: [u8; gca!(N)]) {}", .feature_gate },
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
        try expectCodes(case[0], .rust2021, if (case[1]) |*code| code[0..1] else &.{});
    }
}

test "rust.names a hidden parameter still leaves its path arguments to check" {
    const stop = "#[rustc_builtin_macro(compile_error)] macro_rules! stop { () => {} } ";
    for ([_]struct { Str, defs.Code }{
        .{ stop ++ "struct K<const N: usize = { T::f::<Missing, stop!(\"other\")>() }, T = ()>(T);", .later_parameter },
        .{ stop ++ "struct K<T, const N: T::Item<Missing, stop!(\"other\")>>(T);", .dependent_parameter },
    }) |case| {
        try expectCodes(case[0], .rust2021, &.{ case[1], .unresolved_path, .compile_error });
    }
}

test "rust.names our own editions have the rule for the value of a variant only" {
    for ([_]struct { Str, ?defs.Code }{
        .{ "fn f<const N: usize>(x: [u8; N + 1]) {}", null },
        .{ "enum E<const N: isize> { A = N }", .generic_discriminant },
    }) |case| {
        try expectCodes(case[0], .blaze, if (case[1]) |*code| code[0..1] else &.{});
    }
}

test "rust.names the crate that is checked decides what a constant can name, not the crate of a macro" {
    const macros =
        "#[macro_export] macro_rules! ty { ($n:expr) => { [u8; $n] } } " ++
        "#[macro_export] macro_rules! add { ($a:expr, $b:expr) => { [u8; $a + $b] } }";
    const uses = "type A<const N: usize> = sample::ty!(N + 1); type B<const N: usize> = sample::add!(N, 1);";
    for ([_]struct { ids.Edition, ids.Edition, []const defs.Code }{
        .{ .rust2021, .blaze, &.{} },
        .{ .blaze, .rust2021, &.{ .generic_operation, .generic_operation } },
    }) |case| {
        var sample: Sample = undefined;
        try sample.init(macros, case[0]);
        defer sample.deinit();
        errdefer sample.print();
        try testing.expectEqual(0, sample.crate.faults().len);
        const user = try sample.user(uses, case[1]);
        const faults = user.faults();
        try testing.expectEqual(case[2].len, faults.len);
        for (case[2], faults) |code, fault| try testing.expectEqual(code, fault.code);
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
        var sample: Sample = undefined;
        try sample.init(case[0], .rust2021);
        defer sample.deinit();
        errdefer sample.print();
        const faults = sample.crate.faults();
        try testing.expectEqual(case[2].len, faults.len);
        for (case[2], faults) |name, fault| {
            try testing.expectEqual(case[1], fault.code);
            try testing.expectEqualStrings(name, fault.text);
        }
    }
}
