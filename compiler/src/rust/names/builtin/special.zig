//! Diagnostics are output data. Neither token logging nor tracing may perform
//! I/O during expansion or share switches across independently built crates.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const ids = @import("../../ids.zig");
const tt = @import("../tt.zig");
const syntax = @import("../../syntax/parse.zig");
const tokens = @import("../../syntax/tokens.zig");
const Crate = @import("../crate.zig").Crate;
const Place = @import("../defs.zig").Place;
const Tokens = tokens.Tokens;
const Str = []const u8;
const A = std.mem.Allocator;
const builtin = @import("../builtin.zig");
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;

pub const Diagnostics = struct {
    events: std.ArrayList(Event) = .empty,
    tracing: bool = false,
    direct_constants: IdMap(ids.Span, void) = .empty,

    pub const Event = struct {
        place: Place,
        value: union(enum) {
            syntax: Str,
            expansion: ids.Def,
        },
    };
};

pub fn trace(c: *Crate, p: Place, d: ids.Def) !void {
    const diag = &c.builtins.diagnostics;
    if (diag.tracing) try diag.events.append(c.a, .{ .place = p, .value = .{ .expansion = d } });
}

pub const Key = enum {
    iter,
    gca,
    view_type,
    quote,
    test_binder_constraints,
    log_syntax,
    trace_macros,
};

pub fn expand(c: *Crate, p: Place, name: Str, start: u32, end: u32) !Tokens {
    const key = std.meta.stringToEnum(Key, name) orelse return error.UnsupportedBuiltin;
    const v = c.view(p.buffer);
    if (start > end or end >= v.tokens.tags.len) return error.InvalidArguments;
    const diag = &c.builtins.diagnostics;
    switch (key) {
        .iter => return generator(c.work, v, start, end),
        .gca => {
            const out = try directConstant(c.work, v, start, end);
            const target = std.math.cast(u32, c.buffers.items.len) orelse return error.TooManyBuffers;
            try diag.direct_constants.put(c.a, .{ .buffer = @fromBackingInt(target), .token = 2 }, {});
            return out;
        },
        .log_syntax => {
            const message = try builtin.stringify(c.a, v, start, end);
            try diag.events.append(c.a, .{ .place = p, .value = .{ .syntax = message } });
        },
        .trace_macros => {
            if (end - start != 1) return error.ExpectedTraceSwitch;
            diag.tracing = switch (v.tokens.tags[start]) {
                .kw_true => true,
                .kw_false => false,
                else => return error.ExpectedTraceSwitch,
            };
        },
        // These have distinct rustc nodes or require the proc-macro bridge.
        .view_type => return error.ViewTypeProjection,
        .test_binder_constraints => return error.BinderConstraintItem,
        .quote => return error.ProcMacroQuoteBridge,
    }

    const tag = c.ast(p.buffer).tag(p.node);
    const o = builtin.generatedOrigin(v, start);
    return switch (tag) {
        .item_macro_call => .{
            .tags = &.{.eof},
            .text = .{ .all = &.{.empty} },
            .origin = .{ .loose = try c.work.dupe(Tokens.Origin, &.{o}) },
            .edition = o.edition,
        },
        .expr_macro, .stmt_macro => .{
            .tags = &.{ .l_paren, .r_paren, .eof },
            .text = .{ .all = &.{ .empty, .empty, .empty } },
            .origin = .{ .loose = try c.work.dupe(Tokens.Origin, &.{ o, o, o }) },
            .edition = o.edition,
        },
        else => error.InvalidDiagnosticMacroPosition,
    };
}

const Token = struct { tokens.Tag, ids.Symbol };

fn surround(a: A, v: tt.View, start: u32, end: u32, prefix: []const Token, suffix: []const Token) !Tokens {
    const len = try std.math.add(u32, end - start, @intCast(prefix.len + suffix.len + 1));
    const tags = try a.alloc(tokens.Tag, len);
    const text = try a.alloc(ids.Symbol, len);
    const origins = try a.alloc(Tokens.Origin, len);
    var mark = builtin.generatedOrigin(v, start);
    mark.joint = false;
    @memset(origins, mark);
    for (prefix, 0..) |tok, i| {
        tags[i] = tok[0];
        text[i] = tok[1];
    }
    const after = prefix.len + (end - start);
    @memcpy(tags[prefix.len..after], v.tokens.tags[start..end]);
    v.tokens.text.copy(text[prefix.len..after], start);
    for (origins[prefix.len..after], start..) |*o, i| o.* = v.origin(@intCast(i));
    for (suffix, after..) |tok, i| {
        tags[i] = tok[0];
        text[i] = tok[1];
    }
    tags[len - 1] = .eof;
    text[len - 1] = .empty;
    return .{ .tags = tags, .text = .{ .all = text }, .origin = .{ .loose = origins }, .edition = mark.edition };
}

fn generator(a: A, v: tt.View, start: u32, end: u32) !Tokens {
    var i = start;
    var limit = end;
    while (i < limit and v.tokens.tags[i] == .open_none and v.mate(i) == limit - 1) {
        i += 1;
        limit -= 1;
    }
    if (i == limit) return error.ExpectedGeneratorClosure;
    var parsed = try syntax.parse(a, &v.tokens, .expr, i);
    defer parsed.tree.deinit(a);
    if (parsed.end != limit or parsed.tree.faults().len != 0 or parsed.node == .none or
        parsed.tree.tag(parsed.node) != .expr_closure) return error.ExpectedGeneratorClosure;
    const closure = parsed.tree.as(.expr_closure, parsed.node);
    if (closure.flags.is_async or
        closure.flags.is_gen or
        closure.flags.is_static or
        closure.flags.is_const or
        closure.binder.len != 0)
        return error.ExpectedPlainClosure;
    return surround(a, v, i, limit, &.{.{ .kw_gen, try v.symbols.intern("gen") }}, &.{});
}

fn directConstant(a: A, v: tt.View, start: u32, end: u32) !Tokens {
    const last = if (start < end and v.tokens.tags[end - 1] == .comma) end - 1 else end;
    if (start == last) return error.ExpectedDirectConstant;
    var parsed = try syntax.parse(a, &v.tokens, .expr, start);
    defer parsed.tree.deinit(a);
    if (parsed.end != last or parsed.tree.faults().len != 0 or parsed.node == .none)
        return error.ExpectedDirectConstant;
    return surround(a, v, start, last, &.{
        .{ .ident, try v.symbols.intern("builtin") },
        .{ .pound, .empty },
        .{ .ident, try v.symbols.intern("direct_constant") },
        .{ .l_paren, .empty },
    }, &.{.{ .r_paren, .empty }});
}

test "rust.builtin generator closure and direct const retain operand spans" {
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    for ([_]Str{ "move |x:u8| {yield x;}", "|| yield 2" }) |source| {
        const v = try tt.lex(a, syms, source, .rust2024);
        const out = try generator(a, v, 0, @intCast(v.tokens.tags.len - 1));
        const parsed = try syntax.parse(a, &out, .whole_expr, 0);
        try t.expectEqual(0, parsed.tree.faults().len);
        try t.expect(parsed.tree.as(.expr_closure, parsed.node).flags.is_gen);
        try t.expectEqual(v.origin(0), out.origin.at(1));
    }
    const num = try tt.lex(a, syms, "5", .rust2024);
    try t.expectError(error.ExpectedGeneratorClosure, generator(a, num, 0, 1));
    const bad = try tt.lex(a, syms, "async || 3", .rust2024);
    try t.expectError(error.ExpectedPlainClosure, generator(a, bad, 0, 3));
    const value = try tt.lex(a, syms, "N + 1,", .rust2024);
    const out = try directConstant(a, value, 0, 4);
    try t.expectEqualSlices(
        tokens.Tag,
        &.{ .ident, .pound, .ident, .l_paren, .ident, .plus, .int_lit, .r_paren, .eof },
        out.tags,
    );
    try t.expectEqual(value.origin(2), out.origin.at(6));
}

test "rust.builtin diagnostic events are ordered and scoped to the invoking crate" {
    const fixture = struct {
        fn read(_: A, file: Str) anyerror!Str {
            if (mem.endsWith(u8, file, "helpers.rs")) return "#![macro_use] macro_rules! exported {()=>{5}}";
            if (!mem.endsWith(u8, file, "lib.rs")) return error.FileNotFound;
            return
            \\#[rustc_builtin_macro(log_syntax)] macro_rules! emit { () => {} }
            \\#[rustc_builtin_macro(trace_macros)] macro_rules! trace_it { () => {} }
            \\#[macro_export] macro_rules! helper {()=>{11}}
            \\#[macro_export(local_inner_macros)] macro_rules! outer {($m:ident)=>{(helper!(),$m!())}}
            \\macro_rules! pick { [$]=>{1}; [($)]=>{2}; [other]=>{3} }
            \\macro_rules! forward { ()=>{pick![$]} }
            \\const TOKENS:[usize;3]=[forward!(),pick![($)],pick![other]];
            \\macro_rules! member { () => {fn get()->u32{5}} }
            \\fn build() {
            \\    struct Local; impl Local { member!(); }
            \\    macro_rules! recurse {()=>{recurse!(done)}; (done)=>{42}}
            \\    macro_rules! use_later {()=>{later!()}}
            \\    macro_rules! later {()=>{43}}
            \\    let pair=(recurse!(),use_later!());
            \\}
            \\macro_rules! member { (later) => {} }
            \\struct Wrap<T>(T);
            \\macro_rules! inside { ($(A<$ty:ty>),*) => { type Parts=($($ty,)*); }; }
            \\inside!(A<Wrap<u8>>, A<Wrap<Wrap<u16>>>, A<u32>);
            \\mod helpers;
            \\mod nested {
            \\    const FILE:u32=exported!();
            \\    macro_rules! helper {()=>{22}}
            \\    const VALUE:(u32,u32)=outer!(helper);
            \\}
            \\mod origin {
            \\    #[rustc_builtin_macro(log_syntax)] pub macro report($t:tt){}
            \\    pub macro wrapped(){report!(marked)}
            \\    #[rustc_macro_transparency="semiopaque"] pub macro mixed(){report!()}
            \\    #[rustc_macro_transparency="transparent"] pub macro value(){local}
            \\    mod hidden { pub macro inner(){44} pub macro outer(){crate::origin::hidden::inner!()} }
            \\    pub use self::hidden::outer;
            \\}
            \\const REACHED:u32=origin::outer!();
            \\macro_rules! report { () => {33} }
            \\fn transparent(){let local=3; let _=(origin::mixed!(),origin::value!());}
            \\fn f() { origin::wrapped!(); trace_it!(true); emit!(name + 2); trace_it!(false); emit!(outside); }
            ;
        }
    };
    const t = testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    const c = try @import("../crate.zig").build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "src/lib.rs",
        .read = fixture.read,
        .edition = .rust2024,
    });
    try t.expectEqual(0, c.faults().len);
    var hits: [3]usize = @splat(0);
    for (c.sources()) |source| {
        const ts = source.tokens;
        if (ts.tags.len != 2 or ts.tags[0] != .int_lit) continue;
        if (mem.eql(u8, c.text(ts.text.at(0)), "11")) hits[0] += 1;
        if (mem.eql(u8, c.text(ts.text.at(0)), "22")) hits[1] += 1;
        if (mem.eql(u8, c.text(ts.text.at(0)), "33")) hits[2] += 1;
    }
    try t.expectEqual([3]usize{ 1, 1, 1 }, hits);
    const diag = c.builtins.diagnostics;
    try t.expect(!diag.tracing);
    try t.expectEqualStrings("marked", diag.events.items[0].value.syntax);
    const events = diag.events.items[1..];
    try t.expectEqual(4, events.len);
    try t.expectEqualStrings("emit", c.text(c.column(events[0].value.expansion, .name)));
    try t.expectEqualStrings("name + 2", events[1].value.syntax);
    try t.expectEqualStrings("trace_it", c.text(c.column(events[2].value.expansion, .name)));
    try t.expectEqualStrings("outside", events[3].value.syntax);
}

test "rust.builtin extern macro prelude is lexical and accepts selected exports" {
    const fixture = struct {
        fn read(_: A, file: Str) !Str {
            if (mem.eql(u8, file, "provider")) return
            \\#[macro_export] macro_rules! leaf { () => { 1 } }
            \\#[macro_export] macro_rules! extra { () => { 2 } }
            \\#[macro_export] macro_rules! both { () => { (crate::here!(), $crate::extra!()) } }
            ;
            return
            \\#[macro_use(leaf, both,)] extern crate provider;
            \\#[macro_export] macro_rules! here { () => { 3 } }
            \\const PAIR:(u32,u32)=both!();
            \\mod inner { const X:u32=leaf!(); macro_rules! leaf {(local)=>{3}} const Y:u32=leaf!(local); }
            ;
        }
    };
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(tt.Symbols);
    try syms.init(a);
    defer syms.deinit();
    const build = @import("../crate.zig").build;
    const lib = try build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "provider",
        .file = "provider",
        .read = fixture.read,
        .edition = .rust2021,
    });
    const c = try build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(1),
        .name = "client",
        .file = "client",
        .read = fixture.read,
        .edition = .rust2021,
        .libraries = &.{&lib},
    });
    try testing.expectEqual(0, c.faults().len);
    try testing.expectEqual(6, c.sources().len);
    try testing.expect(!c.table.macro_imports.contains(try syms.intern("extra")));
    try testing.expect(c.lookup(c.table.root, .macros, try syms.intern("leaf")) == null);
}

test "rust.builtin 4497 crate limits count nested expansions independently of body syntax" {
    const fixture = struct {
        fn read(_: A, source: Str) !Str {
            return source;
        }
    };
    const inputs: [160]u8 = @splat(',');
    const long = "macro_rules! fold { () => {0}; ($x:tt $($xs:tt)*) => {1+fold!($($xs)*)} } fn f()->u32 { fold!(" ++
        inputs ++
        ") }";
    const concat = "#[rustc_builtin_macro(concat)] macro_rules! join {()=>{}} ";
    const eager = concat ++ "macro_rules! word {()=>{\"x\"}} fn f(){let _=join!(join!(word!()));}";
    const wrapped = concat ++ "macro_rules! outer {()=>{join!(join!(\"x\"))}} fn f(){let _=outer!();}";
    const deep = concat ++ "fn f(){let _=" ++ (comptime blk: {
        var x: Str = "\"x\"";
        for (0..70) |_| x = "join!(" ++ x ++ ")";
        break :blk x;
    }) ++ ";}";
    // The place of `row!()` is that of `far!`, three hundred calls up.
    const steps: [300]u8 = @splat(',');
    const far =
        "#[rustc_builtin_macro(line)] macro_rules! row {()=>{}} macro_rules! far { () => {row!()}; ($x:tt $($xs:tt)*) => {far!($($xs)*)} } fn f()->u32 { far!(" ++ steps ++ ") }";
    const short = "macro_rules! one {()=>{7}} fn f()->u32 { (((one!()))) }";
    const copy = "#[rustc_diagnostic_item=\"Copy\"] #[lang=\"copy\"] trait Bitwise {} " ++
        "#[rustc_builtin_macro(Copy)] pub macro Bits($t:item){} #[derive(Bits)] struct S;";
    const many: [520]u8 = @splat(',');
    const items =
        "macro_rules! gone { () => {}; ($x:tt $($xs:tt)*) => {gone!{$($xs)*}} } macro_rules! last {()=>{pub struct Last;}} macro_rules! eat { () => {last!{}}; ($x:tt $($xs:tt)*) => {eat!{$($xs)*}} } mod m { eat!{" ++ many ++ "} } use m::Last;";
    for ([_]struct { Str, usize }{
        .{ "#![recursion_limit=\"1000\"]" ++ items, 0 },
        .{ "#![recursion_limit=\"1000\"]" ++ items ++ "trait T{} impl T for Last{ gone!{" ++ steps ++ "} }", 0 },
        .{ "#![recursion_limit=\"256\"]" ++ long, 0 },
        .{ long, 1 },
        .{ deep, 0 },
        .{ "#![recursion_limit=\"3\"]" ++ eager, 0 },
        .{ "#![recursion_limit=\"2\"]" ++ eager, 1 },
        .{ "#![recursion_limit=\"3\"]" ++ wrapped, 0 },
        .{ "#![recursion_limit=\"2\"]" ++ wrapped, 1 },
        .{ "#![recursion_limit=\"400\"]" ++ far, 0 },
        .{ "#![recursion_limit=\"1\"]" ++ short, 0 },
        .{
            concat ++
                "macro_rules! word {()=>{\"x\";}} macro_rules! all {()=>{join!(word!(), \"y\");}} #[export_name = all!()] pub fn f() {}",
            0,
        },
        .{ "#![recursion_limit=\"0\"]" ++ short, 1 },
        .{ "#![recursion_limit=\"0\"]" ++ copy, 1 },
        .{ "#![recursion_limit=\"1\"]" ++ copy, 0 },
    }) |case| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const syms = try a.create(tt.Symbols);
        try syms.init(a);
        defer syms.deinit();
        const c = try @import("../crate.zig").build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(0),
            .name = "sample",
            .file = case[0],
            .read = fixture.read,
            .edition = .rust2021,
        });
        try testing.expectEqual(case[1], c.faults().len);
        for (c.faults()) |f| try testing.expect(f.code == .recursion_limit);
    }
}
