//! An imported macro may emit textual declarations after its caller's module
//! has closed. Order them by invocation site, never by expansion completion.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const ids = @import("../../ids.zig");
const tt = @import("../tt.zig");
const Crate = @import("../crate.zig").Crate;
const Start = @import("../imports.zig").Start;
const Def = ids.Def;
const Snapshot = Crate.Snapshot;
const Key = struct { scope: Def, name: ids.Symbol };
const Block = struct { scope: Def, buffer: ids.Buffer };
/// `attr` is the token of the attribute that gave `macro`.
const Given = struct { attr: u32, macro: Def };

pub const Emitted = struct {
    names: IdMap(Key, std.ArrayList(Def)) = .empty,
    added: u32 = 0,
    /// What attributes on the statements of a block gave it. The walk over a body
    /// does not enter their output, so it brings these into scope itself.
    blocks: IdMap(Block, std.ArrayList(Given)) = .empty,

    /// The macros that attributes in `buffer` gave `scope`, in the order in which they enter it.
    pub fn given(self: *const Emitted, c: *const Crate, scope: Def, buffer: ids.Buffer) []const Given {
        const list = self.blocks.getPtr(.{ .scope = scope, .buffer = buffer }) orelse return &.{};
        std.mem.sortUnstable(Given, list.items, c, struct {
            fn less(x: *const Crate, a: Given, b: Given) bool {
                return if (a.attr != b.attr) a.attr < b.attr else before(x, a.macro, b.macro);
            }
        }.less);
        return list.items;
    }
    fn give(self: *Emitted, c: *Crate, scope: Def, d: Def) !void {
        const block = c.row(scope).place.buffer;
        var buffer = c.row(d).place.buffer;
        var home: ?@TypeOf(c.row(d).place) = null;
        while (buffer != block) switch (c.buffers.items[@backingInt(buffer)].from) {
            .file => break,
            .call => |at| {
                if (c.ast(at.buffer).tag(at.node) == .attr) home = at;
                buffer = at.buffer;
            },
        };
        const at = home orelse return;
        const slot = try self.blocks.getOrPut(c.a, .{ .scope = scope, .buffer = at.buffer });
        if (!slot.found_existing) slot.value_ptr.* = .empty;
        try slot.value_ptr.append(c.a, .{ .attr = @backingInt(c.ast(at.buffer).token(at.node)), .macro = d });
    }

    fn earlier(c: *const Crate, left: Snapshot, right: Snapshot) bool {
        var a = left;
        var b = right;
        while (a.parent != b.parent) {
            if (b.parent == null or (a.parent != null and a.parent.? > b.parent.?)) {
                a = c.frames.items[a.parent.?].caller;
            } else b = c.frames.items[b.parent.?].caller;
        }
        return a.end < b.end;
    }

    fn before(c: *const Crate, a: Def, b: Def) bool {
        return earlier(c, c.sites.items[a.index], c.sites.items[b.index]);
    }

    pub fn add(self: *Emitted, c: *Crate, start: Def, name: ids.Symbol, d: Def) !void {
        self.added += 1;
        var scope = start;
        while (true) {
            const slot = try self.names.getOrPut(c.a, .{ .scope = scope, .name = name });
            if (!slot.found_existing) slot.value_ptr.* = .empty;
            const list = slot.value_ptr;
            try list.append(c.a, d);
            // Sorted power-of-two runs bound insertion cost even when later
            // imports unlock many earlier declarations of the same name.
            const len = list.items.len;
            const size = len & (0 -% len);
            if (size > 1) std.mem.sortUnstable(Def, list.items[len - size ..], c, before);
            if (scope != c.table.root and c.row(scope).name == .empty) try self.give(c, scope, d);
            if (scope == c.table.root or !c.metadata.items[scope.index].macro_use) break;
            scope = c.scope(c.row(scope).parent);
        }
    }

    pub fn lookup(self: *const Emitted, c: *const Crate, start: Def, name: ids.Symbol, site: Snapshot, initial: ?Def) ?Def {
        if (self.names.count() == 0) return initial;
        var scope = start;
        var best = initial;
        while (true) {
            if (self.names.get(.{ .scope = scope, .name = name })) |list| {
                var end = list.items.len;
                while (end != 0) {
                    const start_run = end & (end - 1);
                    var lo = start_run;
                    var hi = end;
                    while (lo < hi) {
                        const mid = lo + (hi - lo) / 2;
                        if (earlier(c, c.sites.items[list.items[mid].index], site)) lo = mid + 1 else hi = mid;
                    }
                    if (lo > start_run and (best == null or before(c, best.?, list.items[lo - 1]))) best = list.items[lo - 1];
                    end = start_run;
                }
            }
            if (scope == c.table.root or c.row(scope).name == .empty) break;
            scope = c.scope(c.row(scope).parent);
        }
        return best;
    }
};

/// Whose textual macros a call sees.
pub const Reader = union(enum) {
    /// A module's items, in order.
    items,
    body: *late.Walk,
    /// The items of a block, before its body is walked.
    block: struct { boundary: Def, around: *late.Walk },

    pub fn find(r: Reader, c: *const Crate, scope: Def, name: Symbol, context: ids.Context) ?Def {
        return switch (r) {
            // The module's own definition predates what is visible at the call.
            .items => if (c.row(scope).kind == .module) c.emitted.lookup(c, scope, name, c.current, c.atSite(.none, name, c.current)) else c.textual(scope, name),
            .body => |w| w.macroNamed(name, context) orelse c.textual(scope, name),
            .block => |x| c.emitted.lookup(c, scope, name, c.current, c.atSite(x.boundary, name, c.current)) orelse
                x.around.macroNamed(name, context) orelse c.textual(x.boundary, name),
        };
    }
};

const late = @import("../late.zig");
const tree = @import("../../syntax/tree.zig");
const defs = @import("../defs.zig");
const attrs = @import("../attrs.zig");
const Symbol = ids.Symbol;
const Place = defs.Place;
/// `context` is of the macro's name, `written` of the token before the expansion.
const Site = struct { def: Def, name: Symbol, context: ids.Context, written: ids.Context };

pub fn localSite(c: *const Crate, ctx: ids.Context) ?Site {
    if (ctx == .root or @backingInt(ctx) > c.contexts.items.len) return null;
    const mark = c.contexts.items[@backingInt(ctx) - 1];
    const def = mark.macro;
    if (def.owner() != c.options.id) return null;
    const row = c.row(def);
    const place = row.place;
    const t = c.ast(place.buffer);
    if (t.tag(place.node) != .item_macro_rules) return null;
    const tok = t.as(.item_macro_rules, place.node).name;
    return .{ .def = def, .name = row.name, .context = c.view(place.buffer).tokens.context(@backingInt(tok)), .written = mark.written };
}

pub fn macroMark(c: *Crate, p: Place, n: tree.Index) ?Def {
    const t = c.ast(p.buffer);
    const tok = t.token(t.list(t.as(.path, n).segments)[0]);
    return definition(c, c.view(p.buffer).tokens.context(@backingInt(tok)));
}

pub fn definition(c: *Crate, context: ids.Context) ?Def {
    const ctx = @backingInt(context);
    return if (ctx != 0 and ctx <= c.contexts.items.len) c.contexts.items[ctx - 1].macro else null;
}

pub fn isOpaque(c: *Crate, p: Place, n: tree.Index) bool {
    return opaqueMark(c, macroMark(c, p, n));
}

pub fn transparency(c: *const Crate, d: Def) attrs.Transparency {
    const at = c.row(d).place;
    const h = c.home(d);
    return h.metadata.items[d.index].transparency orelse if (h.ast(at.buffer).tag(at.node) == .item_macro) .@"opaque" else .semiopaque;
}

pub fn opaqueMark(c: *Crate, site: ?Def) bool {
    const d = site orelse return false;
    return c.home(d).metadata.items[d.index].local_inner_macros or transparency(c, d) == .@"opaque";
}

pub fn macroPath(c: *Crate, scope: Def, p: Place, n: tree.Index, seg: []const Symbol, start: Start) ?defs.Partial {
    return bangPath(c, scope, macroMark(c, p, n), seg, start);
}

// local_inner_macros prefixes only template-authored, unqualified bang calls.
pub fn bangPath(c: *Crate, scope: Def, site: ?Def, seg: []const Symbol, start: Start) ?defs.Partial {
    if (start == .scope and seg.len == 1) {
        if (site) |d| {
            const h = c.home(d);
            if (h.metadata.items[d.index].local_inner_macros)
                return c.table.fromRoot(scope, h.table.root, .macros, &.{ c.table.crate_kw, seg[0] });
        }
    }
    return markedPath(c, scope, site, .call, seg, start);
}

pub fn markedPath(c: *Crate, scope: Def, site: ?Def, sort: @import("../imports.zig").Sort, seg: []const Symbol, start: Start) ?defs.Partial {
    if (site) |d| {
        const h = c.home(d);
        const own = transparency(c, d) == .@"opaque";
        // What such a macro names is private or not from where the macro is, also below its crate's root.
        if (seg[0] == c.table.crate_kw) return if (own) h.table.fromRoot(h.scope(d), h.table.root, .macros, seg) else c.table.fromRoot(scope, h.table.root, .macros, seg);
        if (own) return h.table.macro(h.scope(d), sort, seg, start);
    }
    return c.table.macro(scope, sort, seg, start);
}

pub fn invoke(c: *Crate, d: Def, p: Place, args: tree.Range, scope: Def) !@import("../../syntax/tokens.zig").Tokens {
    try @import("special.zig").trace(c, p, d);
    const h = c.home(d);
    const r = c.row(d);
    const m = h.metadata.items[d.index];
    const raw_first = @backingInt(args.start);
    const raw_last = @backingInt(args.end);
    if (m.builtin) |key| {
        const builtin = @import("../builtin.zig");
        const name = c.text(if (key == .empty) r.name else key);
        return builtin.expand(c, h, scope, name, p, raw_first, raw_last);
    }
    return declarative(c, d, c.view(p.buffer), raw_first, raw_last);
}

pub fn declarative(c: *Crate, d: Def, source: tt.View, raw_first: u32, raw_last: u32) !@import("../../syntax/tokens.zig").Tokens {
    const h = c.home(d);
    const r = c.row(d);
    // Matching keeps nothing but the winning arm's output.
    const mark = c.scratch.mark();
    defer c.scratch.rewind(mark);
    const scratch = c.scratch.allocator();
    const normalized = try tt.macroInput(scratch, source, raw_first, raw_last, .raw);
    const input = normalized.view;
    var whole: @import("../match.zig").Input = .{ .view = input, .first = normalized.start, .last = normalized.end };
    const v = h.view(r.place.buffer);
    const node = h.ast(r.place.buffer).get(r.place.node);
    const body = switch (node) {
        .item_macro_rules => |x| x.body,
        .item_macro => |x| x.body,
        .item_fn => return error.MissingMacroOutput,
        else => return error.NotDeclarativeMacro,
    };
    var i = @backingInt(body.start);
    var end = @backingInt(body.end);
    const tags = v.tokens.tags;
    const single = node == .item_macro and tags[i] == .l_paren;
    if (node == .item_macro and !single) {
        end = v.mate(i);
        i += 1;
    }
    while (i < end) {
        const close = v.mate(i);
        if (close <= i or close >= end) return error.InvalidMatcher;
        const rhs = close + 1 + @as(u32, if (single) 0 else 1);
        if (rhs >= end or (!single and tags[close + 1] != .fat_arrow) or v.mate(rhs) <= rhs or v.mate(rhs) >= end) return error.InvalidTemplate;
        const key: Crate.Arm = .{ .def = d, .at = i };
        const matcher = c.matchers.get(key) orelse blk: {
            const compiled = try @import("../match.zig").compile(c.a, scratch, v, i + 1, close);
            try c.matchers.put(c.a, key, compiled);
            break :blk compiled;
        };
        if (try matcher.matchIn(scratch, &whole, @import("../../syntax/parse.zig").parse)) |caps| {
            try c.contexts.append(c.a, .{ .macro = d });
            const context: ids.Context = @fromBackingInt(@as(u32, @intCast(c.contexts.items.len)));
            const mode = transparency(c, d);
            const caller = source.tokens.context(raw_first -| 1);
            return @import("../transcribe.zig").marked(c.a, c.work, scratch, v, rhs + 1, v.mate(rhs), input, caps, .{
                .context = if (mode == .transparent) caller else context,
                .crate_keyword = if (mode == .@"opaque") context else .root,
                .dollar_crate = context,
                .layers = .{
                    .macro = d,
                    .to = &c.contexts,
                    .transparent = mode == .transparent,
                    .variables = if (c.options.expander != null) &c.macros.variables else null,
                    .foreign = if (h == c) null else h.contexts.items,
                },
            });
        }
        i = v.mate(rhs) + 1;
        if (i < end and (tags[i] == .semi or tags[i] == .comma)) i += 1;
    }
    return error.NoRuleMatched;
}

test "rust.names block items hoist, preserve generic and module scope and stay private" {
    const front = @import("../crate.zig");
    const A = std.mem.Allocator;
    const Str = []const u8;
    const fixture = struct {
        fn read(_: A, _: Str) anyerror!Str {
            return
            \\#![blaze::arbitrary_ints]
            \\mod outer {
            \\    struct Inner(*const Self, u24, i3);
            \\    pub struct A;
            \\    pub use u8 as Byte;
            \\    enum Choice { First }
            \\    fn sized<const N: usize>() {}
            \\    macro_rules! accept { ($e:expr) => { $e } }
            \\    macro_rules! send { ($n:literal) => { accept!(sized::<$n>()) } }
            \\    fn nested() { send!(4); }
            \\    fn make(b: Byte) -> Choice { Choice::from(b) }
            \\    macro_rules! declare { ($( $v:vis struct $n:ident; )+) => { $( $v struct $n; )+ } }
            \\    pub(crate) use declare;
            \\    self::declare!(pub struct Extra;);
            \\    macro_rules! via { () => { declare!(struct Early;); fn delayed(){ accept!(1); } } }
            \\    pub(crate) use via;
            \\    self::via!();
            \\    macro_rules! declare { () => {} }
            \\    type Check = Early;
            \\    fn f<T>(x: T) {
            \\        macro_rules! capture { () => { x } }
            \\        let captured = capture!();
            \\        let y: T = x;
            \\        let k: Local = build(self::A);
            \\        struct Local(Alias);
            \\        use self::A as Alias;
            \\        macro_rules! make { () => { Local(A) } }
            \\        fn build(_: Alias) -> Local { make!() }
            \\        { const N: u8 = 1; let n = N; let z = make!(); }
            \\        extern "C" { fn run(a: Alias); }
            \\        unsafe { run(A); }
            \\    }
            \\}
            ;
        }
    };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(front.Symbols);
    try syms.init(a);
    const c = try front.build(a, .{ .symbols = syms, .id = @fromBackingInt(0), .name = "sample", .file = "lib.rs", .read = fixture.read, .edition = .rust2021 });
    for (c.faults()) |f| std.debug.print("{s} {s}\n", .{ @tagName(f.code), f.text });
    try std.testing.expectEqual(0, c.faults().len);
    const outer = c.table.resolve(c.table.root, .types, &.{try c.intern("outer")}, .scope).?.res.def;
    try std.testing.expect(c.table.resolve(outer, .types, &.{try c.intern("Local")}, .scope) == null);
    try std.testing.expectEqual(10, c.sources().len);
}

test "rust.names statement macros declare for their whole block, once" {
    const front = @import("../crate.zig");
    const A = std.mem.Allocator;
    const Str = []const u8;
    const fixture = struct {
        fn read(_: A, source: Str) anyerror!Str {
            return source;
        }
    };
    const provider =
        \\#![recursion_limit = "8"]
        \\mod deep { pub struct X; pub struct T; pub trait Named {} }
        \\mod exported { macro_rules! far { () => { use crate::deep::X; } } pub(crate) use far; }
        \\macro_rules! uses { ($i:ident) => { use crate::deep::*; use crate::{deep::T as $i}; } }
        \\macro_rules! only { (a) => {} }
        \\macro_rules! runs { () => { let x = 1; let y = x; } }
        \\macro_rules! nests { ($i:ident) => { uses!($i); } }
        \\macro_rules! again { () => { use crate::deep::*; again!(); } }
        \\
    ;
    for ([_]struct { Str, usize }{
        // Before and after the call, in nested items and in the block's own code.
        .{ "fn a() { fn early(_: X, _: U) {} uses!(U); fn both<A: T0 + Named>(_: X) {} use crate::deep::Named as T0; let x: U; }", 0 },
        .{ "fn a() { nests!(U); fn f(_: X, _: U) {} }", 0 },
        .{ "fn a() { nests!(U); let x: U; }", 0 },
        .{ "fn a() { exported::far!(); fn f(_: X) {} }", 0 },
        .{ "fn a() { use exported::far as near; near!(); fn f(_: X) {} }", 0 },
        .{ "fn a() { macro_rules! own { () => { fn g() {} } } { own!(); fn f() { g() } } }", 0 },
        .{ "fn a() { macro_rules! makes { () => { macro_rules! made { () => { struct Z; } } } } makes!(); made!(); fn f(_: Z) {} }", 0 },
        .{ "fn a() { runs!(); struct S; runs!(); }", 0 },
        // What a block declares ends with it.
        .{ "fn a() { { uses!(U); } fn f(_: U) {} }", 1 },
        // One report for each failure, with and without a scope.
        .{ "fn a() { only!(b); }", 1 },
        .{ "fn a() { only!(b); struct S; }", 1 },
        .{ "fn a() { struct S; absent!(); }", 1 },
        .{ "fn a() { again!(); }", 1 },
    }) |case| {
        errdefer std.debug.print("{s}\n", .{case[0]});
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const syms = try a.create(front.Symbols);
        try syms.init(a);
        defer syms.deinit();
        const c = try front.build(a, .{ .symbols = syms, .id = @fromBackingInt(0), .name = "sample", .file = try std.mem.concat(a, u8, &.{ provider, case[0] }), .read = fixture.read, .edition = .rust2021 });
        errdefer for (c.faults()) |f| std.debug.print("{t} {s}\n", .{ f.code, f.text });
        try std.testing.expectEqual(case[1], c.faults().len);
    }
}

test "rust.builtin delayed macro definitions respect invocation order, module boundaries and hygiene" {
    const front = @import("../crate.zig");
    const A = std.mem.Allocator;
    const Str = []const u8;
    const fixture = struct {
        fn read(_: A, source: Str) anyerror!Str {
            return source;
        }
    };
    const provider =
        \\mod factory {
        \\    macro_rules! provide { () => {
        \\        macro_rules! fresh { () => { 5 } }
        \\        macro_rules! add_item { () => { pub struct Generated; } }
        \\    } }
        \\    pub(crate) use provide;
        \\    pub macro hidden() {macro_rules! fresh {()=>{6}}}
        \\}
    ;
    for ([_]struct { Str, usize }{
        .{ provider ++ "mod consumer {use crate::factory::provide; provide!(); add_item!(); fn read(_:Generated)->u32{fresh!()}}", 0 },
        .{ provider ++ "fn early()->u32{fresh!()} factory::provide!(); fn late()->u32{fresh!()}", 1 },
        .{ provider ++ "mod child {crate::factory::provide!();} fn sibling()->u32{fresh!()}", 1 },
        .{ provider ++ "#[macro_use] mod child {crate::factory::provide!();} fn sibling()->u32{fresh!()}", 0 },
        .{ provider ++ "factory::hidden!(); fn read()->u32{fresh!()}", 1 },
        // An import in front of the call that makes the macro, and in a module before it.
        .{ provider ++ "mod early {use crate::late::fresh; fn read()->u32{fresh!()}} mod late {crate::factory::provide!(); pub(crate) use fresh;} fn read()->u32{late::fresh!()}", 0 },
        .{ provider ++ "macro_rules! fresh{(old)=>{6}} mod late {crate::factory::provide!(); pub(crate) use fresh;} fn read()->u32{late::fresh!()}", 0 },
        .{ provider ++ "mod late {macro_rules! fresh{(old)=>{6}} pub(crate) use fresh; crate::factory::provide!();} fn read()->u32{late::fresh!(old)}", 0 },
        .{ provider ++ "factory::provide!(); macro_rules! fresh{(later)=>{6}} fn read()->u32{fresh!(later)}", 0 },
    }) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const syms = try a.create(front.Symbols);
        try syms.init(a);
        defer syms.deinit();
        const c = try front.build(a, .{ .symbols = syms, .id = @fromBackingInt(0), .name = "sample", .file = case[0], .read = fixture.read, .edition = .rust2021 });
        try std.testing.expectEqual(case[1], c.faults().len);
        for (c.faults()) |fault| try std.testing.expectEqualStrings("fresh", fault.text);
    }
}

test "rust.names a type may be 200 deep" {
    const front = @import("../crate.zig");
    const fixture = struct {
        fn read(_: std.mem.Allocator, source: []const u8) anyerror![]const u8 {
            return source;
        }
    };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(front.Symbols);
    try syms.init(a);
    defer syms.deinit();
    const open: [200][2]u8 = @splat("W<".*);
    const close: [200][2]u8 = @splat(" >".*);
    const file = try std.mem.concat(a, u8, &.{ "struct W<T>(T); type A = ", std.mem.sliceAsBytes(&open), "u8", std.mem.sliceAsBytes(&close), ";" });
    const c = try front.build(a, .{ .symbols = syms, .id = @fromBackingInt(0), .name = "sample", .file = file, .read = fixture.read, .edition = .rust2021 });
    try std.testing.expectEqual(0, c.faults().len);
}

test "rust.builtin a generated macro keeps the crate its author wrote through later crates" {
    const front = @import("../crate.zig");
    const fixture = struct {
        fn read(_: std.mem.Allocator, file: []const u8) anyerror![]const u8 {
            if (std.mem.eql(u8, file, "base")) return
            \\pub fn origin()->u32{1}
            \\#[macro_export] macro_rules! leaf { ($x:tt) => { $crate::leaf!($x: $x) }; ($x:tt: $y:tt) => { $crate::origin() } }
            \\#[macro_export] macro_rules! make { ($n:ident) => { #[macro_export] macro_rules! $n { () => { ($crate::leaf!("a"), $crate::origin(), crate::own()) } } } }
            \\make!(near);
            ;
            if (std.mem.eql(u8, file, "middle")) return "extern crate base; base::make!(far); pub fn own()->u32{2} fn f(){far!();}";
            return "extern crate base; extern crate middle; pub fn own()->u32{3} fn f(){base::near!(); middle::far!(); { use middle::far as again; again!(); }}";
        }
    };
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(front.Symbols);
    try syms.init(a);
    defer syms.deinit();
    var crates: [3]*const Crate = undefined;
    for (&crates, [_][]const u8{ "base", "middle", "client" }, 0..) |*slot, name, i| {
        const c = try a.create(Crate);
        c.* = try front.build(a, .{ .symbols = syms, .id = @fromBackingInt(@as(u32, @intCast(i))), .name = name, .file = name, .read = fixture.read, .edition = .rust2021, .libraries = crates[0..i] });
        for (c.faults()) |f| std.debug.print("{s}: {s} {s}\n", .{ name, @tagName(f.code), f.text });
        try std.testing.expectEqual(0, c.faults().len);
        slot.* = c;
    }
}

test "rust.builtin a macro in a builtin's arguments is the one its call sees" {
    const front = @import("../crate.zig");
    const fixture = struct {
        fn read(_: std.mem.Allocator, source: []const u8) anyerror![]const u8 {
            return source;
        }
    };
    const lib = "#[rustc_builtin_macro(concat)] macro_rules! join {()=>{}} #[rustc_builtin_macro(compile_error)] macro_rules! say {()=>{}} ";
    for ([_][2][]const u8{
        .{ "mod m{macro_rules! s{()=>{\"m\"}} fn f(){macro_rules! op{()=>{say!(join!(s!(),1))}} {op!()}}}", "m1" },
        .{ "fn f(){macro_rules! s{()=>{\"a\"}} {macro_rules! op{()=>{say!(join!(s!()))}} op!()} macro_rules! s{()=>{\"b\"}}}", "a" },
        .{ "fn f(){macro_rules! s{()=>{\"a\"}} {macro_rules! op{()=>{say!(join!(s!()))}} op!(); let x=1; let y={op!()};}}", "aa" },
        .{ "macro_rules! s{()=>{\"o\"}} fn f(){macro_rules! s{()=>{\"a\"}} {macro_rules! s{()=>{\"b\"}} say!(join!(s!()));} say!(join!(s!()));}", "ab" },
        .{ "say!(join!(s!(),x::t!())); mod x{macro_rules! t{()=>{\"t\"}} pub(crate) use t;} macro_rules! s{()=>{\"b\"}}", "say: UnresolvedEagerMacro" },
        .{ "x::d!{{s}{t}} say!(join!(s!(),x::t!())); mod x{macro_rules! d{({$($n:ident)*}{$m:ident})=>{$crate::x::d!{$($n)*}}; ($($n:ident)*)=>{$(macro_rules! $n{()=>{\"n\"}})*}} pub(crate) use d; macro_rules! t{()=>{\"t\"}} pub(crate) use t;}", "nt" },
        .{ "fn f(){{macro_rules! op{()=>{say!(join!(s!()))}} op!()} macro_rules! s{()=>{\"b\"}}}", "say: UnresolvedEagerMacro" },
    }) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const syms = try a.create(front.Symbols);
        try syms.init(a);
        defer syms.deinit();
        const file = try std.mem.concat(a, u8, &.{ lib, case[0] });
        const c = try front.build(a, .{ .symbols = syms, .id = @fromBackingInt(0), .name = "sample", .file = file, .read = fixture.read, .edition = .rust2021 });
        var said: std.ArrayList(u8) = .empty;
        for (c.faults()) |fault| try said.appendSlice(a, fault.text);
        try std.testing.expectEqualStrings(case[1], said.items);
    }
}
