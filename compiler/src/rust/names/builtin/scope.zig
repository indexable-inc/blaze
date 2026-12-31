//! An imported macro may emit textual declarations after its caller's module
//! has closed. Order them by invocation site, never by expansion completion.
const std = @import("std");
const IdMap = @import("../../map.zig").Map;
const ids = @import("../../ids.zig");
const tt = @import("../tt.zig");
const Crate = crate.Crate;
const Start = @import("../imports.zig").Start;
const Def = ids.Def;
const Snapshot = Crate.Snapshot;
const crate = @import("../crate.zig");
const tokens = @import("../../syntax/tokens.zig");
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;
const Allocator = std.mem.Allocator;
const testing = std.testing;
const Key = struct { scope: Def, name: ids.Symbol };

pub const Emitted = struct {
    names: IdMap(Key, std.ArrayList(Def)) = .empty,
    added: u32 = 0,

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
            if (size > 1) mem.sortUnstable(Def, list.items[len - size ..], c, before);
            if (scope == c.table.root or !c.metadata.items[scope.index].macro_use) break;
            scope = c.scope(c.column(scope, .parent));
        }
    }

    pub fn lookup(
        self: *const Emitted,
        c: *const Crate,
        start: Def,
        name: ids.Symbol,
        site: Snapshot,
        initial: ?Def,
    ) ?Def {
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
                    if (lo > start_run and (best == null or before(c, best.?, list.items[lo - 1]))) {
                        best = list.items[lo - 1];
                    }
                    end = start_run;
                }
            }
            if (scope == c.table.root or c.column(scope, .name) == .empty) break;
            scope = c.scope(c.column(scope, .parent));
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
            .items => if (c.column(scope, .kind) == .module)
                c.emitted.lookup(c, scope, name, c.current, c.atSite(.none, name, c.current))
            else
                c.textual(scope, name),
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
    return .{
        .def = def,
        .name = row.name,
        .context = c.view(place.buffer).tokens.context(@backingInt(tok)),
        .written = mark.written,
    };
}

pub fn macroMark(c: *Crate, p: Place, n: tree.Index) ?Def {
    const t = c.ast(p.buffer);
    const tok = t.token(t.list(t.as(.path, n).segments)[0]);
    return definition(c, c.view(p.buffer).tokens.context(@backingInt(tok)));
}

pub fn definition(c: *const Crate, context: ids.Context) ?Def {
    const ctx = @backingInt(context);
    return if (ctx != 0 and ctx <= c.contexts.items.len) c.contexts.items[ctx - 1].macro else null;
}

pub fn isOpaque(c: *Crate, p: Place, n: tree.Index) bool {
    return opaqueMark(c, macroMark(c, p, n));
}

pub fn transparency(c: *const Crate, d: Def) attrs.Transparency {
    const at = c.column(d, .place);
    const h = c.home(d);
    return h.metadata.items[d.index].transparency orelse
        if (h.ast(at.buffer).tag(at.node) == .item_macro) .@"opaque" else .semiopaque;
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

pub fn markedPath(
    c: *Crate,
    scope: Def,
    site: ?Def,
    sort: @import("../imports.zig").Sort,
    seg: []const Symbol,
    start: Start,
) ?defs.Partial {
    if (site) |d| {
        const h = c.home(d);
        const own = transparency(c, d) == .@"opaque";
        // What such a macro names is private or not from where the macro is, also below its crate's root.
        if (seg[0] == c.table.crate_kw) {
            return if (own)
                h.table.fromRoot(h.scope(d), h.table.root, .macros, seg)
            else
                c.table.fromRoot(scope, h.table.root, .macros, seg);
        }
        if (own) return h.table.macro(h.scope(d), sort, seg, start);
    }
    return c.table.macro(scope, sort, seg, start);
}

pub fn invoke(c: *Crate, d: Def, p: Place, args: tree.Range, scope: Def) !tokens.Tokens {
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
    return declarative(c, d, c.view(p.buffer), raw_first, raw_last, try c.nextBuffer());
}

pub fn declarative(
    c: *Crate,
    d: Def,
    source: tt.View,
    raw_first: u32,
    raw_last: u32,
    target: ids.Buffer,
) !tokens.Tokens {
    return rules(c, d, source, raw_first, raw_last, null, target);
}

fn attrArm(v: tt.View, i: u32, end: u32) ?u32 {
    const at = i + @as(u32, @intFromBool(v.tokens.tags[i] == .kw_unsafe));
    return if (at < end and v.tokens.tags[at] == .ident and mem.eql(u8, v.word(at), "attr")) at else null;
}

pub fn hasAttribute(v: tt.View, body: tree.Range) bool {
    var i = @backingInt(body.start);
    const end = @backingInt(body.end);
    while (i < end) {
        if (attrArm(v, i, end) != null) return true;
        const rhs = v.mate(i) + 2;
        if (rhs >= end or v.mate(rhs) <= rhs) return false;
        i = v.mate(rhs) + 1;
        if (i < end and (v.tokens.tags[i] == .semi or v.tokens.tags[i] == .comma)) i += 1;
    }
    return false;
}

pub fn rules(
    c: *Crate,
    d: Def,
    source: tt.View,
    raw_first: u32,
    raw_last: u32,
    attribute: ?Place,
    target: ids.Buffer,
) !tokens.Tokens {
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
        const arm = if (node == .item_macro_rules) attrArm(v, i, end) else null;
        const attr = arm != null;
        const unsafe_arm = attr and arm.? != i;
        const first = (arm orelse i) + 1;
        var close = v.mate(i);
        // Match both groups together so the template sees captures from both.
        if (attr) {
            if (first >= end or v.mate(first) <= first or v.mate(first) + 1 >= end) return error.InvalidMatcher;
            const item = v.mate(first) + 1;
            close = v.mate(item);
            if (close <= item) return error.InvalidMatcher;
        }
        if (close <= i or close >= end) return error.InvalidMatcher;
        const rhs = close + 1 + @as(u32, if (single) 0 else 1);
        if (rhs >= end or (!single and tags[close + 1] != .fat_arrow) or v.mate(rhs) <= rhs or v.mate(rhs) >= end) {
            return error.InvalidTemplate;
        }
        const key: Crate.Arm = .{ .def = d, .at = i };
        i = v.mate(rhs) + 1;
        if (i < end and (tags[i] == .semi or tags[i] == .comma)) i += 1;
        if (attr != (attribute != null)) continue;
        const matcher = c.matchers.get(key) orelse blk: {
            const compiled = try @import("../match.zig").compile(
                c.a,
                scratch,
                v,
                first,
                if (attr) close + 1 else close,
            );
            try c.matchers.put(c.a, key, compiled);
            break :blk compiled;
        };
        if (try matcher.matchIn(scratch, &whole, @import("../../syntax/parse.zig").parse)) |caps| {
            if (attribute) |at| {
                const wrapped = c.ast(at.buffer).as(.attr, at.node).is_unsafe == .yes;
                if (wrapped != unsafe_arm) {
                    try c.fault(
                        at,
                        .invalid_attribute,
                        if (wrapped)
                            "unnecessary `unsafe` on safe attribute invocation"
                        else
                            "unsafe attribute invocation requires `unsafe`",
                    );
                }
            }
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
                    .variables = if (c.unkeyed.expander != null) &c.macros.variables else null,
                    .foreign = if (h == c) null else .{ .marks = h.contexts.items, .target = target },
                },
            });
        }
    }
    return error.NoRuleMatched;
}

test "rust.names block items hoist, preserve generic and module scope and stay private" {
    const front = crate;
    const A = Allocator;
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
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(front.Symbols);
    try syms.init(a);
    const c = try front.build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = "lib.rs",
        .read = fixture.read,
        .edition = .rust2021,
    });
    for (c.faults()) |f| debug.print("{s} {s}\n", .{ @tagName(f.code), f.text });
    try testing.expectEqual(0, c.faults().len);
    const outer = c.table.resolve(c.table.root, .types, &.{try c.intern("outer")}, .scope).?.res.def;
    try testing.expect(c.table.resolve(outer, .types, &.{try c.intern("Local")}, .scope) == null);
    try testing.expectEqual(10, c.sources().len);
}

test "rust.names statement macros declare for their whole block, once" {
    const front = crate;
    const A = Allocator;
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
        .{
            "fn a() { fn early(_: X, _: U) {} uses!(U); fn both<A: T0 + Named>(_: X) {} use crate::deep::Named as T0; let x: U; }",
            0,
        },
        .{ "fn a() { nests!(U); fn f(_: X, _: U) {} }", 0 },
        .{ "fn a() { nests!(U); let x: U; }", 0 },
        .{ "fn a() { exported::far!(); fn f(_: X) {} }", 0 },
        .{ "fn a() { use exported::far as near; near!(); fn f(_: X) {} }", 0 },
        .{ "fn a() { macro_rules! own { () => { fn g() {} } } { own!(); fn f() { g() } } }", 0 },
        .{
            "fn a() { macro_rules! makes { () => { macro_rules! made { () => { struct Z; } } } } makes!(); made!(); fn f(_: Z) {} }",
            0,
        },
        .{ "fn a() { runs!(); struct S; runs!(); }", 0 },
        // What a block declares ends with it.
        .{ "fn a() { { uses!(U); } fn f(_: U) {} }", 1 },
        // One report for each failure, with and without a scope.
        .{ "fn a() { only!(b); }", 1 },
        .{ "fn a() { only!(b); struct S; }", 1 },
        .{ "fn a() { struct S; absent!(); }", 1 },
        .{ "fn a() { again!(); }", 1 },
    }) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const syms = try a.create(front.Symbols);
        try syms.init(a);
        defer syms.deinit();
        const c = try front.build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(0),
            .name = "sample",
            .file = try mem.concat(a, u8, &.{ provider, case[0] }),
            .read = fixture.read,
            .edition = .rust2021,
        });
        errdefer for (c.faults()) |f| debug.print("{t} {s}\n", .{ f.code, f.text });
        try testing.expectEqual(case[1], c.faults().len);
    }
}

test "rust.builtin delayed macro definitions respect invocation order, module boundaries and hygiene" {
    const front = crate;
    const A = Allocator;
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
        .{
            provider ++
                "mod consumer {use crate::factory::provide; provide!(); add_item!(); fn read(_:Generated)->u32{fresh!()}}",
            0,
        },
        .{ provider ++ "fn early()->u32{fresh!()} factory::provide!(); fn late()->u32{fresh!()}", 1 },
        .{ provider ++ "mod child {crate::factory::provide!();} fn sibling()->u32{fresh!()}", 1 },
        .{ provider ++ "#[macro_use] mod child {crate::factory::provide!();} fn sibling()->u32{fresh!()}", 0 },
        .{ provider ++ "factory::hidden!(); fn read()->u32{fresh!()}", 1 },
        // An import in front of the call that makes the macro, and in a module before it.
        .{
            provider ++
                "mod early {use crate::late::fresh; fn read()->u32{fresh!()}} mod late {crate::factory::provide!(); pub(crate) use fresh;} fn read()->u32{late::fresh!()}",
            0,
        },
        .{
            provider ++
                "macro_rules! fresh{(old)=>{6}} mod late {crate::factory::provide!(); pub(crate) use fresh;} fn read()->u32{late::fresh!()}",
            0,
        },
        .{
            provider ++
                "mod late {macro_rules! fresh{(old)=>{6}} pub(crate) use fresh; crate::factory::provide!();} fn read()->u32{late::fresh!(old)}",
            0,
        },
        .{ provider ++ "factory::provide!(); macro_rules! fresh{(later)=>{6}} fn read()->u32{fresh!(later)}", 0 },
    }) |case| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const syms = try a.create(front.Symbols);
        try syms.init(a);
        defer syms.deinit();
        const c = try front.build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(0),
            .name = "sample",
            .file = case[0],
            .read = fixture.read,
            .edition = .rust2021,
        });
        try testing.expectEqual(case[1], c.faults().len);
        for (c.faults()) |fault| try testing.expectEqualStrings("fresh", fault.text);
    }
}

test "rust.names a type may be 200 deep" {
    const front = crate;
    const fixture = struct {
        fn read(_: Allocator, source: []const u8) anyerror![]const u8 {
            return source;
        }
    };
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(front.Symbols);
    try syms.init(a);
    defer syms.deinit();
    const open: [200][2]u8 = @splat("W<".*);
    const close: [200][2]u8 = @splat(" >".*);
    const file = try mem.concat(
        a,
        u8,
        &.{ "struct W<T>(T); type A = ", mem.sliceAsBytes(&open), "u8", mem.sliceAsBytes(&close), ";" },
    );
    const c = try front.build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "sample",
        .file = file,
        .read = fixture.read,
        .edition = .rust2021,
    });
    try testing.expectEqual(0, c.faults().len);
}

test "rust.names the writer of an expression or an item decides whether it can use our extensions" {
    const front = crate;
    const fixture = struct {
        fn read(_: Allocator, file: []const u8) ![]const u8 {
            // `main.rs` and `main.bl` share one text, so an include of either name finds it.
            return texts.get(std.fs.path.stem(file)) orelse error.FileNotFound;
        }

        const dep =
            \\#[macro_export] macro_rules! pair {
            \\    ($left:expr, $right:expr $(,)?) => { pub struct Fragment; };
            \\    ($($tokens:tt)*) => { pub struct Tokens; };
            \\}
            \\#[macro_export] macro_rules! relay {
            \\    ($e:expr) => { $crate::pair!{ $e, 9 } };
            \\    ($($tokens:tt)*) => { pub struct Tokens; };
            \\}
            \\#[macro_export] macro_rules! after {
            \\    ($v:vis $word:ident $($tokens:tt)*) => { $crate::item!{ $v $word $($tokens)* } };
            \\}
            \\#[macro_export] macro_rules! item {
            \\    ($item:item) => { pub struct Fragment; };
            \\    ($($tokens:tt)*) => { pub struct Tokens; };
            \\}
            \\#[macro_export] macro_rules! generated {
            \\    () => { $crate::pair!{ with rate = credit { paid(2) }, 9 } };
            \\}
            \\#[macro_export] macro_rules! make {
            \\    () => { #[macro_export] macro_rules! made { () => { $crate::pair!{ with rate = credit { paid(2) }, 9 } } } };
            \\}
            \\#[macro_export] macro_rules! wrap {
            \\    ($($body:tt)*) => { #[macro_export] macro_rules! wrapped { () => { $($body)* } } };
            \\}
            \\#[rustc_macro_transparency = "transparent"] pub macro clear() {
            \\    $crate::pair!{ with rate = credit { paid(2) }, 9 }
            \\}
        ;
        const include = "#[rustc_builtin_macro(include)] macro_rules! include {()=>{}}";
        const texts = std.StaticStringMap([]const u8).initComptime(.{
            .{ "lib", dep },
            .{ "beside", "#[path=\"other.bl\"] mod other;" ++ dep },
            .{ "other", "" },
            .{ "middle", "dep::make!(); dep::wrap!{ dep::pair!{ with rate = credit { paid(2) }, 9 } }" },
            .{ "main", "dep::pair!(with rate = credit { paid(2) }, 9,);" },
            .{ "outer", include ++ "include!(\"main.bl\");" },
            .{ "inner", include ++ "include!(\"main.rs\");" },
            .{ "forward", "dep::relay!(with rate = credit { paid(2) });" },
            .{ "after", "dep::after!(type Either = u8 | u16;);" },
            .{ "generated", "dep::generated!();" },
            .{ "made", "middle::made!();" },
            .{ "here", "dep::make!(); made!();" },
            .{ "wrapped", "middle::wrapped!();" },
            .{ "clear", "dep::clear!();" },
        });
    };
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(front.Symbols);
    try syms.init(a);
    // The writer of the expression or item decides: the caller, or the crate whose macro has it in its template.
    for ([_]struct { lib: []const u8, middle: []const u8, caller: []const u8, fragment: bool }{
        .{ .lib = "lib.rs", .middle = "middle.rs", .caller = "main.rs", .fragment = false },
        .{ .lib = "lib.rs", .middle = "middle.rs", .caller = "main.bl", .fragment = true },
        // What is included has its own writer.
        .{ .lib = "lib.rs", .middle = "middle.rs", .caller = "outer.rs", .fragment = true },
        .{ .lib = "lib.rs", .middle = "middle.rs", .caller = "inner.bl", .fragment = false },
        .{ .lib = "lib.rs", .middle = "middle.rs", .caller = "forward.rs", .fragment = false },
        .{ .lib = "lib.rs", .middle = "middle.rs", .caller = "forward.bl", .fragment = true },
        // The macro writes the invisible group of the visibility, also of none. The item after it is the caller's.
        .{ .lib = "lib.rs", .middle = "middle.rs", .caller = "after.bl", .fragment = true },
        .{ .lib = "lib.rs", .middle = "middle.rs", .caller = "generated.bl", .fragment = false },
        .{ .lib = "lib.bl", .middle = "middle.rs", .caller = "generated.rs", .fragment = true },
        // The buffers of the caller say nothing of the files of the other crate.
        .{ .lib = "beside.rs", .middle = "middle.rs", .caller = "generated.rs", .fragment = false },
        // A macro of `dep` writes the macro that is called, in `middle` or in the caller.
        .{ .lib = "lib.rs", .middle = "middle.bl", .caller = "made.bl", .fragment = false },
        .{ .lib = "lib.bl", .middle = "middle.rs", .caller = "made.rs", .fragment = true },
        .{ .lib = "lib.rs", .middle = "middle.rs", .caller = "here.bl", .fragment = false },
        .{ .lib = "lib.bl", .middle = "middle.rs", .caller = "here.rs", .fragment = true },
        // `middle` gives a macro of `dep` the body of that macro.
        .{ .lib = "lib.rs", .middle = "middle.bl", .caller = "wrapped.rs", .fragment = true },
        .{ .lib = "lib.bl", .middle = "middle.rs", .caller = "wrapped.bl", .fragment = false },
        // The tokens of a transparent macro have the context of the call.
        .{ .lib = "lib.rs", .middle = "middle.rs", .caller = "clear.bl", .fragment = false },
        .{ .lib = "lib.bl", .middle = "middle.rs", .caller = "clear.rs", .fragment = true },
    }) |case| {
        errdefer debug.print("{s} and {s}, called in {s}\n", .{ case.lib, case.middle, case.caller });
        const dep = try front.build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(0),
            .name = "dep",
            .file = case.lib,
            .read = fixture.read,
            .edition = .rust2024,
        });
        try testing.expectEqual(0, dep.faults().len);
        const middle = try front.build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(1),
            .name = "middle",
            .file = case.middle,
            .read = fixture.read,
            .edition = .rust2024,
            .deps = &.{.{ .name = "dep", .crate = &dep }},
        });
        try testing.expectEqual(0, middle.faults().len);
        const c = try front.build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(2),
            .name = "caller",
            .file = case.caller,
            .read = fixture.read,
            .edition = .rust2024,
            .deps = &.{ .{ .name = "dep", .crate = &dep }, .{ .name = "middle", .crate = &middle } },
        });
        try testing.expectEqual(0, c.faults().len);
        const expected = if (case.fragment) "Fragment" else "Tokens";
        try testing.expect(c.lookup(c.table.root, .types, try c.intern(expected)) != null);
    }
}

test "rust.builtin a generated macro keeps the crate its author wrote through later crates" {
    const front = crate;
    const fixture = struct {
        fn read(_: Allocator, file: []const u8) anyerror![]const u8 {
            if (mem.eql(u8, file, "base")) return
            \\pub fn origin()->u32{1}
            \\#[macro_export] macro_rules! leaf { ($x:tt) => { $crate::leaf!($x: $x) }; ($x:tt: $y:tt) => { $crate::origin() } }
            \\#[macro_export] macro_rules! make { ($n:ident) => { #[macro_export] macro_rules! $n { () => { ($crate::leaf!("a"), $crate::origin(), crate::own()) } } } }
            \\make!(near);
            ;
            if (mem.eql(u8, file, "middle")) {
                return "extern crate base; base::make!(far); pub fn own()->u32{2} fn f(){far!();}";
            }
            return "extern crate base; extern crate middle; pub fn own()->u32{3} fn f(){base::near!(); middle::far!(); { use middle::far as again; again!(); }}";
        }
    };
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(front.Symbols);
    try syms.init(a);
    defer syms.deinit();
    var crates: [3]*const Crate = undefined;
    for (&crates, [_][]const u8{ "base", "middle", "client" }, 0..) |*slot, name, i| {
        const c = try a.create(Crate);
        c.* = try front.build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(@as(u32, @intCast(i))),
            .name = name,
            .file = name,
            .read = fixture.read,
            .edition = .rust2021,
            .libraries = crates[0..i],
        });
        for (c.faults()) |f| debug.print("{s}: {s} {s}\n", .{ name, @tagName(f.code), f.text });
        try testing.expectEqual(0, c.faults().len);
        slot.* = c;
    }
}

test "rust.builtin a macro in a builtin's arguments is the one its call sees" {
    const front = crate;
    const fixture = struct {
        fn read(_: Allocator, source: []const u8) anyerror![]const u8 {
            return source;
        }
    };
    const lib =
        "#[rustc_builtin_macro(concat)] macro_rules! join {()=>{}} #[rustc_builtin_macro(compile_error)] macro_rules! say {()=>{}} #[rustc_builtin_macro(cfg_select)] macro_rules! pick {()=>{}} #[rustc_builtin_macro(cfg)] macro_rules! on {()=>{}} ";
    for ([_][2][]const u8{
        .{ "mod m{macro_rules! s{()=>{\"m\"}} fn f(){macro_rules! op{()=>{say!(join!(s!(),1))}} {op!()}}}", "m1" },
        .{
            "fn f(){macro_rules! s{()=>{\"a\"}} {macro_rules! op{()=>{say!(join!(s!()))}} op!()} macro_rules! s{()=>{\"b\"}}}",
            "a",
        },
        .{
            "fn f(){macro_rules! s{()=>{\"a\"}} {macro_rules! op{()=>{say!(join!(s!()))}} op!(); let x=1; let y={op!()};}}",
            "aa",
        },
        .{
            "macro_rules! s{()=>{\"o\"}} fn f(){macro_rules! s{()=>{\"a\"}} {macro_rules! s{()=>{\"b\"}} say!(join!(s!()));} say!(join!(s!()));}",
            "ab",
        },
        .{
            "say!(join!(s!(),x::t!())); mod x{macro_rules! t{()=>{\"t\"}} pub(crate) use t;} macro_rules! s{()=>{\"b\"}}",
            "say: UnresolvedEagerMacro",
        },
        .{
            "x::d!{{s}{t}} say!(join!(s!(),x::t!())); mod x{macro_rules! d{({$($n:ident)*}{$m:ident})=>{$crate::x::d!{$($n)*}}; ($($n:ident)*)=>{$(macro_rules! $n{()=>{\"n\"}})*}} pub(crate) use d; macro_rules! t{()=>{\"t\"}} pub(crate) use t;}",
            "nt",
        },
        .{
            "macro_rules! s{()=>{\"s\"}} say!(pick!{any()=>{1+1} all()=>{join!(s!(),on!(any()),on!(all()))}}); say!(join!(pick!{all()=>\"x\", _=>f()}, pick!{_=>{s!()}}));",
            "sfalsetruexs",
        },
        .{ "say!(pick!{any()=>{\"x\"}});", "say: NoMatchingCfgArm" },
        .{ "say!(on!(all()));", "say: UnsupportedEagerMacro" },
        .{ "say!(pick!{target_thread_local=>{\"x\"} _=>{\"y\"}});", "cfg_target_thread_localy" },
        .{
            "fn f(){{macro_rules! op{()=>{say!(join!(s!()))}} op!()} macro_rules! s{()=>{\"b\"}}}",
            "say: UnresolvedEagerMacro",
        },
    }) |case| {
        var arena = heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const syms = try a.create(front.Symbols);
        try syms.init(a);
        defer syms.deinit();
        const file = try mem.concat(a, u8, &.{ lib, case[0] });
        const c = try front.build(a, .{
            .symbols = syms,
            .id = @fromBackingInt(0),
            .name = "sample",
            .file = file,
            .read = fixture.read,
            .edition = .rust2021,
        });
        var said: std.ArrayList(u8) = .empty;
        for (c.faults()) |fault| try said.appendSlice(a, fault.text);
        try testing.expectEqualStrings(case[1], said.items);
    }
}

test "rust.names declarative attribute and bang arms share one macro" {
    const front = crate;
    const fixture = struct {
        fn read(_: Allocator, file: []const u8) anyerror![]const u8 {
            if (mem.eql(u8, file, "provider")) return
            \\#![no_core] #![feature(macro_attr)]
            \\#[macro_export]
            \\macro_rules! wrap {
            \\    attr(seed = $n:literal) ($vis:vis fn $name:ident($p:ident: $ty:ty) $b:block) => {
            \\        $vis fn $name() { let $p: $ty = $n; $b }
            \\    };
            \\    ($name:ident) => { struct $name; };
            \\    attr() (struct $name:ident;) => { $crate::wrap!($name); };
            \\}
            ;
            return
            \\#![no_core] #![feature(macro_attr)]
            \\extern crate provider;
            \\#[provider::wrap(seed = 7)] fn check(n: u32) { let _ = n; }
            \\#[provider::wrap] struct Made;
            \\provider::wrap!(Direct);
            ;
        }
    };
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(front.Symbols);
    try syms.init(a);
    const provider = try front.build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(0),
        .name = "provider",
        .file = "provider",
        .read = fixture.read,
        .edition = .rust2021,
    });
    try testing.expectEqual(0, provider.faults().len);
    const c = try front.build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(1),
        .name = "sample",
        .file = "lib.rs",
        .read = fixture.read,
        .edition = .rust2021,
        .libraries = &.{&provider},
    });
    for (c.faults()) |f| debug.print("{s} {s}\n", .{ @tagName(f.code), f.text });
    try testing.expectEqual(0, c.faults().len);
    try testing.expectEqual(5, c.sources().len);
}

pub fn requireAttribute(c: *Crate, p: Place) !void {
    const token = c.ast(p.buffer).token(p.node);
    if (c.view(p.buffer).tokens.editionAt(@backingInt(token)).isBlaze()) return;
    const feature = try c.intern("macro_attr");
    if (!c.enables(feature) and !@import("../stability.zig").allowed(c, p, token, feature))
        try c.fault(p, .feature_gate, "macro_attr");
}

const wrapper = "#[macro_export] macro_rules! w { attr() ($($i:tt)*) => {$($i)*}; () => {}; }";
const enabled = "#![feature(macro_attr)] ";

fn attributeCrate(
    a: Allocator,
    syms: *crate.Symbols,
    edition: ids.Edition,
    source: []const u8,
    dep: ?*const Crate,
) !Crate {
    return crate.build(a, .{
        .symbols = syms,
        .id = @fromBackingInt(@as(u32, @intFromBool(dep != null))),
        .name = if (dep == null) "dep" else "caller",
        .file = source,
        .read = @import("../proc.zig").Fake.read,
        .edition = edition,
        .deps = if (dep) |d| try a.dupe(crate.Dependency, &.{.{ .name = "dep", .crate = d }}) else &.{},
    });
}

test "rust.names declarative attribute gates definitions and foreign calls independently" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(crate.Symbols);
    try syms.init(a);
    const call = "#[dep::w] struct S;";
    const dep = try attributeCrate(a, syms, .rust2024, enabled ++ wrapper, null);
    try testing.expectEqual(0, dep.faults().len);
    for ([_]Crate{
        try attributeCrate(a, syms, .rust2024, wrapper, null),
        try attributeCrate(a, syms, .rust2024, call, &dep),
    }) |c| {
        try testing.expectEqual(1, c.faults().len);
        try testing.expectEqual(defs.Code.feature_gate, c.faults()[0].code);
        try testing.expectEqualStrings("macro_attr", c.faults()[0].text);
    }
    const blaze = try attributeCrate(a, syms, .blaze, wrapper, null);
    try testing.expectEqual(0, blaze.faults().len);
    try testing.expectEqual(0, (try attributeCrate(a, syms, .blaze, call, &blaze)).faults().len);
    try testing.expectEqual(0, (try attributeCrate(a, syms, .rust2024, "dep::w!();", &dep)).faults().len);
}

test "rust.names declarative attribute safety follows the matching arm" {
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const syms = try a.create(crate.Symbols);
    try syms.init(a);
    const dep = try attributeCrate(a, syms, .rust2024, enabled ++
        "#[macro_export] macro_rules! w { unsafe attr(a) ($i:item) => {$i}; attr() ($i:item) => {$i}; }", null);
    try testing.expectEqual(0, dep.faults().len);
    const c = try attributeCrate(a, syms, .rust2024, enabled ++
        "#[unsafe(dep::w)] struct A; #[dep::w(a)] struct B; #[dep::w] struct C; #[unsafe(dep::w(a))] struct D;", &dep);
    try testing.expectEqual(2, c.faults().len);
    for (c.faults()) |f| try testing.expectEqual(defs.Code.invalid_attribute, f.code);
    try testing.expectEqualStrings("unnecessary `unsafe` on safe attribute invocation", c.faults()[0].text);
    try testing.expectEqualStrings("unsafe attribute invocation requires `unsafe`", c.faults()[1].text);
}
