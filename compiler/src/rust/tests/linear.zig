const std = @import("std");
const rust = @import("../mod.zig");
const audit = @import("../flow/drops/audit.zig");
const mono = rust.mono;

const header = mono.reduced[0..std.mem.indexOf(u8, mono.reduced, "pub const fn identity").?] ++
    \\#[lang="drop"] trait D { fn drop(&mut self); } #[lang="drop_glue"] fn drop_glue<T>(_: &mut T) {}
    \\#[lang="manually_drop"] struct Keep<T> { value: T }
    \\#[lang="phantom_data"] struct Owns<T>;
    \\enum Option<T> { #[lang="None"] None, #[lang="Some"] Some(T) }
    \\enum Result<T, E> { #[lang="Ok"] Ok(T), #[lang="Err"] Err(E) }
    \\use Option::{None, Some}; use Result::{Ok, Err};
    \\#[blaze::linear] struct Token(i32);
    \\#[blaze::linear] struct Guard(i32);
    \\impl D for Guard { fn drop(&mut self) {} }
    \\#[blaze::must_handle] enum E { Lost, Busy(i32) }
    \\struct Wrap { t: Token, n: i32 }
    \\struct Pair { a: Token, b: Token }
    \\#[blaze::consumes] fn consume(_t: Token) {}
    \\#[blaze::consumes] fn close(_t: Guard) {}
    \\fn open() -> Token { Token(1) }
    \\fn end(t: Token) -> i32 { let Token(n) = t; n }
    \\fn fails(b: bool) -> Result<(), E> { if b { Ok(()) } else { Err(E::Busy(2)) } }
    \\fn drop<T>(_x: T) {}
    \\
;
const entry = "#[unsafe(no_mangle)] pub extern \"C\" fn main()->i32 ";

/// Null accepts every instance. A name is the one fault or error reported.
const Case = struct { ?[]const u8, []const u8, []const u8 };
const cases = [_]Case{
    .{ null, "", "let t = Token(1); consume(t); 0" },
    .{ null, "fn pass(t: Token)->Token { t }", "consume(pass(Token(2))); 0" },
    .{ null, "fn choose(t: Token, b: bool) { if b { consume(t); } else { consume(t); } }", "choose(Token(3), true); 0" },
    .{ "linear_drop", "", "let _t = Token(1); 0" },
    .{ "linear_drop", "", "let _ = open(); 0" },
    .{ "linear_drop", "fn choose(t: Token, b: bool) { if b { consume(t); } }", "choose(Token(3), true); 0" },
    .{ "linear_drop", "", "let mut t = Token(1); t = Token(2); consume(t); 0" },
    .{ null, "", "let mut t = Token(1); consume(t); t = Token(2); consume(t); 0" },
    .{ "linear_drop", "", "let t = Token(1); let mut i = 0; loop { if i == 3 { return 0; } i += 1; }" },
    // Destructuring ends the value; only `..` leaves something unsaid.
    .{ null, "", "end(open())" },
    .{ null, "", "let Wrap { t, n } = Wrap { t: open(), n: 2 }; consume(t); n" },
    .{ "linear_drop", "", "let Wrap { n, .. } = Wrap { t: open(), n: 2 }; n" },
    .{ "linear_drop", "", "let Wrap { t: _, n } = Wrap { t: open(), n: 2 }; n" },
    // Held in structs, tuples and arrays, and moved out in parts.
    .{ "linear_drop", "", "let _w = Wrap { t: open(), n: 2 }; 0" },
    .{ null, "", "let w = Wrap { t: open(), n: 2 }; consume(w.t); w.n" },
    .{ "linear_drop", "", "let p = Pair { a: open(), b: open() }; consume(p.a); 0" },
    .{ null, "", "let p = Pair { a: open(), b: open() }; consume(p.a); consume(p.b); 0" },
    .{ "linear_drop", "", "let p = (open(), 3); p.1" },
    .{ null, "", "let p = (open(), 3); consume(p.0); p.1" },
    .{ "linear_drop", "", "let _a = [open()]; 0" },
    // The variant decides what is owed.
    .{ null, "", "match Some(open()) { Some(t) => consume(t), None => {} } 0" },
    .{ "linear_drop", "", "match Some(open()) { Some(_) => {}, None => {} } 0" },
    .{ "linear_drop", "", "if let None = Some(open()) { 1 } else { 0 }" },
    .{ null, "fn maybe(o: Option<Token>)->i32 { if let Some(t) = o { end(t) } else { 0 } }", "maybe(Some(open()))" },
    .{ null, "", "let _n: Option<Token> = None; 0" },
    .{ null, "", "let mut o: Option<Token> = None; o = Some(open()); match o { Some(t) => end(t), None => 0 }" },
    // Errors are matched by variant, passed up, or refused.
    .{ null, "", "match fails(true) { Ok(_) => 1, Err(E::Lost) => 0, Err(E::Busy(n)) => n }" },
    .{ null, "", "match fails(true) { Ok(_) => 1, Err(E::Lost | E::Busy(_)) => 0 }" },
    .{ null, "", "match fails(true) { Ok(_) | Err(E::Busy(_)) => 1, Err(E::Lost) => 0 }" },
    .{ null, "", "match fails(true) { Err(E::Lost) | Err(E::Busy(_)) => 1, Ok(_) => 0 }" },
    .{ "unhandled", "", "match fails(true) { Ok(_) => 1, Err(_) => 0 }" },
    .{ "unhandled", "", "match fails(true) { Ok(_) => 1, Err(E::Lost) => 0, Err(_) => 1 }" },
    .{ "unhandled", "", "match fails(true) { Ok(_) => 1, Err(E::Lost) | Err(_) => 1 }" },
    .{ "unhandled", "", "let _ = fails(true); 0" },
    .{ "unhandled", "", "fails(true); 0" },
    .{ null, "fn up(b: bool)->Result<(), E> { match fails(b) { Ok(_) => {}, Err(e) => return Err(e) } Ok(()) }", "match up(true) { Ok(_) => 1, Err(E::Lost | E::Busy(_)) => 0 }" },
    // An error exit may end a value whose author wrote a destructor, no other.
    .{ null, "fn f(b: bool)->Result<(), i32> { let g = Guard(1); if b { return Err(1); } close(g); Ok(()) }", "match f(true) { Ok(_) => 1, Err(n) => n }" },
    .{ "linear_drop", "fn f(b: bool)->Result<(), i32> { let g = Guard(1); if b { return Ok(()); } close(g); Ok(()) }", "match f(true) { Ok(_) => 1, Err(n) => n }" },
    .{ "linear_drop", "fn f(b: bool)->Result<(), i32> { let g = Token(1); if b { return Err(1); } consume(g); Ok(()) }", "match f(true) { Ok(_) => 1, Err(n) => n }" },
    // A place that does not own its contents would lose the value.
    .{ "linear_lost", "", "let _k = Keep { value: open() }; 0" },
    .{ "linear_lost", "fn f()->Result<(), i32> { let _k = Keep { value: Guard(1) }; Err(0) }", "0" },
    .{ "linear_lost", "", "let k = Keep { value: open() }; let _n = k.value.0; 0" },
    .{ null, "", "let k = Keep { value: open() }; end(k.value)" },
    .{ "linear_overwrite", "fn set(p: &mut Token) { *p = Token(2); }", "let mut t = open(); set(&mut t); end(t)" },
    .{ null, "fn peek(p: &Token)->i32 { p.0 }", "let t = open(); let n = peek(&t); consume(t); n" },
    .{ "linear_drop", "struct V<T> { p: *const T, o: Owns<T> } fn ends(v: V<Token>)->i32 { 0 }", "0" },
    // A closure body is its own flow.
    .{ "linear_drop", "", "let _f = |x: i32| { let _t = Token(x); 0 }; 0" },
    .{ null, "", "let _f = |x: i32| { consume(Token(x)); 0 }; 0" },
    .{ "LinearCopy", "#[blaze::linear] struct Bad(i32); impl Duplicable for Bad {}", "let _b = Bad(1); 0" },
};

/// Each instance is judged with its own types, so generics need no mark.
const instances = [_]Case{
    .{ null, "", "drop(1); 0" },
    .{ "linear_drop", "", "drop(open()); 0" },
    .{ "linear_drop", "", "drop(Wrap { t: open(), n: 1 }); 0" },
    .{ "linear_lost", "fn forget<T>(x: T) { let _k = Keep { value: x }; }", "forget(open()); 0" },
    .{ "linear_lost", "fn keep<T>(x:T)->Keep<T> { Keep { value:x } }", "let _k = keep(open()); 0" },
    .{ null, "fn keep<T>(x:T)->Keep<T> { Keep { value:x } }", "end(keep(open()).value)" },
    .{ null, "fn keep<T>(x:T)->Keep<T> { Keep { value:x } } struct Owner(Keep<Token>); impl D for Owner { fn drop(&mut self) {} }", "let _o = Owner(keep(open())); 0" },
    .{ null, "fn pass<T>(x: T)->T { let y = x; y }", "end(pass(open()))" },
};

/// Teardown by the one binding in scope that provides the context.
const contexts =
    \\#[blaze::drop_with] trait With<C> { #[blaze::consumes] fn end(self, cx: C); }
    \\struct Heap(i32);
    \\#[blaze::linear] struct Buf(i32);
    \\impl With<&mut Heap> for Buf { fn end(self, h: &mut Heap) { let Buf(n) = self; h.0 = h.0 * 10 + n; } }
    \\fn free(b: Buf, h: &mut Heap) { b.end(h) }
    \\#[blaze::linear] struct Slot(i32);
    \\impl With<&Heap> for Slot { fn end(self, _h: &Heap) { let Slot(_) = self; } }
    \\
;
const branded_mem = "struct Dev<'a>(&'a i32); #[blaze::linear] struct Mem<'a>(&'a i32); impl<'a> With<&Dev<'a>> for Mem<'a> { fn end(self, _d: &Dev<'a>) { let Mem(_) = self; } } ";
const count_glue =
    \\struct Count(*mut i32);
    \\impl D for Count { fn drop(&mut self) { unsafe { *self.0 = *self.0 + 1; } } }
    \\#[blaze::linear] struct Managed(Count);
    \\impl With<&Heap> for Managed { fn end(self, h: &Heap) { unsafe { *self.0.0 = *self.0.0 + h.0; } } }
    \\
;
const teardowns = [_]Case{
    .{ null, "", "let mut h = Heap(0); let _b = Buf(1); 0" },
    .{ null, "fn f(h: &mut Heap) { let _b = Buf(1); }", "0" },
    .{ null, "fn f(_b: Buf, h: &mut Heap) {}", "0" },
    .{ null, "fn f(h: &Heap) { let _s = Slot(1); }", "0" },
    .{ null, "fn f(h: &mut Heap) { let _s = Slot(1); }", "0" },
    .{ null, "fn f(h: &mut Heap, b: bool) -> i32 { let x = Buf(1); if b { return 1; } free(x, h); 2 }", "0" },
    .{ null, "", "let h = Heap(0); let mut i = 0; loop { let _s = Slot(i); if i == 3 { return 0; } i += 1; }" },
    // Nothing in scope provides it, or it cannot be borrowed so.
    .{ "linear_drop", "", "let _b = Buf(1); 0" },
    .{ "linear_drop", "", "let _b = Buf(1); let mut h = Heap(0); 0" },
    .{ "linear_drop", "", "let h = Heap(0); let _b = Buf(1); 0" },
    .{ "linear_drop", "fn f(h: &Heap) { let _b = Buf(1); }", "0" },
    // Two could, and none is preferred.
    .{ "linear_context", "", "let mut g = Heap(0); let mut h = Heap(0); let _b = Buf(1); 0" },
    .{ "linear_context", "fn f(g: &Heap, h: &Heap) { let _s = Slot(1); }", "0" },
    .{ null, "fn f(g: &mut Heap, h: &mut Heap) { let b = Buf(1); free(b, g); }", "0" },
    // The context is used where the value ends, and only if it is still owed.
    .{ "moved", "fn eat(_h: Heap) {}", "let mut h = Heap(0); let _b = Buf(1); eat(h); 0" },
    .{ null, "fn eat(_h: Heap) {}", "let mut h = Heap(0); let b = Buf(1); free(b, &mut h); eat(h); 0" },
    // A call that panics ends what is owed there, whatever a later call finds.
    .{ null, "fn eat(_h: Heap) {} fn other() {}", "let mut h = Heap(0); let b = Buf(1); other(); free(b, &mut h); other(); eat(h); other(); 0" },
    .{ null, "fn eat(_h: Heap) {} fn other() {}", "let mut g = Heap(0); let a = Slot(1); let mut h = Heap(0); other(); 0" },
    .{ "moved", "fn eat(_h: Heap) {} fn other() {}", "let mut h = Heap(0); let _b = Buf(1); other(); eat(h); other(); 0" },
    .{ null, "fn other() {} fn f(h: &mut Heap) -> &i32 { let b = Buf(1); other(); free(b, h); other(); &h.0 }", "0" },
    .{ "conflict", "fn f(h: &mut Heap) -> &i32 { let _b = Buf(1); &h.0 }", "0" },
    .{ null, "fn f(h: &mut Heap) -> &i32 { let b = Buf(1); free(b, h); &h.0 }", "0" },
    // A struct or tuple without a teardown ends field by field.
    .{ null, "struct Two { a: Buf, b: i32 }", "let mut h = Heap(0); let _t = Two { a: Buf(1), b: 2 }; 0" },
    .{ null, "struct Two { a: Buf, b: Slot }", "let mut h = Heap(0); let _t = (Two { a: Buf(1), b: Slot(2) }, 3); 0" },
    .{ null, "struct Two { a: Buf, b: Buf }", "let mut h = Heap(0); let t = Two { a: Buf(1), b: Buf(2) }; free(t.a, &mut h); 0" },
    .{ null, "struct Two { a: Buf, b: Buf } fn f(h: &mut Heap, t: Two) { let Two { a, .. } = t; }", "0" },
    .{ "linear_drop", "struct Two { a: Buf, b: Token }", "let mut h = Heap(0); let _t = Two { a: Buf(1), b: Token(2) }; 0" },
    .{ "linear_context", "struct Two { a: Buf, b: i32 }", "let mut g = Heap(0); let mut h = Heap(0); let _t = Two { a: Buf(1), b: 2 }; 0" },
    // The author who marks the struct decides how it ends.
    .{ "linear_drop", "#[blaze::linear] struct Two { a: Buf, b: i32 }", "let mut h = Heap(0); let _t = Two { a: Buf(1), b: 2 }; 0" },
    // Neither an element nor the payload of a variant has a drop of its own.
    .{ "linear_drop", "", "let mut h = Heap(0); let _t = [Buf(1)]; 0" },
    .{ "linear_drop", "", "let mut h = Heap(0); let _t = Some(Buf(1)); 0" },
    // Glue and erased lifetimes matter only when the compiler must generate a call.
    .{ null, count_glue ++ "fn pass(h: &Heap, m: Managed)->Managed { m }", "0" },
    .{ null, count_glue ++ "fn f(h: &Heap, _m: Managed) {}", "0" },
    .{ "GapTeardownGlue", count_glue ++ "fn f(h: &Heap, m: Managed, b: bool) { if b { return; } let Managed(c) = m; }", "0" },
    .{ "GapTeardownGlue", count_glue ++ "#[blaze::consumes] fn f(h: &Heap, m: Managed, b: bool, p: *mut i32) { let _x = if b { m } else { Managed(Count(p)) }; }", "0" },
    .{ null, count_glue ++ "fn other() {} fn f(h: &Heap, m: Managed) { other(); m.end(h); }", "0" },
    // At the join the ordinary destructor may still run and unwind before m ends.
    .{ null, count_glue ++ "fn f(h: &Heap, m: Managed, p: *mut i32, b: bool) { { let d; if b { d = Count(p); } } m.end(h); }", "0" },
    .{ null, branded_mem ++ "fn f<'a>(d: &Dev<'a>, m: Mem<'a>) { m.end(d); }", "0" },
    .{ null, branded_mem ++ "fn f<'a>(d: &Dev<'a>, m: Mem<'a>) {}", "0" },
    .{ null, branded_mem ++ "fn other() {} fn f<'a>(d: &Dev<'a>, m: Mem<'a>) { other(); m.end(d); }", "0" },
    .{ "GapTeardownBrand", "struct Pool<T>(T); #[blaze::linear] struct Own<T>(T); impl<T> With<&mut Pool<T>> for Own<T> { fn end(self, _p: &mut Pool<T>) { let Own(_) = self; } } fn f<'a, 'b>(p: &mut Pool<&'a i32>, o: Own<&'b i32>) {}", "0" },
    .{ "linear_drop", "#[blaze::linear] struct Mem(i32); impl With<&'static Heap> for Mem { fn end(self, _d: &'static Heap) { let Mem(_) = self; } } fn f(d: &Heap) { let _m = Mem(1); }", "0" },
    .{ "conflict", "fn f(h: &mut Heap) -> &i32 { let _b = Buf(1); let r = &h.0; r }", "0" },
    .{ null, "fn f(h: &Heap) -> &i32 { let _s = Slot(1); &h.0 }", "0" },
};

/// The digits are the order in which values ended.
const orders = [_]struct { i32, []const u8, []const u8 }{
    // Both paths run the consumer (+10) and ordinary field drop (+1) once.
    .{ 11, count_glue, "let mut n = 0; let h = Heap(10); let m = Managed(Count(&mut n)); m.end(&h); n" },
    .{ 11, count_glue, "let mut n = 0; let h = Heap(10); { let _m = Managed(Count(&mut n)); } n" },
    // Fields in declaration order, each at most once.
    .{ 123, "struct Two { a: Buf, b: Buf }", "let mut h = Heap(0); { let _c = Buf(3); let _t = Two { a: Buf(1), b: Buf(2) }; } h.0" },
    .{ 21, "struct Two { a: Buf, b: Buf }", "let mut h = Heap(0); { let t = Two { a: Buf(1), b: Buf(2) }; free(t.b, &mut h); } h.0" },
    .{ 21, "struct Two { a: Buf, b: Buf } fn f(h: &mut Heap, c: bool) { let t = Two { a: Buf(1), b: Buf(2) }; if c { free(t.b, h); } }", "let mut h = Heap(0); f(&mut h, true); h.0" },
    .{ 12, "struct Two { a: Buf, b: Buf } fn f(h: &mut Heap, c: bool) { let t = Two { a: Buf(1), b: Buf(2) }; if c { free(t.b, h); } }", "let mut h = Heap(0); f(&mut h, false); h.0" },
    .{ 12, "struct One { a: Buf, n: i32 }", "let mut h = Heap(0); { let mut t = One { a: Buf(1), n: 5 }; t = One { a: Buf(2), n: 6 }; t.n = 7; } h.0" },
    .{ 1, "struct One { a: Buf, n: i32 }", "let mut h = Heap(0); { let t = One { a: Buf(1), n: 5 }; let One { a: Buf(_), n } = t; h.0 = 1; } h.0" },
    .{ 12, "", "let mut h = Heap(0); { let _t = (Buf(1), Buf(2)); } h.0" },
    .{ 21, "", "let mut h = Heap(0); { let _a = Buf(1); let _b = Buf(2); } h.0" },
    .{ 3, "", "let mut h = Heap(0); { let a = Buf(3); free(a, &mut h); } h.0" },
    .{ 12, "", "let mut h = Heap(0); { let mut a = Buf(1); a = Buf(2); } h.0" },
    .{ 57, "fn f(h: &mut Heap, b: bool) { let x = Buf(5); if b { free(x, h); } else {} let _y = Buf(7); }", "let mut h = Heap(0); f(&mut h, true); h.0" },
    .{ 75, "fn f(h: &mut Heap, b: bool) { let x = Buf(5); if b { free(x, h); } else {} let _y = Buf(7); }", "let mut h = Heap(0); f(&mut h, false); h.0" },
    .{ 1234, "", "let mut h = Heap(0); let mut i = 1; loop { let _b = Buf(i); if i == 4 { break; } i += 1; } h.0" },
};

threadlocal var source: ?[]const u8 = null;
fn read(_: std.mem.Allocator, file: []const u8) ![]const u8 {
    return if (std.mem.eql(u8, file, "entry.rs")) source.? else error.GapAdditionalModule;
}

/// Flow alone. The instance queue wants the layout of every signature first,
/// and a gap there would leave the body unchecked.
fn bodies(a: std.mem.Allocator, session: *rust.session.Session, c: *const rust.names.Crate) !?[]const u8 {
    var db = try session.queries(1);
    var q = db.worker(db.types.allocator(), 0);
    q.current = c.options.id;
    try q.buildIndex();
    const local = try a.create(rust.ty.Types.Local);
    try local.init(a);
    const ts: rust.ty.Types = .{ .global = db.types.global, .local = local };
    const cache = try a.create(rust.flow.Cache);
    cache.* = .{};
    var verdict: ?[]const u8 = null;
    for (c.rows.items(.kind), 0..) |kind, i| {
        if (kind != .fn_ and kind != .assoc_fn) continue;
        const d = try rust.ids.Def.init(c.options.id, @intCast(i));
        if (q.node(d) != .item_fn or q.node(d).item_fn.body == .none or (kind == .assoc_fn and (try q.generics(d)).count() != 0)) continue;
        const h = try rust.body.lower(a, c, d, c.symbols);
        const t = try rust.body.check(a, ts, &q, &h);
        if (t.faults.len != 0) return @tagName(t.faults[0].code);
        const list = ts.items(ts.get((try q.signature(d)).sig).sig.tys);
        const result = rust.flow.runWithItems(a, ts, &q, cache, &h, &t, list[list.len - 1].term(), .rust2024, false) catch |err| return @errorName(err);
        if (result == .fault) {
            if (verdict != null) return "a second fault";
            verdict = @tagName(result.fault.code);
        }
    }
    return verdict;
}

fn run(table: []const Case, comptime generic: bool) !void {
    var failed: usize = 0;
    for (table) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        source = try std.mem.concat(a, u8, &.{ header, case[1], "\n", entry, "{ ", case[2], " }" });
        defer source = null;
        var out: mono.Product = .{};
        const actual = if (generic) blk: {
            break :blk if (rust.compile.single(a, source.?, null, &out)) null else |err| if (err == error.FlowFault) fault: {
                try std.testing.expect(out.flow_site != null);
                break :fault out.fault.?;
            } else @errorName(err);
        } else blk: {
            var session = try rust.session.Session.init(a, &.{});
            const c = try session.add(.{ .id = @fromBackingInt(0), .symbols = session.symbols, .edition = .rust2024, .name = "entry", .file = "entry.rs", .read = read });
            if (c.faults().len != 0) break :blk @tagName(c.faults()[0].code);
            break :blk try bodies(a, &session, c);
        };
        if (std.mem.eql(u8, case[0] orelse "accepted", actual orelse "accepted")) continue;
        failed += 1;
        std.debug.print("{s}\n{s}\n  want {s}, got {s}\n", .{ case[1], case[2], case[0] orelse "accepted", actual orelse "accepted" });
    }
    try std.testing.expectEqual(0, failed);
}

test "rust.ext_effects linear values and errors end exactly once" {
    try run(&cases, false);
}
test "rust.ext_effects drop_with takes the only binding that provides its context" {
    var table = teardowns;
    for (&table) |*case| case[1] = try std.mem.concat(std.testing.allocator, u8, &.{ contexts, case[1] });
    defer for (table) |case| std.testing.allocator.free(case[1]);
    try run(&table, false);
    try audit.expect(.{ .drop_with = 20 });
}
test "rust.ext_effects drop_with ends each value once, in reverse order" {
    for (orders) |case| {
        var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var out: mono.Product = .{};
        errdefer std.debug.print("{s}\n{s}\n fault {?s}\n", .{ case[1], case[2], out.fault });
        try rust.compile.single(a, try std.mem.concat(a, u8, &.{ header, contexts, case[1], "\n", entry, "{ ", case[2], " }" }), null, &out);
        var code = try @import("../code/native_test.zig").publish(a, &out.module);
        defer code.deinit();
        const main = try code.getFn(*const fn () callconv(.c) i32, out.entry);
        try std.testing.expectEqual(case[0], main());
    }
    try audit.expect(.{ .drop_with = 12 });
}
test "rust.ext_effects linear obligations are judged in each instance" {
    try run(&instances, true);
}

test "rust.ext_effects ordinary Drop owns linear fields but cannot handle errors" {
    const owner = "struct Managed<T>(T); impl<T> D for Managed<T> { fn drop(&mut self) {} } ";
    try run(&.{
        .{ null, owner, "let _m = Managed(open()); 0" },
        .{ null, owner ++ "struct Outer(Managed<Token>); fn make(t: Token)->Outer { Outer(Managed(t)) }", "let _o = make(open()); 0" },
        .{ null, owner ++ "fn set(m: &mut Managed<Token>) { *m = Managed(open()); }", "let mut m = Managed(open()); set(&mut m); 0" },
        .{ "unhandled", owner, "let _m = Managed((open(), E::Lost)); 0" },
        .{ "linear_drop", "#[blaze::linear] struct Marked(Token); impl D for Marked { fn drop(&mut self) {} }", "let _m = Marked(open()); 0" },
        .{ "linear_drop", contexts ++ "struct Both(Token); impl D for Both { fn drop(&mut self) {} } impl With<&Heap> for Both { fn end(self, _h: &Heap) {} }", "let _m = Both(open()); 0" },
    }, false);
}

const context_types = contexts ++
    \\struct Dev<'a>(&'a i32);
    \\impl<'a> Duplicable for Dev<'a> {}
    \\#[blaze::linear] struct Mem<T>(T);
    \\
;
const context_impl = "impl<'a,T> With<Dev<'a>> for Mem<T> { fn end(self, d: Dev<'a>) { let Mem(_) = self; } }";

test "rust.ext_effects drop_with can copy a context at any independent lifetime" {
    const borrowed = context_types ++ "fn f<'a>(d: Dev<'a>, m: Mem<i32>) {} ";
    const body = " { fn end(self, d: Dev<'a>) { let Mem(_) = self; } }";
    try run(&.{
        .{ null, borrowed ++ context_impl, "0" },
        .{ "borrowed_assign", context_types ++ context_impl, "let mut n = 0; let d = Dev(&n); let m = Mem(1); n = 2; 0" },
        .{ "GapTeardownBrand", borrowed ++ "impl<T> With<Dev<'static>> for Mem<T> { fn end(self, d: Dev<'static>) { let Mem(_) = self; } }", "0" },
        .{ "GapTeardownBrand", borrowed ++ "impl<'a: 'static,T> With<Dev<'a>> for Mem<T>" ++ body, "0" },
        .{ "GapTeardownBrand", borrowed ++ "impl<'a,T: 'a> With<Dev<'a>> for Mem<T>" ++ body, "0" },
    }, false);
    try audit.expect(.{ .drop_with = 1 });
}

test "rust.ext_effects drop_with keeps element and context loans independent" {
    const types = context_types ++
        \\trait Sealed {}
        \\impl Sealed for Dev<'_> {}
        \\trait Release: Duplicable + Sealed {}
        \\fn f<'a,'b>(d: Dev<'a>, m: Mem<&'b i32>) {}
        \\
    ;
    const blanket = "impl<C: Release,T> With<C> for Mem<T> { fn end(self, d: C) { let Mem(_) = self; } }";
    try run(&.{
        .{ null, types ++ "impl Release for Dev<'_> {}" ++ blanket, "0" },
        .{ null, types ++ context_impl, "0" },
        .{ "GapTeardownBrand", types ++ "impl Release for Dev<'static> {}" ++ blanket, "0" },
        .{ "GapTeardownBrand", types ++ "impl<'a: 'static> Release for Dev<'a> {}" ++ blanket, "0" },
        .{ "GapTeardownBrand", types ++ "impl<'a> With<Dev<'a>> for Mem<&'a i32> { fn end(self, d: Dev<'a>) { let Mem(_) = self; } }", "0" },
        .{ "GapTeardownBrand", context_types ++ "impl<T> With<T> for Mem<T> { fn end(self, d: T) { let Mem(_) = self; } } fn f<'a,'b>(d: Dev<'a>, m: Mem<Dev<'b>>) {}", "0" },
        .{ "borrowed_assign", context_types ++ context_impl, "let mut n = 0; let a = 1; let d = Dev(&a); let m = Mem(&n); n = 2; 0" },
    }, false);
    try audit.expect(.{ .drop_with = 2 });
}

test "rust.ext_effects drop_with checks the brand of a borrowed context" {
    const types = contexts ++
        \\struct Dev<'a>(*mut &'a i32);
        \\#[blaze::linear] struct Mem<'a>(*mut &'a i32);
        \\impl<'a> With<&Dev<'a>> for Mem<'a> { fn end(self, _d: &Dev<'a>) { let Mem(_) = self; } }
        \\
    ;
    const many = types ++
        \\#[blaze::linear] struct Page<'x, 'id>(&'x i32, *mut &'id i32);
        \\impl<'x, 'id> With<&Dev<'id>> for Page<'x, 'id> { fn end(self, _d: &Dev<'id>) { let Page(_, _) = self; } }
        \\
    ;
    try run(&.{
        .{ null, types ++ "fn f<'a>(d: &Dev<'a>, m: Mem<'a>) {}", "0" },
        .{ null, types ++ "fn f<'a>(d: Dev<'a>, m: Mem<'a>) {}", "0" },
        .{ "lifetime", types ++ "fn f<'a,'b>(d: Dev<'a>, m: Mem<'b>) {}", "0" },
        .{ null, many ++ "fn f<'a,'b>(d: &Dev<'a>, m: Page<'b,'a>) {}", "0" },
        .{ "lifetime", many ++ "fn f<'a,'b>(d: &Dev<'a>, m: Page<'a,'b>) {}", "0" },
        .{ "lifetime", types ++ "fn f<'a,'b>(d: &Dev<'a>, m: Mem<'b>) {}", "0" },
        .{ "lifetime", types ++ "fn f<'a,'b>(d: &Dev<'a>, m: Mem<'b>) where 'a: 'b {}", "0" },
    }, false);
    try audit.expect(.{ .drop_with = 3 });
}

test "rust.ext_effects drop_with borrows a binding only for the call" {
    const types = contexts ++
        \\struct Dev<'a>(*mut &'a i32);
        \\#[blaze::linear] struct Mem<'a>(*mut &'a i32);
        \\impl<'a> With<&'a Dev<'a>> for Mem<'a> { fn end(self, _d: &'a Dev<'a>) { let Mem(_) = self; } }
        \\
    ;
    try run(&.{
        .{ "GapTeardownBrand", types ++ "fn f<'a>(d: Dev<'a>, m: Mem<'a>) {}", "0" },
    }, false);
}

test "rust.ext_effects drop_with compares nested context lifetimes" {
    const types = contexts ++
        \\struct Dev<'a,T>(*mut &'a i32, T);
        \\impl<'a,T:Duplicable> Duplicable for Dev<'a,T> {}
        \\#[blaze::linear] struct Mem(i32);
        \\impl<'a> With<Dev<'a,&'a i32>> for Mem { fn end(self, _d: Dev<'a,&'a i32>) { let Mem(_) = self; } }
        \\
    ;
    try run(&.{
        .{ null, types ++ "fn f<'a>(d: Dev<'a,&'a i32>, m: Mem) {}", "0" },
        .{ "lifetime", types ++ "fn f<'a,'b>(d: Dev<'a,&'b i32>, m: Mem) {}", "0" },
    }, false);
    try audit.expect(.{ .drop_with = 1 });
}

test "rust.ext_effects drop_with checks a context forwarded to the payload" {
    const shell = context_types ++
        \\impl<T: With<C>, C> With<C> for Option<T> {
        \\    fn end(self, c: C) { if let Some(t) = self { t.end(c); } }
        \\}
        \\fn f<'a>(d: Dev<'a>, m: Option<Mem<i32>>) {}
        \\
    ;
    try run(&.{
        .{ null, shell ++ context_impl, "0" },
        .{ "lifetime", shell ++ "impl<T> With<Dev<'static>> for Mem<T> { fn end(self, d: Dev<'static>) { let Mem(_) = self; } }", "0" },
    }, false);
    try audit.expect(.{ .drop_with = 1 });
}

test "rust.ext_effects drop_with proves the owner lifetime through a context bound" {
    const types = contexts ++
        \\struct Dev<'a>(*mut &'a i32);
        \\impl<'a> Duplicable for Dev<'a> {}
        \\trait ReleaseIn<'a> {}
        \\impl<'a> ReleaseIn<'a> for Dev<'a> {}
        \\#[blaze::linear] struct World<'a>(*mut &'a i32);
        \\impl<'a, C: ReleaseIn<'a>> With<C> for World<'a> { fn end(self, _d: C) { let World(_) = self; } }
        \\
    ;
    try run(&.{
        .{ null, types ++ "fn f<'a>(d: Dev<'a>, w: World<'a>) {}", "0" },
        .{ "lifetime", types ++ "fn f<'a,'b>(d: Dev<'a>, w: World<'b>) {}", "0" },
    }, false);
    try audit.expect(.{ .drop_with = 1 });
}

test "rust.ext_effects drop_with needs a loan proof before instantiation" {
    try run(&.{
        .{ "GapTeardownBrand", contexts ++ branded_mem ++ "fn discard<'a,T>(d: &Dev<'a>, m: T) {}", "let n = 0; let d = Dev(&n); discard(&d, Mem(&n)); 0" },
    }, true);
}
