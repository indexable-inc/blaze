const std = @import("std");
const rust = @import("../../mod.zig");
const mono = rust.mono;

const header = mono.reduced[0..std.mem.indexOf(u8, mono.reduced, "pub const fn identity").?] ++
    \\#[lang="drop"] trait D { fn drop(&mut self); }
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
    .{ null, "fn pass<T>(x: T)->T { let y = x; y }", "end(pass(open()))" },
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
    var verdict: ?[]const u8 = null;
    for (c.rows.items(.kind), 0..) |kind, i| {
        if (kind != .fn_ and kind != .assoc_fn) continue;
        const d = try rust.ids.Def.init(c.options.id, @intCast(i));
        if (q.node(d) != .item_fn or q.node(d).item_fn.body == .none or (try q.generics(d)).count() != 0) continue;
        const h = try rust.body.lower(a, c, d, c.symbols);
        const t = try rust.body.check(a, ts, &q, &h, .rust2024);
        if (t.faults.len != 0) return @tagName(t.faults[0].code);
        const list = ts.items(ts.get((try q.signature(d)).sig).sig.tys);
        const result = rust.flow.runWithItems(a, ts, &q, &h, &t, list[list.len - 1].term(), .rust2024, false) catch |err| return @errorName(err);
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
            break :blk if (mono.single(a, source.?, null, &out)) null else |err| if (err == error.FlowFault) out.fault.? else @errorName(err);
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
test "rust.ext_effects linear obligations are judged in each instance" {
    try run(&instances, true);
}
