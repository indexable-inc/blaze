//! Show what the caller of an item gets, without checking unrelated bodies.
const std = @import("std");
const commands = @import("../project/commands.zig");
const Crate = @import("../rust/names/crate.zig").Crate;
const Worker = @import("../rust/session.zig").Database.Worker;
const S = []const u8;
const A = std.mem.Allocator;
const W = std.Io.Writer;
const Io = std.Io;
const fmt = std.fmt;
const mem = std.mem;

pub const usage = "blaze sig PATH [FILE.rs] [-p PKG] [--json]";

const Options = struct {
    path: S = "",
    dir: S = ".",
    member: ?S = null,
    json: bool = false,

    fn parse(args: []const S) ?Options {
        var o: Options = .{};
        var i: usize = 0;
        while (i < args.len) : (i += 1) {
            const arg = args[i];
            if (mem.eql(u8, arg, "--json")) {
                if (o.json) return null;
                o.json = true;
            } else if (mem.eql(u8, arg, "-p") or mem.eql(u8, arg, "--package")) {
                i += 1;
                if (i == args.len or o.member != null or args[i].len == 0 or args[i][0] == '-') return null;
                o.member = args[i];
            } else if (arg.len == 0 or arg[0] == '-') return null else if (@import("../rust/paths.zig").isSource(arg)) {
                if (!mem.eql(u8, o.dir, ".")) return null;
                o.dir = arg;
            } else if (o.path.len == 0) o.path = arg else return null;
        }
        if (o.path.len == 0 or (o.member != null and !mem.eql(u8, o.dir, "."))) return null;
        return o;
    }
};

pub fn run(a: A, io: Io, args: []const S, out: *W, err: *W) !u8 {
    if (args.len == 1 and (mem.eql(u8, args[0], "--help") or mem.eql(u8, args[0], "-h"))) {
        try out.writeAll(usage ++
            "\nShow a function's signature and effects or a type's fields, layout and traits.\nQuote paths with spaces, such as 'Clone for Parser'. A ? marks unknown effects or an unresolved trait.\n");
        return 0;
    }
    const o = Options.parse(args) orelse {
        try err.writeAll("usage: " ++ usage ++ "\n");
        return 2;
    };
    return execute(a, io, o, out, err);
}

fn execute(a: A, io: Io, o: Options, out: *W, err: *W) !u8 {
    return commands.inspect(a, io, o.dir, o.member, err, Request{ .o = o, .out = out }) catch |failure| {
        if (failure == error.OpaqueSignature) {
            try err.print(
                "cannot expand impl Trait in '{s}'. Write a named type or type parameter with bounds.\n",
                .{o.path},
            );
            return 2;
        }
        if (failure == error.OutOfMemory or failure == error.WriteFailed) return failure;
        try err.print("cannot show '{s}' ({t}). Run blaze check {s} to check the declaration.\n", .{
            o.path,
            failure,
            o.dir,
        });
        return 2;
    };
}

const output = @import("sig_print.zig");
const Record = output.Record;

const Rows = @import("../project/rows.zig").Rows;

pub fn collect(a: A, io: Io, path: S, err: *W, rows: *Rows) !u8 {
    return commands.inspect(a, io, ".", null, err, Request{ .o = .{ .path = path }, .out = err, .rows = rows });
}

const Request = struct {
    rows: ?*Rows = null,
    o: Options,
    out: *W,

    pub fn write(r: Request, a: A, dir: S, roots: []const *const Crate, q: *Worker, err: *W) !u8 {
        const lookup = @import("sig_lookup.zig");
        var paths: lookup.Paths = .empty;
        const found = try lookup.find(a, q, roots, r.o.path, err, &paths);
        if (found.len == 0) return 1;
        const records = try a.alloc(Record, found.len);
        for (found, records) |d, *rec| {
            rec.* = try output.describe(a, dir, q, d);
            if (paths.get(d)) |path| rec.rust = try fmt.allocPrint(a, "{s} // {s}", .{ rec.rust, path });
            if (r.rows) |rows| {
                const signature = if (rec.effects) |effects|
                    try fmt.allocPrint(a, "{s}\neffects {s}", .{ rec.rust, effects })
                else
                    rec.source orelse rec.rust;
                const message = if (rec.traits) |traits|
                    try fmt.allocPrint(a, "{s}\ntraits {s}", .{ signature, traits })
                else
                    signature;
                try rows.add(.{
                    .crate = q.db.crates.unkept[d.crate].options.name,
                    .file = rec.file,
                    .line = rec.line,
                    .code = "sig",
                    .message = message,
                });
            }
        }
        if (r.rows != null) return 0;
        mem.sort(Record, records, {}, Record.before);
        if (r.o.json) {
            try r.out.writeAll(try std.json.Stringify.valueAlloc(a, .{ .items = records }, .{}));
            try r.out.writeByte('\n');
        } else for (records) |rec| try rec.print(r.out);
        return 0;
    }
};

test "rust.sig selects a member or one file" {
    const t = std.testing;
    try t.expectEqualDeep(Options{ .path = "total", .dir = "one.rs" }, Options.parse(&.{ "one.rs", "total" }).?);
    try t.expectEqualDeep(
        Options{ .path = "Read for Parser", .member = "demo", .json = true },
        Options.parse(&.{ "-p", "demo", "Read for Parser", "--json" }).?,
    );
    for ([_][]const S{
        &.{},                          &.{ "f", "g" },               &.{ "f", "-p" },
        &.{ "f", "--json", "--json" }, &.{ "f", "a.rs", "-p", "x" },
    }) |args| {
        try t.expect(Options.parse(args) == null);
    }
}

const Golden = struct { path: S, expected: S, status: u8 = 0, json: bool = false, source_only: bool = false };

fn packageGoldens(edition: S, lib: S, parser: S, cases: []const Golden) !void {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.createDirPath(t.io, "src");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "Cargo.toml",
        .data = try fmt.allocPrint(a, "[package]\nname='demo'\nversion='1.0.0'\nedition='{s}'\n", .{edition}),
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/lib.rs", .data = lib });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/parser.rs", .data = parser });
    for (cases) |case| {
        var out: W.Allocating = .init(a);
        var err: W.Allocating = .init(a);
        errdefer std.debug.print("{s}{s}", .{ out.written(), err.written() });
        try t.expectEqual(
            case.status,
            try execute(
                a,
                t.io,
                .{ .dir = root, .path = case.path, .member = "demo", .json = case.json },
                &out.writer,
                &err.writer,
            ),
        );
        if (case.source_only) {
            var lines = mem.splitScalar(u8, out.written(), '\n');
            _ = lines.next();
            try t.expectEqualStrings(case.expected, lines.next() orelse "");
        } else try t.expectEqualStrings(if (case.status == 0) case.expected else "", out.written());
        try t.expectEqualStrings(if (case.status == 0) "" else case.expected, err.written());
    }
}

test "rust.sig 2024 distinguishes trait declarations and implementations and names elisions" {
    const method =
        \\src/parser.rs:3
        \\blaze  fn read(&self) -> u32 // effects: {}
        \\rust   fn read<'a>(self: &'a Parser) -> u32
        \\
    ;
    try packageGoldens("2024",
        \\mod parser;
        \\#[lang="sized"] pub trait Sized {}
        \\pub trait Mark {}
        \\pub fn keep<T>(x: &T) -> &T where T: Mark { x }
        \\fn unrelated() -> u8 { false }
        \\fn again() {}
        \\fn forever() { loop {} }
    ,
        \\pub struct Parser;
        \\pub trait Read { fn read(&self) -> u32; }
        \\impl Read for Parser { fn read(&self) -> u32 { 1 } }
        \\fn again() {}
    , &.{
        .{ .path = "keep", .expected =
        \\src/lib.rs:4
        \\blaze  pub fn keep<T>(x: &T) -> &T where T: Mark // effects: {}
        \\rust   pub fn keep<'a, T>(x: &'a T) -> &'a T where T: Mark, T: Sized
        \\
        },
        .{ .path = "parser::Read::read", .expected =
        \\src/parser.rs:2
        \\blaze  fn read(&self) -> u32 // effects: {?}
        \\rust   fn read<'a>(self: &'a Self) -> u32
        \\
        },
        .{ .path = "<Parser as Read>::read", .expected = method },
        .{ .path = "Read for Parser", .expected = method },
        .{ .path = "forever", .expected =
        \\src/lib.rs:7
        \\blaze  fn forever() // effects: {diverge, unbounded}
        \\rust   fn forever()
        \\
        },
        .{ .path = "again", .expected =
        \\src/lib.rs:6
        \\blaze  fn again() // effects: {}
        \\rust   fn again()
        \\src/parser.rs:4
        \\blaze  fn again() // effects: {}
        \\rust   fn again()
        \\
        },
        .{ .path = "missing", .expected = "unknown item 'missing'\n", .status = 1 },
    });
}

const ownership_traits =
    "#[lang=\"sized\"] trait Sized {} #[lang=\"copy\"] trait Copy {} #[lang=\"drop\"] trait Drop {} ";

test "rust.sig 2026 keeps parameters by value and shows inferred effects" {
    try packageGoldens("blaze-2026.11", ownership_traits ++ "mod parser;",
        \\struct Token;
        \\fn pass(x: Token) -> Token { x }
    , &.{.{ .path = "pass", .expected =
        \\src/parser.rs:2
        \\blaze  fn pass(x: Token) -> Token / {}
        \\rust   fn pass(x: Token) -> Token
        \\
    }});
}

test "rust.sig shows a call of what was handed in" {
    try packageGoldens(
        "blaze-2027",
        ownership_traits ++ "#[lang=\"legacy_receiver\"] trait Receive {} impl<T:?Sized> Receive for &T {} mod parser;",
        \\trait Say { fn say(self) -> u8; }
        \\type Held(run: pure fn() -> u8, any: extern "C" fn() -> u8)
        \\fn tell(x: &dyn Say) -> u8 { x.say() }
        \\fn any(x: &Held) -> u8 { (x.any)() }
        \\fn pure_one(x: &Held) -> u8 { (x.run)() }
    ,
        &.{
            .{ .path = "tell", .source_only = true, .expected = "blaze  fn tell(x: &dyn Say) -> u8 / {given}" },
            .{ .path = "any", .source_only = true, .expected = "blaze  fn any(x: &Held) -> u8 / {given}" },
            .{ .path = "pure_one", .source_only = true, .expected = "blaze  fn pure_one(x: &Held) -> u8 / {}" },
        },
    );
}

test "rust.sig 2027 qualifies a type found in a sibling module" {
    try packageGoldens(
        "blaze-2027",
        ownership_traits ++ "mod parser; fn consume(move x: Token) {}",
        "pub type Token()",
        &.{.{ .path = "consume", .expected =
        \\src/lib.rs:1
        \\blaze  fn consume(move x: crate::parser::Token) / {}
        \\rust   pub fn consume(x: crate::parser::Token)
        \\
        }},
    );
}

test "rust.sig shows the binding that ends at the brace and omits a transferred value" {
    try packageGoldens("blaze-2027", ownership_traits ++ "mod parser;",
        \\type Token()
        \\type Outcome<T,E> { #[lang="Ok"] Yes(T) | #[lang="Err"] No(E) }
        \\#[lang="end"] trait Finish {
        \\    #[lang="end_error"] type Error;
        \\    #[lang="end_fn"] fn finish(move self) -> Outcome<(),Self::Error>;
        \\    #[lang="abandon"] fn leave(move self);
        \\}
        \\impl Finish for Token {
        \\    type Error = !;
        \\    fn finish(move self) -> Outcome<(),!> { Outcome::Yes(()) }
        \\    fn leave(move self) {}
        \\}
        \\fn consume(move x: Token) {}
        \\fn pass(move x: Token) -> Token { x }
    , &.{
        .{
            .path = "consume",
            .source_only = true,
            .expected = "blaze  fn consume(move x: Token) / {end x: Token -> !}",
        },
        .{ .path = "pass", .source_only = true, .expected = "blaze  fn pass(move x: Token) -> Token / {}" },
    });
}

test "rust.sig shows the errors that a body says in place of the hole" {
    try packageGoldens(
        "blaze-2026.11",
        ownership_traits ++
            "#[lang=\"error_union\"] struct ErrorUnion<M>(M); #[lang=\"error_union_from\"] trait Fits<T> { type Path; } #[lang=\"error_union_widen\"] fn widen<X, Y: Fits<X>>(x: X) -> Y { loop {} } enum Result<T, E> { #[lang=\"Ok\"] Ok(T), #[lang=\"Err\"] Err(E) } mod parser;",
        \\use super::Result; use super::Result::*;
        \\pub struct Low; pub struct High;
        \\pub fn one(n: bool) -> Result<u8, _> { if n { Err(High) } else { Ok(1) } }
        \\pub fn two(n: bool) -> Result<u8, _> { if n { return Err(High) } Err(Low) }
        \\fn none() -> Result<u8, _> { Ok(1) }
    ,
        &.{
            .{ .path = "one", .expected =
            \\src/parser.rs:3
            \\blaze  fn one(n: bool) -> Result<u8, High> / {}
            \\rust   pub fn one(n: bool) -> Result<u8, High>
            \\
            },
            .{ .path = "two", .expected =
            \\src/parser.rs:4
            \\blaze  fn two(n: bool) -> Result<u8, Low | High> / {diverge, unbounded}
            \\rust   pub fn two(n: bool) -> Result<u8, ErrorUnion<(Low, High)>>
            \\
            },
            .{ .path = "none", .expected =
            \\src/parser.rs:5
            \\blaze  fn none() -> Result<u8, !> / {}
            \\rust   fn none() -> Result<u8, !>
            \\
            },
        },
    );
}

test "rust.sig 2027 shows what a function promises after its types" {
    // The fixture has no function for the panic of a condition that is not proved, so the effects are unknown,
    // as those of a method without a body are.
    try packageGoldens("blaze-2027", ownership_traits ++ "mod parser;",
        \\type Outcome<T,E> { #[lang="Ok"] Yes(T) | #[lang="Err"] No(E) }
        \\type High()
        \\fn low(x: u8) -> u8 ! _ never alloc, block requires x > 1 ensures result < 9 { if x == 3 { fail High() } x & 7 }
        \\trait Get { fn get(self) ! High may panic; }
    , &.{
        .{
            .path = "low",
            .source_only = true,
            .expected = "blaze  fn low(x: u8) -> u8 ! High / {?} never alloc, block requires x > 1 ensures result < 9",
        },
        .{ .path = "Get::get", .source_only = true, .expected = "blaze  fn get(self) ! High / {?} may panic" },
    });
}

test "rust.sig 2027 stops at each type and keeps defaults and tags" {
    try packageGoldens("blaze-2027", ownership_traits ++ "mod parser;",
        \\type Token()
        \\type Size(n: u8 = 1)
        \\#[repr(u8)] type State { Start | End = 4 }
        \\type Never {}
        \\fn after() {}
    , &.{
        .{ .path = "Token", .source_only = true, .expected = "blaze  type Token()" },
        .{ .path = "Size", .source_only = true, .expected = "blaze  type Size(n: u8 = 1)" },
        .{ .path = "State", .source_only = true, .expected = "blaze  type State { Start | End = 4 }" },
        .{ .path = "Never", .source_only = true, .expected = "blaze  type Never {}" },
    });
}

test "rust.sig 2027 expands modes and follows a borrow into a field" {
    try packageGoldens("blaze-2027", "mod parser;",
        \\pub type Parser(text: &str)
        \\impl Parser {
        \\    pub fn word(mut self) -> &str from self.text { self.text }
        \\}
        \\fn total(items: [u32], mut n: u32, move x: u32) -> u32 { x }
        \\sealed type Buffer(len: u32)
        \\fn double(x: u32) -> u32 { x + x }
        \\fn next(x: u32) -> u32 { x % 8 + 1 }
    , &.{
        .{ .path = "Buffer", .expected =
        \\src/parser.rs:6
        \\blaze  sealed type Buffer(len: u32)
        \\rust   pub struct Buffer { len: u32 } // crate::parser::Buffer
        \\layout size 4, align 4
        \\
        },
        .{ .path = "parser::Parser::word", .expected =
        \\src/parser.rs:3
        \\blaze  fn word(mut self) -> &str from self.text / {}
        \\rust   pub fn word<'a, 'b>(self: &'b mut Parser<'a>) -> &'a str
        \\
        },
        .{ .path = "Parser", .expected =
        \\src/parser.rs:1
        \\blaze  type Parser(text: &str)
        \\rust   pub struct Parser<'a> { pub text: &'a str } // crate::parser::Parser
        \\layout size 16, align 8
        \\variance 'a covariant
        \\
        },
        .{ .path = "Parser", .json = true, .expected =
        \\{"items":[{"file":"src/parser.rs","line":1,"source":"type Parser(text: &str)","rust":"pub struct Parser<'a> { pub text: &'a str } // crate::parser::Parser","effects":null,"layout":"size 16, align 8","variance":"'a covariant","traits":null}]}
        \\
        },
        .{ .path = "total", .expected =
        \\src/parser.rs:5
        \\blaze  fn total(items: [u32], mut n: u32, move x: u32) -> u32 / {}
        \\rust   pub fn total<'a, 'b>(items: &'a [u32], n: &'b mut u32, x: u32) -> u32 // crate::parser::total
        \\
        },
        // A sum that may not fit stops the program. One that is proved to fit has no effect.
        .{ .path = "double", .expected =
        \\src/parser.rs:7
        \\blaze  fn double(x: u32) -> u32 / {panic}
        \\rust   pub fn double(x: u32) -> u32 // crate::parser::double
        \\
        },
        .{ .path = "next", .expected =
        \\src/parser.rs:8
        \\blaze  fn next(x: u32) -> u32 / {}
        \\rust   pub fn next(x: u32) -> u32 // crate::parser::next
        \\
        },
    });
}

test "rust.sig names anonymous type and const arguments and identifies the declared bound" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "Cargo.toml",
        .data = "[package]\nname='demo'\nversion='1.0.0'\nedition='blaze-2027'\n",
    });
    try tmp.dir.createDirPath(t.io, "src");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/lib.rs", .data =
        \\#[lang="sized"] trait Sized {}
        \\trait Mark {}
        \\type Batch<T: Mark, const N: usize>([T; N])
        \\fn inspect(x: &Batch<_, _>) {}
    });
    var out: W.Allocating = .init(a);
    var err: W.Allocating = .init(a);
    errdefer std.debug.print("{s}{s}", .{ out.written(), err.written() });
    try t.expectEqual(0, try execute(a, t.io, .{ .dir = root, .path = "inspect" }, &out.writer, &err.writer));
    for ([_]S{
        "__Arg0, const __Arg1: usize",
        "Batch<__Arg0, __Arg1>",
        "__Arg0: Mark /* implied by demo::Batch */",
    }) |part|
        try t.expect(mem.find(u8, out.written(), part) != null);
}

test "rust.sig leaves out implicit size bounds on traits and aliases" {
    try packageGoldens("blaze-2027",
        \\#[lang="pointee_sized"] trait PointeeSized {}
        \\#[lang="meta_sized"] trait MetaSized: PointeeSized {}
        \\#[lang="sized"] trait Sized: MetaSized {}
        \\trait Plain { type Item; }
        \\trait Above: Plain {}
        \\fn each<I: Plain>(x: &I::Item) {}
        \\fn wide<I: Plain + ?Sized>(x: &I::Item) {}
        \\trait Empty = ;
        \\trait Bare: Empty {}
        \\auto trait Au {}
        \\trait Al = Au;
        \\trait Via: Al { fn read(self); }
        \\trait Named = MetaSized;
        \\trait Explicit: Named {}
        \\trait Bound = where Self: MetaSized;
        \\trait ViaWhere: Bound {}
    , "", &.{
        .{ .path = "Plain", .expected =
        \\src/lib.rs:4
        \\rust   pub trait Plain
        \\
        },
        .{ .path = "Above", .expected =
        \\src/lib.rs:5
        \\rust   pub trait Above where Self: Plain
        \\
        },
        .{ .path = "each", .expected =
        \\src/lib.rs:6
        \\blaze  fn each<I: Plain>(x: &I::Item) / {}
        \\rust   pub fn each<'a, I>(x: &'a <I as Plain>::Item) where I: Plain, I: Sized
        \\
        },
        .{ .path = "wide", .expected =
        \\src/lib.rs:7
        \\blaze  fn wide<I: Plain + ?Sized>(x: &I::Item) / {}
        \\rust   pub fn wide<'a, I>(x: &'a <I as Plain>::Item) where I: Plain, I: MetaSized
        \\
        },
        .{ .path = "Bare", .expected =
        \\src/lib.rs:9
        \\rust   pub trait Bare where Self: Empty
        \\
        },
        .{ .path = "Via", .expected =
        \\src/lib.rs:12
        \\rust   pub trait Via where Self: Al, Self: Au /* implied by demo::Al */
        \\
        },
        .{ .path = "Via::read", .expected =
        \\src/lib.rs:12
        \\blaze  fn read(self) / {?}
        \\rust   fn read<'a>(self: &'a Self) where Self: Al, Self: Au /* implied by demo::Al */
        \\
        },
        .{ .path = "Explicit", .expected =
        \\src/lib.rs:14
        \\rust   pub trait Explicit where Self: Named, Self: MetaSized /* implied by demo::Named */
        \\
        },
        .{ .path = "ViaWhere", .expected =
        \\src/lib.rs:16
        \\rust   pub trait ViaWhere where Self: Bound, Self: MetaSized /* implied by demo::Bound */
        \\
        },
    });
}

test "rust.sig marks specialization on the written callback but leaves pointers alone" {
    try packageGoldens("blaze-2027",
        \\#[lang="sized"] trait Sized {}
        \\#[lang="fn_once"] #[rustc_paren_sugar] trait FnOnce<A>{#[lang="fn_once_output"] type Output;}
        \\#[lang="fn_mut"] #[rustc_paren_sugar] trait FnMut<A>:FnOnce<A>{}
        \\#[lang="fn"] #[rustc_paren_sugar] trait Fn<A>:FnMut<A>{}
        \\fn observe(f: fn(&u32) -> u32) {}
        \\fn pointer(f: &fn(&u32) -> u32) {}
    , "", &.{
        .{
            .path = "observe",
            .source_only = true,
            .expected = "blaze  fn observe(f: fn(&u32) -> u32) / {} // compiled per callback",
        },
        .{ .path = "pointer", .source_only = true, .expected = "blaze  fn pointer(f: &fn(&u32) -> u32) / {}" },
    });
}

test "rust.sig selects a workspace binary alongside its library and reads a standalone file" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "Cargo.toml", .data = "[workspace]\nmembers=['first','second']\n" });
    inline for (.{ "first", "second" }) |member| {
        try tmp.dir.createDirPath(t.io, member ++ "/src");
        try tmp.dir.writeFile(t.io, .{
            .sub_path = member ++ "/Cargo.toml",
            .data = "[package]\nname='" ++ member ++ "'\nversion='1.0.0'\nedition='2024'\n",
        });
        try tmp.dir.writeFile(t.io, .{ .sub_path = member ++ "/src/lib.rs", .data = "pub fn library() {}" });
        try tmp.dir.writeFile(t.io, .{ .sub_path = member ++ "/src/main.rs", .data = "fn main() {}" });
    }
    var out: W.Allocating = .init(a);
    var err: W.Allocating = .init(a);
    errdefer std.debug.print("{s}{s}", .{ out.written(), err.written() });
    try t.expectEqual(
        0,
        try execute(a, t.io, .{ .dir = root, .member = "second", .path = "main" }, &out.writer, &err.writer),
    );
    try t.expectEqualStrings(
        "second/src/main.rs:1\nblaze  fn main() // effects: {}\nrust   fn main()\n",
        out.written(),
    );
    out.clearRetainingCapacity();
    const single = try std.fs.path.join(a, &.{ root, "first", "src", "main.rs" });
    try t.expectEqual(0, try run(a, t.io, &.{ "main", single }, &out.writer, &err.writer));
    try t.expectEqualStrings("main.rs:1\nblaze  fn main() // effects: {}\nrust   fn main()\n", out.written());
    try t.expectEqualStrings("", err.written());
}

test "rust.sig 2027 explains written, blanket and field impls and asks for the same rhs" {
    try packageGoldens("blaze-2027",
        \\#![no_core]
        \\#[lang="sized"] trait Sized {}
        \\#[blaze::given(format)] trait Show {}
        \\#[blaze::given(compare)] trait Compare<R> {}
        \\#[blaze::given(hash_fields)] trait Key {}
        \\#[blaze::no(Show)]
        \\pub type Secret(u8)
        \\impl Show for Secret {}
        \\impl Compare<Secret> for Secret {}
        \\impl<T: Show> Key for T {}
        \\#[blaze::given(marker)] trait Label {}
        \\impl Label for u8 {}
    , "", &.{
        .{ .path = "Secret", .expected =
        \\src/lib.rs:7
        \\blaze  type Secret(u8)
        \\rust   pub struct Secret(pub u8);
        \\layout size 1, align 1
        \\traits Show (impl), Compare (impl), Key (impl), Label (fields), no(Show)
        \\
        },
    });
}

test "rust.sig 2021 keeps the Rust declaration" {
    try packageGoldens("2021",
        \\#![no_core]
        \\#[blaze::given(format)] trait Show {}
        \\pub struct Secret(u8);
        \\impl Show for Secret {}
    , "", &.{
        .{ .path = "Secret", .expected =
        \\src/lib.rs:3
        \\rust   pub struct Secret(u8);
        \\layout size 1, align 1
        \\
        },
    });
}
