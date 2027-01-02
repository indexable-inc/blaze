const std = @import("std");
const rust = @import("../mod.zig");
const ty = @import("../types/ty.zig");
const typed = @import("../body/typed.zig");
const Edition = @import("../ids.zig").Edition;
const ArrayList = std.ArrayList;
const debug = std.debug;
const heap = std.heap;
const mem = std.mem;
const testing = std.testing;

const accepted_label = "accepted";

/// The faults of the names and items of the last source, for the row that fails.
threadlocal var said: ArrayList(u8) = .empty;

fn say(comptime fmt: []const u8, args: anytype) void {
    said.print(heap.page_allocator, fmt, args) catch @panic("OOM");
}

/// A table whose rows all run. `before` and `after` go around each source.
pub const Table = struct {
    rows: @import("programs.zig").Rows = .{},
    in: In = .{},
    before: []const u8 = "",
    after: []const u8 = "",

    /// `want` is the code or null, whether any code is there, or the error.
    pub fn row(t: *Table, source: []const u8, want: anytype) void {
        const text = mem.concat(testing.allocator, u8, &.{ t.before, source, t.after }) catch @panic("OOM");
        defer testing.allocator.free(text);
        t.judge(source, text, want);
    }

    fn judge(t: *Table, label: []const u8, text: []const u8, want: anytype) void {
        const Want = @TypeOf(want);
        const got: anyerror!?typed.Code = if (run(.body, t.in, text)) |out| out.code else |err| err;
        const name = if (got) |code| if (code) |c| @tagName(c) else accepted_label else |err| @errorName(err);
        if (Want == bool) {
            if (if (got) |code| (code != null) != want else |_| true) {
                t.rows.wrong(label, if (want) "refused" else accepted_label, name, said.items);
            }
        } else if (@typeInfo(Want) == .error_set) {
            if (if (got) |_| true else |err| err != want) t.rows.wrong(label, @errorName(want), name, said.items);
        } else {
            const code: ?typed.Code = want;
            if (if (got) |g| g != code else |_| true) {
                t.rows.wrong(label, if (code) |c| @tagName(c) else accepted_label, name, said.items);
            }
        }
    }

    /// The reason that the items are refused for.
    fn items(t: *Table, source: []const u8, want: ?[]const u8) void {
        const text = mem.concat(testing.allocator, u8, &.{ t.before, source, t.after }) catch @panic("OOM");
        defer testing.allocator.free(text);
        const got = if (run(.coherence, t.in, text)) |reason| reason orelse accepted_label else |err| @errorName(err);
        if (!mem.eql(u8, got, want orelse accepted_label)) {
            t.rows.wrong(source, want orelse accepted_label, got, said.items);
        }
    }

    pub fn end(t: *Table) !void {
        return t.rows.end();
    }
};

/// Outside a table, a source that cannot be judged says why.
fn told(out: anytype) @TypeOf(out) {
    if (out) |_| {} else |_| debug.print("{s}\n", .{said.items});
    return out;
}

pub fn check(source: []const u8) !?typed.Code {
    return (try told(run(.body, .{}, source))).code;
}

test "rust.body signature privacy follows the user of a function value" {
    const source =
        \\#[lang="sized"] trait Sized {}
        \\fn takes<T>(_: T) {}
        \\mod outer {
        \\    pub struct Shell<T>(T);
        \\    mod inner {
        \\        pub(super) struct Hidden;
        \\        pub(crate) fn accept(_: super::Shell<Hidden>) {}
        \\        pub(crate) fn give() -> (u8, Hidden) { (0, Hidden) }
        \\        pub(crate) fn pointer(_: fn(&Hidden)) {}
        \\        pub(crate) fn visible(_: u8) {}
        \\    }
        \\    pub(crate) use inner::{accept, give, pointer, visible};
        \\}
    ;
    var table: Table = .{ .before = "fn caller() { ", .after = " } " ++ source };
    table.row("takes(outer::accept);", typed.Code.private_type);
    table.row("let _ = outer::give;", typed.Code.private_type);
    table.row("outer::give();", typed.Code.private_type);
    table.row("takes(outer::pointer);", typed.Code.private_type);
    table.row("takes(outer::visible);", null);
    table.row("", null);
    try table.end();
}

test "rust.body signature privacy checks methods and aliases without revealing fields" {
    const dep =
        \\struct Hidden;
        \\pub type Alias = Hidden;
        \\pub struct Visible(Hidden);
        \\pub struct Construct(pub Hidden);
        \\pub fn make() -> Visible { Visible(Hidden) }
        \\pub fn reveal() -> Alias { Hidden }
        \\impl Visible { pub fn secret(&self) -> Hidden { Hidden } }
    ;
    var table: Table = .{ .in = .{ .dep = dep }, .before = "fn caller() { ", .after = " }" };
    table.row("let _ = dep::Visible::secret;", typed.Code.private_type);
    table.row("dep::make().secret();", typed.Code.private_type);
    table.row("let _ = dep::reveal;", typed.Code.private_type);
    table.row("let _ = dep::Construct;", typed.Code.private_type);
    table.row("let _ = dep::make;", null);
    table.row("dep::make();", null);
    try table.end();
    try testing.expectEqual(
        null,
        try check("fn inside(){ let _ = child::f; } mod child { pub(super) struct Hidden; pub fn f(_: Hidden) {} }"),
    );
}

/// Checks the first item of a crate that uses the crate `dep`.
pub fn across(dep: []const u8, source: []const u8) !?typed.Code {
    return (try told(run(.body, .{ .dep = dep }, source))).code;
}

pub fn acrossIn(edition: Edition, dep: []const u8, source: []const u8) !?typed.Code {
    return (try told(run(.body, .{ .dep = dep, .older = edition, .edition = edition }, source))).code;
}

/// The same where `dep` is a library as `alloc` is: a crate has it once it names it.
pub fn beside(dep: []const u8, source: []const u8) !?typed.Code {
    return (try told(run(.body, .{ .dep = dep, .library = true }, source))).code;
}

/// Checks the first item of the crate `dep`, which `source` uses.
pub fn within(dep: []const u8, source: []const u8) !?typed.Code {
    return (try told(run(.body, .{ .dep = dep, .upstream = true }, source))).code;
}

pub fn checkIn(edition: Edition, source: []const u8) !?typed.Code {
    return (try told(run(.body, .{ .edition = edition }, source))).code;
}

/// How many predicates about outliving the body leaves to `flow`, which must not accept a `broken` body that owes any.
pub fn owes(source: []const u8, broken: bool) !usize {
    const out = try told(run(.body, .{}, source));
    if (out.code != null) return error.Refused;
    if (broken and out.outlives != 0) try testing.expect(!(accepts(source) catch |err| switch (err) {
        // Flow cannot name a hidden type that borrows yet, so it refuses the body, as it does
        // for a debt that it did not come across.
        error.GapOpaqueMemberConstraint, error.GapOutlives => false,
        else => return err,
    }));
    return out.outlives;
}

/// Whether checking and `flow` together accept the first body. An error is a named gap.
pub fn accepts(source: []const u8) !bool {
    return (try told(run(.flow, .{}, source))).accepted;
}

pub fn acceptsIn(edition: Edition, source: []const u8) !bool {
    return (try told(run(.flow, .{ .edition = edition }, source))).accepted;
}

/// The same for a crate of the 2024 edition and `dep`, of an older one.
pub fn acceptsFrom(dep: []const u8, source: []const u8) !bool {
    return (try told(run(.flow, .{ .dep = dep, .older = .rust2021 }, source))).accepted;
}

/// How many goals the body leaves to `flow` because their proof ignored a lifetime.
pub fn goals(source: []const u8) !usize {
    const out = try told(run(.body, .{}, source));
    return if (out.code == null) out.goals else error.Refused;
}

/// How many types with aliases the body normalizes that no cache has.
fn normalizations(source: []const u8) !usize {
    const out = try told(run(.body, .{}, source));
    return if (out.code == null) out.normalized else error.Refused;
}

/// The reason the first item is refused by its own checks, not its body's.
pub fn items(source: []const u8) !?[]const u8 {
    return told(run(.coherence, .{}, source));
}

pub fn itemsIn(edition: Edition, source: []const u8) !?[]const u8 {
    return told(run(.coherence, .{ .edition = edition }, source));
}

/// The same for a crate that is to run.
pub fn itemsOfProgram(dep: []const u8, source: []const u8) !?[]const u8 {
    return told(run(.coherence, .{ .dep = dep, .program = true }, source));
}

/// The same with a crate that `source` depends on.
pub fn itemsFrom(dep: []const u8, source: []const u8) !?[]const u8 {
    return told(run(.coherence, .{ .dep = dep }, source));
}

const In = struct {
    sampled_bound: bool = false,
    trait_failure: ?[]const u8 = null,
    proven_law: bool = false,
    expected_failure: ?[]const u8 = null,
    standard: bool = false,
    dep: []const u8 = "",
    older: Edition = .rust2024,
    edition: Edition = .rust2024,
    upstream: bool = false,
    library: bool = false,
    program: bool = false,
    implied_by: ?[]const u8 = null,
};

pub fn withStd(comptime macros: []const u8, source: []const u8) !?typed.Code {
    const lib = "pub mod pre { pub mod rust_2024 {} } #[prelude_import] use crate::pre::rust_2024::*; " ++ macros;
    return (try told(run(
        .body,
        .{ .edition = .blaze2027, .library = true, .standard = true, .dep = lib },
        source,
    ))).code;
}

/// How often the body's goals were tried until all were decided, and how many proofs they and what they rest on took.
pub fn tries(source: []const u8) !struct { goals: usize, proofs: usize } {
    const out = try told(run(.body, .{}, source));
    return if (out.code == null) .{ .goals = out.tries, .proofs = out.proofs } else error.Refused;
}

/// The most goals that the last check of a crate's items had open at once.
threadlocal var deepest: usize = 0;

fn run(
    comptime what: enum { body, flow, coherence },
    in: In,
    source: []const u8,
) !(if (what == .coherence)
    ?[]const u8
else
    struct {
        code: ?typed.Code,
        outlives: usize,
        goals: usize,
        tries: usize,
        proofs: usize,
        accepted: bool,
        normalized: usize,
    }) {
    said.clearRetainingCapacity();
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(@import("../symbols.zig").Symbols);
    try symbols.init(a);
    const ts: ty.Types = .{ .global = try a.create(ty.Global), .local = try a.create(ty.Types.Local) };
    try ts.global.init(a);
    try ts.local.?.init(a);
    const Input = struct {
        threadlocal var texts: [2][]const u8 = undefined;

        fn read(_: mem.Allocator, file: []const u8) anyerror![]const u8 {
            return texts[@intFromBool(mem.eql(u8, file, "ui.rs"))];
        }
    };
    Input.texts = .{ in.dep, source };
    const lib = try rust.names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = if (in.standard) "std" else "dep",
        .file = "dep.rs",
        .read = Input.read,
        .edition = in.older,
    });
    try testing.expectEqual(0, lib.faults().len);
    const names = try rust.names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(1),
        .name = "sample",
        .file = "ui.rs",
        .read = Input.read,
        .edition = in.edition,
        .program = in.program,
        .deps = if (in.library) &.{} else &.{.{ .name = "dep", .crate = &lib }},
        .libraries = if (in.library) &.{&lib} else &.{},
    });
    for (names.faults()) |f| say("name fault: {t} {s}; ", .{ f.code, f.text });
    if (names.faults().len != 0) return error.NameFault;
    var db = try rust.items.Database(rust.names.Crate).init(
        a,
        symbols,
        ts.global,
        &.{ &lib, &names },
        &.{ lib.rows.len, names.rows.len },
        1,
        &rust.mono.above,
    );
    var q = db.worker(a, 0);
    const home = if (in.upstream) &lib else &names;
    q.current = home.options.id;
    defer for (q.faults.items) |f| say("item fault: {s}; ", .{q.text(f.reason)});
    q.buildIndex() catch |err| {
        if (err != error.Reported) return err;
        // A dependency's impl without a type reaches the body, which decides whether it matters.
        for (db.index.unplaced.items) |d| if (d.crate == @backingInt(home.options.id)) return err;
    };
    if (in.trait_failure) |call| {
        for (home.children(home.table.root)) |d| {
            if (q.kind(d) != .impl) continue;
            const results = try @import("../flow/contracts.zig").obligations(a, a, ts, &q, d);
            try testing.expectEqual(1, results.len);
            try testing.expectEqualStrings(call, results[0].finding.call);
            break;
        } else return error.MissingItem;
    }
    if (what == .coherence) {
        q.deepest = 0;
        defer deepest = q.deepest;
        for (db.definitions) |d| {
            inline for (rust.check.rules) |pass| pass(&q, d) catch |err| switch (err) {
                error.Reported => return heap.page_allocator.dupe(
                    u8,
                    q.text(q.faults.items[q.faults.items.len - 1].reason),
                ) catch unreachable,
                else => return err,
            };
        }
        return null;
    }
    // The first item with a body that is not a macro, or the first such method or constant of an impl or trait.
    const owner = found: for (home.children(home.table.root)) |d| {
        if (q.kind(d) == .macro) continue;
        if (q.kind(d) != .impl and q.kind(d) != .trait) break d;
        for (home.children(d)) |m| switch (q.kind(m)) {
            .assoc_fn, .assoc_const => |kind| if (rust.check.hasBody(home, m, kind)) break :found m,
            else => {},
        };
    } else return error.MissingItem;

    var answers: rust.types.solve.Cache = .{};
    const checked = try rust.body.stored.run(a, ts, &q, owner, &answers);
    const body = checked.h;
    const out = checked.t;
    if (in.sampled_bound) {
        const answer = try rust.flow.contracts.ask(&q, owner);
        try testing.expectEqual(1, answer.findings.len);
        const f = answer.findings[0];
        try testing.expectEqual(.tested, f.state());
        try testing.expectEqual(256, f.tried);
        try testing.expect(!answer.proved(0));
        try testing.expectEqual(0, answer.bounds.len);
    }
    if (in.proven_law) {
        const findings = (try rust.flow.contracts.ask(&q, owner)).findings;
        try testing.expectEqual(1, findings.len);
        try testing.expect(findings[0].law and findings[0].evidence().?.permitsRewrite());
    }
    if (in.expected_failure) |call| {
        const findings = (try rust.flow.contracts.ask(&q, owner)).findings;
        try testing.expectEqual(1, findings.len);
        try testing.expectEqualStrings(call, findings[0].call);
    }
    if (in.implied_by) |name| {
        try testing.expect(out.faults.len != 0);
        const source_def = out.faults[0].implied_by;
        try testing.expect(source_def != rust.ids.Def.none);
        try testing.expectEqualStrings(name, q.text(q.name(source_def)));
    }
    // An answer that another body left in the cache owes what it owed there.
    if (what == .flow) {
        try testing.expectEqualDeep(out.outlives, (try rust.body.checkCached(a, ts, &q, &body, &answers)).outlives);
    }
    // Each definition of a closure has its answer in the body.
    if (out.faults.len == 0) {
        for (db.definitions) |d| if (d.crate == @backingInt(home.options.id) and q.kind(d) == .closure) try q.answer(d);
    }
    const accepted = out.faults.len == 0 and what == .flow and blk: {
        const tys = ts.items(ts.get((try q.signature(body.owner)).sig).sig.tys);
        const output = try rust.types.fold.erase(ts, tys[tys.len - 1].term());
        var cache: rust.flow.Cache = .{};
        const result = try rust.flow.runWithItems(a, ts, &q, &cache, &body, &out, output, in.edition, true);
        break :blk result == .body;
    };
    var outlives: usize = 0;
    var goals_owed: usize = 0;
    for (out.outlives) |o| switch (o.need) {
        .predicate, .header => outlives += 1,
        .goal => goals_owed += 1,
        .result => {},
    };
    return .{
        .accepted = accepted,
        .code = if (out.faults.len == 0) null else out.faults[0].code,
        .outlives = outlives,
        .goals = goals_owed,
        .tries = answers.settled.load(.monotonic),
        .proofs = answers.proofs.load(.monotonic),
        .normalized = answers.normalizations.load(.monotonic),
    };
}

test "rust.types.solve an auto trait holds for a type that holds thousands of others" {
    const a = testing.allocator;
    var fields: ArrayList(u8) = .empty;
    defer fields.deinit(a);
    for (0..10_000) |i| try fields.print(a, "N<{d}>,", .{i});
    const source = try mem.concat(a, u8, &.{
        "#[lang=\"sized\"] trait Sized{} fn f(){n::<S>()} fn n<T:U>(){} auto trait U{} struct N<const I:usize>; struct S(",
        fields.items,
        ");",
    });
    defer a.free(source);
    try testing.expectEqual(null, try check(source));
    try testing.expectEqual(.endless_goal, try check(
        "#[lang=\"sized\"] trait Sized{} fn f(){n::<S<u8>>()} fn n<T:U>(){} auto trait U{} struct S<T:'static>(&'static S<(T,u8)>,&'static S<(T,u16)>,T);",
    ));
}

test "rust.types.solve overlap depends on whether downstream impls are possible" {
    const decl = " #[lang=\"sized\"] trait S{} trait A{} trait B{} struct V<T>(T); impl<T:A>B for T{} ";
    var table: Table = .{ .before = decl };
    table.items("impl<T>B for V<T>{}", null);
    table.items("impl A for V<u8>{} impl B for V<u8>{}", "E0119");
    try table.end();
}

test "rust.types.solve the orphan rule reads the value of a projection" {
    const dep =
        "#[lang=\"sized\"] pub trait S{} pub trait Tr<T:?S>{} pub trait P{type X;} impl P for u8{type X=u8;} pub struct V<T>(T); impl<T> P for V<T>{type X=T;} pub trait R<Z>{type W;}";
    const decl =
        "use dep::*; pub struct L; pub struct A; pub struct N<T>(T); pub struct U<T>(T); pub trait Q{type Y;} " ++
        "impl P for L{type X=A;} impl Q for L{type Y=u16;} impl<T> Q for N<T>{type Y=A;} impl<T> Q for U<T>{type Y=N<T>;} impl<T:P> P for N<T>{type X=N<T::X>;} " ++
        "impl<T> Q for &T{type Y=A;} impl<T> Q for V<T>{type Y=A;} impl Q for A{type Y=L;} impl<T,Z> R<Z> for N<T>{type W=A;} ";
    const Row = struct { []const u8, ?[]const u8 };
    var failed: usize = 0;
    for ([_]Row{
        .{ "impl Tr<u8> for <L as P>::X{}", null },
        .{ "type Of<T>=<T as P>::X; impl<D> Tr<D> for Of<L> where L:P,u8:P,<u8 as P>::X:P{}", null },
        .{ "impl<T:P> Tr<N<T>> for <N<T> as P>::X{}", null },
        .{ "impl<T> Tr<T> for <U<T> as Q>::Y{}", null },
        .{ "impl Tr<u8> for &<L as P>::X{}", null },
        .{ "impl Tr<u8> for <L as Q>::Y{}", "E0117" },
        .{ "impl Tr<u8> for <u8 as P>::X{}", "E0117" },
        .{ "impl Tr<u8> for (<L as P>::X,){}", "E0117" },
        .{ "impl<T> Tr<T> for <L as Q>::Y{}", "E0210" },
        .{ "impl Tr<u8> for <<L as P>::X as Q>::Y{}", null },
        // Another crate may write the impl that would give the value: `impl Q for &Own`, `impl P for V<Own>`.
        .{ "impl<T> Tr<T> for <V<T> as Q>::Y{}", null },
        .{ "impl<T> Tr<N<T>> for <&'static T as Q>::Y{}", null },
        .{ "impl<T> Tr<T> for <&'static T as Q>::Y{}", "E0210" },
        .{ "impl<T> Tr<V<T>> for <&'static T as Q>::Y{}", "E0117" },
        .{ "impl Tr<u8> for <V<A> as P>::X{}", "E0117" },
        .{ "impl<T> Tr<T> for <N<T> as R<&'static u8>>::W{}", null },
        .{ "impl<T> Tr<T> for <N<T> as R<T>>::W{}", "E0210" },
    }) |row| {
        const got = try itemsFrom(dep, try mem.concat(heap.page_allocator, u8, &.{ decl, row[0] }));
        if (mem.eql(u8, got orelse "", row[1] orelse "")) continue;
        debug.print("row failed: {s} | got {?s}\n", .{ row[0], got });
        failed += 1;
    }
    try testing.expectEqual(0, failed);
}

test "rust.body an associated type equals its declared value, or only itself" {
    const decl =
        \\ #[lang="sized"] trait Sized{} #[lang="copy"] trait Copy{} #[lang="deref"] trait Deref{#[lang="deref_target"] type Target:?Sized; fn deref(&self)->&Self::Target;} #[lang="eq"] trait PartialEq<R:?Sized=Self>{fn eq(&self,o:&R)->bool;}
        \\ enum Option<T>{Some(T),None} use Option::*; impl<T> Option<T>{fn unwrap(self)->T{loop{}}}
        \\ #[lang="fn_once"] trait FnOnce<A>{#[lang="fn_once_output"] type Output;} #[lang="fn_mut"] trait FnMut<A>:FnOnce<A>{}
        \\ trait Iterator{type Item; fn next(&mut self)->Option<Self::Item>; fn fold<B,F:FnMut<(B,Self::Item),Output=B>>(self,b:B,f:F)->B where Self:Sized{loop{}} fn each<F:FnMut<(Self::Item,),Output=()>>(self,f:F) where Self:Sized{} fn last(self)->Option<Self::Item> where Self:Sized{loop{}}}
        \\ trait IntoIterator{type Item; type IntoIter:Iterator<Item=Self::Item>; fn into_iter(self)->Self::IntoIter;} impl<I:Iterator> IntoIterator for I{type Item=I::Item; type IntoIter=I; fn into_iter(self)->I{self}}
        \\ struct Bytes; struct OsStr{b:Bytes} struct OsString{b:Bytes} struct Text; impl Deref for OsString{type Target=OsStr; fn deref(&self)->&OsStr{loop{}}} impl Deref for Text{type Target=str; fn deref(&self)->&str{loop{}}}
        \\ impl PartialEq for OsStr{fn eq(&self,o:&OsStr)->bool{true}} impl PartialEq<str> for OsStr{fn eq(&self,o:&str)->bool{true}} impl PartialEq for str{fn eq(&self,o:&str)->bool{true}} impl<T> PartialEq for *const T{fn eq(&self,o:&*const T)->bool{true}}
        \\ struct Keys<'a,K>(&'a K); impl<'a,K> Iterator for Keys<'a,K>{type Item=&'a K; fn next(&mut self)->Option<&'a K>{loop{}}} struct Pairs<'a,K,V>(&'a K,&'a V); impl<'a,K,V> Iterator for Pairs<'a,K,V>{type Item=(&'a K,&'a V); fn next(&mut self)->Option<(&'a K,&'a V)>{loop{}}}
        \\ trait Join<S>{type Output; fn join(&self,s:S)->Self::Output;} impl Join<&str> for Text{type Output=Text; fn join(&self,s:&str)->Text{Text}} fn text(_:&str)->u8{1}
        \\ trait Pattern{type Searcher; fn into(self)->Self::Searcher;} impl<F:FnMut<(char,),Output=bool>> Pattern for F{type Searcher=u8; fn into(self)->u8{1}}
    ;
    const sound = [_][]const u8{
        "fn f<I:Iterator>(mut i:I){let a=[i.next().unwrap(),i.next().unwrap()];}",
        "fn f<I:Iterator,const N:usize>(a:[I::Item;N])->[I::Item;N]{a}",
        "fn f(a:&OsString,b:&OsString)->bool{**a==**b}",
        "fn f(a:&OsString,b:&str)->bool{**a==*b}",
        "fn f(t:Text){text(&t.join(\"a\"));}",
        "fn f(t:Text)->u8{let s:&str=&t.join(\"a\"); text(s)}",
        "fn f(x:Option<&Text>)->&str{match x{Some(s)=>s,None=>\"\"}}",
        "fn f(b:bool,t:&Text)->&str{if b{\"a\"}else{t}}",
        "fn f<'a,K,B,F:FnMut<(B,&'a K),Output=B>>(k:Keys<'a,K>,b:B,g:F)->B{k.fold(b,g)}",
        "fn f<T:IntoIterator<Item=(u8,u16)>>(t:T){t.into_iter().each(|(k,v)|{let a:u8=k;})}",
        "fn f<C:IntoIterator>(c:C)->Option<C::Item>{c.into_iter().last()}",
        "fn f<T,I:IntoIterator<Item=T>>(i:I)->Option<T>{i.into_iter().next()}",
        "fn f<P:Pattern>(p:P)->P::Searcher{p.into()}",
        "fn f<P:Pattern>(p:P)-><P as Pattern>::Searcher{Pattern::into(p)}",
        "fn f<P:Pattern>(p:P){let x=Pattern::into(p); let y=x;}",
        // The value of an alias decides which coercion applies.
        "fn f<P:Deref>(p:&P)->&P::Target{p}",
        "fn f<P:Deref<Target=Text>>(p:&P)->&str{p}",
        "fn f(p:&OsString)->&<OsString as Deref>::Target{p}",
        "fn f(b:bool,t:&Text,s:&&str){let x=if b{\"a\"}else{t}; let y=if b{t}else{\"a\"}; let z=match b{true=>s,false=>\"a\"}; text(x); text(y); text(z);}",
        "fn f(x:*const u8,y:*mut u8,z:&u8)->bool{x==y && x==z && z as *const _==y as *mut _}",
        "impl Q for u8{type I=W<fn(u8)->u8>; fn i(self)->Self::I{p(h)}} fn h(x:u8)->u8{x} trait Q{type I; fn i(self)->Self::I;} struct W<F>(F); fn p<F:FnMut<(u8,)>>(f:F)->W<F>{W(f)}",
        "impl<K> Q for (K,){type I=fn(&K)->u8; fn i(self)->Self::I{g}} fn g<K>(x:&K)->u8{0} trait Q{type I; fn i(self)->Self::I;}",
        "fn f(){n::<A>()} fn n<T:U>(){} unsafe auto trait U{} struct A{x:u8}",
        "fn f(){n::<A>()} fn n<T:U>(){} auto trait U{} struct A{unsafe x:u8}",
        "fn f(){n::<A<u8>>(); n::<(u8,u16)>()} fn n<T:U>(){} auto trait U{} impl U for A<u8>{} impl U for (u8,){} struct A<T>(T);",
        "fn f(){n(a())} fn n<T:U>(_:T){} auto trait U{} impl U for A<u8>{} struct A<T>(T); struct B; fn a()->impl Sized{B}",
        "fn f(){n::<A>()} fn n<T:U+?Sized>(){} auto trait U{} trait D:U{} struct A(&'static dyn D);",
        "impl<T:Iterator> Iterator for Rep<T>{type Item=T::Item; fn next(&mut self)->Option<T::Item>{self.0.next()}} struct Rep<T>(T);",
        "impl<I:Iterator> Step<I>{fn go(&mut self)->Option<I::Item>{self.spec()}} struct Step<I>(I); trait By<I>{type Item; fn spec(&mut self)->Option<Self::Item>;} impl<I:Iterator> By<I> for Step<I>{type Item=I::Item; fn spec(&mut self)->Option<I::Item>{loop{}}}",
    };
    const broken = [_][]const u8{
        "fn f<T:IntoIterator<Item=u8>>(t:T)->Option<u16>{t.into_iter().next()}",
        "fn f<I:Iterator,J:Iterator>(mut i:I)->Option<J::Item>{i.next()}",
        "fn f<I:Iterator>(mut i:I)->Option<u8>{i.next()}",
        "fn f<P:Pattern>(p:P)->u8{p.into()}",
        "fn f(x:*const u8,y:*mut u16)->bool{x==y}",
        "fn f(b:bool,t:&Text,s:&OsString){let x=if b{s}else{t};}",
        "fn f(b:bool,t:&Text,s:&mut str){let x:&mut str=if b{s}else{t};}",
        "fn f(){n::<A>()} fn n<T:U>(){} unsafe auto trait U{} struct A{unsafe x:u8}",
        "fn f(){n::<A<u16>>()} fn n<T:U>(){} auto trait U{} impl U for A<u8>{} struct A<T>(T);",
        "fn f<T:U>(){n::<A<T>>()} fn n<T:U>(){} auto trait U{} impl U for A<u8>{} struct A<T>(T);",
        "fn f(){n::<(u8,u16)>()} fn n<T:U>(){} auto trait U{} impl U for (u8,u8){}",
        "fn f(){n::<A>()} fn n<T:U+?Sized>(){} auto trait U{} trait D{} struct A(&'static dyn D);",
        "fn f<P:Deref,Q:Deref>(p:&P)->&Q::Target{p}",
        "fn f<P:Pattern>(p:&P)->&P::Searcher{p}",
        "fn f<'a,K,B,F:FnMut<(B,K),Output=B>>(k:Keys<'a,K>,b:B,g:F)->B{k.fold(b,g)}",
        "fn f(a:&OsString,b:&Text)->bool{**a==*b}",
        "fn f(t:Text)->&'static [u8]{let s:&[u8]=&t.join(\"a\"); s}",
    };
    var table: Table = .{ .after = decl };
    inline for (.{ sound, broken }, .{ false, true }) |cases, refused| for (cases) |source| table.row(source, refused);
    try table.end();
}

test "rust.body a conditionally const bound can be called, and only it in a const fn" {
    const decl =
        " #[lang=\"sized\"] trait Sized{} #[lang=\"destruct\"] const trait Destruct{} #[lang=\"tuple_trait\"] trait Tuple{} #[lang=\"fn_once\"] #[rustc_paren_sugar] const trait FnOnce<A:Tuple>{#[lang=\"fn_once_output\"] type Output; extern \"rust-call\" fn call_once(self,a:A)->Self::Output;}";
    var table: Table = .{ .after = decl };
    table.row("const fn f<F:[const] FnOnce(u8)->u8>(g:F)->u8{g(1)}", null);
    table.row("fn f<F:FnOnce(u8)->u8>(g:F)->u8{g(1)}", null);
    table.row("const fn f<F:FnOnce(u8)->u8>(g:F)->u8{g(1)}", typed.Code.not_const);
    try table.end();
    // rustc's answers. A method's name is a value like any other, and the trait's own clauses are asked with its call.
    table = .{
        .after = " #[lang=\"sized\"] trait Sized{} const trait Eqx{} const trait Orx:[const] Eqx{fn mx(&self)->u8;} const fn take<T>(g:fn(&T)->u8)->u8{0} struct Hx<T>(T); const impl<T:[const] Orx> Orx for Hx<T>{fn mx(&self)->u8{1}} const impl<T:[const] Orx> Eqx for Hx<T>{}",
    };
    table.row("const fn f<T:Orx>()->u8{take::<T>(T::mx)}", null);
    table.row("const fn f<T:Orx>()->u8{take::<Hx<T>>(<Hx<T> as Orx>::mx)}", null);
    table.row("const fn f<T:[const] Orx>(a:&T)->u8{T::mx(a)}", null);
    table.row("const fn f<T:Orx>(a:&T)->u8{T::mx(a)}", true);
    table.row("const fn f<T:Orx>(a:&Hx<T>)->u8{Orx::mx(a)}", true);
    table.row("const fn f<T>()->u8{take::<T>(T::mx)}", true);
    try table.end();
}

test "rust.body a box ends in a const fn when its destructor and what it owns do" {
    const decl =
        " #[lang=\"sized\"] trait Sized{} #[lang=\"destruct\"] const trait Destruct{} #[lang=\"drop\"] const trait Drop{fn drop(&mut self);} #[lang=\"owned_box\"] struct Box<T>(*const T); struct N; impl Drop for N{fn drop(&mut self){}} const fn end<T:[const] Destruct>(t:&T){}";
    var free: Table = .{ .after = decl ++ " impl<T> const Drop for Box<T>{fn drop(&mut self){}}" };
    free.row("const fn f(b:&Box<u8>){end(b)}", null);
    free.row("const fn f(b:&Box<N>){end(b)}", typed.Code.unsatisfied_bound);
    free.row("fn f(b:&Box<N>){end(b)}", null);
    try free.end();
    var bound: Table = .{ .after = decl ++ " impl<T> Drop for Box<T>{fn drop(&mut self){}}" };
    bound.row("const fn f(b:&Box<u8>){end(b)}", typed.Code.unsatisfied_bound);
    bound.row("fn f(b:&Box<u8>){end(b)}", null);
    try bound.end();
}

test "rust.body what unions and empty payloads ask of a match and of a literal" {
    const decl =
        " #[lang=\"sized\"] trait Sized{} enum R<T,E>{Ok(T),Err(E)} enum V{} union U{a:R<u8,!>} mod m{pub struct P(!); pub union O{pub a:u8,b:u8}} struct H{x:u8} union X{p:H} union W<'a>{n:u8,p:H,w:X2,r:&'a mut H} struct X2{w:X}";
    var table: Table = .{ .after = decl };
    for ([_][]const u8{
        "fn f(r:R<u8,!>)->u8{match r{R::Ok(x)=>x}}",
        "fn f(r:R<u8,V>)->u8{let R::Ok(x)=r;x}",
        "fn f(r:R<u8,(u8,!)>)->u8{match r{R::Ok(x)=>x}}",
        "fn f(r:(R<u8,!>,u8))->u8{match r.0{R::Ok(x)=>x}}",
        "fn g()->R<u8,!>{loop{}} fn f()->u8{match g(){R::Ok(x)=>x}}",
        // Beside parts that are tested too, at any depth.
        "fn f(r:R<R<bool,V>,R<V,bool>>)->u8{match r{R::Ok(R::Ok(true))=>1,R::Ok(R::Ok(false))=>2,R::Err(R::Err(_))=>3}}",
        "fn f(r:(R<bool,!>,bool))->u8{match r{(R::Ok(true),_)=>1,(R::Ok(_),true)=>2,(_,false)=>3}}",
        "fn f(r:(bool,V))->u8{match r{(true,_)=>1}}",
        "fn f(r:&(R<bool,!>,bool))->u8{match r{(R::Ok(_),true)=>1,(R::Err(_),true)=>2,(_,false)=>3}}",
        // A part of a union that is only named, not looked at, is no read.
        "fn f(r:U)->u8{let U{a:_}=r;1}",
        "fn f(r:W)->u8{unsafe{match r{W{n:1}=>1,W{n}=>n}}}",
        "fn f(r:W)->u8{unsafe{match r{W{n:0..=255}=>1}}}",
        "fn f(r:W){r.n=1;r.w.w.p.x=1;(r.p.x,r.n)=(1,2);}",
    }) |source| table.row(source, null);
    for ([_][]const u8{
        "fn f(r:W)->u8{let W{n}=r;n}",
        "fn f(r:W)->u8{match r{W{n:1}=>1,_=>2}}",
        "fn f(W{n}:W)->u8{n}",
        "fn f(r:W){let W{p:H{..}}=r;}",
        "fn f(r:W){r.r.x=1;}",
    }) |source| table.row(source, .needs_unsafe);
    table.row("fn f(r:W)->u8{unsafe{let W{n,..}=r;n}}", .other);
    table.row("fn f()->m::O{m::O{a:1}}", null);
    table.row("fn f()->m::O{m::O{b:1}}", .private_member);
    table.row("fn f(r:W)->u8{unsafe{let W{n,p}=r;n}}", .other);
    for ([_][]const u8{
        "fn f(r:&R<u8,!>)->u8{match r{R::Ok(x)=>1}}",
        "fn f(r:&R<u8,!>)->u8{match *r{R::Ok(x)=>1}}",
        "fn f(r:&(R<u8,!>,u8))->u8{match r.0{R::Ok(x)=>1}}",
        "fn f(r:R<u8,&!>)->u8{match r{R::Ok(x)=>x}}",
        "fn f<E>(r:R<u8,E>)->u8{match r{R::Ok(x)=>x}}",
        "fn f(r:R<u8,m::P>)->u8{match r{R::Ok(x)=>x}}",
        "fn f(r:U)->u8{unsafe{match r.a{R::Ok(x)=>1}}}",
        "fn f(r:R<R<bool,V>,R<V,bool>>)->u8{match r{R::Ok(R::Ok(true))=>1,R::Err(R::Err(_))=>3}}",
        "fn f(r:&(R<bool,!>,bool))->u8{match r{(R::Ok(_),true)=>1,(_,false)=>3}}",
        "fn f(r:(&R<bool,!>,bool))->u8{match r{(&R::Ok(_),true)=>1,(_,false)=>3}}",
        "fn f(r:(&R<bool,!>,bool))->u8{match r{(R::Ok(_),true)=>1,(_,false)=>3}}",
        "fn f(r:&(bool,V))->u8{match r{(true,_)=>1}}",
        "fn f(r:U)->u8{unsafe{match r{U{a:R::Ok(1)}=>1,U{a:R::Ok(_)}=>2}}}",
        "fn f(r:W)->u8{unsafe{match r{W{n:1}=>1}}}",
    }) |source| table.row(source, .non_exhaustive);
    try table.end();
}

test "rust.body only a default type leaves its projection open, and the attribute exempts one body" {
    const decl = " #[lang=\"sized\"] trait Sized{} struct R<A>(A); trait Fast{}";
    var table: Table = .{ .after = decl };
    table.row(
        "fn f<A>(r:R<A>)->A{r.n()} trait M{type I;fn n(self)->Self::I;} impl<A> M for R<A>{type I=A;default fn n(self)->A{loop{}}}",
        null,
    );
    table.row(
        "fn f<A>(r:R<A>)->A{r.n()} trait M{type I;fn n(self)->Self::I;} impl<A> M for R<A>{default type I=A;default fn n(self)->Self::I{loop{}}}",
        true,
    );
    table.row("#[rustc_do_not_const_check] const fn f()->u8{g()} fn g()->u8{1}", null);
    table.row("const fn f()->u8{g()} fn g()->u8{1}", typed.Code.not_const);
    // A constant panics with a string or with nothing.
    const shows =
        " #[lang=\"panic_display\"] #[rustc_do_not_const_check] const fn show<T>(x:&T)->!{loop{}} #[lang=\"begin_panic\"] #[rustc_do_not_const_check] const fn begin<M>(m:M)->!{loop{}}" ++ decl;
    var more: Table = .{ .after = shows };
    more.row("const fn f(m:&str)->u8{show(&m)}", null);
    more.row("fn f(m:u8)->u8{show(&m)}", null);
    more.row("const fn f(m:u8)->u8{show(&m)}", typed.Code.not_const);
    more.row("const fn f(m:&&str)->u8{show(&m)}", typed.Code.not_const);
    more.row("const fn f(m:&str)->u8{begin(m)}", null);
    more.row("const fn f(m:u8)->u8{begin(m)}", typed.Code.not_const);
    table.rows.failed += more.rows.failed;
    try table.end();
}

test "rust.body only code that a constant can run is kept from thread locals" {
    const decl =
        " #[thread_local] static T:i32=4; #[thread_local] static mut M:i32=4; static G:i32=4; struct S; #[lang=\"sized\"] trait Sized{} #[lang=\"copy\"] trait Copy{} impl Copy for i32{}";
    // Every row was run through rustc.
    var table: Table = .{ .after = decl };
    for ([_]struct { []const u8, ?typed.Code }{
        .{ "const fn f()->i32{T}", .thread_local_in_constant },
        .{ "const fn f(){let _=T;}", .thread_local_in_constant },
        .{ "const fn f()->*const i32{&raw const T}", .thread_local_in_constant },
        .{ "const fn f()->i32{if false{unsafe{M}}else{0}}", .thread_local_in_constant },
        .{ "impl S{const fn f(&self)->i32{T}}", .thread_local_in_constant },
        .{ "const trait K{fn k(&self)->i32;} const impl K for S{fn k(&self)->i32{T}}", .thread_local_in_constant },
        .{ "const trait K{fn k(&self)->i32{T}}", .thread_local_in_constant },
        .{ "trait K{fn k(&self)->i32;} impl K for S{fn k(&self)->i32{T}}", null },
        .{ "trait K{fn k(&self)->i32{T}}", null },
        .{ "const trait K{fn k(&self)->i32;} impl K for S{fn k(&self)->i32{T}}", null },
        .{ "const F:i32=T;", .thread_local_in_constant },
        .{ "static F:i32=T;", .thread_local_in_constant },
        .{ "const fn f(){let c=||T;}", null },
        .{ "const fn f()->i32{fn g()->i32{T} 3}", null },
        .{ "const fn f()->i32{G}", null },
        .{ "fn f()->i32{T}", null },
    }) |case| table.row(case[0], case[1]);
    try table.end();
}

test "rust.body coverage of open domains and constants" {
    const Code = typed.Code;
    const defs =
        " #[lang=\"sized\"] trait S{} #[lang=\"copy\"] trait Copy{} impl Copy for usize{} impl Copy for u8{} #[lang=\"structural_peq\"] trait Same{} " ++
        "const A:u8=1; const B:u8=A+1; const Z:usize=0; const M:i8=-128; const T:&str=\"t\"; const L:&[u8;2]=b\"ab\"; const Y:&u8=&3; " ++
        "struct P(u8); impl Same for P{} impl P{const Q:P=P(1); const N:u8=7;} struct R(u8); const X:R=R(1); " ++
        "enum E{F,G} impl E{const F:u8=0; const H:E=E::G; fn m(&self)->u8{match self{Self::F=>1,Self::G=>2}} fn n(self)->u8{match self{Self::H=>1,_=>2}}} impl Same for E{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} type W=E; struct J(E); impl Same for J{} impl J{const O:J=J(E::F); const T:J=J(E::G);} struct Y1<T>(T); impl<T> Y1<T>{const O:u8=1;} trait K{const C:u8;} const V:Pair=(1,true); type Pair=(u8,bool); " ++
        "const Bt:&bool=&true; const Wd:(u8,&str)=(1,\"a\"); const Sl:&[bool]=&[true]; const Nan:f64=0.0/0.0; const Np:(u8,f64)=(1,Nan); const Fp:(u8,f64)=(1,2.0); #[lang=\"eq\"] trait Eq<R:?S=Self>{fn eq(&self,o:&R)->bool;} impl Eq for str{fn eq(&self,_:&str)->bool{true}}";
    var table: Table = .{ .after = defs };
    inline for ([_]struct { []const u8, ?Code }{
        .{ "fn f(x:usize)->u8{match x{0=>1,1..=9=>2,_=>3}}", null },
        .{ "fn f(x:usize)->u8{match x{0=>1,1..=9=>2}}", .non_exhaustive },
        .{ "fn f(x:&str)->u8{match x{\"a\"..=\"b\"=>1,_=>2}}", .unordered_range },
        .{ "fn f(x:bool)->u8{match x{false..=true=>1}}", .unordered_range },
        .{ "fn f(x:bool)->u8{if x{return 1;}}", .missing_else },
        .{ "fn f(x:bool)->u8{if x{}}", .mismatched_types },
        .{ "fn f(x:bool){if x{1}}", .mismatched_types },
        .{ "fn f()->u8{return;}", .missing_return_value },
        .{ "const O:()={return;};", .return_outside_function },
        .{ "static O:u8={return 1};", .return_outside_function },
        .{ "trait O{const U:usize=return;}", .return_outside_function },
        .{ "fn f(){const{return}}", .return_outside_function },
        .{ "fn f(){[();return];}", .return_outside_function },
        .{ "fn f()->u8{become 1}", .tail_call_operand },
        .{ "fn f(x:u8)->u8{become x+1}", .tail_call_operand },
        .{ "const O:u8={become 1};", .return_outside_function },
        .{ "fn f(x:u8)->u8{become g(x)} fn g(x:u8)->u8{x}", null },
        .{ "fn f(x:u8)->u8{become g(x)} fn g(x:u8)->bool{true}", .mismatched_types },
        .{ "fn f(){const{let c=||{return};}}", null },
        .{ "const O:u8={let c=||{return 1};1};", null },
        .{ "const O:u8={fn g()->u8{return 1} 1};", null },
        .{ "fn f(x:usize)->u8{match x{0..=9=>1,10.. =>2}}", null },
        .{ "fn f(x:usize)->u8{match x{0..=0xffff_ffff_ffff_ffff=>1}}", .non_exhaustive },
        .{ "fn f(x:isize)->u8{match x{..0=>1,0=>2,1.. =>3}}", null },
        .{ "fn f(x:isize)->u8{match x{-0x8000_0000_0000_0000..=0x7fff_ffff_ffff_ffff=>1}}", .non_exhaustive },
        .{ "fn f(x:(usize,bool))->u8{match x{(Z,true)=>1,(1..,_)=>2,(_,false)=>3}}", null },
        .{ "fn f(x:&str)->u8{match x{\"a\"|\"b\"=>1,T=>2,_=>3}}", null },
        .{ "fn f(x:&str)->u8{match x{\"a\"=>1,T=>2}}", .non_exhaustive },
        .{ "fn f(x:&str)->u8{match x{1=>1,_=>2}}", .mismatched_types },
        .{ "fn f(x:(&str,bool))->u8{match x{(\"a\",true)=>1,(_,true)=>2,(_,false)=>3}}", null },
        .{ "fn f(x:f64)->u8{match x{0.0=>1,1.0..=2.0=>2,_=>3}}", null },
        .{ "fn f(x:f64)->u8{match x{..0.0=>1,0.0.. =>2}}", .non_exhaustive },
        .{ "fn f(x:&[u8])->u8{match x{b\"ab\"=>1,L=>4,[]=>2,[_,..]=>3}}", .mismatched_types },
        .{ "fn f(x:&[u8])->u8{match x{b\"ab\"=>1,b\"\"=>2,[_,..]=>3}}", null },
        .{ "fn f(x:&[u8;2])->u8{match x{L=>1,_=>2}}", null },
        .{ "fn f(x:u8)->u8{match x{0=>0,A=>1,B..=255=>2}}", null },
        .{ "fn f(x:u8)->u8{match x{0=>0,A=>1,B=>2}}", .non_exhaustive },
        .{ "fn f(x:i8)->u8{match x{M..=-1=>0,0..=127=>2}}", null },
        .{ "fn f(x:(u8,bool))->u8{match x{(0|A,_)=>0,(B..,true)=>1,(2..=255,false)=>2}}", null },
        .{ "fn f(x:u8)->u8{match x{P::N=>1,<P>::N=>2,_=>3}}", null },
        .{ "fn f(x:usize)->u8{match x{A=>1,_=>3}}", .mismatched_types },
        .{ "fn f(x:P)->u8{match x{P::Q=>1,_=>3}}", null },
        .{ "fn f(x:R)->u8{match x{X=>1,_=>3}}", .unsatisfied_bound },
        .{ "fn f(x:&u8)->u8{match x{Y=>1,_=>3}}", null },
        .{ "fn f(x:&u8)->u8{match x{A=>1,_=>3}}", .mismatched_types },
        .{ "fn f(x:E)->u8{match x{E::H=>1,W::F=>2,W::G=>3}}", null },
        .{ "fn f(x:E)->u8{match x{E::H=>1,E::F=>2}}", null },
        .{ "fn f(x:J)->u8{match x{J::O=>1,J::T=>2}}", null },
        .{ "fn f(x:J)->u8{match x{J::O=>1}}", .non_exhaustive },
        .{ "fn f(x:(J,bool))->u8{match x{(J::O,_)=>1,(J::T,true)=>2,(J(E::G),false)=>3}}", null },
        .{ "fn f(x:Pair)->u8{match x{V=>1,(0|2..,_)=>2,(1,false)=>3}}", null },
        .{ "fn f(x:(u8,&str))->u8{match x{Wd=>1,(0|2..,_)=>2,(1,_)=>3}}", null },
        .{ "fn f(x:(u8,&str))->u8{match x{Wd=>1,(0|2..,_)=>2}}", .non_exhaustive },
        .{ "const fn f(x:(u8,&str))->u8{match x{Wd=>1,_=>2}}", .not_const },
        .{ "fn f<const N:u8>(x:u8)->u8{match x{N=>1,_=>3}}", .open_constant },
        .{ "fn f<T:K>(x:u8)->u8{match x{T::C=>1,_=>3}}", .open_constant },
        .{ "fn f<T>(x:u8)->u8{match x{Y1::<T>::O=>1,_=>3}}", null },
        .{
            "fn f(x:[E;24])->u8{match x{[E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F,E::F]=>1,_=>3}}",
            null,
        },
        .{
            "fn f(x:&[u8])->u8{match x{[b'!',b'E',b'L',b'E',b'M',b'E',b'N',b'T',..]=>1,[b'!',b'A',b'T',b'T',b'L',b'I',b'S',b'T',..]=>2,[b'?',..]=>3,_=>4}}",
            null,
        },
        .{ "fn f(x:Pair)->u8{match x{V=>1,(_,true)=>2,(_,false)=>3}}", null },
        .{ "fn f(x:&bool)->u8{match x{Bt=>1,false=>2}}", null },
        .{ "fn f(x:&bool)->u8{match x{Bt=>1}}", .non_exhaustive },
        .{ "fn f(x:&[bool])->u8{match x{Sl=>1,[false]|[]|[_,_,..]=>2}}", null },
        .{ "fn f(x:&[bool])->u8{match x{Sl=>1,[]|[_,_,..]=>2}}", .non_exhaustive },
        .{ "fn f(x:(u8,f64))->u8{match x{Fp=>1,(1..,_)=>2,(0,_)=>3}}", null },
        .{ "fn f(x:(u8,f64))->u8{match x{Fp=>1,(2..,_)=>2,(0,_)=>3}}", .non_exhaustive },
        .{ "fn f(x:f64)->u8{match x{Nan=>1,_=>2}}", .other },
        .{ "fn f(x:f64)->u8{match x{0.0..Nan=>1,_=>2}}", .other },
        .{ "fn f(x:(u8,f64))->u8{match x{Np=>1,_=>2}}", .other },
        .{ "const fn f(x:&str)->u8{match x{\"a\"=>1,_=>2}}", .not_const },
        .{ "const fn f(x:&[u8])->u8{match x{b\"a\"=>1,_=>2}}", null },
    }) |case| table.row(case[0], case[1]);
    try table.end();
}

// Each letter is one arm. Every row was run through rustc; `refused` also holds the rows that crash it.
test "rust.body arms without an expected type convert in the order they are written" {
    const decl =
        \\ (i:u8,a:&A,b:&B,c:&C,d:&D,r:&&C,v:&mut A,t:&dyn T,p:*const C,q:*mut C,x:&[u8;2],y:&[u8;3],s:&[u8],m:&mut [u8;2],k:fn(u8)->u8,l:unsafe fn(u8)->u8,j:u8){let f=f0; let g=f1; let h=f2; let o=|x:u8|x; let n=|x:u8|x; let w=|x:u8|x+j;
        \\ #[lang="sized"] trait Sized{} #[lang="unsize"] trait Unsize<T:?Sized>{} #[lang="copy"] trait Copy{} #[lang="deref"] trait Deref{#[lang="deref_target"] type Target:?Sized; fn deref(&self)->&Self::Target;}
        \\ struct A(B); struct B(C); struct C(D); struct D; impl Deref for A{type Target=B; fn deref(&self)->&B{&self.0}} impl Deref for B{type Target=C; fn deref(&self)->&C{&self.0}} impl Deref for C{type Target=D; fn deref(&self)->&D{&self.0}}
        \\ trait T{} impl T for A{} impl T for C{} fn f0(x:u8)->u8{x} fn f1(x:u8)->u8{x} unsafe fn f2(x:u8)->u8{x}
    ;
    const split = mem.indexOfScalar(u8, decl, '\n').?;
    const fine =
        "ab ba acb bca cba cab aab bab va av vac avc acv dcba dabc at ta ct cta tac atc ac qp pq qpq xs sx ms sm xsy ysx xm mx sxy fg fgk gfk kfg fo of ofk on kl lk lkf fh hf fhl klk lfk rc cr";
    const refused =
        "abc bac abd bcd acd abcd bacd ccbd ar rv acp cap xy yx xym xyy xmy mxy kh hk fgh khf fkl fol onl fgl kfl fw wf kw xk ra ap pa crd";
    var table: Table = .{};
    inline for (.{ fine, refused }, .{ false, true }) |rows, wrong| {
        var each = mem.tokenizeScalar(u8, rows, ' ');
        while (each.next()) |row| {
            var text: ArrayList(u8) = .empty;
            defer text.deinit(testing.allocator);
            try text.print(testing.allocator, "fn arms{s} let z=match i{{", .{decl[1..split]});
            for (row, 0..) |arm, i| {
                if (i + 1 < row.len) {
                    try text.print(testing.allocator, "{d}=>{c},", .{ i, arm });
                } else {
                    try text.print(testing.allocator, "_=>{c}}};}}", .{arm});
                }
            }
            try text.appendSlice(testing.allocator, decl[split..]);
            table.judge(row, text.items, wrong);
        }
    }
    try table.end();
}

test "rust.body a binding has a known size" {
    const decl =
        \\ #[lang="sized"] trait Sized{} #[lang="deref"] trait Deref{#[lang="deref_target"] type Target:?Sized; fn deref(&self)->&Self::Target;}
        \\ trait D{} struct S<T:?Sized>(u8,T); trait P{type A:?Sized; type B;} fn any<T>()->T{loop{}} trait V{fn it(self);fn by(&self);} trait G<T:?Sized>{fn g(&self)->T;}
    ;
    const cases = [_]struct { []const u8, ?typed.Code }{
        .{ "fn f<X:?Sized>(x:&X){let _:X; let y=x; let ref z=*x;}", null },
        .{ "fn f<X>(x:X){let y=x; let z:S<X>;}", null },
        .{ "fn f<X:?Sized+P>(){let y:X::B; let z=(any::<X::B>(),1u8);}", null },
        .{ "fn f<X:?Sized>(){let y:X;}", .unsatisfied_bound },
        .{ "fn f<X:?Sized>(x:&X){let y=*x;}", .unsatisfied_bound },
        .{ "fn f<X:?Sized>(){let (y,z):(S<X>,u8);}", .unsatisfied_bound },
        .{ "fn f<X:P>(){let y:X::A;}", .unsatisfied_bound },
        .{ "fn f(){let y:[u8];}", .unsatisfied_bound },
        .{ "fn f(x:&dyn D){match *x{y=>{}}}", .unsatisfied_bound },
        // What a closure takes and gives, and what an expression makes or overwrites.
        .{ "fn f<X>(x:X){let c=|y:X|y; let s=S(1,2u8); let g:fn(u8,X)->S<X>=S;}", null },
        .{ "fn f<X:?Sized>(x:&mut S<X>){x.0=1; let c=|y:&X|{};}", null },
        .{ "fn f(){let c=|y:[u8]|{};}", .unsatisfied_bound },
        .{ "fn f<X:?Sized>(){let c=|y:X|{};}", .unsatisfied_bound },
        .{ "fn f(){let g:fn(u8,[u8])->S<[u8]>=S;}", .unsatisfied_bound },
        .{ "fn f<X:?Sized>(x:&mut X,y:&X){*x=*y;}", .unsatisfied_bound },
        // What a call takes as `self` and gives, and what a statement drops.
        .{ "fn f<X:V>(x:&X,y:&dyn V){y.by(); x.it(); (*y).by();}", null },
        .{ "fn f(x:&dyn V){(*x).it();}", .unsized_move },
        .{ "fn f<X:V+?Sized>(x:&X){(*x).it();}", .unsized_move },
        .{ "fn f(x:&dyn G<[u8]>){let _=x.g();}", .unsized_move },
        .{ "fn f(x:&dyn G<[u8]>){x.g();}", .unsized_move },
        .{ "fn f(x:&[u8]){*x;}", .unsized_move },
    };
    var table: Table = .{ .after = decl };
    inline for (cases) |case| table.row(case[0], case[1]);
    try table.end();
}

test "rust.body the rest of a record comes from a value of its own type" {
    const decl = " #[lang=\"sized\"] trait Sized{} struct M<S>{s:S,c:u8} fn any<T>()->T{loop{}}";
    // Every verdict is rustc's.
    const cases = [_]struct { []const u8, ?typed.Code }{
        .{ "fn f(m:M<u8>)->M<u8>{M{s:1,..m}}", null },
        .{ "fn f(){let x=M{s:true,..any()}; let y=M{s:true,..loop{}};}", null },
        .{ "fn f(m:M<u8>)->M<bool>{M{s:true,..m}}", .mismatched_types },
        .{ "fn f(m:M<u8>){let x=M{s:true,..m};}", .mismatched_types },
        .{ "#![feature(type_changing_struct_update)] fn f(m:M<u8>)->M<bool>{M{s:true,..m}}", null },
    };
    var table: Table = .{ .after = decl };
    inline for (cases) |case| table.row(case[0], case[1]);
    try table.end();
}

test "rust.body an associated type that a body writes has its own bounds met" {
    const decl =
        \\ #[lang="sized"] trait Sized{} #[lang="copy"] trait Copy{} impl Copy for u8{} impl<T:?Sized> Copy for &T{}
        \\ struct N; trait D{type P<T:Copy>;} impl D for u8{type P<T:Copy>=();} impl D for bool{type P<T:Copy>=T;} trait B{type A where Self:Sized;} fn g<T>(){}
    ;
    // Every verdict is rustc's.
    const cases = [_]struct { []const u8, ?typed.Code }{
        .{ "fn f(x:&u8){let y:<u8 as D>::P<&u8>; let z:<bool as D>::P<_>=1u8; g::<<u8 as D>::P<u8>>()}", null },
        .{ "fn f<T:B>(){let y:T::A;}", null },
        .{ "fn f(){let y:<u8 as D>::P<N>;}", .unsatisfied_bound },
        .{ "fn f<X:D>(){let y:X::P<N>;}", .unsatisfied_bound },
        .{ "fn f(){g::<<u8 as D>::P<N>>()}", .unsatisfied_bound },
        .{ "fn f(){let c=|y:<u8 as D>::P<N>|{};}", .unsatisfied_bound },
        .{ "fn f(){let y:<bool as D>::P<_>=N;}", .unsatisfied_bound },
        .{ "fn f(){let y:<u8 as D>::P<_>=();}", .type_annotations_needed },
        .{ "fn f<T:B+?Sized>(){let y:<T as B>::A;}", .unsatisfied_bound },
    };
    var table: Table = .{ .after = decl };
    inline for (cases) |case| table.row(case[0], case[1]);
    try table.end();
}

test "rust.body a receiver is known, an intrinsic has no address, and an assigned pattern looks through nothing" {
    const decl =
        \\ #[lang="sized"] trait Sized{} struct U; enum O{N,S(u8)} trait Tr{fn foo(&self);fn bar(&self);} impl dyn Tr{fn foo(&self){} fn baz(&self){}}
        \\ trait M{fn null(&self)->bool{loop{}}} impl<T> M for *const T{} impl<T> M for &T{} fn any<T>()->T{loop{}}
        \\ #[rustc_intrinsic] fn size<T>()->usize; #[rustc_intrinsic] fn align<T>()->usize;
    ;
    // Every verdict is rustc's.
    const cases = [_]struct { []const u8, ?typed.Code }{
        .{ "fn f(p:*const u8){let q=p as *const _; let _:*const u8=q; q.null();}", null },
        .{ "fn f(p:*const u8){(p as *const _).null();}", .type_annotations_needed },
        .{ "fn f(p:*const u8){let q=p as *const _; q.null(); let _:*const u8=q;}", .type_annotations_needed },
        .{ "fn f(){let x=&any(); x.null(); let _:&u8=x;}", .type_annotations_needed },
        .{ "fn f(){let x=&any(); x[1]; let _:&[u8;2]=x;}", .type_annotations_needed },
        .{ "fn f(x:bool){let g=size::<u8>; g(); let h=if x{g}else{size::<u8>};}", null },
        .{ "fn f(){let g:fn()->usize=size::<u8>;}", .mismatched_types },
        .{ "fn f(x:bool){let g=if x{size::<u8>}else{align::<u8>};}", .mismatched_types },
        .{ "fn f(){let g=size::<u8> as fn()->usize;}", .invalid_cast },
        .{ "fn f(){let g=size::<u8> as usize;}", .invalid_cast },
        .{ "fn f(mut x:u8,mut y:u8){(x,y)=(1,2); U=U;}", null },
        .{ "fn f(mut x:&u8,mut y:&u8){let (a,b)=&(1,2); (x,(y,_))=(a,(b,1));}", null },
        .{ "fn f(mut x:&u8,mut y:&u8){(x,y)=&(1,2);}", .mismatched_types },
        .{ "fn f(mut x:&u8){((x,_),_)=(&(1,2),3);}", .mismatched_types },
        .{ "fn f(o:O){O::N=o;}", .refutable },
        .{ "fn f(x:&dyn Tr){x.bar();x.baz();}", null },
        .{ "fn f(x:&dyn Tr){x.foo();}", .ambiguous_method },
        .{ "fn f(x:&dyn Tr){<dyn Tr>::foo(x);}", .ambiguous_method },
        .{ "fn f<X:?Sized>(x:&X){*x;}", .unsized_move },
        .{ "fn f<X:?Sized>(){|_:&X|{};}", null },
        .{ "fn f<X:?Sized>(){|_:X|{};}", .unsatisfied_bound },
        .{ "fn f(){let c:fn([u8])=|_|{};}", .unsatisfied_bound },
        .{ "fn f(){|x:&[u8]|->[u8]{loop{}};}", .unsatisfied_bound },
        .{
            "trait G{fn g(&self)->[u8]; fn h(&self)->Self where Self:Sized;} fn f<X:G>(x:&X){let _=x.h(); let _=X::h(x);}",
            null,
        },
        .{ "trait G{fn g(&self)->[u8];} fn f(x:&dyn G){let _=x.g();}", .unsized_move },
        .{ "trait G{fn g(&self)->[u8];} fn f(x:&dyn G){let _=&x.g();}", .unsized_move },
        .{ "trait G{fn g(&self)->[u8];} fn f(x:&dyn G){x.g();}", .unsized_move },
        .{ "trait G{fn g(&self)->[u8];} fn f<X:G>(x:&X){let _=X::g(x);}", .unsatisfied_bound },
        .{ "trait G{fn g(&self)->[u8];} fn f<X:G>(){X::g;}", .unsatisfied_bound },
        .{ "fn f(x:fn()->[u8]){let _=x();}", .unsized_move },
        .{ "fn f(x:fn()->[u8]){x();}", .unsized_move },
    };
    var table: Table = .{ .after = decl };
    inline for (cases) |case| table.row(case[0], case[1]);
    try table.end();
}

test "rust.body an object type that a body writes names a trait that has objects" {
    const decl =
        \\ #[lang="sized"] trait Sized{} trait D{fn f(&self);} trait N{fn f();} struct S<T:?Sized>(*const T); fn any<T>()->T{loop{}} fn un<T:?Sized>(){}
    ;
    const cases = [_]struct { []const u8, ?typed.Code }{
        .{ "fn f(){let x:&dyn D=any(); un::<dyn D>(); let c=|x:&dyn D|{};}", null },
        .{ "fn f(){let x:&dyn N=any();}", .no_object },
        .{ "fn f(){let x:S<(u8,&dyn N)>=any();}", .no_object },
        .{ "fn f(){let x=any::<&dyn N>();}", .no_object },
        .{ "fn f(){un::<dyn N>();}", .no_object },
        .{ "fn f(){let c=|x:&dyn N|{};}", .no_object },
        .{ "fn f(x:*const S<u8>){let y=x as *const dyn N;}", .no_object },
    };
    var table: Table = .{ .after = decl };
    inline for (cases) |case| table.row(case[0], case[1]);
    try table.end();
}

test "rust.body a parameter that `cfg` removes is no parameter" {
    var table: Table = .{
        .after = " #[lang=\"sized\"] trait Sized{} #[lang=\"copy\"] trait Copy{} impl Copy for u8{} trait T{fn m(&self,#[cfg(no)] x:Missing,y:u8)->u8; fn r<'a>(#[cfg(no)] x:&'a u8,y:&u8)->&u8;}",
    };
    table.row("fn f()->u8{g(#[cfg(no)] x,1)} fn g(#[cfg(no)] x:Missing,y:u8)->u8{y}", null);
    table.row("fn f()->u8{g(2,1)} fn g(#[cfg(no)] x:u8,y:u8)->u8{y}", .argument_count);
    table.row("fn f()->u8{g(1)} fn g(#[cfg(all())] x:u8,#[cfg(no)] y:u8)->u8{x}", null);
    table.row("fn f(x:fn(#[cfg(no)] Missing,u8)->u8)->u8{x(1)}", null);
    table.row("fn f()->u8{let c=|#[cfg(no)] x:Missing,y:u8|y; c(1)}", null);
    table.row(
        "fn f(x:u8)->u8{x.m(1)} impl T for u8{fn m(&self,y:u8,#[cfg(no)] x:Missing)->u8{y} fn r<'a>(y:&u8)->&u8{y}}",
        null,
    );
    try table.end();
}

test "rust.body the type behind an `impl Trait` is `Send` where its body says so" {
    var table: Table = .{
        .after = " #[lang=\"sized\"] trait Sized{} auto trait Send{} impl<X:?Sized> !Send for *const X{} trait P{} struct O<X>(X); struct Q; impl P for Q{} struct R(*const u8); impl P for R{} fn need<X:Send>(_:X){} trait T{fn m(&self)->O<impl P+Send>;}",
    };
    // Every verdict is rustc's. What a trait's method hides is the selected impl's type.
    table.row("fn f(){need(g())} fn g()->impl P{Q}", null);
    table.row("fn f(){need(g())} fn g()->impl P{R(loop{})}", .unsatisfied_bound);
    table.row("fn f(){need(g())} fn g()->impl P{h()} fn h()->impl P{R(loop{})}", .unsatisfied_bound);
    table.row("fn f(){need(O(g()))} fn g()->O<impl P>{O(Q)}", null);
    table.row("fn f<X:P+Send>(x:X){need(g(x))} fn g<X:P>(x:X)->impl P{x}", null);
    table.row("fn f<X:P>(x:X){need(g(x))} fn g<X:P>(x:X)->impl P{x}", .unsatisfied_bound);
    table.row("fn f<A:P,B:P+Send>(b:B,a:A){need(g(a,b))} fn g<A:P,B:P>(_:A,b:B)->impl P{let _x=1u8; b}", null);
    table.row(
        "fn f<'a>(x:&'a u8){need(g(x))} struct B<'a>(&'a u8); impl<'a> P for B<'a>{} fn g<'a>(x:&'a u8)->impl P+'a{B(x)}",
        null,
    );
    table.row("fn f(){need(Q.g())} trait G{fn g(&self)->impl P;} impl G for Q{fn g(&self)->impl P{Q}}", null);
    table.row(
        "fn f(){need(Q.g())} trait G{fn g(&self)->impl P;} impl G for Q{fn g(&self)->impl P{R(loop{})}}",
        .unsatisfied_bound,
    );
    table.row(
        "fn f<X>(x:X){need(x.g())} trait G{fn g(&self)->O<impl P>;} impl<X> G for X{fn g(&self)->O<impl P>{O(Q)}}",
        null,
    );
    table.row(
        "fn f<X>(x:X){need(x.g())} trait G{fn g(&self)->O<impl P>;} impl<X> G for X{fn g(&self)->O<impl P>{O(R(loop{}))}}",
        .unsatisfied_bound,
    );
    table.row(
        "fn f(){need(Q.g(R(loop{})))} trait G{fn g<Y:P>(&self,y:Y)->impl P;} impl G for Q{fn g<Y:P>(&self,y:Y)->impl P{y}}",
        .unsatisfied_bound,
    );
    table.row(
        "fn f(){need(Q.g(Q))} trait G{fn g<Y:P>(&self,y:Y)->impl P;} impl G for Q{fn g<Y:P>(&self,y:Y)->impl P{y}}",
        null,
    );
    table.row("fn f(){need(Q.g())} trait G{fn g(&self)->impl P{Q}} impl G for Q{}", null);
    table.row("fn f(){need(Q.g())} trait G{fn g(&self)->impl P{R(loop{})}} impl G for Q{}", .unsatisfied_bound);
    table.row("fn f<X:G>(x:X){need(x.g())} trait G{fn g(&self)->impl P{Q}} impl G for Q{}", .unsatisfied_bound);
    table.row("fn f<X:G>(x:X){need(x.g())} trait G{fn g(&self)->impl P;}", .unsatisfied_bound);
    table.row("fn f<X:G>(x:X){need(x.g())} trait G{fn g(&self)->impl P+Send;}", null);
    table.items("impl T for u8{fn m(&self)->O<impl P>{O(Q)}}", null);
    table.items("impl T for u8{fn m(&self)->O<impl P>{O(R(loop{}))}}", "E0277");
    try table.end();
}

test "rust.items an opaque type written in a bound of another knows what their function asks" {
    var table: Table = .{
        .after = " #[lang=\"sized\"] trait Sized{} trait I{type T;} trait P<X>{} struct N<X:C>(X); trait C{} struct O<X>(X); impl<X> I for O<X>{type T=X;} impl<X,Y> P<Y> for O<X>{}",
    };
    table.items("fn f<X>(x:X)->impl I<T=impl P<X>>{O(O(x))}", null);
    table.items("fn f<X:C>(x:X)->impl I<T=impl P<N<X>>>{O(O(x))}", null);
    table.items("fn f<X>(x:X)->impl I<T=impl P<N<X>>>{O(O(x))}", null);
    table.items("fn f<X>(x:X)->impl P<N<X>>{O(x)}", null);
    table.items("fn f<X>(x:X)->impl I<T=N<X>>{O(loop{})}", "E0277");
    table.items("fn f<X>(x:X,y:impl P<N<X>>){}", "E0277");
    try table.end();
}

test "rust.types the only impl names a goal's variables under a binder, behind a reference and for an object" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"unsize\"] trait Un<T:?Z>{} #[lang=\"coerce_unsized\"] trait CU<T>{} impl<'a,'b:'a,T:?Z+Un<U>,U:?Z> CU<&'a U> for &'b T{}" ++
            " #[lang=\"deref\"] trait D{#[lang=\"deref_target\"] type Target:?Z; fn deref(&self)->&Self::Target;} impl<T:?Z> D for &T{type Target=T; fn deref(&self)->&T{*self}}" ++
            " struct P<T>(*const T); trait S<'a>{type V;} impl<'a,T> S<'a> for P<T>{type V=T;} struct R<T>(*const T); impl<'a,T:'static> S<'a> for R<T>{type V=&'a T;} fn p<T>()->P<T>{loop{}} fn r<T>()->R<T>{loop{}} fn s<X,T>(x:X)->T where X:for<'a> S<'a,V=T>{loop{}}" ++
            " trait A<T:?Z>{fn a(&self)->&T;} struct W; impl A<u8> for W{fn a(&self)->&u8{loop{}}} impl A<i8> for W{fn a(&self)->&i8{loop{}}}" ++
            " trait F{type O;} struct N<T>(*const T); impl<T> F for N<T>{type O=T;} fn n<T>()->N<T>{loop{}} fn o<X:F>(x:X)->impl F<O=(X::O,u8)>{n()}",
    };
    t.row("fn f()->u8{s(p())}", null);
    t.row("fn f()->u8{s(r())}", true);
    t.row("fn f(){s(p());}", .undecided_bound);
    t.row("fn f(w:&W)->impl D<Target=u8>+'_{w.a()}", null);
    t.row("fn f(w:&W)->impl D<Target=u16>+'_{w.a()}", true);
    t.row("fn f(){let x:&dyn F<O=(i8,u8)>=&o(n());}", null);
    t.row("fn f(){let x:&dyn F<O=(i8,i8)>=&o(n());}", true);
    try t.end();
}

test "rust.body a type that a body writes meets the bounds of what it names" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} struct N<X:C>(X); trait C{} impl C for u16{} enum O<T>{No,So(T)} fn any<T>()->T{loop{}} fn un<T:?Z>(){} trait Tr{type A; fn m();} impl<T> Tr for T{type A=T; fn m(){}} struct G<T>(T); impl<T> G<T>{const K:u8=0; fn h<U:?Z>(&self){}}",
    };
    inline for (.{
        "let c=|x:N<$>|();",
        "let x:N<$>;",
        "let x:O<N<$>>=O::No;",
        "let x:*const N<$>=any();",
        "any::<N<$>>();",
        "un::<N<$>>();",
        "let x=any::<*const u8>() as *const N<$>;",
        "<N<$> as Tr>::m();",
        "let x=G::<N<$>>::K;",
        "G(1u8).h::<N<$>>();",
        "let x:fn(N<$>)=any();",
        "let x:<N<$> as Tr>::A;",
    }) |body| {
        inline for (.{ "u16", "u8", "T", "P" }, .{
            null,               @as(?typed.Code, .unsatisfied_bound),
            .unsatisfied_bound, null,
        }) |with, want| {
            const at = comptime mem.indexOfScalar(u8, body, '$').?;
            t.row("fn f<T,P:C>(){" ++ body[0..at] ++ with ++ body[at + 1 ..] ++ "}", want);
        }
    }
    t.row("fn f(){let x:N<_>; x=any::<N<u16>>();}", null);
    t.row("fn f(){let c=||->N<u8>{loop{}};}", null);
    t.row("fn f(){un::<[str]>();}", .unsatisfied_bound);
    t.row("fn f(){let x:&(str,u8)=any();}", .unsatisfied_bound);
    t.row("fn f(){let x:&(u8,str)=any();}", null);
    try t.end();
}

test "rust.body a destructor is neither called nor named" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Sized{} #[lang=\"drop\"] trait Drop{fn drop(&mut self);} struct A; impl Drop for A{fn drop(&mut self){}} trait Own{fn drop(&mut self);} impl Own for u8{fn drop(&mut self){}} fn c<F>(f:F){} fn drop<T>(x:T){}",
    };
    // Every verdict is rustc's.
    inline for (.{
        "fn f(mut a:A){a.drop()}",
        "fn f(mut a:A){Drop::drop(&mut a)}",
        "fn f(mut a:A){<A as Drop>::drop(&mut a)}",
        "fn f(mut a:A){A::drop(&mut a)}",
        "fn f(){let g=A::drop;}",
        "fn f(mut a:A){(&mut a).drop()}",
        "fn f<T:Drop>(mut a:T){a.drop()}",
        "fn f<T:Drop>(){let g=T::drop;}",
        "fn f(){c(<A as Drop>::drop)}",
        "const F:fn(&mut A)=<A as Drop>::drop;",
    }) |row| t.row(row, .named_destructor);
    t.row("fn f(mut a:u8){Own::drop(&mut a); a.drop()}", null);
    t.row("fn f(a:A){drop(a)}", null);
    try t.end();
    var own: Table = .{ .after = " #[lang=\"sized\"] trait Sized{} struct A;" };
    own.row("#[lang=\"drop\"] trait Drop{fn drop(&mut self){unsafe{Drop::pin(self)}} fn pin(&mut self);}", null);
    own.row(
        "#[lang=\"drop\"] trait Drop{fn drop(&mut self); fn pin(&mut self);} impl Drop for A{fn drop(&mut self){unsafe{Drop::pin(self)}} fn pin(&mut self){}}",
        .named_destructor,
    );
    try own.end();
}

test "rust.body a path on an open type finds the traits in scope" {
    var table: Table = .{
        .after = " #[lang=\"sized\"] trait Sized{} trait D{fn make()->Self;} struct Z; impl D for u8{fn make()->u8{0}} impl D for Z{fn make()->Z{Z}}",
    };
    // Every verdict is rustc's.
    table.row("fn f()->u8{<_>::make()}", null);
    table.row("fn f()->u8{let g:fn()->u8=<_>::make; g()}", null);
    table.row("fn f(){let x=<_>::make(); let _y:u8=x;}", null);
    table.row("fn f(){<_>::make();}", .undecided_bound);
    table.row("fn f()->bool{<_>::make()}", .unsatisfied_bound);
    table.row("fn f()->u8{<_>::own()} impl Z{fn own()->u8{1}}", .no_method);
    table.row("fn f()->u8{<_>::make()} trait N{fn make()->Self;} impl N for u8{fn make()->u8{1}}", .ambiguous_method);
    // Only a bound names a member of a type without its trait.
    var of: Table = .{
        .after = " #[lang=\"sized\"] trait Sized{} trait N{type B; fn go();} struct A<T>(T); impl N for A<u8>{type B=u8; fn go(){}} impl N for u8{type B=u8; fn go(){}}",
    };
    of.row("fn f(){A::B::go();}", .ambiguous_member_type);
    of.row("fn f(){<A<u8> as N>::B::go();}", null);
    of.row("fn f<T:N>() where T::B:N{T::B::go();}", null);
    of.row("fn f<T:N>() where T::B:N,<T::B as N>::B:N{T::B::B::go();}", .ambiguous_member_type);
    of.row("fn f<T:N>() where T::B:N,<T::B as N>::B:N{<T::B as N>::B::go();}", null);
    try of.end();
    // The value of either member is the other one.
    var each: Table = .{ .after = " #[lang=\"sized\"] trait Sized{} trait P{type X;} trait Q{type Y;} fn b<T:P>(){}" };
    each.row("fn f<T:P<X=<T as Q>::Y>+Q<Y=<T as P>::X>>(){b::<T::X>();}", .endless_goal);
    each.row("fn f<T:P<X=<T as Q>::Y>+Q<Y=u8>>(x:T::X)->u8{x}", null);
    try each.end();
    // Each value names another one.
    var grows: Table = .{
        .after = " #[lang=\"sized\"] trait Sized{} trait P<'a>{type X;} trait M<T>{} fn b<T:P<'static>>(x:T::X){}",
    };
    grows.row("fn f<T:for<'a> P<'a,X=for<'b> fn(<T as P<'b>>::X)>>(x:<T as P<'static>>::X){b::<T>(x);}", .endless_goal);
    try grows.end();
    try table.end();
}

test "rust.body a closure is no part of its own signature or captures" {
    var table: Table = .{
        .after = " #[lang=\"sized\"] trait Sized{} #[lang=\"fn_once\"] #[rustc_paren_sugar] trait FnOnce<A>{#[lang=\"fn_once_output\"] type Output;} #[lang=\"fn_mut\"] #[rustc_paren_sugar] trait FnMut<A>:FnOnce<A>{} #[lang=\"fn\"] #[rustc_paren_sugar] trait Fn<A>:FnMut<A>{}" ++
            " enum O<T>{S(T),N} struct A<T:Fn()>{x:O<T>,b:u8} fn g<F:FnOnce(O<F>)>(_:F){} fn h<F:FnOnce(O<G>),G:FnOnce(u8)>(_:F,_:G){} fn u(x:&u8){}",
    };
    table.row("fn f(){g(|_|{});}", .closure_in_itself);
    table.row("fn f(){h(|_|{},|_|{});}", null);
    table.row("fn f(){let mut p=A{x:O::N,b:4}; let q=||u(&p.b); p.x=O::S(q);}", null);
    table.row("fn f(){let mut p=A{x:O::N,b:4}; let r=&p; let q=||{let s=r;}; p.x=O::S(q);}", .mismatched_types);
    table.row("fn f(){let r=5; let q=||u(&r); let p=A{x:O::S(q),b:4};}", null);
    try table.end();
}

test "rust.body a goal that waits for itself has no end" {
    var table: Table = .{
        .after = " #[lang=\"sized\"] trait Sized{} struct Z; fn any<T>()->T{loop{}} fn ask<L:Tr<R>,R>(l:L,r:R){}" ++
            " trait Tr<R>:Sized{type P:Tr<R,P=Self>;} trait In<L:Tr<R>,R>:Tr<R,P=<L::P as Tr<R>>::P>{} impl<L,R> In<L,R> for R where L:Tr<R>,R:Tr<R,P=<L::P as Tr<R>>::P>{} impl<L,R> Tr<R> for L where L:Tr<R>,R:In<L,R>{type P=R;}",
    };
    table.row("fn f<X:Tr<Z,P=X>>(x:X){ask::<X,Z>(x,Z)}", null);
    table.row("fn f(){ask::<_,Z>(1u8,Z)}", .endless_goal);
    try table.end();
}

test "rust.body dereferencing ends at the recursion limit" {
    const after =
        " #[lang=\"sized\"] trait Sized{} #[lang=\"deref\"] trait Deref{#[lang=\"deref_target\"] type Target; fn deref(&self)->&Self::Target;} struct W<T>(T); impl<T> Deref for W<T>{type Target=W<W<T>>; fn deref(&self)->&W<W<T>>{loop{}}} struct Z; impl Z{fn m(&self){}}";
    var table: Table = .{ .after = after };
    table.row("fn f(w:W<u8>){w.none();}", .endless_deref);
    table.row("fn f(w:W<u8>){w.none;}", .endless_deref);
    table.row("fn f(w:W<u8>){w();}", .endless_deref);
    table.row("fn f(w:&W<u8>)->&Z{w}", .endless_deref);
    try table.end();
    // As many steps as the limit are allowed.
    var four: Table = .{ .before = "#![recursion_limit=\"4\"]", .after = after };
    four.row("fn f(z:&&&&Z){z.m();}", null);
    four.row("fn f(z:&&&&&Z){z.m();}", .endless_deref);
    try four.end();
}

test "rust.body inference learns from every goal that has one answer" {
    const decl =
        \\ #[lang="sized"] trait Sized{} #[lang="copy"] trait Copy{} impl Copy for u8{}
        \\ enum Option<T>{Some(T),None} use Option::*;
        \\ #[lang="fn_once"] trait FnOnce<A>{#[lang="fn_once_output"] type Output;} #[lang="fn_mut"] trait FnMut<A>:FnOnce<A>{}
        \\ trait From<T>{} trait Into<T>{fn into(self)->T;} impl<T,U:From<T>> Into<U> for T{fn into(self)->U{loop{}}} impl From<u8> for u16{} impl From<u8> for u32{}
        \\ trait Iterator{type Item; fn map<B,F:FnMut<(Self::Item,),Output=B>>(self,f:F)->Map<Self,F> where Self:Sized{Map(self,f)} fn collect<B:FromIterator<Self::Item>>(self)->B where Self:Sized{loop{}}}
        \\ struct Map<I,F>(I,F); impl<B,I:Iterator,F:FnMut<(I::Item,),Output=B>> Iterator for Map<I,F>{type Item=B;} struct Bytes; impl Iterator for Bytes{type Item=u8;}
        \\ struct Vec<T>(T); trait FromIterator<A>{} impl<T> FromIterator<T> for Vec<T>{}
        \\ enum Flow<B,C>{Stop(B),Go(C)} trait Try{type Output;} impl<B,C> Try for Flow<B,C>{type Output=C;} impl<B,C> Flow<B,C>{fn stop(self)->Option<B>{loop{}}}
        \\ trait Mark{} impl Mark for u8{} impl Mark for u16{} trait Pick<A>{} impl<B:Mark> Pick<Flow<B,u8>> for Vec<u8>{} impl<B:Mark> Pick<Vec<B>> for Vec<u16>{} fn pick<I:Iterator,A>(i:I)->A where Vec<I::Item>:Pick<A>{loop{}}
        \\ struct Wrap<B>(B); trait Name{type Id;} impl<B:Mark> Name for Wrap<B>{type Id=Flow<B,u8>;} trait Pair<A>{} impl<B> Pair<Flow<B,u8>> for Vec<Flow<B,u8>>{} impl Pair<u8> for Vec<u8>{} fn pair<W:Name,A>(w:W)->A where Vec<W::Id>:Pair<A>{loop{}} fn wrap<B>()->Wrap<B>{loop{}}
        \\ trait Len:Iterator{} struct Own<T>(T); impl<T> Iterator for Own<T>{type Item=T;} impl<T> Len for Own<T>{}
        \\ trait Put<A,I>{fn put(&self,i:I);} impl<T,I:Iterator<Item=T>> Put<T,I> for Vec<T>{default fn put(&self,i:I){}} impl<T,I:Len<Item=T>> Put<T,I> for Vec<T>{default fn put(&self,i:I){}} impl<T> Put<T,Own<T>> for Vec<T>{fn put(&self,i:Own<T>){}}
        \\ fn put<T,A,I>(v:&Vec<T>,i:I) where Vec<T>:Put<A,I>{} fn empty<T>()->Vec<T>{loop{}}
        \\ trait Any<A>{fn any(&self);} impl<T,A> Any<A> for Vec<T>{default fn any(&self){}} impl<T> Any<u8> for Vec<T>{fn any(&self){}} fn any<T,A>(v:Vec<T>) where Vec<T>:Any<A>{}
        \\ trait Two<A>{fn two(&self);} impl<T> Two<u8> for Vec<T>{default fn two(&self){}} impl<T> Two<u16> for Vec<T>{default fn two(&self){}} fn two<T,A>(v:Vec<T>) where Vec<T>:Two<A>{}
        \\ trait Sib<A,U>{fn sib(&self);} impl<T> Sib<T,u8> for Vec<T>{fn sib(&self){}} impl<T> Sib<T,u16> for Vec<T>{fn sib(&self){}} impl<T,U> Sib<T,U> for Vec<T>{default fn sib(&self){}} fn sib<T,A,U>(v:Vec<T>,u:&U)->A where Vec<T>:Sib<A,U>{loop{}} fn blank<T>()->T{loop{}}
        \\ trait Bis<A,U>{fn bis(&self);} impl<T,U> Bis<T,U> for Vec<T>{default fn bis(&self){}} impl<T> Bis<T,u8> for Vec<T>{fn bis(&self){}} impl<T> Bis<T,u16> for Vec<T>{fn bis(&self){}} fn bis<T,A,U>(v:Vec<T>,u:&U)->A where Vec<T>:Bis<A,U>{loop{}}
        \\ trait Odd<A,U>{} impl<T> Odd<T,u8> for Vec<T>{} impl<T> Odd<u16,u16> for Vec<T>{} fn odd<T,A,U>(v:Vec<T>,u:&U)->A where Vec<T>:Odd<A,U>{loop{}}
        \\ trait Tag{type A;type B;} impl<T> Tag for Vec<T>{default type A=u32;default type B=u32;} impl<T:Copy> Tag for Vec<T>{default type A=u16;} impl Tag for Vec<u8>{}
        \\ trait Prim{type Raw;} impl<T> Prim for Own<T>{type Raw=T;} struct Cell<T>(T); struct Atom<T:Prim>(Cell<T::Raw>); struct Node{next:Atom<Own<Node>>} fn sized<T>(t:&T){}
        \\ fn last<U:Iterator>(l:Option<U::Item>,i:U)->Option<U::Item>{l} fn call<A,F:FnOnce<A>>(f:F,a:A)->F::Output{loop{}}
        \\ fn drive<I:Iterator,F:FnMut<(I::Item,),Output=R>,R:Try<Output=()>>(i:I,f:F)->R{loop{}}
        \\ fn each<I:Iterator,F:FnMut<(I::Item,),Output=()>>(i:I,f:&mut F){}
    ;
    const sound = [_][]const u8{
        // The closure's result holds a variable that the goal does not show.
        "fn f(b:Bytes)->Vec<Option<u8>>{b.map(|_| None).collect()}",
        "fn f(b:Bytes)->Vec<Option<u8>>{b.map(|_| None).collect::<Vec<_>>()}",
        // An alias that waits for a variable leaves the rest of its goal to teach it.
        "fn f(b:Bytes)->Vec<u16>{b.map(|x| x.into()).collect()}",
        "fn f<I:Iterator>(i:I)->Vec<Flow<I::Item,u8>>{let v=i.map(|x| Flow::Stop(x)).collect(); v}",
        "fn f<I:Iterator>(i:I)->Option<I::Item>{drive(i,|x| Flow::Stop(x)).stop()}",
        // The value of an alias says which impl is meant, although the impl's condition is open.
        "fn f(b:Bytes)->Option<u8>{pick(b).stop()}",
        // Two impls fit until the alias, which has one impl, is a goal of its own.
        "fn f()->Option<u8>{pair(wrap()).stop()}",
        // A bound declares a value that waits for a variable.
        "fn f<T,E:From<T>>(i:T)->Res<(T,Option<T>),E>{run(same((dig,opt(dig))),i)} enum Res<T,E>{Ok(T),Err(E)} trait Parser<I>{type Output;type Error;} impl<I,O,E,F:FnMut<(I,),Output=Res<(I,O),E>>> Parser<I> for F{type Output=O;type Error=E;} impl<I,E,A:Parser<I,Error=E>,B:Parser<I,Error=E>> Parser<I> for (A,B){type Output=(A::Output,B::Output);type Error=E;} struct Opt<F>(F); impl<I,F:Parser<I>> Parser<I> for Opt<F>{type Output=Option<F::Output>;type Error=F::Error;} fn dig<T,E:From<T>>(_:T)->Res<(T,T),E>{loop{}} fn opt<I,F:Parser<I>>(f:F)->impl Parser<I,Output=Option<F::Output>,Error=F::Error>{Opt(f)} fn same<I,O,E,F:Parser<I,Output=O,Error=E>>(f:F)->impl Parser<I,Output=O,Error=E>{f} fn run<I,P:Parser<I>>(_:P,_:I)->Res<P::Output,P::Error>{loop{}}",
        // An impl's header names an alias of the parameter that the result decides.
        "fn f<A:Ar>(s:&[A::Item])->Small<A>{small(s)} trait Ar{type Item;} struct Small<A:Ar>(A); impl<A:Ar> From<&[A::Item]> for Small<A>{} fn small<T,A:Ar>(t:T)->Small<A> where Small<A>:From<T>{loop{}}",
        // Impls that specialize one another agree on what the general one teaches.
        "fn f<I:Iterator>(i:I)->Vec<I::Item>{let v=empty(); put(&v,i); v}",
        "fn f<I:Len>(i:I)->Vec<I::Item>{let v=empty(); put(&v,i); v}",
        "fn f<T>(i:Own<T>)->Vec<T>{let v=empty(); put(&v,i); v}",
        "fn f(v:Vec<u8>){any::<u8,u8>(v)}",
        // The impls agree on one argument while another is open, in either order of declaration.
        "fn f(v:Vec<Flow<u8,u8>>)->(Option<u8>,u16){let u=blank(); let b=sib(v,&u).stop(); (b,u)}",
        "fn f(v:Vec<Flow<u8,u8>>)->(Option<u8>,u16){let u=blank(); let b=bis(v,&u).stop(); (b,u)}",
        // An item that the chosen impl leaves out comes from the nearest one that has it.
        "fn f(a:<Vec<u8> as Tag>::A)->u16{a}",
        "fn f(b:<Vec<u8> as Tag>::B)->u32{b}",
        // A function's signature names an alias of its own open parameter.
        "fn f<I:Iterator>(i:I,a:I::Item)->Option<I::Item>{call(last,(Some(a),i))}",
        // The bound on what a reference points at types the closure behind it.
        "fn f<I:Iterator<Item=Bytes>>(i:I){each(i,&mut |x| {x.map(|y| y);})}",
        "fn f(){own().map(|x| x.map(|y| y));} fn own()->impl Iterator<Item=Bytes>{blank::<Own<Bytes>>()}",
        // The type written on a closure's parameter says what the items are.
        "fn f(){hunt(blank::<Own<_>>(),|x:&Flow<u8,u8>| {}).stop();} fn hunt<I:Iterator,F:for<'a> FnMut<(&'a I::Item,),Output=()>>(i:I,f:F)->I::Item{loop{}}",
        // A cast to a pointer fixes what its operand leaves open.
        "fn f()->*const [u8]{&[] as *const [u8]}",
        // The type holds itself behind an alias.
        "fn f(n:Node){sized(&n)}",
    };
    const broken = [_][]const u8{
        "fn f(b:Bytes)->Vec<Option<u8>>{b.map(|_| Some(true)).collect()}",
        "fn f(b:Bytes){each(b,&mut |x| {x.map(|y| y);})}",
        "fn f(b:Bytes){each(b,&mut |x,y| {})}",
        "fn f(b:Bytes){b.map(|_| None).collect::<Vec<_>>();}",
        "fn f(b:Bytes)->Vec<bool>{b.map(|x| x.into()).collect()}",
        "fn f(b:Bytes){b.map(|x| x.into()).collect::<Vec<_>>();}",
        "fn f(b:Bytes)->Option<u8>{drive(b,|x| Flow::Go(x)).stop()}",
        // The finer impl alone says u8, and two impls without an order say two things.
        "fn f(v:Vec<u8>){any(v)}",
        "fn f<I:Iterator>(i:I)->Option<I::Item>{call(last,(Some(1u8),i))}",
        "fn f(v:Vec<u8>){two(v)}",
        "fn f(a:<Vec<u8> as Tag>::A)->u32{a}",
    };
    var table: Table = .{ .after = decl };
    inline for (.{ sound, broken }, .{ false, true }) |cases, refused| for (cases) |source| table.row(source, refused);
    // One of the impls says something else, so the receiver stays unknown.
    table.row(
        "fn f(v:Vec<Flow<u8,u8>>)->(Option<u8>,u8){let u=blank(); let b=odd(v,&u).stop(); (b,u)}",
        error.InferredMethodReceiver,
    );
    try table.end();
}

test "rust.body a bound on an associated type is one on the parameter that it equals" {
    var table: Table = .{
        .after = " #[lang=\"sized\"] trait Sized{} trait De:Sized{fn read()->Self; fn go(&self){}} trait Own{type Owned;}",
    };
    table.row("fn f<T:Own<Owned=U>,U>()->U where T::Owned:De{U::read()}", null);
    table.row("fn f<T:Own<Owned=U>,U>()->U where T::Owned:De{T::Owned::read()}", null);
    table.row("fn f<T:Own<Owned=U>,U>(u:U) where T::Owned:De{u.go()}", null);
    table.row("fn f<T:Own<Owned=U>,U>(u:T::Owned) where T::Owned:De{u.go()}", null);
    table.row("fn f<T:Own<Owned=U>,U,V>(v:V) where T::Owned:De{v.go()}", .no_method);
    table.row("fn f<T:Own,U>(u:U) where T::Owned:De{u.go()}", .no_method);
    try table.end();
}

test "rust.body types that hold each other around an unknown one are asked about once each" {
    const decl =
        \\ #[lang="sized"] trait Sized{} auto trait Send{} auto trait Sync{} struct P<T>(*const T); fn any<T>()->T{loop{}} fn need<T:Send>(t:&T){} trait Is<T>{} impl<T> Is<T> for T{}
        \\ impl<T:Send+Sync> Send for P<T>{} impl<T:Send+Sync> Sync for P<T>{} impl<T> !Send for *const T{} impl<T> !Sync for *const T{}
        \\ struct A<R>(P<A<R>>,P<B<R>>,P<C<R>>,P<D<R>>,P<E<R>>,P<F<R>>,P<G<R>>,P<H<R>>, R); struct B<R>(P<A<R>>,P<B<R>>,P<C<R>>,P<D<R>>,P<E<R>>,P<F<R>>,P<G<R>>,P<H<R>>, R); struct C<R>(P<A<R>>,P<B<R>>,P<C<R>>,P<D<R>>,P<E<R>>,P<F<R>>,P<G<R>>,P<H<R>>, R); struct D<R>(P<A<R>>,P<B<R>>,P<C<R>>,P<D<R>>,P<E<R>>,P<F<R>>,P<G<R>>,P<H<R>>, R); struct E<R>(P<A<R>>,P<B<R>>,P<C<R>>,P<D<R>>,P<E<R>>,P<F<R>>,P<G<R>>,P<H<R>>, R); struct F<R>(P<A<R>>,P<B<R>>,P<C<R>>,P<D<R>>,P<E<R>>,P<F<R>>,P<G<R>>,P<H<R>>, R); struct G<R>(P<A<R>>,P<B<R>>,P<C<R>>,P<D<R>>,P<E<R>>,P<F<R>>,P<G<R>>,P<H<R>>, R); struct H<R>(P<A<R>>,P<B<R>>,P<C<R>>,P<D<R>>,P<E<R>>,P<F<R>>,P<G<R>>,P<H<R>>, R);
    ;
    const known = "fn f(){let a=any::<A<u8>>(); need(&a);}" ++ decl;
    const later = "fn f(){let a=any(); need(&a); let b:A<u8>=a;}" ++ decl;
    try testing.expectEqual(null, try check(known));
    const asked = (try tries("fn f(){let a=any::<A<_>>(); need(&a); let b:A<u8>=a;}" ++ decl)).proofs;
    try testing.expectEqual(null, try check(later));
    // 89 when this was written. The number of paths before each answer was kept ran out of the work a goal may do.
    if (asked > 300) debug.print("{d} proofs\n", .{asked});
    try testing.expect(asked <= 300);
    // What lacks the bound is still found, whichever type of the circle has it.
    try testing.expectEqual(
        .unsatisfied_bound,
        try check("fn f(){let a=any::<A<_>>(); need(&a); let b:A<*const u8>=a;}" ++ decl),
    );
}

test "rust.body bounds whose subjects are each other's associated types are not asked about in every order" {
    // Whether `<T as M>::O` is some other type leads through every such bound back to itself.
    const decl =
        \\ #[lang="sized"] trait Sized{} #[lang="copy"] trait Copy{} trait From<T>{fn from(t:T)->Self;} trait M<R=Self>{type O;} trait P{type O;}
        \\ trait Int:Copy+From<bool>{fn or(self,o:Self)->Self; fn cut<R>(self,r:R)->Self where Self:Cut<R>;} trait Cut<R>{}
        \\ trait S:Int+Cut<u8>+Cut<u16>+M<Self,O=Self>+P<O=Self>{} trait U:Int+Cut<u8>+Cut<u16>+M<Self,O:S>+P<O:S>{}
    ;
    const asked =
        try normalizations(
            "fn f<A:U+From<B>,B:U+From<C>,C:U>(b:B,c:C)->A{A::from(b).or(A::from(B::from(c))).or(A::from(b.cut(1u8))).cut(2u16)}" ++ decl,
        );
    // 1,503 when this was written.
    if (asked > 3_000) debug.print("{d} normalizations\n", .{asked});
    try testing.expect(asked <= 3_000);
}

test "rust.body an impl in a crate that uses this one settles nothing here" {
    const dep =
        \\ fn f(x:&u8){x.same(any())} #[lang="sized"] pub trait Sized{} pub fn any<T>()->T{loop{}}
        \\ pub trait Same<T>{fn same(&self,o:T);} impl Same<u8> for u8{fn same(&self,o:u8){}}
    ;
    const user = "fn f(x:&u8){x.same(dep::any())} use dep::Same; struct V; impl Same<V> for u8{fn same(&self,o:V){}}";
    try testing.expectEqual(null, try within(dep, user));
    try testing.expectEqual(.undecided_bound, try across(dep, user));
    // A crate of procedural macros is not part of the program that uses it, and neither is what it uses.
    const macros = "#[lang=\"sized\"] trait Sized{} impl u8{pub fn two(&self){}} ";
    const call = "fn f(x:&u8){x.two()} use dep as _;";
    try testing.expectEqual(null, try across(macros, call));
    try testing.expectEqual(.no_method, try across(macros ++ "#[proc_macro] pub fn m(i:u8)->u8{i}", call));
}

test "rust.body impls that specialize one another settle what they agree on" {
    const decl =
        \\ #[lang="sized"] trait Sized{} trait It{type Item;} trait Tl:It{} trait Ra{} trait Rc:Ra{}
        \\ struct Vec<T>(T); struct Into<T>(T); impl<T> It for Into<T>{type Item=T;} impl<T> Tl for Into<T>{}
        \\ trait Ext<T,I>{fn ext(&mut self,i:I);} fn new<T>()->Vec<T>{loop{}}
        \\ impl<T,I:It<Item=T>> Ext<T,I> for Vec<T>{default fn ext(&mut self,i:I){}}
        \\ impl<T,I:Tl<Item=T>> Ext<T,I> for Vec<T>{default fn ext(&mut self,i:I){}}
        \\ impl<T> Ext<T,Into<T>> for Vec<T>{fn ext(&mut self,i:Into<T>){}}
        \\ struct Zip<A,B>(A,B); trait Z<A,B>{type Item;fn nth(&mut self)->Option<Self::Item>;fn sup(&mut self)->Option<Self::Item>;} enum Option<T>{Some(T),None}
    ;
    const zip =
        \\ impl<A,B> Zip<A,B>{fn all(&mut self)->Option<(A::Item,B::Item)> where A:It,B:It{loop{}}}
        \\ impl<A:It,B:It> Z<A,B> for Zip<A,B>{type Item=(A::Item,B::Item);default fn nth(&mut self)->Option<(A::Item,B::Item)>{self.all()} default fn sup(&mut self)->Option<(A::Item,B::Item)>{self.all()}}
        \\ impl<A:Ra+It,B:Ra+It> Z<A,B> for Zip<A,B>{default fn nth(&mut self)->Option<Self::Item>{self.all()}}
        \\ impl<A:Rc+It,B:Rc+It> Z<A,B> for Zip<A,B>{fn nth(&mut self)->Option<Self::Item>{self.all()}}
    ;
    var table: Table = .{ .after = decl };
    for ([_]struct { []const u8, bool }{
        .{ "fn f<T>(i:Into<T>)->Vec<T>{let mut v=new(); v.ext(i); v}", false },
        .{ "fn f(i:Into<u8>)->Vec<u8>{let mut v=new(); v.ext(i); v}", false },
        .{ "fn f(i:Into<u8>)->Vec<u16>{let mut v=new(); v.ext(i); v}", true },
        .{ zip, false },
    }) |case| table.row(case[0], case[1]);
    try table.end();
}

test "rust.body a condition says what an associated type in an impl's header is" {
    const decl =
        \\ #[lang="sized"] trait Sized{} trait To{type Into;} trait P{type Item;} trait C<I>{type R;}
        \\ trait Fold<T>{type Out;fn done(self)->Self::Out;} struct Fm<C,F,R>(C,F,R);
        \\ struct N;struct G;struct K;impl P for N{type Item=u8;} impl To for G{type Into=N;} impl C<u8> for K{type R=u16;}
    ;
    const fold =
        "impl<T,U:P,C:self::C<U::Item>,F:To<Into=U>> Fold<T> for Fm<C,F,C::R>{type Out=C::R;fn done(self)->Self::Out{self.2}} ";
    var table: Table = .{ .after = decl };
    for ([_]struct { []const u8, bool }{
        .{ fold, false },
        .{ "fn f(x:Fm<K,G,u16>)->u16{<Fm<K,G,u16> as Fold<u8>>::done(x)} " ++ fold, false },
        .{ "fn f(x:Fm<K,G,u32>)->u16{<Fm<K,G,u32> as Fold<u8>>::done(x)} " ++ fold, true },
    }) |case| table.row(case[0], case[1]);
    try table.end();
}

test "rust.body an object with for<'a> takes what holds for every lifetime" {
    const decl =
        \\ #[lang="sized"] trait Sized{} #[lang="unsize"] trait Unsize<T:?Sized>{} #[lang="tuple_trait"] trait Tuple{}
        \\ #[lang="fn_once"] #[rustc_paren_sugar] trait FnOnce<A:Tuple>{#[lang="fn_once_output"] type Output;} #[lang="fn_mut"] #[rustc_paren_sugar] trait FnMut<A:Tuple>:FnOnce<A>{} #[lang="fn"] #[rustc_paren_sugar] trait Fn<A:Tuple>:FnMut<A>{}
        \\ fn call<R>(_:&dyn Fn(&u8)->R)->R{loop{}} fn get(x:&u8)->u8{*x} fn wide(x:&u16)->u8{0} fn long(x:&'static u8)->u8{0}
        \\ struct Own<T:?Sized>(*const T); #[lang="coerce_unsized"] trait CoerceUnsized<T>{} impl<T:?Sized+Unsize<U>,U:?Sized> CoerceUnsized<Own<U>> for Own<T>{} fn own<T>(x:T)->Own<T>{loop{}}
        \\ trait Send{} impl Send for u8{} trait P<'a>{fn put(&self,x:&'a u8)->&'a u8;} struct S; impl<'a> P<'a> for S{fn put(&self,x:&'a u8)->&'a u8{x}} fn takes(_:&dyn for<'a> P<'a>){}
        \\ fn two(_:&dyn Fn(&u8,&'static u8)->u8)->u8{0} fn half(_:&u8,_:&'static u8)->u8{0} fn both(_:&'static u8,_:&'static u8)->u8{0}
        \\ fn by<'x>(_:&dyn Fn(&u8,&'x u8)->u8)->u8{0} fn own2<'x:'x>(_:&u8,_:&'x u8)->u8{0} fn own1<'x:'x>(_:&'x u8,_:&'x u8)->u8{0}
        \\ trait G<T>{} struct No<T>(T); impl<T> G<T> for No<T>{} fn none<T>()->No<T>{loop{}}
        \\ struct U; impl P<'static> for U{fn put(&self,x:&'static u8)->&'static u8{x}} struct V<'v>(&'v u8); impl<'v> P<'v> for V<'v>{fn put(&self,x:&'v u8)->&'v u8{x}}
    ;
    const cases = [_]struct { []const u8, ?typed.Code }{
        .{ "fn f()->u8{call(&get)}", null },
        // The bound on the parameter of `hint` says which `m` it is before `g` is called, so the argument loses a
        // reference.
        .{
            "fn f(n:&u16){trait Q{fn m(&self);} impl Q for u16{fn m(&self){}} impl<T:Q> Q for &T{fn m(&self){}} fn hint<T,F:FnOnce(&T)>(f:F)->F{f} let g=hint::<u16,_>(Q::m); g(&n)}",
            null,
        },
        .{
            "fn f(n:&u16){trait Q{fn m(&self);} impl Q for u16{fn m(&self){}} impl<T:Q> Q for &T{fn m(&self){}} fn hint<T,F:FnOnce(&T)>(f:F)->F{f} let g=hint::<&u16,_>(Q::m); g(&n)}",
            null,
        },
        .{
            "fn f(n:u16){trait Q{fn m(&self);} impl Q for u16{fn m(&self){}} impl<T:Q> Q for &T{fn m(&self){}} fn hint<T,F:FnOnce(&T)>(f:F)->F{f} let g=hint::<&u16,_>(Q::m); g(&n)}",
            .mismatched_types,
        },
        .{ "fn f()->u8{call(&|x|*x)}", null },
        .{ "fn f()->u8{call(&|x:&u8|*x)}", null },
        .{ "fn f(k:u8)->u8{call(&|x|get(x)+k)}", null },
        .{ "fn f()->Own<dyn Fn(&u8)->u8>{own(|x|*x)}", null },
        .{ "fn f<F:Fn(&u8)->u8>(g:F)->Own<dyn Fn(&u8)->u8>{own(g)}", null },
        // Only the object, behind two structs, says what the value is of.
        .{ "fn f()->Own<Own<dyn G<u8>>>{own(own(none()))}", null },
        .{ "fn f()->Own<Own<dyn G<u8>>>{own(own(none::<u16>()))}", .unsatisfied_bound },
        .{ "fn f<'x>(d:&dyn for<'a> P<'a>,x:&'x u8)->&'x u8{takes(d); d.put(x)}", null },
        .{ "fn f(){takes(&S)}", null },
        .{ "fn f()->u8{call(&wide)}", .call_inputs },
        .{ "fn f()->u8{call(&long)}", .unsatisfied_bound },
        .{ "fn f<'x>(p:fn(&'x u8)->u8)->u8{call(&p)}", .unsatisfied_bound },
        .{ "fn f(p:fn(&u8)->u8)->u8{call(&p)}", null },
        // Two closures meet in a pointer, which keeps what each says of its lifetimes.
        .{ "fn f(c:u8)->u8{let g=match c{0=>|x:&u8|*x,_=>|x:&u8|1u8}; call(&g)}", null },
        .{ "fn f(c:u8)->u8{let g=match c{0=>|x:&u8|*x,_=>get}; call(&g)}", null },
        .{ "fn f(c:u8)->u8{let g=match c{0=>|x:&'static u8|*x,_=>|x:&'static u8|1u8}; call(&g)}", .unsatisfied_bound },
        .{ "fn f()->u8{two(&half)}", null },
        .{ "fn f()->u8{two(&both)}", .unsatisfied_bound },
        .{ "fn f<'x>()->u8{by(&own2::<'x>)}", null },
        .{ "fn f<'x>()->u8{by(&own1::<'x>)}", .unsatisfied_bound },
        .{ "fn f(p:fn(&u8,&'static u8)->u8)->u8{two(&p)}", null },
        .{ "fn f(p:fn(&'static u8,&u8)->u8)->u8{two(&p)}", .unsatisfied_bound },
        .{ "fn f(g:fn(&u8,&'static u8)){h(g)} fn h<F:Fn(&u8,&u8)>(f:F){}", .unsatisfied_bound },
        .{ "fn f(p:fn(&u8)->u8)->fn(&'static u8)->u8{p}", null },
        .{ "fn f()->fn(&'static u8)->u8{get}", null },
        .{ "fn f()->fn(&'static u8)->u8{|x:&u8|*x}", null },
        .{ "fn f(p:fn(&u16)->u8)->fn(&'static u8)->u8{p}", .mismatched_types },
        .{ "fn f(){takes(&U)}", .unsatisfied_bound },
        .{ "fn f<'x>(v:&V<'x>){takes(v)}", .unsatisfied_bound },
        .{ "fn f()->u16{call::<u16>(&get)}", .projection_mismatch },
        .{ "fn f<F:Fn(&u16)->u8>(g:F)->Own<dyn Fn(&u8)->u8>{own(g)}", .unsatisfied_bound },
        .{ "fn f(){takes(&1u8)}", .unsatisfied_bound },
    };
    var table: Table = .{ .after = decl };
    for (cases) |case| table.row(case[0], case[1]);
    try table.end();
}

test "rust.body coerce arms, operands and tuple parts to the type that is wanted there" {
    const defs =
        " #[lang=\"sized\"] trait S{} #[lang=\"deref\"] trait D{#[lang=\"deref_target\"] type Target;fn deref(&self)->&Self::Target;}" ++
        " #[lang=\"eq\"] trait Eq<R=Self>{fn eq(&self,r:&R)->bool;fn ne(&self,r:&R)->bool{loop{}}} impl<A:Eq<B>,B> Eq<&B> for &A{fn eq(&self,r:&&B)->bool{loop{}}}" ++
        " struct V; struct W; impl D for V{type Target=W;fn deref(&self)->&W{loop{}}} fn w(x:&W){} fn a(x:&mut u8){} fn b(x:&mut u8){} fn c(x:&u8){} fn p(f:fn(&mut u8)){}" ++
        " trait I{type X;} struct H<T>{x:T} impl I for u8{type X=H<u8>;} impl I for u16{type X=(&'static u8,u8);} fn two<T:I>(_:T,_:T::X){}";
    const cases = [_]struct { []const u8, ?typed.Code }{
        .{ "fn f(x:bool){p(if x {a} else {b})}", null },
        .{ "fn f(x:bool,i:&mut u8){(match x {true=>a,false=>b})(i)}", null },
        .{ "fn f(x:bool){let g=if x {a} else {c};}", .mismatched_types },
        // Values that nothing gives a type agree on lifetimes too: each of these serves as the other, yet they are two
        // types.
        .{
            "fn f(x:bool,p:for<'a,'b>fn(&'a u8,&'b u8),q:for<'a>fn(&'a u8,&'a u8)){let g=if x {p} else {q};}",
            .mismatched_types,
        },
        .{
            "fn f(x:bool,p:for<'a,'b>fn(&'a u8,&'b u8),q:for<'a>fn(&'a u8,&'a u8)){let g=match x{true=>q,false=>p};}",
            .mismatched_types,
        },
        .{
            "fn f(x:bool,p:for<'a,'b>fn(&'a u8,&'b u8)){fn j<'a>(_:&'a u8,_:&'a u8){} let g=[p,j];}",
            .mismatched_types,
        },
        .{ "fn f(x:bool,p:for<'a,'b>fn(&'a u8,&'b u8),q:for<'c,'d>fn(&'d u8,&'c u8)){let g=if x {p} else {q};}", null },
        .{
            "fn f(x:bool,p:for<'a,'b>fn(&'a u8,&'b u8),q:for<'a>fn(&'a u8,&'a u8)){let g:for<'a>fn(&'a u8,&'a u8)=if x {p} else {q};}",
            null,
        },
        .{ "fn f(){fn i(_:&u8,_:&u8){} fn j<'a>(_:&'a u8,_:&'a u8){} let g=[i,j];}", null },
        // What lies before or beside another value has a known size, though no value ever comes.
        .{ "fn f(){let [ref x]; let _:&str=x;}", .unsatisfied_bound },
        .{ "fn f(){let (ref x,ref y); let _:&str=x; let _:&u8=y;}", .unsatisfied_bound },
        .{ "fn f(){let ((ref x,ref y),ref z); let _:&u8=x; let _:&str=y; let _:&u8=z;}", .unsatisfied_bound },
        .{ "fn f(){let (ref x,ref y); let _:&u8=x; let _:&str=y;}", null },
        .{ "fn f(){let ref x; let _:&str=x;}", null },
        // Behind any number of references.
        .{ "fn f(x:&V){w(&x)}", null },
        .{ "fn f(x:&V){w(&&&x)}", null },
        .{ "fn f(x:&H<u8>){w(&x)}", .mismatched_types },
        // A borrowed value is no coercion site, but its parts are.
        .{ "fn f(x:&V){let _:&(&W,u8)=&(x,1u8);}", null },
        .{ "fn f(x:&V){let _:&(u8,&W)=&{(1u8,x)};}", null },
        .{ "fn f(x:&V){let t=(x,1u8); let _:&(&W,u8)=&t;}", .mismatched_types },
        // The one impl for references says that the right side is a shared one.
        .{ "fn f<K:Eq>(x:K,y:&mut K)->bool{&x==y}", null },
        .{ "fn f<K:Eq>(x:K,y:K)->bool{&x==y}", .mismatched_types },
        // An associated type is known by its value, in a parameter and in an argument.
        .{ "fn f(x:&<u8 as I>::X)->u8{x.x}", null },
        .{ "fn f(x:&'static mut u8){two(1u16,(x,1))}", null },
        // The bounds of an associated type say what is behind it.
        .{ "fn f<M:G>(x:M::P<H<u8>>)->u8{x.x} trait G{type P<T>:D<Target=T>;}", null },
        .{ "fn f<M:G>(x:&M::P)->u8{x.x} trait G{type P;}", .no_field },
    };
    var table: Table = .{ .after = defs };
    inline for (cases) |case| table.row(case[0], case[1]);
    try table.end();
}

test "rust.body a macro in a body names an associated type of the function's parameter" {
    const defs = " #[lang=\"sized\"] trait S{} trait Ar{type I; type J:Ar;} fn size<T>()->usize{0}";
    const macro = "macro_rules! m{($($t:tt)*)=>{$($t)*}} ";
    var table: Table = .{ .before = macro, .after = defs };
    inline for (.{
        "fn f<A>()->usize where A:Ar{m!(size::<A::I>())}",
        "impl<A:Ar> V<A>{fn f()->usize{m!(size::<(A::I,<A::J as Ar>::I)>())}} struct V<A:Ar>(A);",
        "fn f<A:Ar>()->usize{m!(size::<<A as Ar>::J>())}",
    }) |text| table.row(text, null);
    try table.end();
}

test "rust.body the last expression after expansion is the value of the block" {
    const defs = " struct V; #[lang=\"sized\"] trait S{}";
    const macros =
        "macro_rules! id{($($t:tt)*)=>{$($t)*}} macro_rules! no{()=>{}} macro_rules! two{($e:expr)=>{id!{$e} no!{}}} ";
    var table: Table = .{ .before = macros, .after = defs };
    inline for (.{
        .{ "fn f()->V{id!{V} no!{}}", null },
        .{ "fn f()->u8{let x=1u8; two!{{x}}}", null },
        .{ "fn f(b:bool)->u8{if b {1} else {2} no!{}}", null },
        .{ "fn f()->V{id!{V} no!{} ;}", .mismatched_types },
        .{ "fn f()->V{id!{V} no!();}", .mismatched_types },
        .{ "fn f()->V{two!{V};}", .mismatched_types },
        .{ "fn f()->V{id!{V} fn g(){}}", .mismatched_types },
    }) |case| table.row(case[0], case[1]);
    try table.end();
}

test "rust.body a macro takes the word self from its caller" {
    const defs = " struct V(u8); #[lang=\"sized\"] trait S{} #[lang=\"copy\"] trait C{} impl C for u8{}";
    const macro =
        "macro_rules! m{(&$s:ident=>$e:expr)=>{fn f(&$s)->u8{$e}}; (mut $s:ident=>$e:expr)=>{fn f(mut $s)->u8{$s.0=1;$e}}; ($s:ident=>$e:expr)=>{fn f($s:&Self)->u8{$e}}} ";
    var table: Table = .{ .before = macro, .after = defs };
    inline for (.{
        "impl V{m!{&self=>self.0}}",
        "impl V{m!{mut self=>self.0}}",
        "impl V{m!{self=>self.0}}",
    }) |text| table.row(text, null);
    try table.end();
}

test "rust.body an inherent impl that failed is in doubt only for types its crate may extend" {
    const dep =
        "#[lang=\"sized\"] pub trait S{} struct G; impl G<u8>{pub fn a(&self)->u8{0}} pub struct H; pub struct J<T>(T);";
    var table: Table = .{ .in = .{ .dep = dep } };
    table.row("fn f(x:&M)->u8{x.a()} struct M; impl M{fn a(&self)->u8{0}}", null);
    table.row("fn f(x:&u8)->u8{x.a()} trait T{fn a(&self)->u8;} impl T for u8{fn a(&self)->u8{0}}", null);
    table.row("fn f(x:&dep::H)->u8{x.a()}", error.Reported);
    // With variables: the type is only in this body's own arena.
    table.row("fn f()->W<u8>{W::a(0)} struct W<T>(T); impl<T> W<T>{fn a(t:T)->W<T>{W(t)}}", null);
    table.row("fn f()->u8{dep::J::a(0)}", error.Reported);
    try table.end();
}

test "rust.body a deref step that is not taken owes nothing" {
    const defs =
        " #[lang=\"sized\"] trait S{} #[lang=\"deref\"] trait D{#[lang=\"deref_target\"] type Target:?S; fn deref(&self)->&Self::Target;} trait Ar{type I;} struct V<A:Ar>(A); impl<A:Ar> D for V<A>{type Target=[A::I]; fn deref(&self)->&[A::I]{loop{}}} impl<A:Ar> V<A>{fn new()->V<A>{loop{}} fn grow(&mut self,_:usize){}}";
    var table: Table = .{ .after = defs };
    table.row("fn f<A:Ar>(n:usize)->V<A>{let mut v=V::new(); v.grow(n); v}", null);
    try table.end();
}

test "rust.body a deref step before inference knows its type refuses nothing unless it is taken" {
    const defs =
        " #[lang=\"sized\"] trait S{} #[lang=\"copy\"] trait C{} #[lang=\"deref\"] trait D{#[lang=\"deref_target\"] type Target:?S; fn deref(&self)->&Self::Target;} struct G; struct V<T>(*const T); impl<T> V<T>{fn len(&self)->u8{0}} struct L<T>(V<T>); impl<T:C> D for L<T>{type Target=V<T>; fn deref(&self)->&V<T>{&self.0}} struct W<T>(T); impl<T:D> D for W<T>{type Target=T::Target; fn deref(&self)->&T::Target{loop{}}} impl<T> W<L<T>>{fn new()->W<L<T>>{loop{}} fn put(&mut self,_:T){}} impl C for u8{}";
    var table: Table = .{ .after = defs };
    table.row("fn f(){let mut w=W::<L<_>>::new(); w.put(G);}", null);
    table.row("fn f()->u8{let mut w=W::<L<_>>::new(); let n=w.len(); w.put(1u8); n}", null);
    table.row("fn f()->u8{let mut w=W::<L<_>>::new(); let n=w.len(); w.put(G); n}", .unsatisfied_bound);
    // The step that is not taken comes first, and the one that is asks the same.
    table.row("fn f()->u8{let mut w=W::<L<_>>::new(); w.put(G); w.len()}", .no_method);
    try table.end();
}

test "rust.body find a method on an opaque type, and behind an associated type in its impl header" {
    const defs =
        " #[lang=\"sized\"] trait S{} trait P<I>{fn go(&self,_:&I)->u8{0}} trait It{fn go(&self,_:u8)->bool{true}} impl<T:It> It for &T{} struct A<T>(T); impl<T> P<T> for A<T>{} fn a<T>()->A<T>{loop{}}" ++
        " fn hide<I,F:P<I>>(f:F)->impl P<I>{f} trait Try{type Output;} struct C<B,X>(B,X); impl<R:Try> C<R,R::Output>{fn done(self)->R{loop{}}} impl Try for u8{type Output=bool;}" ++
        " trait Q<I,O>{fn run(&mut self,i:&mut I)->O;} trait St{type T;} struct V<P,I,O>(P,I,O); impl<P:Q<I,O>,I,O> Q<I,u8> for V<P,I,O>{fn run(&mut self,i:&mut I)->u8{0}} fn val<P:Q<I,O>,I,O>(p:P)->V<P,I,O>{loop{}}" ++
        " #[lang=\"arbitrary_int\"] trait Wide{} trait Most{fn top(&self)->u8{0}} impl<T:Wide> Most for T{} trait Own{fn top(&self)->u8{0}} impl Own for u8{} fn own()->impl Own{0u8}" ++
        " struct L; impl<I:St> Q<I,I::T> for L{fn run(&mut self,i:&mut I)->I::T{loop{}}} fn lit<I:St>()->impl Q<I,<I as St>::T>{L} fn wrap<I,O>(p:impl Q<I,O>)->impl Q<I,O>{p}";
    const cases = [_]struct { []const u8, ?typed.Code }{
        // Its bounds are all that is known of an opaque type, so `It` is not a candidate.
        .{ "fn f(i:&u16)->u8{hide(a()).go(i)}", null },
        // Nor can it be an integer: `Most` is no candidate.
        .{ "fn f()->u8{own().top()}", null },
        .{ "fn f(c:C<u8,bool>)->u8{c.done()}", null },
        .{ "fn f<R:Try>(c:C<R,R::Output>)->R{c.done()}", null },
        .{ "fn f(c:C<u8,u8>)->u8{c.done()}", .no_method },
        // The only impl or bound names `I::T` before anything says what `I` is.
        .{ "fn f<I:St>(i:&mut I)->I::T{wrap(L).run(i)}", null },
        .{ "fn f<I:St>(i:&mut I)->u8{wrap(L).run(i)}", .mismatched_types },
        .{ "fn f<I:St>(i:&mut I)->u8{val(lit()).run(i)}", null },
        .{ "fn f<I>(i:&mut I)->u8{val(lit()).run(i)}", .unsatisfied_bound },
    };
    var table: Table = .{ .after = defs };
    inline for (cases) |case| table.row(case[0], case[1]);
    try table.end();
    // No opaque type is an integer, so the library's `Clone` for the integers of any width is no candidate either.
    var guard: Table = .{
        .after = " #[lang=\"sized\"] trait S{} #[lang=\"clone\"] trait Cl:S{fn clone(&self)->Self;} #[lang=\"arbitrary_int\"] trait Any{} impl<T:Any> Cl for T{fn clone(&self)->T{loop{}}} #[lang=\"deref\"] trait Deref{#[lang=\"deref_target\"] type Target:?S; fn deref(&self)->&Self::Target;} struct A; impl Cl for A{fn clone(&self)->A{A}} fn lock(a:&A)->impl Deref<Target=A>{G(A)} struct G(A); impl Deref for G{type Target=A; fn deref(&self)->&A{&self.0}} fn both(a:&A)->impl Deref<Target=u8>+Cl{loop{}}",
    };
    guard.row("fn f(a:&A)->A{lock(a).clone()}", null);
    guard.row("fn f(a:&A)->u8{both(a).clone()}", .mismatched_types);
    try guard.end();
    var index: Table = .{
        .after = " #[lang=\"sized\"] trait S{} trait Ix<T:?S>{type O:?S;} impl<T> Ix<[T]> for usize{type O=T;} fn at<T,I:Ix<[T]>>(v:&[T],i:I)->&I::O{loop{}} struct V<T>(T); #[lang=\"deref\"] trait Deref{#[lang=\"deref_target\"] type Target:?S; fn deref(&self)->&Self::Target;} impl<T> Deref for V<T>{type Target=[T]; fn deref(&self)->&[T]{loop{}}} fn s(x:&[u8]){}",
    };
    index.row("fn f(v:&[V<u8>]){s(&{at(v,0)})}", null);
    index.row("fn f(v:&[V<u8>]){s(&at(v,0))}", null);
    index.row("fn f(v:&[V<u16>]){s(&at(v,0))}", true);
    try index.end();
}

test "rust.body an operator that no right side fits is refused as the operator, not as a bound" {
    const defs =
        " #[lang=\"sized\"] trait S{} #[lang=\"add\"] trait Add<R=Self>{type O;fn add(self,r:R)->Self::O;} #[lang=\"add_assign\"] trait AddA<R=Self>{fn add_assign(&mut self,r:R);}" ++
        " #[lang=\"neg\"] trait Neg{type O;fn neg(self)->Self::O;} #[lang=\"deref\"] trait Deref{#[lang=\"deref_target\"] type T:?S;fn deref(&self)->&Self::T;} #[lang=\"index\"] trait Index<I>{type O;fn index(&self,i:I)->&Self::O;}" ++
        " struct N; struct V; impl Add<u8> for V{type O=u8;fn add(self,r:u8)->u8{r}} impl Index<u8> for V{type O=u8;fn index(&self,i:u8)->&u8{loop{}}} impl Add for i32{type O=i32;fn add(self,r:i32)->i32{r}} impl Add for f32{type O=f32;fn add(self,r:f32)->f32{r}} #[lang=\"deref_mut\"] trait DerefMut:Deref{fn deref_mut(&mut self)->&mut Self::T;} #[lang=\"index_mut\"] trait IndexMut<I>:Index<I>{fn index_mut(&mut self,i:I)->&mut Self::O;} struct Rc(P); struct P{x:u8} impl Deref for Rc{type T=P;fn deref(&self)->&P{&self.0}}";
    var table: Table = .{ .after = defs };
    inline for (.{
        .{ "fn f(a:N,b:N){a+b;}", .invalid_operand },
        .{ "fn f<X>(a:X,b:X){a+b;}", .invalid_operand },
        .{ "fn f(a:V){a+N;}", .mismatched_types },
        .{ "fn f(mut a:N){a+=1u8;}", .assigned_operand },
        .{ "fn f(a:N){-a;}", .unary_operand },
        .{ "fn f(a:N){*a;}", .not_dereferencable },
        .{ "fn f(a:N){a[0u8];}", .not_indexable },
        .{ "fn f(a:V){a[N];}", .unsatisfied_bound },
        .{ "fn f(a:i32,b:f32){a+b;}", .unsatisfied_bound },
        .{ "fn f(a:f32){a+1;}", .unsatisfied_bound },
        .{ "fn f(a:bool){a+1;}", .invalid_operand },
        .{ "fn f(a:i32,b:u8){a+b;}", .mismatched_types },
        .{ "fn f(mut a:Rc){&mut *a;}", .fixed_borrow },
        .{ "fn f(mut a:Rc){&mut a.x;}", .fixed_borrow },
        .{ "fn f(mut a:Rc){*a=P{x:1};}", .fixed_assignment },
        .{ "fn f(a:&mut Rc){a.x=1;}", .fixed_assignment },
        .{ "fn f(a:&mut Rc){a.x+=1;}", .fixed_assignment },
        .{ "fn f(mut a:V){a[0u8]=1;}", .fixed_assignment },
        .{ "fn f(mut a:V){&mut a[0u8];}", .fixed_borrow },
        .{ "fn f(mut a:V){a[N]=1;}", .unsatisfied_bound },
        .{ "fn f(mut a:N){*a=1;}", .not_dereferencable },
        .{ "fn f(mut a:N){a[0u8]=1;}", .not_indexable },
    }) |case| table.row(case[0], case[1]);
    try table.end();
}

test "rust.body indexing follows only the exposed Deref bound of impl Trait" {
    var table: Table = .{ .after =
        \\ #[lang="sized"] trait S{}
        \\ #[lang="deref"] trait Deref{#[lang="deref_target"] type Target:?S;fn deref(&self)->&Self::Target;}
        \\ #[lang="RangeTo"] struct To<T>{end:T}
        \\ #[lang="index"] trait Index<I>{type Output:?S;fn index(&self,i:I)->&Self::Output;}
        \\ impl Index<To<usize>> for [u8]{type Output=[u8];fn index(&self,i:To<usize>)->&[u8]{loop{}}}
        \\ struct Text;
        \\ impl Deref for Text{type Target=[u8];fn deref(&self)->&[u8]{loop{}}}
        \\ trait Marker{} impl Marker for Text{}
        \\ fn exposed()->impl Deref<Target=[u8]>{Text}
        \\ fn hidden()->impl Marker{Text}
    };
    for ([_]Edition{ .rust2015, .rust2018, .rust2021, .rust2024 }) |edition| {
        table.in.edition = edition;
        table.row("fn f(n:usize){let x=exposed();let y:&[u8]=&x[..n];}", null);
        table.row("fn f(n:usize){let x=hidden();let y:&[u8]=&x[..n];}", true);
    }
    try table.end();
}

test "rust.body a trait gives str its operators" {
    const defs =
        " #[lang=\"sized\"] trait S{} #[lang=\"eq\"] trait Eq<R:?S=Self>{fn eq(&self,r:&R)->bool;fn ne(&self,r:&R)->bool{loop{}}} impl Eq for str{fn eq(&self,r:&str)->bool{loop{}}}" ++
        " #[lang=\"partial_ord\"] trait Ord<R:?S=Self>{fn lt(&self,r:&R)->bool;}";
    var table: Table = .{ .after = defs };
    inline for (.{
        .{ "fn f(a:&str,b:&str)->bool{*a==*b}", null },
        .{ "fn f(a:&&str,b:&str)->bool{**a!=*b}", null },
        .{ "fn f(a:&str)->bool{*a==1u8}", .mismatched_types },
        .{ "fn f(a:&str,b:&str)->bool{*a<*b}", .invalid_operand },
        // `!` has impls too; only `&&` and `||` take an operand that ends the function.
        .{ "fn f(a:&N,b:&N)->bool{a.0==b.0} struct N(!); impl Eq for !{fn eq(&self,r:&!)->bool{*self}}", null },
        .{ "fn f(a:&N,b:&N)->bool{a.0==b.0} struct N(!);", .invalid_operand },
        .{ "fn f(a:bool)->bool{(return a) && (a || return a)}", null },
        .{ "fn f(a:u8)->bool{(return true) && a}", .mismatched_types },
    }) |case| table.row(case[0], case[1]);
    try table.end();
}

test "rust.body comparison operand coerces to the right side of the only impl" {
    const defs =
        \\ #[lang="sized"] trait Sized{}
        \\ #[lang="deref"] trait Deref{#[lang="deref_target"] type Target:?Sized; fn deref(&self)->&Self::Target;}
        \\ #[lang="eq"] trait PartialEq<R:?Sized=Self>{fn eq(&self,r:&R)->bool;fn ne(&self,r:&R)->bool{loop{}}}
        \\ #[lang="partial_ord"] trait PartialOrd<R:?Sized=Self>{fn lt(&self,r:&R)->bool;fn le(&self,r:&R)->bool;fn gt(&self,r:&R)->bool;fn ge(&self,r:&R)->bool;}
        \\ impl<A:?Sized,B:?Sized> PartialOrd<&B> for &A where A:PartialOrd<B>{fn lt(&self,r:&&B)->bool{loop{}} fn le(&self,r:&&B)->bool{loop{}} fn gt(&self,r:&&B)->bool{loop{}} fn ge(&self,r:&&B)->bool{loop{}}}
        \\ impl<A:?Sized,B:?Sized> PartialOrd<&mut B> for &mut A where A:PartialOrd<B>{fn lt(&self,r:&&mut B)->bool{loop{}} fn le(&self,r:&&mut B)->bool{loop{}} fn gt(&self,r:&&mut B)->bool{loop{}} fn ge(&self,r:&&mut B)->bool{loop{}}}
        \\ impl<A:?Sized,B:?Sized> PartialEq<&B> for &A where A:PartialEq<B>{fn eq(&self,r:&&B)->bool{true}}
        \\ impl<A:?Sized,B:?Sized> PartialEq<&mut B> for &A where A:PartialEq<B>{fn eq(&self,r:&&mut B)->bool{true}}
        \\ impl PartialOrd for str{fn lt(&self,r:&str)->bool{true} fn le(&self,r:&str)->bool{true} fn gt(&self,r:&str)->bool{true} fn ge(&self,r:&str)->bool{true}}
        \\ impl PartialOrd for u32{fn lt(&self,r:&u32)->bool{true} fn le(&self,r:&u32)->bool{true} fn gt(&self,r:&u32)->bool{true} fn ge(&self,r:&u32)->bool{true}}
        \\ impl PartialOrd for bool{fn lt(&self,r:&bool)->bool{true} fn le(&self,r:&bool)->bool{true} fn gt(&self,r:&bool)->bool{true} fn ge(&self,r:&bool)->bool{true}}
        \\ impl<T> PartialOrd for *const T{fn lt(&self,r:&*const T)->bool{true} fn le(&self,r:&*const T)->bool{true} fn gt(&self,r:&*const T)->bool{true} fn ge(&self,r:&*const T)->bool{true}}
        \\ impl PartialOrd for fn(){fn lt(&self,r:&fn())->bool{true} fn le(&self,r:&fn())->bool{true} fn gt(&self,r:&fn())->bool{true} fn ge(&self,r:&fn())->bool{true}}
        \\ impl PartialEq for str{fn eq(&self,r:&str)->bool{true}}
        \\ struct Other;
        \\ impl PartialEq<Other> for str{fn eq(&self,r:&Other)->bool{true}}
        \\ impl PartialEq for u32{fn eq(&self,r:&u32)->bool{true}}
        \\ struct Text;
        \\ impl Deref for Text{type Target=str; fn deref(&self)->&str{loop{}}}
        \\ struct Wrap<T>(T);
        \\ impl<T> Deref for Wrap<T>{type Target=T; fn deref(&self)->&T{&self.0}}
    ;
    var table: Table = .{ .after = defs };
    inline for (.{
        .{ "fn f(a:&str,b:&Text)->bool{a>b}", null },
        .{ "fn f(a:&str,b:&mut Text)->bool{a>b}", null },
        .{ "fn f(a:&str,b:&&str)->bool{a>b}", null },
        .{ "fn f(a:&u32,b:&Wrap<u32>)->bool{a>b}", null },
        .{ "fn f(a:&u32,b:&Wrap<u32>)->bool{a==b}", .unsatisfied_bound },
        .{ "fn f(a:&u32)->bool{*a==1u8}", .mismatched_types },
        .{ "fn f(a:&bool,b:&Wrap<bool>)->bool{a<b}", null },
        .{ "fn f(a:&*const u8,b:&Wrap<*const u8>)->bool{a<=b}", null },
        .{ "fn f(a:&fn(),b:&Wrap<fn()>)->bool{a>=b}", null },
        .{ "fn f(a:&str,b:&u32)->bool{a>b}", .mismatched_types },
        .{ "fn f(a:&&str,b:&&Text)->bool{a>b}", .mismatched_types },
        .{ "fn f(a:&Text,b:&str)->bool{a>b}", .invalid_operand },
        .{ "fn f(a:&str,b:&Text)->bool{a==b}", .unsatisfied_bound },
        .{ "fn f(a:&str)->bool{*a==1u8}", .unsatisfied_bound },
    }) |case| table.row(case[0], case[1]);
    try table.end();
}

test "rust.items `impl Trait` in the bounds of a parameter declares another one" {
    const base =
        "#[lang=\"sized\"]trait Sized{} trait A{} impl A for u8{} trait It{type T;fn n(&self)->Self::T;} struct O<X>(X);impl<X> It for O<X>{type T=X;fn n(&self)->X{loop{}}} trait From<X>{fn from(x:X)->Self;} #[lang=\"fn_once\"]#[rustc_paren_sugar] trait FnOnce<A>{type Output;} ";
    var t: Table = .{ .after = base };
    t.row("fn f(){g(O(1u8));h::<_,u8>(O(1u8),2);}fn g<I:It<T=impl A>>(i:I){}fn h<I:It<T=impl A>,J>(i:I,j:J){}", null);
    t.row("fn f(){g(O(true));}fn g<I:It<T=impl A>>(i:I){}", true);
    t.row("fn f<I:It<T=impl It<T=impl A>>>(i:I){i.n().n();}", null);
    t.row("fn f()->S{S::from(O(1u8))}struct S;impl<I:It<T=impl A>> From<I> for S{fn from(i:I)->S{S}}", null);
    t.items("fn f<I>(i:I)where I:It<T=impl A>{}", "E0562");
    t.items("struct S<I:It<T=impl A>>(I);", "E0562");
    t.items("fn f<I:FnOnce(impl A)>(i:I){}", "E0562");
    try t.end();
}

test "rust.items impls are apart only when a condition fails" {
    const dep =
        "#[lang=\"sized\"] #[fundamental] #[rustc_deny_explicit_impl] pub trait Z{} #[lang=\"tuple_trait\"] pub trait Tu{} #[lang=\"fn_once\"] #[fundamental] #[rustc_paren_sugar] pub trait FnOnce<A>{#[lang=\"fn_once_output\"] type Output;}" ++
        " #[lang=\"fn_mut\"] #[fundamental] #[rustc_paren_sugar] pub trait FnMut<A>:FnOnce<A>{} pub trait Er{} impl !Er for &str{} pub trait Se{} impl<T> !Se for [T]{} impl<T,const N:usize> !Se for [T;N]{} pub trait Sk{} impl<T:Er> !Sk for [T]{} pub trait It{type I;} pub struct In<T>(T); impl<T> It for In<T>{type I=T;} #[fundamental] pub struct Bx<T>(T);";
    const calls = "use dep::*; trait M<A>{} struct N; impl<A,F:FnMut(&A)->bool> M<A> for F{} ";
    const grows =
        "use dep::*; trait G{} trait Num{} impl Num for u8{} trait Up{} struct W<T>(T); struct L<T>(T); impl<T> Up for W<T> where W<L<T>>:Up{} ";
    const endless =
        "use dep::*; trait F<A>{} trait S{type X;} trait Pr{} struct M<T>(T); impl<T:S> S for M<T>{type X=M<T::X>;} ";
    const denies = "#![feature(negative_impls,with_negative_coherence)] use dep::*; trait T{} trait G{} ";
    const special =
        "#![feature(specialization)] use dep::*; trait L:It{} trait E<I>{fn e(&self,_:I);} struct V<T>(T); ";
    const cases = [_]struct { []const u8, ?[]const u8 }{
        // The language makes no struct or number callable.
        .{ calls ++ "impl<A> M<A> for N{}", null },
        .{ calls ++ "impl<A> M<A> for u8{}", null },
        .{ calls ++ "impl<A> M<A> for fn(&A)->bool{}", "E0119" },
        // Every step of `Up` asks about a longer type. The other condition decides alone, if it can.
        .{ grows ++ "impl<T> G for W<T> where W<T>:Up{} impl<T:Num> G for T{}", null },
        .{ grows ++ "impl<T> G for W<T> where W<T>:Up{} impl<T:Up> G for T{}", "OverlapOverflow" },
        // The headers ask for `T = M<T::X>`, and `M<_>` has an X for ever. Only the condition on T says no.
        .{ endless ++ "impl<T:S+Pr> F<[M<T::X>;2]> for M<T>{} impl<T> F<[T;2]> for M<T>{}", null },
        .{ endless ++ "impl<T:S> F<[M<T::X>;2]> for M<T>{} impl<T> F<[T;2]> for M<T>{}", "OverlapOverflow" },
        // Another crate may make a `Bx` of its own type callable.
        .{ calls ++ "impl<A,X> M<A> for Bx<X>{}", "E0119" },
        .{
            "use dep::*; trait M<A>{} struct N; impl<A:It,F:FnMut(&A::I)->bool> M<A> for F{} impl<A:It> M<A> for N{}",
            null,
        },
        // A negative impl says that no other crate adds the impl either, if this crate asks for that.
        .{ denies ++ "impl<X> !T for [X]{} impl<X:T+?Z> G for X{} impl<X> G for [X]{}", null },
        .{ denies ++ "impl !T for [u8]{} impl<X:T+?Z> G for X{} impl<X> G for [X]{}", null },
        .{ denies ++ "impl !T for [u8]{} impl T for [u16]{} impl<X:T+?Z> G for X{} impl<X> G for [X]{}", "E0119" },
        .{ denies ++ "impl<X:Er> G for X{} impl<'a> G for &'a str{}", null },
        .{ denies ++ "impl<X:Er> G for X{} impl G for u8{}", "E0119" },
        .{ denies ++ "impl<X> !T for &'static X{} impl<X:T> G for X{} impl<X> G for &X{}", "E0119" },
        .{ "use dep::*; trait G{} impl<X:Er> G for X{} impl<'a> G for &'a str{}", "E0119" },
        // What that impl asks of X holds wherever the two would meet, unless neither of them asks it.
        .{ denies ++ "impl<X:Se+?Z> G for X{} impl<X> G for [X]{}", null },
        .{ denies ++ "impl<X:Se+?Z> G for X{} impl<X> G for (X,){}", "E0119" },
        .{ denies ++ "impl<X:Se+?Z> G for X{} impl<X> G for [[X;1]]{}", null },
        .{ denies ++ "impl<X:Se> G for X{} impl<X,const N:usize> G for [X;N]{}", null },
        .{ denies ++ "impl<X:Sk+?Z> G for X{} impl<X> G for [X]{}", "E0119" },
        .{ denies ++ "impl<X:Sk+?Z> G for X{} impl<X:Er> G for [X]{}", null },
        // The parent's T follows from its condition on I, and the value in a header from its arguments.
        .{
            special ++
                "impl<T,I:It<I=T>> E<I> for V<T>{default fn e(&self,_:I){}} impl<T,I:L<I=T>> E<I> for V<T>{fn e(&self,_:I){}}",
            null,
        },
        .{
            special ++
                "impl<T,I:It<I=T>> E<I> for V<T>{default fn e(&self,_:I){}} trait O{} impl<T,I:O> E<I> for V<T>{fn e(&self,_:I){}}",
            "E0119",
        },
        .{
            special ++
                "impl<I:It> E<I> for V<I::I>{default fn e(&self,_:I){}} impl<T> E<In<T>> for V<T>{fn e(&self,_:In<T>){}}",
            null,
        },
        .{
            special ++
                "trait O{} impl<I:It> E<I> for V<I::I>{default fn e(&self,_:I){}} impl<T:O,I:O> E<I> for V<T>{fn e(&self,_:I){}}",
            "E0119",
        },
    };
    var table: Table = .{ .in = .{ .dep = dep } };
    for (cases) |case| table.items(case[0], case[1]);
    try table.end();
}

fn nest(comptime n: usize) []const u8 {
    return if (n == 0) "" else "L<" ++ nest(n - 1);
}

test "rust.items a condition is searched deep only when no other keeps two impls apart" {
    const decl = "use dep::*; trait G{} trait Num{} impl Num for u8{} trait Up{} struct W<T>(T); struct L<T>(T); ";
    const in: In = .{ .dep = "#[lang=\"sized\"] pub trait Z{}" };
    // The first condition asks for ever longer types, and the second fails at once.
    try testing.expectEqual(
        null,
        try run(
            .coherence,
            in,
            decl ++ "impl<T> Up for W<T> where W<L<T>>:Up{} impl<T> G for T where T:Up,T:Num{} impl<T> G for W<T>{}",
        ),
    );
    try testing.expectEqual(16, deepest);
    // Only the 40th step of the one condition fails.
    const chain = decl ++ "impl<T:Up> Up for L<T>{} impl<T> G for T where T:Up{} impl G for " ++ comptime nest(40);
    const close: [40]u8 = @splat('>');
    try testing.expectEqual(null, try run(.coherence, in, chain ++ "bool" ++ close ++ "{}"));
    try testing.expect(deepest >= 40);
    try testing.expectEqualStrings(
        "E0119",
        (try run(.coherence, in, chain ++ "u8" ++ close ++ "{} impl Up for u8{}")).?,
    );
}

test "rust.items the sealed traits of integers and function pointers keep impls apart" {
    const defs =
        "#[lang=\"sized\"] trait Z{} #[lang=\"copy\"] trait Copy{} #[lang=\"arbitrary_int\"] #[rustc_deny_explicit_impl] trait Ai{} #[lang=\"fn_ptr_trait\"] #[rustc_deny_explicit_impl] trait Fp{} #[lang=\"int_from\"] #[rustc_deny_explicit_impl] trait If<S>{} #[lang=\"int_try_from\"] #[rustc_deny_explicit_impl] trait Tf<S>{}" ++
        " trait G{} trait From<T>{} trait Into<T>{} trait Try<T>{} impl<T,U:Into<T>> Try<U> for T{} impl<S:Copy,D:Tf<S>> Try<S> for D{} ";
    const cases = [_]struct { []const u8, ?[]const u8 }{
        .{ "impl<F:Fp> G for F{} impl<T:Ai> G for T{}", null },
        .{ "impl<F:Fp> G for F{} impl<T:Copy> G for T{}", "E0119" },
        // `U: Into<T>` needs T to be U or to hold every U, and `T: Tf<U>` is neither.
        .{ "impl<T,U:From<T>> Into<U> for T{} impl<T> From<T> for T{} impl<S:Copy,D:If<S>> From<S> for D{}", null },
        .{ "impl<S:Copy,D:Tf<S>> Into<D> for S{}", "E0119" },
        .{ "impl<T,U:From<T>> Into<U> for T{} impl<S:Copy,D:Tf<S>> From<S> for D{}", "E0119" },
    };
    var table: Table = .{ .before = defs };
    for (cases) |case| table.items(case[0], case[1]);
    try table.end();
    var literal: Table = .{ .after = " " ++
        defs ++
        "impl Copy for u8{} trait Of<T>{fn of(x:T)->Self;} impl<T> Of<T> for T{fn of(x:T)->T{x}} impl<S:Copy,D:If<S>> Of<S> for D{fn of(x:S)->D{loop{}}} trait To<T>{fn to(self)->T;} impl<T,U:Of<T>> To<U> for T{fn to(self)->U{loop{}}}" };
    literal.row("fn f()->u8{0.to()}", null);
    literal.row("fn f(x:u3)->u16{x.to()} impl Copy for u3{}", null);
    literal.row("fn f(x:u8)->u16{x.to()}", true);
    try literal.end();
}

// Methods of axum, clap and hybrid-array, with every trait and bound on their paths. rustc accepts and
// refuses the same rows over its own library.
test "rust.body whole methods of axum, clap and hybrid-array" {
    const prelude =
        \\ #[lang="sized"] trait Sized{} #[lang="clone"] trait Clone{fn clone(&self)->Self;} #[lang="copy"] trait Copy:Clone{} auto trait Send{} auto trait Sync{} #[lang="phantom_data"] struct PhantomData<T:?Sized>;
        \\ #[lang="fn_once"] #[rustc_paren_sugar] trait FnOnce<A>{#[lang="fn_once_output"] type Output; fn call_once(self,a:A)->Self::Output;} #[lang="fn_mut"] #[rustc_paren_sugar] trait FnMut<A>:FnOnce<A>{fn call_mut(&mut self,a:A)->Self::Output;} #[lang="fn"] #[rustc_paren_sugar] trait Fn<A>:FnMut<A>{fn call(&self,a:A)->Self::Output;}
        \\ #[lang="deref"] trait Deref{#[lang="deref_target"] type Target:?Sized; fn deref(&self)->&Self::Target;} #[lang="deref_mut"] trait DerefMut:Deref{fn deref_mut(&mut self)->&mut Self::Target;} #[lang="add"] trait Add<R=Self>{type Output; fn add(self,r:R)->Self::Output;}
        \\ enum Option<T>{#[lang="None"] None,#[lang="Some"] Some(T)} use Option::*; impl<T> Option<T>{fn is_none(&self)->bool{true}} enum Result<T,E>{Ok(T),Err(E)} use Result::*; impl<T,E> Result<T,E>{fn ok(self)->Option<T>{None}} enum Infallible{}
        \\ trait From<T>:Sized{fn from(t:T)->Self;} trait Into<T>:Sized{fn into(self)->T;} impl<T> From<T> for T{fn from(t:T)->T{t}} impl<T,U:From<T>> Into<U> for T{fn into(self)->U{U::from(self)}}
        \\ trait AsRef<T:?Sized>{fn as_ref(&self)->&T;} struct OsStr{inner:[u8]} impl AsRef<OsStr> for str{fn as_ref(&self)->&OsStr{loop{}}} impl<T:?Sized+AsRef<U>,U:?Sized> AsRef<U> for &T{fn as_ref(&self)->&U{loop{}}}
        \\ trait Pattern{} impl Pattern for &str{} impl<F:FnMut(char)->bool> Pattern for F{} impl str{fn starts_with<P:Pattern>(&self,p:P)->bool{true}} impl<T> [T]{fn len(&self)->usize{0} fn split_at_mut(&mut self,n:usize)->(&mut [T],&mut [T]){loop{}}}
        \\ struct MaybeUninit<T>(T); impl<T> MaybeUninit<T>{fn write(&mut self,t:T)->&mut T{loop{}}} struct IterMut<'a,T>(&'a mut [T]); impl<'a,T> Iterator for IterMut<'a,T>{type Item=&'a mut T; fn next(&mut self)->Option<&'a mut T>{None}}
        \\ trait IntoIterator{type Item; type IntoIter:Iterator<Item=Self::Item>; #[lang="into_iter"] fn into_iter(self)->Self::IntoIter;} impl<I:Iterator> IntoIterator for I{type Item=I::Item; type IntoIter=I; fn into_iter(self)->I{self}} impl<'a,T> IntoIterator for &'a mut [T]{type Item=&'a mut T; type IntoIter=IterMut<'a,T>; fn into_iter(self)->IterMut<'a,T>{IterMut(self)}}
        \\ trait Iterator{type Item; #[lang="next"] fn next(&mut self)->Option<Self::Item>; fn count(self)->usize where Self:Sized{0} fn any<F:FnMut(Self::Item)->bool>(&mut self,f:F)->bool where Self:Sized{true} fn find<P:FnMut(&Self::Item)->bool>(&mut self,p:P)->Option<Self::Item> where Self:Sized{None}
        \\ fn filter<P:FnMut(&Self::Item)->bool>(self,p:P)->Filter<Self,P> where Self:Sized{Filter(self,p)} fn map<B,F:FnMut(Self::Item)->B>(self,f:F)->Mapped<Self,F> where Self:Sized{Mapped(self,f)} fn filter_map<B,F:FnMut(Self::Item)->Option<B>>(self,f:F)->FilterMap<Self,F> where Self:Sized{FilterMap(self,f)} fn zip<U:IntoIterator>(self,u:U)->Zip<Self,U::IntoIter> where Self:Sized{Zip(self,u.into_iter())}}
        \\ struct Filter<I,P>(I,P); impl<I:Iterator,P:FnMut(&I::Item)->bool> Iterator for Filter<I,P>{type Item=I::Item; fn next(&mut self)->Option<I::Item>{None}} struct Mapped<I,F>(I,F); impl<B,I:Iterator,F:FnMut(I::Item)->B> Iterator for Mapped<I,F>{type Item=B; fn next(&mut self)->Option<B>{None}}
        \\ struct FilterMap<I,F>(I,F); impl<B,I:Iterator,F:FnMut(I::Item)->Option<B>> Iterator for FilterMap<I,F>{type Item=B; fn next(&mut self)->Option<B>{None}} struct Zip<A,B>(A,B); impl<A:Iterator,B:Iterator> Iterator for Zip<A,B>{type Item=(A::Item,B::Item); fn next(&mut self)->Option<(A::Item,B::Item)>{None}}
    ;
    const axum =
        \\ struct Route<E=Infallible>(BoxCloneSyncService<Request<Body>,Response,E>);
        \\ trait Future{type Output;} struct Request<B>(B); struct Body; struct Response; trait IntoResponse{fn into_response(self)->Response;} impl IntoResponse for Response{fn into_response(self)->Response{self}}
        \\ trait Service<R>{type Response; type Error; type Future:Future<Output=Result<Self::Response,Self::Error>>; fn call(&mut self,r:R)->Self::Future;} trait Layer<S>{type Service; fn layer(&self,s:S)->Self::Service;}
        \\ impl<S,L1,L2> Layer<S> for (L1,L2) where L1:Layer<L2::Service>, L2:Layer<S>{type Service=L1::Service; fn layer(&self,s:S)->Self::Service{let (l1,l2)=self; l1.layer(l2.layer(s))}}
        \\ struct BoxCloneSyncService<T,U,E>(PhantomData<(T,U,E)>); impl<T,U,E> BoxCloneSyncService<T,U,E>{fn new<S>(_:S)->Self where S:Service<T,Response=U,Error=E>+Clone+Send+Sync+'static, S::Future:Send+'static{loop{}}}
        \\ struct Fut<T,E>(PhantomData<(T,E)>); impl<T,E> Future for Fut<T,E>{type Output=Result<T,E>;}
        \\ struct MapIntoResponse<S>{inner:S} impl<S> MapIntoResponse<S>{fn new(inner:S)->Self{Self{inner}}} impl<S:Clone> Clone for MapIntoResponse<S>{fn clone(&self)->Self{loop{}}}
        \\ struct MapIntoResponseFuture<F>(F); impl<F,T,E> Future for MapIntoResponseFuture<F> where F:Future<Output=Result<T,E>>, T:IntoResponse{type Output=Result<Response,E>;}
        \\ impl<B,S> Service<Request<B>> for MapIntoResponse<S> where S:Service<Request<B>>, S::Response:IntoResponse{type Response=Response; type Error=S::Error; type Future=MapIntoResponseFuture<S::Future>; fn call(&mut self,r:Request<B>)->Self::Future{loop{}}}
        \\ impl<B,E> Service<Request<B>> for Route<E>{type Response=Response; type Error=E; type Future=Fut<Response,E>; fn call(&mut self,_:Request<B>)->Self::Future{loop{}}}
        \\ struct MapErr<S,F>{inner:S,f:F} impl<S:Clone,F:Clone> Clone for MapErr<S,F>{fn clone(&self)->Self{loop{}}} struct MapErrFuture<X,F>(X,F); impl<X,F,T,E,N> Future for MapErrFuture<X,F> where X:Future<Output=Result<T,E>>, F:FnOnce(E)->N{type Output=Result<T,N>;}
        \\ impl<S,F,R,N> Service<R> for MapErr<S,F> where S:Service<R>, F:FnOnce(S::Error)->N+Clone{type Response=S::Response; type Error=N; type Future=MapErrFuture<S::Future,F>; fn call(&mut self,r:R)->Self::Future{loop{}}}
        \\ struct MapErrLayer<F>(F); impl<F> MapErrLayer<F>{fn new(f:F)->Self{MapErrLayer(f)}} impl<S,F:Clone> Layer<S> for MapErrLayer<F>{type Service=MapErr<S,F>; fn layer(&self,inner:S)->Self::Service{MapErr{inner,f:self.0.clone()}}}
    ;
    const clap =
        \\ struct Key; impl Key{fn is_position(&self)->bool{true}} struct Arg; impl Arg{fn is_last_set(&self)->bool{true}} struct Map{keys:[Key;2]} struct Cmd{keys:Map,args:[Arg;2],subs:&'static [Cmd],name:&'static str}
        \\ struct Walk<'a,T>(&'a [T]); impl<'a,T> Iterator for Walk<'a,T>{type Item=&'a T; fn next(&mut self)->Option<&'a T>{loop{}}}
        \\ impl Map{fn keys(&self)->impl Iterator<Item=&Key>{Walk(&self.keys)}} impl Cmd{fn get_keymap(&self)->&Map{&self.keys} fn get_arguments(&self)->impl Iterator<Item=&Arg>{Walk(&self.args)} fn get_subcommands(&self)->impl Iterator<Item=&Self>{Walk(self.subs)}
        \\ fn get_name(&self)->&str{self.name} fn get_all_aliases(&self)->impl Iterator<Item=&str>+'_{Walk(self.subs).map(|s|s.get_name())} fn find_subcommand(&self,name:impl AsRef<OsStr>)->Option<&Self>{let name=name.as_ref(); loop{}}}
    ;
    const array =
        \\ trait ArraySize{type Of<T>;} type Sum<A,B>=<A as Add<B>>::Output; struct Array<T,U:ArraySize>(U::Of<T>); impl<T,U:ArraySize> Deref for Array<T,U>{type Target=[T]; fn deref(&self)->&[T]{loop{}}} impl<T,U:ArraySize> DerefMut for Array<T,U>{fn deref_mut(&mut self)->&mut [T]{loop{}}}
        \\ impl<T,U:ArraySize> Array<MaybeUninit<T>,U>{fn uninit()->Self{loop{}} unsafe fn assume_init(self)->Array<T,U>{loop{}}} struct Owned<T,U:ArraySize>(Array<T,U>); impl<T,U:ArraySize> Iterator for Owned<T,U>{type Item=T; fn next(&mut self)->Option<T>{loop{}}}
        \\ impl<T,U:ArraySize> IntoIterator for Array<T,U>{type Item=T; type IntoIter=Owned<T,U>; fn into_iter(self)->Owned<T,U>{Owned(self)}}
    ;
    const make =
        "impl<E> Route<E>{fn new<T>(svc:T)->Self where T:Service<Request<Body>,Error=E>+Clone+Send+Sync+'static, T::Response:IntoResponse+'static, T::Future:Send+'static{Self(BoxCloneSyncService::new(MapIntoResponse::new(svc)))}}";
    var rows: @import("programs.zig").Rows = .{};
    {
        var table: Table = .{ .after = axum ++ prelude };
        table.row(make, null);
        table.row(
            "impl<E> Route<E>{fn new<T>(svc:T)->Self where T:Service<Request<Body>,Error=u8>+Clone+Send+Sync+'static, T::Response:IntoResponse+'static, T::Future:Send+'static{Self(BoxCloneSyncService::new(MapIntoResponse::new(svc)))}}",
            true,
        );
        rows.failed += table.rows.failed;
    }
    {
        var table: Table = .{ .after = axum ++ make ++ prelude };
        table.row(
            "impl<E> Route<E>{fn layer<L,N>(self,layer:L)->Route<N> where L:Layer<Route<E>>+Clone+Send+'static, L::Service:Service<Request<Body>>+Clone+Send+Sync+'static, <L::Service as Service<Request<Body>>>::Response:IntoResponse+'static, <L::Service as Service<Request<Body>>>::Error:Into<N>+'static, <L::Service as Service<Request<Body>>>::Future:Send+'static, N:'static{let layer=(MapErrLayer::new(Into::into),layer); Route::new(layer.layer(self))}}",
            null,
        );
        table.row(
            "impl<E> Route<E>{fn layer<L,N>(self,layer:L)->Route<N> where L:Layer<Route<E>>+Clone+Send+'static, L::Service:Service<Request<Body>>+Clone+Send+Sync+'static, <L::Service as Service<Request<Body>>>::Response:IntoResponse+'static, <L::Service as Service<Request<Body>>>::Error:Into<u8>+'static, <L::Service as Service<Request<Body>>>::Future:Send+'static, N:'static{let layer=(MapErrLayer::new(Into::into),layer); Route::new(layer.layer(self))}}",
            true,
        );
        rows.failed += table.rows.failed;
    }
    {
        var table: Table = .{ .after = clap ++ prelude };
        table.row(
            "impl Cmd{fn count(&self)->usize{self.get_keymap().keys().filter(|x|x.is_position()).count()}}",
            null,
        );
        table.row("impl Cmd{fn count(&self)->usize{self.get_keymap().keys().filter(|x|x).count()}}", .mismatched_types);
        table.row("impl Cmd{fn last(&self)->bool{self.get_arguments().any(|x|x.is_last_set())}}", null);
        table.row(
            "impl Cmd{fn possible(&self,arg:Result<&str,&OsStr>)->Option<&str>{let arg=match arg.ok(){Some(v)=>v,None=>{return None;}}; let mut iter=self.get_subcommands().filter_map(|s|{if s.get_name().starts_with(arg){return Some(s.get_name());} s.get_all_aliases().find(|s|s.starts_with(arg))}); if let name @ Some(_)=iter.next(){if iter.next().is_none(){return name;}} if let Some(sc)=self.find_subcommand(arg){return Some(sc.get_name());} None}}",
            null,
        );
        table.row(
            "impl Cmd{fn possible(&self,arg:Result<&str,&OsStr>)->Option<&str>{let arg=match arg.ok(){Some(v)=>v,None=>{return None;}}; let mut iter=self.get_subcommands().filter_map(|s|{if s.get_name().starts_with(arg){return Some(s.get_name());} s.get_all_aliases().find(|s|s.get_name())}); if let name @ Some(_)=iter.next(){if iter.next().is_none(){return name;}} if let Some(sc)=self.find_subcommand(arg){return Some(sc.get_name());} None}}",
            .no_method,
        );
        rows.failed += table.rows.failed;
    }
    {
        var table: Table = .{ .after = array ++ prelude };
        table.row(
            "impl<T,U:ArraySize> Array<T,U>{fn concat<N>(self,other:Array<T,N>)->Array<T,Sum<U,N>> where N:ArraySize, U:Add<N>, Sum<U,N>:ArraySize{let mut c=Array::uninit(); let (left,right)=c.split_at_mut(self.len()); for (val,dst) in self.into_iter().zip(left){dst.write(val);} for (val,dst) in other.into_iter().zip(right){dst.write(val);} unsafe{c.assume_init()}}}",
            null,
        );
        table.row(
            "impl<T,U:ArraySize> Array<T,U>{fn concat<N>(self,other:Array<T,N>)->Array<u8,Sum<U,N>> where N:ArraySize, U:Add<N>, Sum<U,N>:ArraySize{let mut c=Array::uninit(); let (left,right)=c.split_at_mut(self.len()); for (val,dst) in self.into_iter().zip(left){dst.write(val);} for (val,dst) in other.into_iter().zip(right){dst.write(val);} unsafe{c.assume_init()}}}",
            .mismatched_types,
        );
        table.row("fn f<U:ArraySize>(x:Owned<Option<u8>,U>){for Some(n) in x{}}", .refutable);
        rows.failed += table.rows.failed;
    }
    try rows.end();
}

test "rust.body a call may write const arguments among the values where the callee's crate says so" {
    const dep =
        "#[lang=\"sized\"] pub trait S{} #[lang=\"copy\"] pub trait C{} impl C for i32{} #[rustc_legacy_const_generics(1)] pub fn one<const N:i32>(a:u8)->u8{a} #[rustc_legacy_const_generics(0,2)] pub fn two<const A:i32,const B:bool>(a:u8)->u8{a} pub fn none<const N:i32>(a:u8)->u8{a}";
    var table: Table = .{ .in = .{ .dep = dep } };
    table.row("fn f()->u8{dep::one(1u8,0)}", null);
    table.row("fn f()->u8{dep::one(1u8,-1)}", null);
    table.row("fn f()->u8{dep::one(1u8,1+2)}", null);
    table.row("fn f<const M:i32>()->u8{dep::one(1u8,M)}", null);
    table.row("fn f()->u8{dep::one(1u8,K)} const K:i32=3;", null);
    table.row("fn f()->u8{dep::one::<0>(1u8)}", null);
    table.row("fn f()->u8{dep::two(4,1u8,true)}", null);
    table.row("fn f()->u8{dep::two(true,1u8,4)}", error.Reported);
    table.row("fn f()->u8{dep::one::<0>(1u8,0)}", .argument_count);
    table.row("fn f()->u8{dep::none(1u8,0)}", .argument_count);
    table.row(
        "fn f()->u8{one(1u8,0)} #[rustc_legacy_const_generics(1)] fn one<const N:i32>(a:u8)->u8{a}",
        .argument_count,
    );
    try table.end();
}

test "rust.body an item that a macro declares in a caller's block belongs to that expansion" {
    var table: Table = .{ .after = " #[lang=\"sized\"] trait Z{}" };
    table.row("fn f()->u8{w!{a} w!{b} *a} macro w($n:ident){static D:u8=1; let $n=&D;}", null);
    table.row("fn f()->u8{w!{D} D} macro w($n:ident){static $n:u8=1;}", null);
    table.row("fn f()->u8{w!{} D} static D:u8=1; macro w(){static D:u16=1; let n:&u16=&D;}", null);
    table.row("fn f()->u8{w!{}} macro w(){{static D:u8=1; struct S(u8); fn g(s:S)->u8{D} g(S(D))}}", null);
    table.row("fn f()->u8{w!{a} D} macro w($n:ident){static D:u8=1; let $n=&D;}", error.NameFault);
    try table.end();
}

test "rust.body Self::X in an impl for a parameter, and impl Trait inside another's bound" {
    var table: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} struct N<T>(T); trait P{} trait B<R=Self>{type Output; fn b(self,r:R)->Self::Output;}" ++
            " trait It{type Item;} trait In<T>{} impl In<u8> for u16{} struct A; impl It for A{type Item=u16;} fn g<V>(i:impl It<Item=impl In<V>>,v:V){}",
    };
    table.row(
        "impl<T> B<N<T>> for T where T:P+B<Output=T>{type Output=N<T>; fn b(self,r:N<T>)->Self::Output{r}}",
        null,
    );
    table.row(
        "impl<T> B<N<T>> for T where T:P+B<Output=T>{type Output=N<T>; fn b(self,r:N<T>)->Self::Output{self}}",
        true,
    );
    // An item in a body does not see the bounds of the function around it.
    table.row("fn f<I:B>(i:I){fn h<I:It>(i:I,t:I::Item)->I::Item{t}}", null);
    table.row("fn f(){g(A,1u8)}", null);
    table.row("fn f(){g(A,true)}", true);
    // In the bound of a named parameter it is a parameter of the function too.
    table.row("fn k<I:It<Item=impl In<u8>>>(i:I){h(i,1u8)} fn h<I:It<Item=impl In<V>>,V>(i:I,v:V){}", null);
    table.row("fn f(){h(A,1u8)} fn h<I:It<Item=impl In<V>>,V>(i:I,v:V){}", null);
    table.row("fn f(){h(A,true)} fn h<I:It<Item=impl In<V>>,V>(i:I,v:V){}", true);
    try table.end();
}

test "rust.body an async function or block gives a future of its result" {
    var table: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"future_trait\"] trait Fu{#[lang=\"future_output\"] type Output;}" ++
            " fn h<T:Fu>(t:T,x:T::Output){} async fn unit(){} async fn same(x:&u8)->&u8{x} fn never()->!{loop{}}",
    };
    table.row("async fn f()->u8{1}", null);
    table.row("async fn f()->u8{true}", true);
    table.row("trait Ob{} async fn f()->dyn Ob{loop{}}", .object_return);
    table.row("fn f(){h(unit(),())}", null);
    table.row("fn f(){h(unit(),1u8)}", true);
    table.row("async fn f(a:&u8){h(same(a),a)}", null);
    table.row("fn f(){let y=2u8; h(async move{let z=y; return z;},1u8)}", null);
    table.row("fn f(){h(async{1u8},true)}", true);
    table.row("fn f(){let c=||h(async{const{1u8}},1u8); c()}", null);
    table.row("fn f(){h(async{never()},1u8)}", null);
    table.row("fn f(){'a:loop{let x=async{break 'a;};}}", error.NameFault);
    try table.end();
}

test "rust.body a derived Clone of a Copy type and Eq check the fields without const" {
    var table: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"copy\"] trait Copy:Clone{} #[rustc_diagnostic_item=\"Copy\"] trait X{}" ++
            " #[lang=\"clone\"] #[rustc_diagnostic_item=\"Clone\"] const trait Clone:Sz{fn clone(&self)->Self;} trait Sz{} impl<T> Sz for T{}" ++
            " #[lang=\"eq\"] const trait PartialEq{} #[rustc_diagnostic_item=\"Eq\"] const trait Eq{#[rustc_diagnostic_item=\"assert_receiver_is_total_eq\"] fn total(&self){}}" ++
            " #[rustc_builtin_macro] macro Clone($i:item){} #[rustc_builtin_macro] macro Copy($i:item){} #[rustc_builtin_macro] macro Eq($i:item){}" ++
            " impl Copy for u8{} impl Clone for u8{fn clone(&self)->u8{*self}} impl Eq for u8{} fn k<T:Clone>(){} fn e<T:Eq>(){} const fn kc<T:const Clone>(){}",
    };
    table.row("fn f(){kc::<S>()} #[derive_const(Clone)] struct S(u8); impl Copy for S{}", null);
    try table.end();
}

test "rust.body a const block has the bounds and items around it, and may name what it may not call" {
    var table: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} trait M{const B:u8;} struct C<I>(I); const fn h<T:[const] Q>(){} const fn k<T>(){} const trait Q{} struct S; impl Q for S{}",
    };
    table.row("impl<I:M> C<I>{const D:u8=const{I::B};}", null);
    table.row("impl<I> C<I>{const D:u8=const{I::B};}", true);
    table.row("trait X{type I:M; const D:u8=const{Self::I::B};}", null);
    table.row("fn f<I:M>(){let c=||const{I::B};}", null);
    table.row("fn f<const N:usize>()->[u8;N]{const{struct S<const L:usize>([u8;L]); let s=S([0;N]); s.0}}", null);
    table.row("fn f()->u8{const{struct S(bool); let s=S(true); s.0}}", true);
    table.row("fn f(){let x=const{if true{h::<S>}else{k::<S>}}; x()}", null);
    table.row("fn f(){const{h::<S>()}}", true);
    table.row("fn f(){const{let x=h::<S>; x()}}", true);
    try table.end();
}

test "rust.items `?Sized + PointeeSized` asks for no metadata, and an impl's trait is in scope inside it" {
    const lib =
        " #[lang=\"sized\"] trait Z:MS{} #[lang=\"meta_sized\"] trait MS:PS{} #[lang=\"pointee_sized\"] trait PS{} #[lang=\"copy\"] trait Cp{} trait H:PS{fn hash<S>(&self,s:&mut S);} impl<T:?Z+PS> H for *const T{fn hash<S>(&self,s:&mut S){}} impl<T:?Z+PS+H> H for &T{fn hash<S>(&self,s:&mut S){}} struct NN<T:PS>(*const T);";
    var t: Table = .{ .after = lib };
    t.row("fn f<T:PS,S>(p:*const T,s:&mut S){p.hash(s);}", null);
    t.row("fn f<T:?Z,S>(p:*const T,s:&mut S){p.hash(s);}", null);
    t.row("fn hash<T:PS,S>(p:*const T,s:&mut S){use H as J; p.hash(s);}", null);
    try t.end();
    t = .{
        .after = " mod m{pub trait H{fn hash(&self);} impl<T> H for *const T{fn hash(&self){}} } struct NN<T>(*const T); #[lang=\"sized\"] trait Z{}",
    };
    t.row("impl<T> m::H for NN<T>{fn hash(&self){self.0.hash()}}", null);
    t.row("impl<T> NN<T>{fn hash(&self){self.0.hash()}}", true);
    t.row("fn hash<T>(p:*const T){use m::H; p.hash()}", null);
    t.row("fn hash<T>(p:*const T){use crate::m::H; p.hash()}", null);
    t.row(
        "fn f(n:u8)->u8{use n::*; match n{A::N=>1,A::N..=9=>2,_=>3}} mod n{pub trait C{const N:u8;} pub struct A; impl C for A{const N:u8=1;}}",
        null,
    );
    t.row(
        "fn f(){let _=Cur::<&u8,&S>{};} type Cur<F,T>=<T as Ok<F>>::Cur; trait Ok<F>{type Cur;} struct S; struct M; impl<'a,F> Ok<&'a F> for &'a S{type Cur=M;}",
        null,
    );
    try t.end();
}

const size_traits =
    \\#[lang="pointee_sized"] trait PointeeSized {}
    \\#[lang="meta_sized"] trait MetaSized: PointeeSized {}
    \\#[lang="sized"] trait Sized: MetaSized {}
;

test "rust.body a trait alias supplies and requires its own size bound" {
    var t: Table = .{ .after = size_traits ++
        \\auto trait Au {}
        \\trait Al = Au;
        \\trait Empty = ;
        \\trait Weak = Au + PointeeSized;
        \\fn meta<T: MetaSized>() {}
        \\fn alias<T: Al + PointeeSized>() {}
        \\fn empty<T: Empty + PointeeSized>() {}
        \\fn weak<T: Weak + PointeeSized>() {}
    };
    t.row("fn f<T:Al+PointeeSized>() { meta::<T>(); }", null);
    t.row("fn f<T:Empty+PointeeSized>() { meta::<T>(); }", null);
    t.row("fn f<T:Weak+PointeeSized>() { meta::<T>(); }", .unsatisfied_bound);
    t.row("fn f<T:Au+PointeeSized>() { alias::<T>(); }", .unsatisfied_bound);
    t.row("fn f<T:PointeeSized>() { empty::<T>(); }", .unsatisfied_bound);
    t.row("fn f<T:Au+PointeeSized>() { weak::<T>(); }", null);
    t.row("fn f<T:Au+MetaSized>() { alias::<T>(); empty::<T>(); }", null);
    try t.end();
}

test "rust.items an impl reports each missing supertrait once" {
    inline for (.{
        "trait N {} trait S: N {}",
        "trait N<'a> {} trait S: for<'a> N<'a> {}",
    }) |traits| {
        const code = try items(size_traits ++ "unsafe extern \"C\" { type E; }" ++ traits ++ "impl S for E {}");
        try testing.expectEqualStrings("E0277", code orelse return error.ExpectedRejection);
        try testing.expectEqual(2, mem.count(u8, said.items, "E0277"));
    }
}

test "rust.body `[x; _]` takes its length from where it goes" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"copy\"] trait Cp{} struct U{p:[u8;4]} enum Op<T>{N,S(T)}",
    };
    t.row("fn f(){let x=U{p:[1;_]};}", null);
    t.row("fn f(){let x=[1;_];}", .type_annotations_needed);
    t.row("fn f(x:&u8)->[&u8;1]{[x;_]}", null);
    t.row("fn f(x:&mut u8)->[&mut u8;2]{[x;_]}", true);
    t.row("fn f<const N:usize>()->[u8;N]{[0;_]}", null);
    t.row(
        "fn f(x:M<3>)->usize{x.l()} struct M<const N:usize>; trait B{} struct I<const N:usize>; impl B for I<3>{} impl<const N:usize> M<{ N }> where I<{ N }>:B{fn l(self)->usize{N}}",
        null,
    );
    try t.end();
}

test "rust.body a value unsizes from what the goals say it is, also where a bound says how" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"copy\"] trait Cp{} #[lang=\"unsize\"] trait Un<T:?Z>{} #[lang=\"coerce_unsized\"] trait CU<T>{} impl<'a,'b:'a,T:?Z+Un<U>,U:?Z> CU<&'a U> for &'b T{} impl<T:?Z+Un<U>,U:?Z> CU<*const U> for *const T{} struct P<T:?Z>(*const T); impl<T:?Z+Un<U>,U:?Z> CU<P<U>> for P<T>{} trait F<X>{fn from(x:X)->Self;} impl<X> F<X> for X{fn from(x:X)->X{x}} impl<T:?Z> F<&T> for P<T>{fn from(x:&T)->Self{loop{}}} impl<T:?Z> F<&mut T> for P<T>{fn from(x:&mut T)->Self{loop{}}}",
    };
    t.row("fn f(x:&[u8;1]){let p:P<[u8]>=P::from(x);}", null);
    t.row("fn f(x:&[u8;1]){let p:P<[u16]>=P::from(x);}", true);
    t.row("fn f<D:?Z,T:Un<D>>(p:*const T)->*const D{p as *const D}", null);
    t.row("fn f<D:?Z,T:Un<D>>(p:*const T){g(p as *const D)} fn g<X:?Z>(x:*const X){}", null);
    t.row("fn f<D:?Z,T>(p:*const T){g(p as *const D)} fn g<X:?Z>(x:*const X){}", true);
    t.row(
        "fn f<D:?Z,T:Un<D>>(){g::<D>(d::<T>() as *const D)} fn g<X:?Z>(x:*const X){} fn d<T>()->*const T{loop{}}",
        null,
    );
    try t.end();
}

test "rust.body the right side of an operator coerces to what the goals say of the left side" {
    const lib =
        " #[lang=\"sized\"] trait Z{} #[lang=\"copy\"] trait Cp{} #[lang=\"unsize\"] trait Un<T:?Z>{} #[lang=\"coerce_unsized\"] trait CU<T>{} impl<'a,'b:'a,T:?Z+Un<U>,U:?Z> CU<&'a U> for &'b T{} enum Op<T>{None,Some(T)} use Op::Some; #[lang=\"eq\"] trait PE<R:?Z=Self>{fn eq(&self,o:&R)->bool;} impl<T:PE> PE for Op<T>{fn eq(&self,o:&Self)->bool{true}} impl<A:?Z+PE<B>,B:?Z> PE<&B> for &A{fn eq(&self,o:&&B)->bool{true}} impl<T:PE<U>,U> PE<[U]> for [T]{fn eq(&self,o:&[U])->bool{true}} impl PE for u8{fn eq(&self,o:&u8)->bool{true}}";
    var t: Table = .{ .after = lib };
    t.row("fn f(b:Op<&[u8]>)->bool{b==Some(b\"\")}", null);
    t.row("fn f(b:Op<&[u8]>)->bool{if b==Some(b\"\"){true}else{false}}", null);
    t.row("fn f(b:Op<&[u8]>)->bool{let c=b; c==Some(b\"\")}", null);
    t.row("fn f()->bool{let c=g(); c==Some(b\"\")} fn g()->Op<&'static [u8]>{loop{}}", null);
    t.row(
        "fn f(i:J)->bool{let c=i.n(); c==Some(b\"\")} trait I{type T;fn n(&self)->Op<Self::T>;} struct J; impl I for J{type T=&'static [u8]; fn n(&self)->Op<&'static [u8]>{loop{}}}",
        null,
    );
    t.row(
        "fn f(i:J)->bool{let c=i.n(); c==Some(b\"\")} trait I{type T;fn n(&self)->Op<Self::T>;} struct J; impl I for J{type T=u8; fn n(&self)->Op<u8>{loop{}}}",
        true,
    );
    try t.end();
}

test "rust.types a bound in scope comes before the one that the associated type declares" {
    const lib =
        " #[lang=\"sized\"] trait Z{} #[lang=\"copy\"] trait Cp{} enum Op<T>{None,Some(T)} enum No{} trait Try:FR<Self::Residual>{type Output; type Residual:Res<Self::Output>;} trait FR<R>{} impl<T> FR<Op<No>> for Op<T>{} trait Res<O>{type TT:Try<Output=O,Residual=Self>;} impl<T> Res<T> for Op<No>{type TT=Op<T>;} impl<T> Try for Op<T>{type Output=T;type Residual=Op<No>;} trait It{type Item;} struct By<'a,T>(&'a mut T); impl<T:It> It for By<'_,T>{type Item=T::Item;}" ++
        " type Ch<T,V>=<<T as Try>::Residual as Res<V>>::TT; #[lang=\"fn_once\"] #[rustc_paren_sugar] trait FnOnce<A>{#[lang=\"fn_once_output\"] type Output;} #[lang=\"fn_mut\"] #[rustc_paren_sugar] trait FnMut<A>:FnOnce<A>{} #[lang=\"tuple_trait\"] trait Tu{} struct GS<'a,I,R>(I,&'a mut R); fn tp<I,T,R,F,U>(iter:I,f:F)->Ch<I::Item,U> where I:It<Item:Try<Output=T,Residual=R>>, F:FnMut(GS<'_,I,R>)->U, R:Res<U>{loop{}} fn tq<I,U>(iter:I,f:U)->Ch<I::Item,U> where I:It<Item:Try>, <I::Item as Try>::Residual:Res<U>{loop{}} fn mk<X>()->X{loop{}}";
    var t: Table = .{ .after = lib };
    t.row("fn f<S:It,B>(s:&mut S)->Ch<S::Item,B> where S::Item:Try<Residual:Res<B>>{tq(By(s),mk())}", null);
    t.row("fn f<S:It,B>(s:&mut S)->Ch<S::Item,B> where S::Item:Try<Residual:Res<B>>{tp(By(s),|i|mk())}", null);
    t.row(
        "fn f<S,B>(s:S)->Ch<S,B> where S:Try<Residual:Res<B>>{g(s)} fn g<S:Try,U>(s:S)->Ch<S,U> where S::Residual:Res<U>{loop{}}",
        null,
    );
    t.row(
        "trait Jt{type Item; fn tc<B>(&mut self)->Ch<Self::Item,B> where Self:Z, Self::Item:Try<Residual:Res<B>>, B:FI<<Self::Item as Try>::Output>{tr(Bz(self),|i|i.collect())} fn collect<B:FI<Self::Item>>(self)->B where Self:Z{loop{}}} trait FI<A>{} struct Bz<'a,T>(&'a mut T); impl<T:Jt> Jt for Bz<'_,T>{type Item=T::Item;} struct GT<'a,I,R>(I,&'a mut R); impl<I:Jt<Item:Try<Residual=R>>,R> Jt for GT<'_,I,R>{type Item=<I::Item as Try>::Output;} fn tr<I,T,R,F,U>(iter:I,f:F)->Ch<I::Item,U> where I:Jt<Item:Try<Output=T,Residual=R>>, F:FnMut(GT<'_,I,R>)->U, R:Res<U>{loop{}}",
        null,
    );
    try t.end();
    t = .{ .after = " trait R<T>{fn mk()->T;} trait X{type A:R<u8>;} #[lang=\"sized\"] trait Z{}" };
    t.row("fn f<S:X>() where S::A:R<u16>{let y=<S::A>::mk(); let z:u16=y;}", null);
    t.row("fn f<S:X>() where S::A:R<u16>{let y=<S::A>::mk(); let z:u8=y;}", true);
    t.row("fn f<S:X>() where S::A:R<u16>{let y:u8=<S::A as R<u8>>::mk();}", null);
    try t.end();
}

test "rust.items a trait's default for a constant names only the parameters before it" {
    const lib =
        " #[lang=\"sized\"] trait Z{} #[lang=\"copy\"] trait Cp{} #[lang=\"manually_drop\"] struct MD<T:?Z>(T); impl<T> MD<T>{const fn new(x:T)->MD<T>{MD(x)} fn into(x:MD<T>)->T{loop{}}} impl<T> Cp for MD<T>{} struct As{a:bool} impl As{const NO:Self=As{a:false};}";
    var t: Table = .{ .after = lib };
    t.row(
        "trait TF<S,const A:As={As::NO}> where S:?Z{unsafe fn t(s:S)->Self where S:Z,Self:Z{let x:u8=1; loop{}}}",
        null,
    );
    t.row(
        "trait TF<S,const A:u8={1}> where S:?Z{unsafe fn t(s:S)->Self where S:Z,Self:Z{union X<S,D>{s:MD<S>,d:MD<D>} let x=X{s:MD::new(s)}; let d=unsafe{x.d}; MD::into(d)}}",
        null,
    );
    t.row(
        "trait TF<S>{unsafe fn t(s:S)->Self where S:Z,Self:Z{union X<S,D>{s:MD<S>,d:MD<D>} let x=X{s:MD::new(s)}; let d=unsafe{x.d}; MD::into(d)}}",
        null,
    );
    t.row(
        "trait TF<S>{unsafe fn t(s:S)->Self where S:Z,Self:Z{union X<S,D>{s:MD<S>,d:MD<D>} let x=X::<S,Self>{s:MD::new(s)}; loop{}}}",
        null,
    );
    t.row("trait TF<S>{unsafe fn t(s:S)->Self where S:Z,Self:Z{struct X<S>{s:MD<S>} loop{}}}", null);
    try t.end();
}

test "rust.items a computed default of a constant parameter is its value" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} struct As{a:bool} impl As{const NO:Self=As{a:false};} trait TF<S,const A:u8={1}>{fn t(&self,s:[u8;1]);} struct K<const N:usize={1+1}>; const fn two()->usize{2} trait Dn<const N:usize,const M:usize={two()}>{fn a(&self)->[u8;M];}",
    };
    t.row("fn f<T:TF<u8,1>>(t:T){g(t)} fn g<T:TF<u8>>(t:T){}", null);
    t.row("fn f<T:TF<u8,2>>(t:T){g(t)} fn g<T:TF<u8>>(t:T){}", true);
    t.row("fn f(k:K)->K<2>{k}", null);
    t.row("fn f(k:K)->K<3>{k}", true);
    t.row("fn f<T:Dn<7>>(t:T)->[u8;2]{t.a()}", null);
    t.row("fn f<T:Dn<7>>(t:T)->[u8;7]{t.a()}", true);
    try t.end();
}

test "rust.body the opaque type of an alias has its value where `define_opaque` says" {
    const lib =
        " #[lang=\"sized\"] trait Z{} #[lang=\"copy\"] trait Cp{} #[lang=\"fn_once\"] #[rustc_paren_sugar] trait FnOnce<A>{#[lang=\"fn_once_output\"] type Output;} #[lang=\"tuple_trait\"] trait Tu{} struct M<'a,F>(&'a u8,F); fn m<F:FnOnce()->u8>(x:&u8,f:F)->M<'_,F>{M(x,f)} fn g()->u8{1}";
    var t: Table = .{ .before = "#[rustc_builtin_macro(define_opaque)] macro define_opaque($t:tt){} ", .after = lib };
    t.row("#[define_opaque(L)] fn f(c:u8)->L{move||c} type L=impl (FnOnce()->u8)+Cp;", null);
    t.row("#[define_opaque(L)] fn f(c:u8)->L{g} type L=impl FnOnce()->u8;", null);
    t.row("#[define_opaque(L)] fn f(c:u8)->L{||true} type L=impl FnOnce()->u8;", true);
    t.row("fn f(c:u8)->L{g} type L=impl FnOnce()->u8;", true);
    t.row("#[define_opaque(K)] fn f(c:u8)->L{g} type L=impl FnOnce()->u8; type K=impl FnOnce()->u8;", true);
    t.row("#[define_opaque(L)] fn f<'a>(c:&'a u8)->L<'a>{M(c,g)} type L<'a>=M<'a,impl FnOnce()->u8>;", null);
    t.row("#[define_opaque(L)] fn f(c:&u8)->L<'_>{m(c,g)} type L<'a>=M<'a,impl FnOnce()->u8>;", null);
    t.row("#[define_opaque(L)] fn f(c:&u8)->L<'_>{m(c,1u8)} type L<'a>=M<'a,impl FnOnce()->u8>;", true);
    t.row(
        "fn f(c:&u8){#[define_opaque(L)] fn h(c:&u8)->L<'_>{m(c,g)} h(c);} type L<'a>=M<'a,impl FnOnce()->u8>;",
        null,
    );
    t.row("#[define_opaque(L)] fn f<A,B>(a:A,b:B)->L<B,A>{(a,b)} type L<X,Y>=impl Z;", null);
    t.row("#[define_opaque(L)] fn f<A,B>(a:A,b:B)->L<A>{(a,b)} type L<X>=impl Z;", true);
    t.row("#[define_opaque(L)] fn f<A>(a:A)->L<A,A>{a} type L<X,Y>=impl Z;", true);
    t.row("#[define_opaque(L)] fn f(a:u8)->L<u8>{a} type L<X>=impl Z;", true);
    t.row("#[define_opaque(L)] fn f()->L<3>{1u8} type L<const N:usize>=impl Z;", true);
    t.row("#[define_opaque(L)] fn f(a:&'static u8)->L<'static>{M(a,g)} type L<'a>=impl Z;", true);
    t.row("#[define_opaque(L)] fn f<A>(a:A)->L{||1u8} type L=impl FnOnce()->u8;", true);
    // Before 2024 the type of a function names what it captures, but an alias captures all.
    t.in.edition = .rust2021;
    t.row("#[define_opaque(L)] fn f<'a>(c:&'a u8)->L<'a>{M(c,g)} type L<'a>=M<'a,impl FnOnce()->u8>;", null);
    try t.end();
}

test "rust.types a bound of an opaque type may name a projection that waits for a variable" {
    const P =
        " #[lang=\"sized\"] trait Z{} trait St{type K;} struct Li<T>(T); impl St for u8{type K=u16;} impl<I:St> St for Li<I>{type K=I::K;} trait Pa<I,O,E>{fn go(&self,i:&I)->R<O,E>{loop{}} fn with<Y>(self,y:Y)->Wi<Self,Y,I,O,E> where Self:Z,Y:Ta<O>{loop{}}} enum R<O,E>{A(O),B(E)} trait Ta<O>{} impl Ta<u16> for bool{} struct An<I,O,E>(I,O,E); impl<I,O,E> Pa<I,O,E> for An<I,O,E>{} struct Wi<P,Y,I,O,E>(P,Y,I,O,E); impl<P:Pa<I,O,E>,Y:Ta<O>,I,O,E> Pa<I,Y,E> for Wi<P,Y,I,O,E>{} fn one<I:St,E>()->impl Pa<I,I::K,E>{let a:An<I,I::K,E>=loop{}; a}";
    var t: Table = .{ .after = P };
    t.row("fn f(i:&Li<u8>)->R<u16,i32>{one().go(i)}", null);
    t.row("fn f(i:&Li<u8>)->R<u8,i32>{one().go(i)}", true);
    t.row("fn f(i:&Li<u8>)->R<bool,i32>{one().with(true).go(i)}", null);
    t.row("fn f(i:&Li<u8>)->R<char,i32>{one().with('a').go(i)}", true);
    try t.end();
}

test "rust.types a number that no impl takes leaves the other impl" {
    const P =
        " #[lang=\"sized\"] trait Z{} struct N<T>(T); trait F<A>{} trait I<A>{} trait Tf<A>{} impl<T> F<T> for T{} impl F<N<u8>> for N<u64>{} impl<A,B:F<A>> I<B> for A{} impl Tf<u64> for N<u64>{} impl<T,U:I<T>> Tf<U> for T{} fn m<A:Tf<B>,B>(b:B)->A{loop{}}";
    var t: Table = .{ .after = P };
    t.row("fn f()->N<u64>{m(1)}", null);
    t.row("fn f()->N<u64>{m(N(1))}", true);
    t.row("fn f()->N<u64>{m(1u8)}", true);
    t.row("fn f()->N<u64>{m(1.0)}", true);
    try t.end();
}

test "rust.body what a borrow is expected to hold is a hint for the value" {
    var t: Table = .{
        .after = " enum O<T>{S(T),N} fn w(x:&O<&[u8]>){} #[lang=\"sized\"] trait Z{} #[lang=\"unsize\"] trait U<T:?Z>{} #[lang=\"coerce_unsized\"] trait C<T>{} impl<'a,'b:'a,T:?Z+U<V>,V:?Z> C<&'a V> for &'b T{}",
    };
    t.row("fn f(v:&[u8;2]){w(&O::S(v))}", null);
    t.row("fn f(v:&[u8;2]){let x:*const O<&[u8]>=&O::S(v);}", null);
    t.row("fn f(v:&[u8;2]){let x=O::S(v); w(&x)}", true);
    try t.end();
}

test "rust.body an unsized type expected of a call says nothing about its arguments" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"unsize\"] trait U<T:?Z>{} #[lang=\"coerce_unsized\"] trait C<T>{} impl<'a,'b:'a,T:?Z+U<V>,V:?Z> C<&'a V> for &'b T{} struct B<T:?Z>(*const T); impl<T> B<T>{fn new(x:T)->B<T>{loop{}}} impl<T:?Z+U<V>,V:?Z> C<B<V>> for B<T>{} trait K{fn k(&self)->Self;} impl K for u8{fn k(&self)->u8{0}} trait R{} impl R for u8{}",
    };
    t.row("fn f(v:&u8)->B<dyn R>{B::new(K::k(v))}", null);
    t.row("fn f(v:&i8)->B<dyn R>{B::new(K::k(v))}", true);
    try t.end();
}

test "rust.body a result hoped for without a size says nothing about what holds the arguments" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"deref\"] trait De{#[lang=\"deref_target\"] type Target:?Z; fn deref(&self)->&Self::Target;} impl<T:?Z> De for &T{type Target=T; fn deref(&self)->&T{*self}} #[lang=\"unsize\"] trait U<T:?Z>{} #[lang=\"coerce_unsized\"] trait C<T>{} impl<'a,'b:'a,T:?Z+U<V>,V:?Z> C<&'a V> for &'b T{} struct L<T>(T); fn a<T>(x:&[T])->&T{loop{}} fn b<T>(x:&L<T>)->&T{&x.0} fn c<'a,T:?Z>(x:&'a L<&T>)->&'a T{x.0}",
    };
    t.row("fn f<'a>(v:&'a [&'static str;2])->&'a str{a(v)}", null);
    t.row("fn f<'a>(v:&'a L<&'static str>)->&'a str{b(v)}", null);
    t.row("fn f<'a>(v:&'a [&'static [u8];2])->&'a [u8]{a(v)}", null);
    t.row("fn f(v:&[u8;2])->&u8{a(v)}", null);
    // Without a size of its own `T` is the `str`.
    t.row("fn f<'a>(v:&'a L<&'static str>)->&'a str{c(v)}", null);
    t.row("fn f(v:&[u8;2])->&str{a(v)}", true);
    try t.end();
}

test "rust.body an operator's operand takes what the only impl for the other one asks for" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"eq\"] trait E<R:?Z=Self>{fn eq(&self,o:&R)->bool;} impl E for u8{fn eq(&self,o:&u8)->bool{true}} impl E for i32{fn eq(&self,o:&i32)->bool{true}} impl<T:E<U>,U,const N:usize> E<[U;N]> for [T;N]{fn eq(&self,o:&[U;N])->bool{true}} impl<T:E<U>,U,const N:usize> E<[U]> for [T;N]{fn eq(&self,o:&[U])->bool{true}} #[lang=\"index\"] trait X<I:?Z>{type Output:?Z; fn index(&self,i:I)->&Self::Output;} struct M<K>(K); trait B<Q:?Z>{} impl<T:?Z> B<T> for T{} impl<K:B<Q>,Q:?Z> X<&Q> for M<K>{type Output=K; fn index(&self,i:&Q)->&K{&self.0}}",
    };
    t.row("fn f(o:[u8;2])->bool{[1,2]==o}", null);
    t.row("fn f(o:&[u8])->bool{[1,2]==*o}", null);
    t.row("fn f(o:[i32;2])->bool{[1u8,2]==o}", true);
    t.row("fn f(m:&M<u8>,k:&u8)->u8{m[k]}", null);
    t.row("fn f(m:&M<u8>,k:u8)->u8{m[k]}", true);
    try t.end();
}

// Every row was run through rustc.
test "rust.body the value of an alias meets its bounds by the alias's own clauses" {
    const lib =
        " #[lang=\"sized\"] trait Z{} #[lang=\"fn_once\"] #[rustc_paren_sugar] trait FnOnce<A>{#[lang=\"fn_once_output\"] type Output;} #[lang=\"tuple_trait\"] trait Tu{}" ++
        " trait D{} impl D for u8{} trait I{type Item;} struct N<T>(T); impl<T> I for N<T>{type Item=T;} struct S<T:D>(T); fn g<T:D>(){} trait Q<A>{} impl Q<u8> for u8{}";
    var t: Table = .{ .before = "#[rustc_builtin_macro(define_opaque)] macro define_opaque($t:tt){} ", .after = lib };
    t.row("#[define_opaque(L)] fn f<T:D>(t:T)->L<T>{t} type L<T>=impl D;", true);
    t.row("#[define_opaque(L)] fn f<T:D>(t:T)->L<T>{t} type L<T:D>=impl D;", null);
    t.row("#[define_opaque(L)] fn f<A:D,B>(a:A,b:B)->L<B,A>{a} type L<X,Y:D>=impl D;", null);
    t.row("#[define_opaque(L)] fn f<A:D,B:D>(a:A,b:B)->L<B,A>{a} type L<X:D,Y>=impl D;", true);
    t.row("#[define_opaque(L)] fn f<T:D>(t:T)->L<T>{t} type L<T>=impl Z;", null);
    t.row("#[define_opaque(L)] fn f<T:D>(t:T)->L<T>{S(t)} type L<T>=impl Z;", true);
    t.row("#[define_opaque(L)] fn f<T:D>(t:T)->L<T>{S(t)} type L<T:D>=impl Z;", null);
    // A closure and a function item run under clauses of their own.
    t.row("#[define_opaque(L)] fn f<T:D>(t:T)->L<T>{||()} type L<T>=impl FnOnce();", true);
    t.row("#[define_opaque(L)] fn f<T:D>(t:T)->L<T>{||()} type L<T:D>=impl FnOnce();", null);
    t.row("#[define_opaque(L)] fn f<T:D>(t:T)->L<T>{g::<T>} type L<T>=impl FnOnce();", true);
    t.row("#[define_opaque(L)] fn f<T>(t:T)->L<T> where u8:D{||()} type L<T>=impl FnOnce();", null);
    t.row("trait W{#[define_opaque(L)] fn f(self)->L<Self> where Self:Z{||()}} type L<T>=impl FnOnce();", true);
    // A type inside another has its value there as well.
    t.row("#[define_opaque(L)] fn f<T:D>(t:T)->L<T>{N(t)} type L<T>=impl I<Item=impl D>;", true);
    t.row("#[define_opaque(L)] fn f<T:D>(t:T)->L<T>{N(t)} type L<T>=impl I<Item=impl Z>;", null);
    t.row("#[define_opaque(K,L)] fn f()->(L,K){(1u8,1u8)} type L=impl Q<K>; type K=impl D;", null);
    try t.end();
}

test "rust.body a coercion knows its target, and derefs where the same type does not unsize" {
    const P =
        "#[lang=\"sized\"] trait Z{} #[lang=\"unsize\"] trait U<T:?Z>:?Z{} #[lang=\"coerce_unsized\"] trait Co<T>{} #[lang=\"deref\"] trait De{#[lang=\"deref_target\"] type Target:?Z; fn deref(&self)->&Self::Target;} #[lang=\"deref_mut\"] trait Dm:De{fn deref_mut(&mut self)->&mut Self::Target;} trait D{} impl D for u8{} #[lang=\"owned_box\"] struct Bx<T:?Z>(*const T); impl<T:?Z+U<V>,V:?Z> Co<Bx<V>> for Bx<T>{} fn bx<T>(t:T)->Bx<T>{loop{}} struct We<T:?Z>(*const T); impl<T:?Z+U<V>,V:?Z> Co<We<V>> for We<T>{} fn down<T:?Z>(b:&Bx<T>)->We<T>{loop{}} enum O<T>{N,S(T)} struct G<T>(T); impl<T> De for G<T>{type Target=T; fn deref(&self)->&T{&self.0}} impl<T> Dm for G<T>{fn deref_mut(&mut self)->&mut T{&mut self.0}} struct K<T>(T); trait Pa{type P;} impl<T:Pa> De for K<T>{type Target=K<T::P>; fn deref(&self)->&K<T::P>{loop{}}} fn up<T:Pa>(k:&K<T::P>,t:&T){} fn any(k:&K<u8>){} fn mk<T>()->T{loop{}} ";
    var t: Table = .{ .after = P };
    t.row("fn f(mut g:G<O<Bx<dyn D>>>){*g=O::S(bx(1u8));}", null);
    t.row("fn f(mut g:G<O<Bx<dyn D>>>){*g=O::S(bx(true));}", true);
    t.row("fn f(b:&Bx<u8>)->We<dyn D>{down(b) as We<dyn D>}", null);
    t.row("fn f(b:&Bx<u8>)->We<dyn D>{let w:We<dyn D>=down(b); w}", true);
    t.row("fn f<T:Pa>(k:&K<T>,t:&T){up::<T>(k,t)}", null);
    t.row("fn f<T:Pa>(k:&K<T>){any(k)}", true);
    t.row("fn f(){let v=mk(); let b:Bx<dyn D>=bx(v); let w:u8=v;}", null);
    t.row("fn f(){let v=mk(); let b:Bx<dyn D>=bx(v); let w:bool=v;}", true);
    try t.end();
}

test "rust.body an object is called through a supertrait whose arguments bind a lifetime" {
    const P =
        "#[lang=\"sized\"] trait Z{} #[lang=\"tuple_trait\"] trait Tu{} #[lang=\"fn_once\"] #[rustc_paren_sugar] trait O<A:Tu>{#[lang=\"fn_once_output\"] type Output;extern \"rust-call\" fn call_once(self,a:A)->Self::Output;} #[lang=\"fn_mut\"] #[rustc_paren_sugar] trait M<A:Tu>:O<A>{extern \"rust-call\" fn call_mut(&mut self,a:A)->Self::Output;} #[lang=\"fn\"] #[rustc_paren_sugar] trait F<A:Tu>:M<A>{extern \"rust-call\" fn call(&self,a:A)->Self::Output;} trait D{}  struct E(&'static u8); trait Ts:F(&mut dyn D)->E+'static{} trait Tr:for<'a> F(&'a u8)->&'a u8{} trait Tm:F(&mut u8)->bool{} ";
    var t: Table = .{ .after = P };
    t.row("fn f(g:&dyn Ts<Output=E>,w:&mut dyn D)->E{g(w)}", null);
    t.row("fn f(g:&dyn Ts,w:&mut dyn D)->E{g(w)}", null);
    t.row("fn f(g:&dyn Ts<Output=E>,w:&mut dyn D)->bool{g(w)}", true);
    t.row("fn f(g:&dyn Tr,w:&u8)->u8{*g(w)}", null);
    t.row("fn f(g:&dyn Tm<Output=bool>,mut w:&mut u8)->bool{g(&mut w)}", null);
    try t.end();
}

test "rust.body a type capture starts with an unreserved name or a lifetime" {
    var t: Table = .{ .before =
        \\#[lang="sized"] trait Sized {}
        \\macro_rules! choose {
        \\    ($t:ty = $e:expr) => { 1 };
        \\    ($($x:tt)*) => { 2 };
        \\}
        \\macro_rules! forward {
        \\    (meta $x:meta) => { choose!($x += 1) };
        \\    (expr $x:expr) => { choose!($x = 1) };
        \\    (pat $x:pat) => { choose!($x = 1) };
        \\    (ty $x:ty) => { choose!($x += 1) };
        \\    (path $x:path) => { choose!($x += 1) };
        \\    (whole $x:ty) => { choose!($x = 1) };
        \\    (ident $x:ident) => { choose!($x += 1) };
        \\    (lifetime $x:lifetime) => { choose!($x + Send += 1) };
        \\}
    };
    t.row("const CHECK: [(); 2] = [(); choose!(yield += 1)];", null);
    t.row("const CHECK: [(); 2] = [(); choose!(try += 1)];", null);
    t.row("const CHECK: [(); 2] = [(); choose!(gen += 1)];", null);
    t.row("const CHECK: [(); 1] = [(); choose!(r#yield += 1)];", null);
    t.row("const CHECK: [(); 1] = [(); choose!(r#try += 1)];", null);
    t.row("const CHECK: [(); 1] = [(); choose!(Send + r#yield += 1)];", null);
    t.row("const CHECK: [(); 1] = [(); choose!('static += 1)];", null);
    t.row("const CHECK: [(); 1] = [(); choose!('static + Send += 1)];", null);
    t.row("const CHECK: [(); 1] = [(); choose!(Send + 'static += 1)];", null);
    t.row("const CHECK: [(); 1] = [(); choose!(Fn() -> 'static + Send += 1)];", null);
    t.row("const CHECK: [(); 1] = [(); choose!(Fn() -> 'static += 1)];", null);
    t.row("const CHECK: [(); 2] = [(); choose!('static = 1)];", error.NameFault);
    t.row("const CHECK: [(); 2] = [(); forward!(meta x)];", null);
    t.row("const CHECK: [(); 2] = [(); forward!(expr x)];", null);
    t.row("const CHECK: [(); 2] = [(); forward!(pat x)];", null);
    t.row("const CHECK: [(); 2] = [(); forward!(ty x)];", null);
    t.row("const CHECK: [(); 1] = [(); forward!(path x)];", null);
    t.row("const CHECK: [(); 1] = [(); forward!(whole x)];", null);
    t.row("const CHECK: [(); 2] = [(); forward!(ident yield)];", null);
    t.row("const CHECK: [(); 1] = [(); forward!(ident r#yield)];", null);
    t.row("const CHECK: [(); 1] = [(); forward!(lifetime 'a)];", null);
    t.in.edition = .rust2021;
    t.row("const CHECK: [(); 1] = [(); choose!(gen += 1)];", null);
    t.in.edition = .rust2015;
    t.row("const CHECK: [(); 1] = [(); choose!(try += 1)];", null);
    try t.end();
}

test "rust.body a forwarded path but not metadata can extend a type bound" {
    var t: Table = .{ .before =
        \\#[lang="sized"] trait Sized {}
        \\macro_rules! choose {
        \\    ($t:ty = $e:expr) => { 1 };
        \\    ($($x:tt)*) => { 2 };
        \\}
        \\macro_rules! forward {
        \\    ($m:meta) => { choose!(Send + $m += 1) };
        \\}
        \\macro_rules! path {
        \\    ($m:path) => { choose!(Send + $m += 1) };
        \\}
    };
    t.row("const META: [(); 2] = [(); forward!(x)];", null);
    t.row("const PATH: [(); 1] = [(); path!(x)];", null);
    try t.end();
}

test "rust.body a forwarded statement cannot start a type capture" {
    var t: Table = .{ .before =
        \\#[lang="sized"] trait Sized {}
        \\macro_rules! choose {
        \\    ($t:ty = $e:expr) => { 1 };
        \\    ($s:stmt) => { 2 };
        \\}
        \\macro_rules! forward {
        \\    ($s:stmt) => { choose!($s) };
        \\}
    };
    t.row("const CHECK: [(); 2] = [(); forward!(x += 1)];", null);
    t.row("const CHECK: [(); 1] = [(); choose!(x += 1)];", null);
    try t.end();
}

test "rust.body a list of bounds takes the `+` of a `+=`" {
    var t: Table = .{
        .before = "macro_rules! put{($t:ty=$e:expr)=>{{let x:P<$t>=$e;}}} ",
        .after = " #[lang=\"sized\"] trait Z{} trait A{} impl A for u8{} struct P<T:?Z>(*const T);",
    };
    t.row("fn f(x:P<dyn A>){put!(dyn A+=x)}", null);
    t.row("fn f(x:P<dyn A>){put!(dyn A+ =x)}", null);
    t.row("fn f(){put!(&u8+=1)}", error.NameFault);
    t.row("fn f(x:S)->u8{x.0} struct S<T:A+=u8>(T);", null);
    t.row(
        "fn f(){} macro_rules! rest{($($n:tt:$t:ty)*)=>{}} macro_rules! w{($t:ty)=>{rest!(x:$t+:u8);}} w!(u8);",
        null,
    );
    try t.end();
}

test "rust.body what never ends takes the type its uses want, and a statement that never ends ends its block" {
    const P = "#[lang=\"sized\"] trait Z{} struct N(u8); fn r(n:&N)->u8{1} ";
    var t: Table = .{ .after = P };
    t.row("fn f()->u8{let n=loop{}; r(&n)}", null);
    t.row("fn f()->N{let n=loop{}; r(&n); n}", null);
    t.row("fn f()->u8{let n=loop{}; r(&n); n}", true);
    t.row("fn f(c:bool)->u8{if c{return q();}else{return 2;} fn q()->u8{1}}", null);
    t.row("fn f(c:bool)->u8{match c{true=>return 1,_=>{return 2}} fn q(){}}", null);
    t.row("fn f(c:bool)->u8{{if c{return 1}else{loop{}}} fn q(){}}", null);
    t.row("fn f()->u8{let y:u8=return 3;}", null);
    t.row("fn f(c:bool)->u8{if c{return 1;}else{} fn q(){}}", true);
    t.row("fn f(c:bool)->u8{match c{true=>return 1,_=>{}} fn q(){}}", true);
    try t.end();
}

test "rust.body the place of a raw pointer needs no mutable access" {
    const P =
        "#[lang=\"sized\"] trait Z{} #[lang=\"deref\"] trait De{#[lang=\"deref_target\"] type Target:?Z; fn deref(&self)->&Self::Target;} #[lang=\"deref_mut\"] trait Dm:De{fn deref_mut(&mut self)->&mut Self::Target;} struct I<'a>{p:*mut u8,m:&'a mut u8} struct O<'a>(I<'a>); impl<'a> De for O<'a>{type Target=I<'a>; fn deref(&self)->&I<'a>{&self.0}} struct W<'a>(I<'a>); impl<'a> De for W<'a>{type Target=I<'a>; fn deref(&self)->&I<'a>{&self.0}} impl<'a> Dm for W<'a>{fn deref_mut(&mut self)->&mut I<'a>{&mut self.0}} ";
    var t: Table = .{ .after = P };
    t.row("fn f(o:&O){unsafe{*o.p=1}}", null);
    t.row("fn f(o:&O)->*mut u8{unsafe{&raw mut *o.p}}", null);
    t.row("fn f(o:&O)->*mut u8{unsafe{&raw mut *(*o).p}}", null);
    t.row("fn f(w:&mut W){*w.m=1}", null);
    t.row("fn f(w:&mut W){let m=&mut *(**w).m;}", null);
    try t.end();
}

test "rust.body a trait's clause on its own associated type is a bound of that type" {
    const P =
        "#[lang=\"sized\"] trait Z{} trait Un{fn z(&self)->u8;} trait A{type U; fn u(&self)->Self::U;} trait B:A where Self::U:Un{} trait Sg where Self::U:Un, <Self as Sg>::V:Un, Self::U:Of<Self>{type U; type V; fn u(&self)->Self::U; fn v(&self)->Self::V;} trait Of<T:?Z>{fn of(&self,t:&T);} ";
    var t: Table = .{ .after = P };
    t.row("fn f<T:Sg>(t:&T)->u8{t.u().z()}", null);
    t.row("fn f<T:Sg>(t:&T)->u8{t.v().z()}", null);
    t.row("fn f<T:Sg>(t:&T){t.u().of(t)}", null);
    t.row("fn f<T:Sg>(t:&T){t.v().of(t)}", .no_method);
    t.row("fn f<T:B>(t:&T)->u8{t.u().z()}", .no_method);
    try t.end();
}

test "rust.body a variable bound to a type with a constant expression meets the constant's value" {
    var t: Table = .{
        .after = "#[lang=\"sized\"] trait Z{} #[lang=\"coerce_unsized\"] trait Cu<T>{} const CA:usize=4; struct C<const N:usize>; struct B<T:?Z,A=C<CA>>(A,*const T); struct V<T,A=C<CA>>(A,*const T); impl<T,A> V<T,A>{fn n()->Self{loop{}} fn b(self)->B<[T],A>{loop{}}} ",
    };
    t.row("fn f()->B<[u8]>{let v=V::<u8>::n(); v.b()}", null);
    t.row("fn f()->B<[u8],C<4>>{let v=V::<u8>::n(); v.b()}", null);
    t.row("fn f()->B<[u8],C<5>>{let v=V::<u8>::n(); v.b()}", .mismatched_types);
    try t.end();
}

test "rust.body a cast to a pointer whose pointee is open waits for the uses" {
    var t: Table = .{
        .after = "#[lang=\"sized\"] trait Z{} #[lang=\"unsize\"] trait Us<T:?Z>{} #[lang=\"coerce_unsized\"] trait Cu<T>{} #[lang=\"receiver\"] trait Rc{} struct B<T:?Z>(*const T); impl<T:?Z+Us<U>,U:?Z> Cu<B<U>> for B<T>{} impl<'a,'b:'a,T:?Z+Us<U>,U:?Z> Cu<&'a U> for &'b T{} fn b<T>(t:T)->B<T>{loop{}} struct W<T>(T); trait Tr{} impl Tr for u8{} fn no(x:B<bool>){} ",
    };
    t.row("fn f()->W<B<dyn Tr>>{let w=W(b(1u8) as B<_>); w}", null);
    t.row("fn f(x:&u8)->W<&dyn Tr>{let w=W(x as &_); w}", null);
    t.row("fn f(){no(b(true) as B<_>)}", null);
    t.row("fn f(){no(b(1u8) as B<_>)}", .mismatched_types);
    try t.end();
}

test "rust.body what a closure writes with holes takes them from the bound" {
    var t: Table = .{
        .after = "#[lang=\"sized\"] trait Z{} #[lang=\"tuple_trait\"] trait Tu{} #[lang=\"fn_once\"] trait Fo<A:Tu>{#[lang=\"fn_once_output\"] type Output;} struct W<T>(T); fn s(x:&str)->u8{0} fn c<T,R,F:Fo<(T,),Output=R>>(t:T,f:F)->R{loop{}} ",
    };
    t.row("fn f(x:W<&&str>)->u8{c(x,|w:W<_>|s(w.0))}", null);
    t.row("fn f(x:(u8,W<&&str>))->u8{c(x,|(_,w):(_,W<_>)|s(w.0))}", null);
    t.row("fn f(x:W<u8>)->u8{c(x,|w:W<_>|s(w.0))}", .mismatched_types);
    try t.end();
}

test "rust.types a higher-ranked bound's alias keeps the binder's lifetime in its value" {
    const P =
        "#[lang=\"sized\"] trait Z{} trait B{type V<'a>;type P;} impl B for u8{type V<'a>=&'a u8;type P=u16;} trait No<T>{} fn need<F:for<'a> No<&'a u8>>(f:F){} fn both<F:for<'a,'b> No<&'b &'a u8>>(f:F){} fn one<F:No<&'static u8>>(f:F){} fn plain<F:for<'a> No<&'a u16>>(f:F){} ";
    var t: Table = .{ .after = P };
    t.row("fn f<F:for<'a> No<<u8 as B>::V<'a>>>(f:F){need(f)}", null);
    t.row("fn f<F:for<'a> No<<u8 as B>::V<'a>>>(f:F){one(f)}", null);
    t.row("fn f<F:for<'a,'b> No<&'b <u8 as B>::V<'a>>>(f:F){both(f)}", null);
    t.row("fn f<F:for<'a> No<&'a <u8 as B>::P>>(f:F){plain(f)}", null);
    t.row("fn f<F:No<<u8 as B>::V<'static>>>(f:F){need(f)}", true);
    t.row("fn f<F:for<'a> No<<u8 as B>::V<'a>>>(f:F){plain(f)}", true);
    try t.end();
}

test "rust.types a bound hides the impl that gives its associated types" {
    const P =
        "#[lang=\"sized\"] trait Z{} trait J{type Item;} trait K:J{} struct I<T>(T); impl<T> J for I<T>{type Item=T;} fn pair<X:J<Item=Y::Item>,Y:J>(x:X,y:Y){} fn one<X:J<Item=Y>,Y>(x:X){} fn eq<X:J>(x:X,y:X::Item){} ";
    var t: Table = .{ .after = P };
    t.row("fn h<T>(i:I<T>,k:I<T>) where I<T>:K {pair(k,i)}", null);
    t.row("fn h<T>(i:I<T>,k:I<T>) {pair(k,i)}", null);
    t.row("fn d<T>(k:I<T>) where I<T>:K {one::<I<T>,T>(k)}", true);
    t.row("fn d<T>(k:I<T>) where I<T>:K {one(k)}", null);
    t.row("fn e<T>(k:I<T>,t:T) where I<T>:K {eq(k,t)}", true);
    t.row("fn e<T>(k:I<T>,t:T) where I<T>:J {eq(k,t)}", true);
    t.row("fn h<T>(i:I<T>,k:I<u8>) where I<T>:K {pair(k,i)}", true);
    t.row("fn h<T>(i:I<u8>,k:I<T>) where I<T>:K {pair(k,i)}", true);
    t.row("fn h<T>(i:I<T>) where I<T>:K {let x:<I<T> as J>::Item=i.0;}", true);
    t.row("fn h<T>(k:I<T>)-><I<T> as J>::Item where I<T>:K {k.0}", true);
    try t.end();
}

test "rust.body a negated value and an array's later elements know the type that is expected" {
    const P =
        "#[lang=\"sized\"] trait Z{} #[lang=\"unsize\"] trait U<T:?Z>:?Z{} #[lang=\"neg\"] trait Neg{type Output; fn neg(self)->Self::Output;} impl Neg for i64{type Output=i64;fn neg(self)->i64{self}} trait D{} impl D for u8{} impl D for i32{} impl D for f64{} impl<T:?Z> D for &T{} trait Q{} impl Q for bool{} trait De{fn de()->Self;} fn d<T:De>()->T{T::de()} impl De for i64{fn de()->i64{1}} struct A;struct B;impl Neg for B{type Output=A;fn neg(self)->A{A}} fn e(x:&dyn D){} fn q(x:&dyn Q){} #[lang=\"tuple_trait\"] trait Tu{} #[lang=\"fn_once\"] #[rustc_paren_sugar] trait Fo<A>{#[lang=\"fn_once_output\"] type Output;} #[lang=\"fn_mut\"] #[rustc_paren_sugar] trait Fm<A>:Fo<A>{} #[lang=\"fn\"] #[rustc_paren_sugar] trait Fnn<A>:Fm<A>{} fn on<T,F:Fnn(&T)>(f:F)->O<T>{loop{}} enum O<T>{N,S(T)} ";
    var t: Table = .{ .after = P };
    t.row("fn a(c:bool){let x:i64=-(if c{d()}else{d()});}", null);
    t.row("fn a(c:bool){let x:i64=-(match c{_=>d()});}", null);
    t.row("fn a(c:bool){let x:A=-B;}", null);
    t.row("fn a(c:bool){let x:A=-(if c{B}else{B});}", true);
    t.row("fn a(){let v=1; e(&v); let w:u8=v;}", null);
    t.row("fn a(){let v=1; e(&v);}", null);
    t.row("fn a(){let v=1.0; e(&v);}", null);
    t.row("fn a(){let v=1; q(&v);}", true);
    t.row("fn a(h:fn(&dyn D)){let r:O<u8>=on(|x:&_|h(x as &dyn D));}", null);
    t.row("fn a(h:fn(&dyn D)){let r:O<u8>=on(|x:&_|h(x));}", null);
    t.row("fn a(h:fn(&dyn Q)){let r:O<u8>=on(|x:&_|h(x));}", true);
    t.row("fn a(s:&str,r:&u8){let x=[(1u8,O::S(r as &dyn D)),(2,O::S(&s))];}", null);
    t.row("fn a(s:&str,r:&u8){let x=[(1u8,O::S(&s)),(2,O::S(r as &dyn D))];}", true);
    t.row("fn a(s:&str,r:&u8){let x=[r as &dyn D,&s];}", null);
    t.row("fn a(s:&str,r:&[u8]){let x=[(1u8,r),(2,&[1])];}", null);
    t.row("fn a(){let x=[&[1u8,2],&[1]];}", true);
    t.row("fn a(c:bool){let x=[O::N,O::S(1u8),O::N];}", null);
    t.row("fn a(c:bool){let x=[loop{},O::S(1u8),O::N];}", null);
    try t.end();
}

test "rust.body a pattern can name its enum through a trait or an alias" {
    var t: Table = .{
        .after = "#[lang=\"sized\"] trait Z{} trait Ent{type C;} trait Mo{type E:Ent;fn f(&self,c:<Self::E as Ent>::C)->u8;} enum Col<T>{Id,Nm,V(T)} struct En; impl Ent for En{type C=Col<u8>;} type Al=<En as Ent>::C;",
    };
    t.row("fn f(c:Col<u8>)->u8{match c{<En as Ent>::C::Id=>1,<En as Ent>::C::Nm=>2,Al::V(x)=>x}}", null);
    t.row("fn f(c:&Col<u8>)->u8{match c{<En as Ent>::C::Id=>1,Al::Nm=>2,_=>3}}", null);
    t.row("fn f(c:Col<u8>)->u8{match c{<En as Ent>::C::Id=>1,Al::V(x)=>x}}", .non_exhaustive);
    t.row("fn f(c:Col<u16>)->u8{match c{<En as Ent>::C::Id=>1,_=>2}}", .mismatched_types);
    t.row(
        "impl Mo for Md{type E=En;fn f(&self,c:<Self::E as Ent>::C)->u8{match c{<Self::E as Ent>::C::Id=>1,_=>3}}} struct Md;",
        null,
    );
    const to = " enum Co{V(u8),W{x:u8},A} enum Pk{V} trait To{type C; fn f(c:Self::C)->u8;}";
    t.row(
        "impl To for Pk{type C=Co; fn f(c:Self::C)->u8{match c{Self::C::A=>1,Self::C::V(x)=>x,Self::C::W{x}=>x}}}" ++
            to,
        null,
    );
    t.row("impl To for Pk{type C=Co; fn f(c:Self::C)->u8{match c{Self::C::A=>1}}}" ++ to, true);
    t.row(
        "impl To for Pk{type C=Co; fn f(c:Self::C)->u8{match c{Self::C::A=>1,Self::C::V(x)=>g(x),_=>2}}} fn g(b:bool)->u8{0}" ++ to,
        true,
    );
    try t.end();
}

test "rust.body a constant's written type has the values of what it names" {
    var t: Table = .{
        .after = "#[lang=\"sized\"] trait Z{} #[lang=\"clone\"] trait C{} #[lang=\"index\"] trait Ix<I>{type Output:?Z; fn index(&self,i:I)->&Self::Output;} struct R; impl<T,const N:usize> Ix<R> for [T;N]{type Output=[T]; fn index(&self,i:R)->&[T]{loop{}}} const N:usize=4; static K:[u8;N]=[1;N]; const L:[u8;N]=[1;N]; trait H{const A:[u8;N]; type X; const B:&'static [Self::X;N];} impl H for u8{const A:[u8;N]=[1;N]; type X=bool; const B:&'static [bool;N]=&[true;N];} fn e<T,const M:usize>(a:&[T;M],b:&[T;M]){} fn mk<T>()->T{loop{}} ",
    };
    t.row("fn f()->&'static [u8]{&K[R]}", null);
    t.row("fn f()->&'static [u8]{&L[R]}", null);
    t.row("fn f(){e(&K,&[1u8;4])}", null);
    t.row("fn f(){e(&K,&[1u8;5])}", true);
    t.row("fn f(){let x:&[bool]=&<u8 as H>::B[R];}", null);
    t.row("fn f<T:H>(){let x:&[T::X]=&T::B[R];}", null);
    t.row("fn f<T:H>(){let x:&[bool]=&T::B[R];}", true);
    t.row("fn f<T:H>(){e(&T::A,&[1u8;4])}", null);
    try t.end();
}

test "rust.body a method's type may hold associated types that wait, and a parameter's bound comes before the traits in scope" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Sized{} trait St{type X;} trait It{fn take(self)->u8; fn next(&mut self)->u8;} impl<J:It> It for &mut J{fn take(self)->u8{1} fn next(&mut self)->u8{1}} " ++
            "trait Pa<I,O>{fn next(&mut self,i:&mut I)->O; fn take(self)->K<Self,O> where Self:Sized{loop{}}} struct K<P,O>(P,O); struct V<P,O>(P,O); struct L; " ++
            "impl<I:St> Pa<I,I::X> for L{fn next(&mut self,i:&mut I)->I::X{loop{}}} impl<I:St,O,Q:Pa<I,O>> Pa<I,I::X> for K<Q,O>{fn next(&mut self,i:&mut I)->I::X{loop{}}} impl<I:St,O,Q:Pa<I,O>> Pa<I,()> for V<Q,O>{fn next(&mut self,i:&mut I)->(){loop{}}} " ++
            "fn one<I:St>()->impl Pa<I,I::X>{L} fn v<I,O,P:Pa<I,O>>(p:P)->V<P,O>{loop{}} fn w<I:St,O,P:Pa<I,O>>(p:P)->impl Pa<I,O>{p} ",
    };
    t.row("fn f<I:St>(i:&mut I)->I::X{one().take().next(i)}", null);
    t.row("fn f<I:St>(i:&mut I)->I::X{v(one()).take().next(i)}", null);
    t.row("fn f<I:St>(i:&mut I)->I::X{w(v(one())).take().next(i)}", null);
    t.row("fn f<I:St>(i:&mut I)->u8{one().take().next(i)}", true);
    t.row(
        "fn f<I:St>(i:&mut I)->I::X{v(one()).take().next(i)} impl<P,O> It for V<P,O>{fn take(self)->u8{1} fn next(&mut self)->u8{1}}",
        .ambiguous_method,
    );
    try t.end();

    // What a parameter's own bound gives comes before every trait in scope, also behind a reference.
    var own: Table = .{
        .after = " #[lang=\"sized\"] trait Sized{} trait B{fn r(&self)->u16;} impl<T:A> B for T{fn r(&self)->u16{1}} struct S; impl A for S{fn r(&self)->u8{1}}",
    };
    own.row("fn f<T:A>(t:&T)->u8{t.r()} trait A{fn r(&self)->u8;}", null);
    own.row("fn f<T:A>(t:&T)->u16{t.r()} trait A{fn r(&self)->u8;}", true);
    own.row("fn f(t:&S)->u8{t.r()} trait A{fn r(&self)->u8;}", .ambiguous_method);
    try own.end();
}

test "rust.body what follows an expression that never ends need not be const" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} fn g()->u8{1} fn k(x:u8,y:u8){} const fn die()->!{loop{}}",
    };
    const cases = [_]struct { []const u8, ?bool }{
        .{ "const fn f()->u8{loop{} g()}", null },
        .{ "const fn f()->u8{if false{loop{} g()}else{1}}", null },
        .{ "const fn f(b:bool)->u8{if b{return 1}else{return 2}; g()}", null },
        .{ "const fn f(b:bool)->u8{if b{return 1}; g()}", true },
        .{ "const fn f()->u8{die(); g()}", null },
        .{ "const fn f()->u8{let x:u8=return 1; g()}", null },
        .{ "const fn f(){k(loop{},g())}", null },
        .{ "const fn f(){k(g(),loop{})}", true },
        .{ "const fn f(b:bool)->u8{loop{if b{break}} g()}", true },
        .{ "const fn f()->u8{{loop{} 5}; g()}", null },
        .{ "const fn f(b:bool)->u8{'a:{if b{break 'a;} return 1;} g()}", true },
        .{ "const fn f(b:bool)->u8{loop{if b{break} continue; g();} 1}", null },
        .{ "const fn f(b:u8)->u8{match b{1=>return 1,_=>loop{}} g()}", null },
        .{ "const fn f(b:u8)->u8{match b{1=>return 1,_=>{}} g()}", true },
        // A closure is not const unless it says so.
        .{ "const fn f()->u8{(||5u8)()}", true },
        .{ "const fn f()->u8{let g=||5u8;g()}", true },
        .{ "const fn f(){let g=||5u8;}", null },
        .{ "fn f()->u8{(||5u8)()}", null },
    };
    for (cases) |case| if (case[1]) |_| t.row(case[0], .not_const) else t.row(case[0], null);
    try t.end();
}

test "rust.body a path through a qualified trait keeps the trait's arguments, and an opaque type meets the impl for all types" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} trait Fe<I>{fn mk(i:I)->Self;} trait Pa<I=u8>{type E:Fe<I>; fn n(&self)->I;} trait Q{type G<T>:Fe<T>;} impl Fe<u8> for u16{fn mk(i:u8)->u16{1}} struct S; impl Pa<u8> for S{type E=u16; fn n(&self)->u8{1}}",
    };
    t.row("fn f<I,F:Pa<I>>(i:I)->F::E{<F as Pa<I>>::E::mk(i)}", null);
    t.row("fn f<I,J,F:Pa<I>+Pa<J>>(i:I)-><F as Pa<I>>::E{<F as Pa<I>>::E::mk(i)}", null);
    t.row("fn f<I,J,F:Pa<I>+Pa<J>>(i:I)-><F as Pa<I>>::E{<F as Pa<J>>::E::mk(i)}", true);
    t.row("fn f(i:u8)->u16{<S as Pa>::E::mk(i)}", null);
    t.row("fn f(i:u8)->u16{<S as Pa<u8>>::E::mk(i)}", null);
    t.row("fn f(i:u8)->u16{<S as Pa<u16>>::E::mk(i)}", true);
    t.row("fn f<T,F:Q>(i:T)->F::G<T>{<F as Q>::G::<T>::mk(i)}", null);
    t.row("fn f(s:S)->u8{<S as Pa<u8>>::n(&s)}", null);
    try t.end();

    // A function's opaque result meets the impl for all functions, which says what its arguments are.
    var own: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} trait En<I>{} trait Ca<A>{type O; fn go(&self,a:A)->Self::O;} trait P<I>{type E:En<I>; fn p(&self,i:I)->Self::E;} struct W<I,E>(I,E); impl<I,E> Ca<I> for W<I,E>{type O=E; fn go(&self,i:I)->E{loop{}}} impl<I,E:En<I>,F:Ca<I,O=E>> P<I> for F{type E=E; fn p(&self,i:I)->E{loop{}}} fn tag<I,E:En<I>>()->impl Ca<I,O=E>{W::<I,E>(loop{},loop{})}",
    };
    own.row("fn f<T,E:En<T>>(i:T)->E{tag().p(i)}", null);
    own.row("fn f<T,U,E:En<T>>(i:T,u:U)->U{tag().p(i)}", true);
    try own.end();
}

test "rust.body a parameter unsizes to a slice only by a bound and else derefs" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"unsize\"] trait U<T:?Z>{} #[lang=\"deref\"] trait D{#[lang=\"deref_target\"] type Target:?Z; fn deref(&self)->&Self::Target;} trait Bs:D<Target=[u8]>{}",
    };
    t.row("fn f<B:D<Target=[u8]>>(b:&B)->&[u8]{b}", null);
    t.row("fn f<B:Bs>(b:&B)->&[u8]{b}", null);
    t.row("fn f<B>(b:&B)->&[u8]{b}", .mismatched_types);
    t.row("fn f<B:U<[u8]>>(b:&B)->&[u8]{b}", null);
    try t.end();
}

test "rust.body a path through an inferred type finds a trait's item" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} trait D{fn mk()->Self; const N:u8;} impl D for u8{fn mk()->u8{1} const N:u8=1;} struct S; impl S{fn own()->S{S}} trait F{fn both()->u8;} trait G{fn both()->u8;} fn is<T>(t:T,u:T){}",
    };
    t.row("fn f()->u8{<_>::mk()}", null);
    t.row("fn f<T:D>()->T{<_>::mk()}", null);
    t.row("fn f<T:D>(t:T){let x=<_>::mk(); is(x,t)}", null);
    t.row("fn f()->S{<_>::mk()}", .unsatisfied_bound);
    t.row("fn f(){let x=<_>::mk();}", .undecided_bound);
    t.row("fn f()->S{<_>::own()}", .no_method);
    t.row("fn f()->u8{<_>::both()}", .ambiguous_method);
    try t.end();
}

test "rust.body a projection behind a variable in a closure's result has the value that the caller's bounds say" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"fn_once\"] #[rustc_paren_sugar] trait FnOnce<A>{#[lang=\"fn_once_output\"] type Output;}" ++
            " trait Us{} trait Pa<I>{type O; type E; fn fm<G,H>(self,g:G)->Fm<Self,G> where G:FnOnce(Self::O)->H,H:Pa<I,E=Self::E>,Self:Z{loop{}}} struct Tk<E>(E); impl<I,E> Pa<I> for Tk<E>{type O=I; type E=E;} struct Fm<F,G>(F,G);" ++
            " impl<I,F:Pa<I>,G:FnOnce(<F as Pa<I>>::O)->H,H:Pa<I,E=<F as Pa<I>>::E>> Pa<I> for Fm<F,G>{type O=H::O; type E=F::E;} fn take<C:Us,I,E>(c:C)->impl Pa<I,O=I,E=E>{Tk(loop{})}",
    };
    t.row("fn f<I,X,F>(f:F)->impl Pa<I,O=I,E=X> where <F as Pa<I>>::O:Us,F:Pa<I,E=X>{f.fm(|n|take(n))}", null);
    t.row(
        "fn f<I,X,Y,F>(f:F)->impl Pa<I,O=I,E=Y> where <F as Pa<I>>::O:Us,F:Pa<I,E=X>{f.fm(|n|take(n))}",
        .projection_mismatch,
    );
    try t.end();
}

test "rust.body a projection's value is known before an argument or an async block's result meets it" {
    var t: Table = .{
        .after = " #[lang=\"copy\"] trait Cp{} #[lang=\"sized\"] trait Z{} #[lang=\"future_trait\"] trait Fu{#[lang=\"future_output\"] type O;} struct Or<X,Y>(X,Y); trait Q{} impl<T,X:Fu<O=T>,Y:Fu<O=T>> Q for Or<X,Y>{} fn need<X:Q>(x:X){} trait Two:Fu{fn two<F:Fu<O=Self::O>>(self,f:F)->Or<Self,F> where Self:Z{loop{}}} impl<F:Fu> Two for F{}" ++
            " trait D{type G;} struct Pin<P>(P); impl<P:D> Pin<P>{fn set(&mut self,v:P::G) where P::G:Z{loop{}}} struct Bx<T>(T); impl<T> D for Bx<T>{type G=T;} trait Bo<T>{} impl<T> Bo<T> for T{} impl<T> Bo<T> for &T{} struct M<T>(T); struct A<B,T>(B,T); fn new<T,B:Bo<M<T>>>(b:B)->A<B,T>{loop{}}",
    };
    t.row("fn f<T,X:Fu<O=T>>(x:X){need(x.two(async{loop{}}))}", null);
    t.row("fn f<T,X:Fu<O=T>>(x:X,v:T){need(x.two(async move{v}))}", null);
    t.row("fn f<T,X:Fu<O=T>>(x:X){need(x.two(async{1u8}))}", .projection_mismatch);
    t.row("fn f<'a,T>(m:&mut &'a M<T>,mut s:Pin<Bx<A<&'a M<T>,T>>>){s.set(new(m))}", null);
    try t.end();
}

test "rust.body the work of a chain of adapters does not double with each" {
    // Each adapter asks for the inner item in several conditions.
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"fn_once\"] #[rustc_paren_sugar] trait FnOnce<A>{#[lang=\"fn_once_output\"] type Output;} #[lang=\"fn_mut\"] #[rustc_paren_sugar] trait FnMut<A>:FnOnce<A>{}" ++
            " trait It{type I; fn next(&mut self)->Self::I; fn map<B,F:FnMut(Self::I)->B>(self,f:F)->Map<Self,F> where Self:Z{loop{}} fn keep<F:FnMut(&Self::I)->bool>(self,f:F)->Keep<Self,F> where Self:Z{loop{}}} struct Map<S,F>(S,F); struct Keep<S,F>(S,F);" ++
            " impl<S:It,B,F:FnMut(S::I)->B> It for Map<S,F>{type I=B; fn next(&mut self)->B{loop{}}} impl<S:It,F:FnMut(&S::I)->bool> It for Keep<S,F>{type I=S::I; fn next(&mut self)->S::I{loop{}}} struct N; impl It for N{type I=u8; fn next(&mut self)->u8{1}}",
    };
    const some = ".map(|x|(x,1u8)).keep(|x|x.1==1).map(|x|x.0)";
    const chain = some ++ some ++ some ++ some;
    t.row("fn f()->u8{N" ++ chain ++ ".next()}", null);
    t.row("fn f()->u16{N" ++ chain ++ ".next()}", .mismatched_types);
    try t.end();
}

test "rust.body an associated type's value is read through another's bound" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} trait Va{} trait In{type A; type V:Va;} impl<A,V:Va> In for (A,V){type A=A; type V=V;} struct P<I>(I); impl<I> P<I>{fn un<J:In<A=I::A,V=I::V>>(self)->P<J> where I:In{loop{}} fn an<V:Va>(self)->P<(I::A,V)> where I:In{loop{}} fn al(self)->P<(I::A,I::V)> where I:In{loop{}}}",
    };
    t.row("fn f<I:In>(p:P<I>)->P<I>{let t=p.an::<_>(); t.un()}", null);
    t.row("fn f<I:In>(p:P<I>)->P<I>{let t=p.an::<_>(); let t=t.al(); t.un()}", null);
    t.row("fn f<I:In>(p:P<I>){let t=p.an::<_>(); let t=t.al();}", .undecided_bound);
    try t.end();
}

test "rust.body a bound of an associated type that names its own trait again" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"fn_once\"] #[rustc_paren_sugar] trait FnOnce<A>{#[lang=\"fn_once_output\"] type Output;}" ++
            " trait Has{type T;} struct Prim<T>(T); trait Data{type Ph<'a>; type Arr;} trait Num:Data where Self:for<'a> Data<Ph<'a> =Self::Native,Arr=Prim<Self::Native>>{type Native:Nat;} trait Nat:Has<T=<Self::Div as Num>::Native>{type Div:Num;} struct CA<T:Data>(T::Arr);" ++
            " fn apply<L:Data,R:Data,O:Data,K>(l:CA<L>,r:CA<R>,k:K)->CA<O> where K:for<'a> FnOnce(L::Arr,R::Ph<'a>)->O::Arr{loop{}}",
    };
    t.row("fn f<T:Num>(l:CA<T>,r:CA<T>)->CA<T>{apply(l,r,|l,_r|l)}", null);
    t.row("fn f<T:Num>(l:CA<T>,r:CA<T>)->CA<T>{apply(l,r,|_l,r|r)}", .projection_mismatch);
    try t.end();
}

test "rust.body what the value of a family with a lifetime of a function pointer owes belongs to the expression" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} trait Has:'static{type Of<'a>;} struct My<T>(T); impl<T:'static> Has for My<T>{type Of<'a> =&'a mut T;} struct Acc<T:'static,D:Has=My<T>>{g:fn(&mut T)->D::Of<'_>}",
    };
    t.row("impl<T> Acc<T>{fn new()->Self{Self{g:|x|x}}}", null);
    t.row("fn f<T:'static>()->Acc<T>{fn id<T>(x:&mut T)->&mut T{x} Acc{g:id}}", null);
    t.row("impl<T> Acc<T>{fn new()->Self{Self{g:|_|0u8}}}", true);
    // `D` is known after the literal, and the value of its family with it.
    t.row("fn f<T:'static,D:Has>(g:fn(&mut T)->D::Of<'_>)->Acc<T,D>{let a=Acc{g}; a}", null);
    t.row("fn f<T:'static>(g:fn(&mut T)->&mut T)->Acc<T>{let a=Acc{g}; a}", null);
    t.row("fn f<T:'static>()->Acc<T>{fn id<T>(x:&mut T)->&mut T{x} let a=Acc{g:id}; a}", null);
    t.row("fn f<T:'static,D:Has,E:Has>(g:fn(&mut T)->D::Of<'_>)->Acc<T,E>{let a=Acc{g}; a}", .projection_mismatch);
    t.row("fn f<T:'static>(g:fn(&mut T)->&T)->Acc<T>{let a=Acc{g}; a}", .projection_mismatch);
    t.row("fn f<T:'static>(g:fn(&mut T)->&mut T){let a=Acc{g};}", .undecided_bound);
    try t.end();
}

test "rust.body undecided goals share a proof, but none is its own" {
    // Each adapter's trait goal and each projection on it repeat its bounds: 3^10 goals without sharing.
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} trait Q{} impl Q for u8{} trait P{type I;type S;} struct L<A>(A); impl<A:Q> P for L<A>{type I=A;type S=A;} struct M<X>(X); impl<X:P<I=I,S=S>,I,S> P for M<X>{type I=I;type S=S;} struct V<T>(T); impl<T> V<T>{fn new()->V<T>{loop{}} fn m(&self)->u8{1} fn set(&self,t:T){}} fn w<X:P>(x:X)->M<X>{loop{}} fn l<A>(v:&V<A>)->L<A>{loop{}}",
    };
    t.row("fn f(){let v=V::new(); let x=w(w(w(w(w(w(w(w(w(w(l(&v))))))))))); v.m(); v.set(1u8);}", null);
    t.row("fn f(){let v=V::new(); let x=w(w(w(w(w(w(w(w(w(w(l(&v))))))))))); v.m(); v.set(1u16);}", .unsatisfied_bound);
    try t.end();
    var g: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} struct W<T>(T); impl<T> W<T>{fn new()->W<T>{loop{}} fn m(&self)->u8{1}} trait A{} trait B{} impl<T> A for W<T> where W<T>:B{} impl<T> B for W<T> where W<T>:A{} fn a<T:A>(t:&T){} fn both<T:A+B>(t:&T){}",
    };
    g.row("fn f(){let w=W::new(); both(&w); w.m(); let x:u8=w.0;}", error.ObligationDepth);
    g.row("fn f(){let w=W::new(); a(&w); w.m(); let x:u8=w.0;}", error.ObligationDepth);
    try g.end();
}

test "rust.body an impl for the integers of every width leaves an opaque type alone" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"arbitrary_int\"] #[rustc_deny_explicit_impl] trait Ai{} trait A{fn go(&self)->u8;} trait B{fn go(&self)->u16;} impl<T:Ai> B for T{fn go(&self)->u16{1}} impl A for u8{fn go(&self)->u8{1}} fn a()->impl A{1u8} fn own<'a>(x:&'a u8)->impl A+'a{*x} fn need<T:B>(t:T){}",
    };
    t.row("fn f()->u8{a().go()}", null);
    t.row("fn f(x:&u8)->u8{own(x).go()}", null);
    t.row("fn f(){need(a())}", .unsatisfied_bound);
    try t.end();
}

test "rust.body calls on a type that is still open share the wait for it" {
    // The type of the literals is known after the last call: 800^2 proofs without sharing.
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} trait H{} impl H for u8{} impl H for u32{} trait Q<T>{} struct O; impl<T> Q<T> for O{} trait One{} impl<T:H> One for V<T>{} struct V<T>(T); impl<T> V<T>{fn new()->V<T>{loop{}} fn put(&self,t:T) where T:H,O:Q<T>{} fn one(&self) where Self:One{} fn end(self)->T{self.0}}",
    };
    const puts: [800][9]u8 = @splat("v.put(1);".*);
    t.row("fn f()->u8{let v=V::new();" ++ @as(*const [7200]u8, @ptrCast(&puts)) ++ "v.end()}", null);
    t.row("fn f()->u16{let v=V::new(); v.put(1); v.put(2); v.put(3); v.end()}", .unsatisfied_bound);
    t.row("fn f(){let v=V::new(); v.one(); v.one(); v.put(1u8); v.one();}", null);
    t.row("fn f(){let v=V::new(); v.one(); v.one(); let x:u16=v.end();}", .unsatisfied_bound);
    t.row(
        "fn f(){let v=V::new(); let w=V::new(); v.put(1); w.put(2); v.put(3); w.put(4); v.put(w.end()); let x:u8=v.end();}",
        null,
    );
    try t.end();
}

test "rust.body a struct literal does not have the unsized type hoped for" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"unsize\"] trait U<T:?Z>{} #[lang=\"coerce_unsized\"] trait C<T>{} struct B<T:?Z>(*const T); fn b<T>(x:T)->B<T>{loop{}} impl<T:?Z+U<V>,V:?Z> C<B<V>> for B<T>{} trait K{} impl K for u8{} struct G<T:?Z>{v:T} fn g<T>(x:T)->G<T>{loop{}} struct I<T:?Z>{n:u8,g:G<T>}",
    };
    t.row("fn f<T:K>(x:T)->B<I<dyn K>>{b(I{n:0,g:g(x)})}", null);
    t.row("fn f<T:K>(x:T)->B<I<dyn K>>{b(I{n:0,g:G{v:x}})}", null);
    t.row("fn f(x:u16)->B<I<dyn K>>{b(I{n:0,g:g(x)})}", .unsatisfied_bound);
    t.row("fn f()->B<I<u8>>{b(I{n:0,g:g(1)})}", null);
    try t.end();
}

test "rust.body an inherent method whose return type has no value gives way" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"deref\"] trait De{#[lang=\"deref_target\"] type Target:?Z; fn deref(&self)->&Self::Target;} struct W<T>(T); impl<T> De for W<T>{type Target=T; fn deref(&self)->&T{&self.0}} trait Q{type O;} impl Q for u8{type O=u8;} trait D{type O;} impl<T:Q> D for T{type O=T::O;} struct S; struct V<T:Q>(T); impl S{fn a(&self)->u16{0} fn b(&self)->u16{0} fn c(&self)->u16{0} fn d(&self,x:S)->u16{0}}" ++
            " impl<T> W<T>{fn a(&self)->(<T as Q>::O,) where T:Q{loop{}} fn b(&self)->V<T> where T:Q{loop{}} fn c(&self)-><T as D>::O where T:D{loop{}} fn d<X>(&self,x:X)-><X as Q>::O where X:Q{loop{}}}",
    };
    t.row("fn f(w:&W<S>)->u16{w.a()}", null);
    t.row("fn f(w:&W<u8>)->(u8,){w.a()}", null);
    t.row("fn f<T:Q>(w:&W<T>)->(T::O,){w.a()}", null);
    t.row("fn f(w:&W<S>)->u16{w.c()}", null);
    // A bound alone does not, and neither does a type that only the arguments say.
    t.row("fn f(w:&W<S>)->u16{w.b()}", .unsatisfied_bound);
    t.row("fn f(w:&W<S>)->u16{w.d(S)}", .unsatisfied_bound);
    try t.end();
}

test "rust.body a goal gives the type that an if is expected to have before its branches" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} trait Q{type O;} struct V; impl Q for u8{type O=V;} impl Q for u16{type O=u16;} trait N{type B;} struct B; impl N for V{type B=B;} impl N for u16{type B=u8;} impl B{fn end(self)->V{V}} struct P<T>(T); fn p<T>()->P<T>{loop{}} fn out<T>(p:P<T>)->T{loop{}} fn b<T:N>(p:P<T>)->T::B{loop{}} fn g<I:Q<O=A>,A>(i:I,a:A){}",
    };
    t.row("fn f(){g(1u8,{let t=p();if false{out(t)}else{b(t).end()}})}", null);
    t.row("fn f(){g(1u8,{let t=p();match 0{0=>out(t),_=>b(t).end()}})}", null);
    t.row("fn f(){g(1u16,{let t=p();if false{out(t)}else{b(t).end()}})}", .no_method);
    try t.end();
}

test "rust.body a constant in a where clause does not assume the clause" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} trait Q{type O;} impl Q for u8{type O=u8;} trait N{const N:usize;} impl<T> N for T{const N:usize=3;} const fn n<T:N>()->usize{T::N} trait F<T:?Z,const N:usize>{} impl<T:?Z> F<T,3> for (){} struct C(<u8 as Q>::O); trait I{} fn i<T:I>(){}",
    };
    t.row("impl I for C where ():F<Self,{n::<Self>()}>{} fn f(){i::<C>()}", null);
    t.row("impl I for C where ():F<Self,{n::<<u8 as Q>::O>()}>{} fn f(){i::<C>()}", null);
    t.row("impl I for C where ():F<Self,{n::<Self>()+1}>{} fn f(){i::<C>()}", .unsatisfied_bound);
    t.row("fn f<T:N>()->[u8;3]{[0;n::<u8>()]}", null);
    try t.end();
}

test "rust.body the default of an omitted argument chooses the impl of a path" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} trait R{type N;} struct F<T,N=<T as R>::N>(T,N); impl<T> F<T,u8>{fn n(v:u8)->u8{0}} impl<T> F<T,u16>{fn n(v:u16)->u16{0}} struct A; impl R for A{type N=u16;}",
    };
    t.row("fn f(){let x:u16=F::<A>::n(1u16);}", null);
    t.row("fn f(){let x:u8=F::<A,u8>::n(1u8);}", null);
    t.row("fn f(){let x:u8=F::<A>::n(1u8);}", .mismatched_types);
    t.row("fn f<T:R>(){F::<T>::n(1u8);}", .no_method);
    try t.end();
}

test "rust.body a goal under a binder names one variable while others stay open" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"tuple_trait\"] trait Tuple{} #[lang=\"fn_once\"] #[rustc_paren_sugar] trait FnOnce<A:Tuple>{#[lang=\"fn_once_output\"] type Output;} trait Q{type A<'a>; fn m<X>(&self,x:X,a:Self::A<'_>);} impl Q for u16{type A<'a>=(); fn m<X>(&self,x:X,a:()){}} impl<T:Q> Q for &T{type A<'a>=T::A<'a>; fn m<X>(&self,x:X,a:T::A<'_>){}} fn hint<T,X,A,F:FnOnce(&T,X,A)>(f:F)->F{f}",
    };
    t.row("fn f(n:&u16){let g=hint::<u16,_,_,_>(Q::m); g(&n,1u8,())}", null);
    t.row("fn f(n:&u16){let g=hint::<&u16,_,_,_>(Q::m); g(&n,1u8,())}", null);
    t.row("fn f(n:&u16){let g=hint::<u16,_,_,_>(Q::m); g(&n,1u8,1u8)}", .mismatched_types);
    try t.end();
}

test "rust.body a raw pointer cast keeps the metadata of an associated type" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} trait K{type M:?Z; type N:?Z;} struct W<T:?Z+K>(u8,T::M); struct X<T:?Z+K>(u8,T::N); struct S; impl K for S{type M=[u8]; type N=u8;}",
    };
    t.row("fn f<T:?Z+K>(p:*mut W<T>)->*mut T::M{p as *mut T::M}", null);
    t.row("fn f<T:?Z+K>(p:*mut T::M)->*const W<T>{p as *const W<T>}", null);
    t.row("fn f<T:?Z+K>(p:*mut X<T>)->*mut T::M{p as *mut T::M}", .invalid_cast);
    t.row("fn f(p:*mut W<S>)->*mut [u8]{p as *mut [u8]}", null);
    t.row("fn f(p:*mut X<S>)->*mut [u8]{p as *mut [u8]}", .thin_to_wide);
    t.row("fn f<T:?Z+K>(p:*mut T::M)->*mut [u8]{p as *mut [u8]}", .invalid_cast);
    try t.end();
}

test "rust.body a raw pointer to one object becomes a pointer to another with the same method table" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} auto trait Sn{} auto trait Sy{} trait Q{} trait R:Sn{} trait G<T>{} trait U:Q{} struct W<T:?Z>(T); #[lang=\"unsize\"] trait Un<T:?Z>{}",
    };
    t.row("fn f(x:*mut (dyn Sn))->*const (dyn Sy){x as _}", null);
    t.row("fn f(x:*mut (dyn Q+Sn))->*mut W<dyn Q>{x as _}", null);
    t.row("fn f(x:*mut (dyn Q+Sn))->*mut W<dyn Sn>{x as _}", .invalid_cast);
    t.row("fn f(x:*mut dyn Q)->*mut (dyn Q+Sn){x as _}", .added_auto_trait);
    t.row("fn f(x:*mut dyn Q)->*mut W<dyn Q+Sn>{x as _}", .added_auto_trait);
    t.row("fn f(x:*mut dyn R)->*mut (dyn R+Sn){x as _}", null);
    t.row("fn f(x:*mut dyn Q)->*mut dyn R{x as _}", .invalid_cast);
    t.row("fn f(x:*const dyn G<u8>)->*const dyn G<u16>{x as _}", .invalid_cast);
    t.row("fn f(x:*const dyn U)->*const W<dyn Q>{x as _}", .invalid_cast);
    t.row("fn f(x:*const (dyn Sn+Sy))->*const dyn Q{x as _}", .invalid_cast);
    try t.end();
}

test "rust.body a deref follows a type whose field is solved late, and an enum has no field" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"deref\"] trait D{#[lang=\"deref_target\"] type Target:?Z; fn deref(&self)->&Self::Target;} struct S{d:u8} enum E{A{d:u16},B(S)} impl D for E{type Target=S; fn deref(&self)->&S{loop{}}} enum F{A{d:u16}}",
    };
    t.row("fn f(e:E)->u8{e.d}", null);
    t.row("fn f(e:F)->u16{e.d}", .no_field);
    t.row("fn f(e:E)->u16{e.0}", .no_field);
    try t.end();
    var g: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"deref\"] trait D{#[lang=\"deref_target\"] type Target:?Z; fn deref(&self)->&Self::Target;} trait Se{type St;} trait Al:Se{type Item;} struct V<A:Al>{s:A::St} impl<A:Al> D for V<A>{type Target=[A::Item]; fn deref(&self)->&[A::Item]{loop{}}} impl<T> [T]{fn first(&self)->&T{loop{}}}" ++
            " trait Ro{} struct Row<T:Ro,S:Uc<T>>{v:V<S::Rules>,t:T} trait Uc<T:Ro>:Z{type Rules:Al<Item=T>; type Stack:Al<Item=Row<T,Self>>;} struct C<T:Ro,S:Uc<T>>{stack:V<S::Stack>,t:T}",
    };
    g.row("fn f<T:Ro,S:Uc<T>>(c:&C<T,S>)->&Row<T,S>{c.stack.first()}", null);
    g.row("fn f<T:Ro,S:Uc<T>>(c:&C<T,S>)->&Row<T,S>{&c.stack[0]}", null);
    g.row("fn f<T:Ro,S:Uc<T>>(c:&C<T,S>)->&T{c.stack.first().v.first()}", null);
    g.row("fn f<T:Ro,S:Uc<T>>(c:&C<T,S>)->&[Row<T,S>]{&c.stack}", null);
    g.row("fn f<T:Ro,S:Uc<T>>(c:&C<T,S>)->&[T]{&c.stack}", .mismatched_types);
    try g.end();
    var h: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"fn_once\"] #[rustc_paren_sugar] trait FnOnce<A>{#[lang=\"fn_once_output\"] type Output;} #[lang=\"fn_mut\"] #[rustc_paren_sugar] trait FnMut<A>:FnOnce<A>{} trait Re{type O;} struct Ci<R,O=<R as Re>::O>(R,O) where R:Re<O=O>; trait Us<R:Re>{type O; fn cie(&self,o:Self::O)->Ci<R>{loop{}} fn other(&self,o:Self::O)->Ci<R,u8>{loop{}}} fn parse<S:Us<R>,R:Re,F:FnMut(&S,S::O)->Ci<R>>(s:&S,f:F){}",
    };
    h.row("fn f<S:Us<R>,R:Re<O=usize>>(s:&S){parse::<S,R,_>(s,S::cie)}", null);
    h.row("fn f<S:Us<R>,R:Re>(s:&S){parse::<S,R,_>(s,S::cie)}", null);
    h.row("fn f<S:Us<R>,R:Re<O=usize>>(s:&S){parse::<S,R,_>(s,S::other)}", .projection_mismatch);
    try h.end();
}

test "rust.body a question mark takes its residual from its own operand before a bound decides it" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} enum R<A,B>{Ok(A),Err(B)} enum Op<A>{So(A),No} enum Po<A>{Re(A),Pe} trait From<A>{fn from(a:A)->Self;} impl<A> From<A> for A{fn from(a:A)->A{a}} enum CF<B,C>{#[lang=\"Continue\"] Continue(C),#[lang=\"Break\"] Break(B)}" ++
            " #[lang=\"Try\"] trait Try:FR<Self::Residual>{type Output; type Residual; #[lang=\"from_output\"] fn from_output(o:Self::Output)->Self; #[lang=\"branch\"] fn branch(self)->CF<Self::Residual,Self::Output>;} #[lang=\"FromResidual\"] trait FR<X>{#[lang=\"from_residual\"] fn from_residual(x:X)->Self;}" ++
            " impl<A,B> Try for Po<Op<R<A,B>>>{type Output=Po<Op<A>>; type Residual=R<!,B>; fn from_output(o:Po<Op<A>>)->Self{loop{}} fn branch(self)->CF<R<!,B>,Po<Op<A>>>{loop{}}} impl<A,B,F:From<B>> FR<R<!,B>> for Po<Op<R<A,F>>>{fn from_residual(x:R<!,B>)->Self{loop{}}}" ++
            " trait Ts{type Ok; type Error; fn tp(&mut self)->Po<Op<R<Self::Ok,Self::Error>>>;}",
    };
    const head =
        "fn f<S:Ts>(s:&mut S,t:&mut S::Ok)->Po<Op<R<<S::Ok as Ts>::Ok,<S::Ok as Ts>::Error>>> where S::Ok:Ts,<S::Ok as Ts>::Error:From<S::Error>";
    t.row(head ++ "{let x=t.tp()?; let y=s.tp()?; loop{}}", null);
    t.row(head ++ "{let y=s.tp()?; loop{}}", null);
    t.row("fn f<S:Ts>(s:&mut S)->Po<Op<R<u8,u8>>> {let y=s.tp()?; loop{}}", .unsatisfied_bound);
    try t.end();
}

test "rust.body an unsized hint does not make the parts of a value unsized" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"unsize\"] trait Un<T:?Z>{} #[lang=\"coerce_unsized\"] trait CU<T>{} struct P<T:?Z>(*const T); impl<T:?Z+Un<U>,U:?Z> CU<P<U>> for P<T>{} fn p<T>(x:T)->P<T>{loop{}} trait D{} impl D for u8{} impl D for u16{} struct N;",
    };
    t.row("fn f(b:bool)->P<dyn D>{p(if b{1u8}else{2})}", null);
    t.row("fn f(b:bool)->P<dyn D>{p(match b{true=>1u8,_=>return p(2u16)})}", null);
    t.row("fn f()->P<dyn D>{p({let x=1u8;x})}", null);
    t.row("fn f()->P<dyn D>{p('a:{loop{break 'a 1u8}})}", null);
    t.row("fn f()->P<dyn D>{p(loop{break 1u8})}", null);
    t.row("fn f(b:bool)->P<[u8]>{p(if b{[1,2]}else{[3,4]})}", null);
    t.row("fn f(b:bool)->P<dyn D>{p(if b{1u8}else{2u16})}", .mismatched_types);
    t.row("fn f(b:bool)->P<[u8]>{p(if b{[1,2]}else{[3]})}", .mismatched_types);
    t.row("fn f()->P<dyn D>{p({let x=N;x})}", .unsatisfied_bound);
    try t.end();
}

test "rust.body branches, casts and repeats convert as their place asks" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"deref\"] trait D{#[lang=\"deref_target\"] type Target:?Z; fn deref(&self)->&Self::Target;} #[lang=\"deref_mut\"] trait DM:D{fn deref_mut(&mut self)->&mut Self::Target;} struct V; impl D for V{type Target=[u8]; fn deref(&self)->&[u8]{loop{}}} impl DM for V{fn deref_mut(&mut self)->&mut [u8]{loop{}}}" ++
            " #[lang=\"unsize\"] trait Un<T:?Z>{} #[lang=\"coerce_unsized\"] trait CU<T>{} struct P<T:?Z>(*const T); impl<T:?Z+Un<U>,U:?Z> CU<P<U>> for P<T>{} fn p<T>(x:T)->P<T>{loop{}} trait It<X>{} struct Em<X>(X); impl<X> It<X> for Em<X>{} fn em<X>()->Em<X>{loop{}}" ++
            " trait S{type S:D;type E;} const fn four()->usize{4} fn le(x:[u8;four()])->u8{0} fn be(x:[u8;four()])->u8{0} fn five(x:[u8;5])->u8{0} struct F<T:S>(fn(&T::E)->bool);",
    };
    t.row("fn f<T:S>(x:&T::S)->&<T::S as D>::Target{x}", null);
    t.row("fn f<T:S>(x:&T::S)->&u8{x}", .mismatched_types);
    t.row("fn f<'a>(b:bool,s:&'a mut [u8],v:&'a mut V)->&'a mut [u8]{let o=if b{s}else{v}; o}", null);
    t.row("fn f(b:bool,s:&mut [u8],v:&V){let o=if b{s}else{v};}", .mismatched_types);
    t.row("fn f(b:bool){let g=if b{le}else{be};}", null);
    t.row("fn f(b:bool){let g=if b{le}else{five};}", .mismatched_types);
    t.row("fn f<T:S>()->F<T>{F((|_|true) as fn(&T::E)->bool)}", null);
    t.row("fn f()->fn(&u8)->bool{(|x|x) as fn(&u8)->bool}", .mismatched_types);
    t.row("fn f(b:bool,x:P<dyn It<u8>>){let o=if b{x}else{p(em())};}", null);
    t.row("fn f(b:bool,x:P<dyn It<u8>>){let o=if b{x}else{p(em::<u16>())};}", .mismatched_types);
    t.row("fn f(s:&[u8;4]){let a:&[&[u8];2]=&[s;2];}", null);
    t.row("fn f(s:&[u16;4]){let a:&[&[u8];2]=&[s;2];}", .mismatched_types);
    try t.end();
}

test "rust.body a bound of the call says what a borrowed argument holds" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} trait Bo<T>{} impl<T> Bo<T> for T{} struct M<K>(K); impl<K> M<K>{fn get<Q>(&self,q:&Q) where K:Bo<Q>{}}",
    };
    t.row("fn f(m:&M<(&u8,u16)>,k:&&u8){m.get(&(k,1))}", null);
    t.row("fn f(m:&M<((&u8,u8),u16)>,k:&&u8){m.get(&((k,2),1))}", null);
    t.row("fn f(m:&M<(&u8,u16)>,k:&u8){m.get(&(k,k))}", .mismatched_types);
    // A place does not coerce behind its borrow.
    t.row("fn f(m:&M<(&u8,u16)>,k:&&u8){let x=(k,1); m.get(&x)}", .mismatched_types);
    try t.end();
}

test "rust.body a cast that only a coercion can make says what its operand is" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} trait A<T:?Z>{fn a(&self)->&T;} struct S; impl A<u8> for S{fn a(&self)->&u8{loop{}}} impl A<u16> for S{fn a(&self)->&u16{loop{}}} trait Q{} fn u<T:Q>(t:&T){} fn w<T>(t:&T){} trait M{const D:Self;} struct B<X,Y>{x:X,y:Y} impl<X,Y> B<X,Y>{const D:Self=loop{}; fn n()->Self{loop{}}} enum R<T,E>{Ok(T),Err(E)}" ++
            " #[lang=\"tuple_trait\"] trait Tu{} #[lang=\"fn_once\"] #[rustc_paren_sugar] trait FnOnce<A:Tu>{#[lang=\"fn_once_output\"] type Output;} #[lang=\"fn_mut\"] #[rustc_paren_sugar] trait FnMut<A:Tu>:FnOnce<A>{} #[lang=\"fn\"] #[rustc_paren_sugar] trait Fn<A:Tu>:FnMut<A>{} trait Fs:Z{type E; fn from_str(s:&u8)->R<Self,Self::E>;} impl Fs for u16{type E=u32; fn from_str(s:&u8)->R<u16,u32>{loop{}}} impl Fs for u64{type E=u8; fn from_str(s:&u8)->R<u64,u8>{loop{}}} fn pf<F,T,E>(f:F)->R<T,E> where F:Fn(&u8)->R<T,E>{loop{}}",
    };
    t.row("fn f(s:&S)->&u8{s.a() as &u8}", null);
    t.row("fn f(s:&S)->&u32{s.a() as &u32}", .unsatisfied_bound);
    t.row("fn f(){let x=&[] as &[u8];}", null);
    t.row("fn f()->*const u8{&[] as *const _}", null);
    // The target is a hint for the elements of an array and for a closure alone, and the numbers settle before the
    // cast.
    t.row("fn f(){[1,2] as [u8;2];}", null);
    t.row("fn f(){let x={[[1],[2]]} as [[u8;1];2];}", null);
    t.row("fn f(){&[1u8,2] as &[u8];}", null);
    t.row("fn f(){let x:&[u8]=&[1,2];}", null);
    t.row("fn f(){&[1,2] as &[u8];}", .non_primitive_cast);
    t.row("fn f(){let x=&[1,2] as &[_]; g(x)} fn g(x:&[u8]){}", .non_primitive_cast);
    t.row("fn f(){let x=&[1u8,2] as &[_]; g(x)} fn g(x:&[u8]){}", null);
    t.row("fn f(){(1u32,2u8) as (_,u8);}", null);
    t.row("fn f(){(1u32,2) as (_,u8);}", .non_primitive_cast);
    t.row("fn f(){R::<_,()>::Ok(1) as R<u8,()>;}", .non_primitive_cast);
    t.row("fn f(){(|x|{let y:u8=x; x}) as fn(u8)->u8;}", null);
    t.row("fn f()->u8{d() as u8} fn d<T>()->T{loop{}}", .type_annotations_needed);
    t.row("fn f(){d() as S;} fn d<T>()->T{loop{}}", .type_annotations_needed);
    t.row("fn f(){let _=&[] as *const u8;}", null);
    t.row("fn f(x:&[u8;2])->*const u8{x as &_ as *const u8}", null);
    t.row("fn f(x:&[u8;2])->*const u16{x as &_ as *const u16}", .invalid_cast);
    t.row("fn f(){let _=&[] as *const L;} struct L([u8]);", .invalid_cast);
    t.row("fn f(){let _=&[0u32;0] as *const L;} struct L([u8]);", .invalid_cast);
    t.row("fn f(){let _=&[] as *const str;}", .invalid_cast);
    t.row("fn f(){const{let _=&[] as *const str;}}", .invalid_cast);
    t.row("fn f(){let _=&[0;3] as *const u8;}", .invalid_cast);
    t.row("fn f<T:?Z>(){let _=&[] as *const T;}", .invalid_cast);
    t.row("fn f<T:Q>(s:&T){u(s as _)}", null);
    t.row("fn f<T>(s:&T){u(s as _)}", .unsatisfied_bound);
    t.row("fn f(){w(&1u8 as _)}", null);
    t.row("fn f(s:&u8){let p=s as _;}", .type_annotations_needed);
    t.row("fn f(x:u8)->S{x as S}", .non_primitive_cast);
    t.row("fn f<T>(x:u8)->T{x as T}", .non_primitive_cast);
    t.row("fn f(x:u8)->[u8;1]{x as [u8;1]}", .non_primitive_cast);
    t.row("fn f<X,Y>(x:X)->B<X,Y>{B{x,..B::D}}", null);
    t.row("fn f<X,Y>(x:X)->B<X,Y>{B{x,..B::n()}}", null);
    t.row("fn f<X,Y>(x:X)->B<X,Y>{let B{y,..}=B::n(); B{x,y}}", .type_annotations_needed);
    t.row("fn f()->R<u16,u32>{pf(Fs::from_str)}", null);
    t.row("fn f()->R<u16,u8>{pf(Fs::from_str)}", .projection_mismatch);
    t.row("fn f(){pf(Fs::from_str);}", .undecided_self);
    try t.end();
}

test "rust.body a called object takes a value for its own dyn parameter" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"unsize\"] trait Un<T:?Z>{} #[lang=\"tuple_trait\"] trait Tu{} #[lang=\"fn_once\"] #[rustc_paren_sugar] trait FnOnce<A:Tu>{#[lang=\"fn_once_output\"] type Output; fn call_once(self,a:A)->Self::Output;} #[lang=\"fn_mut\"] #[rustc_paren_sugar] trait FnMut<A:Tu>:FnOnce<A>{fn call_mut(&mut self,a:A)->Self::Output;} #[lang=\"fn\"] #[rustc_paren_sugar] trait Fn<A:Tu>:FnMut<A>{fn call(&self,a:A)->Self::Output;} trait D{} struct J<'a>(&'a u8); impl<'a> D for J<'a>{} struct N;",
    };
    t.row("fn f(c:&dyn Fn(&mut dyn D)->u8,j:&mut J<'_>)->u8{c(j)}", null);
    t.row("fn f(c:&dyn Fn(&mut dyn D)->u8,j:&mut N)->u8{c(j)}", .unsatisfied_bound);
    t.row("fn f(c:&dyn Fn(&mut dyn D)->u8,j:&mut J<'_>)->u16{c(j)}", .mismatched_types);
    try t.end();
}

test "rust.body a shift through a reference has the type of its left side, and an undecided binding unsizes" {
    var shift: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"shl\"] trait Shl<R>{type Output; fn shl(self,r:R)->Self::Output;} impl Shl<u8> for u16{type Output=u16; fn shl(self,r:u8)->u16{0}} impl<'a> Shl<&'a u8> for u16{type Output=u16; fn shl(self,r:&'a u8)->u16{0}} impl<'a> Shl<&'a u8> for i32{type Output=i32; fn shl(self,r:&'a u8)->i32{0}} impl<'a> Shl<&'a u8> for u8{type Output=u8; fn shl(self,r:&'a u8)->u8{0}}",
    };
    shift.row("fn f(x:&u8)->u16{1<<x}", null);
    shift.row("fn f(x:&u8)->u8{let y=1; let z=y<<x; z}", null);
    shift.row("fn f(x:&u8)->u8{let y=1u16<<x; y}", .mismatched_types);
    shift.row("fn f(x:&u8)->bool{1<<x}", .mismatched_types);
    try shift.end();
    var object: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"unsize\"] trait Un<T:?Z>{} #[lang=\"coerce_unsized\"] trait Cu<T>{} trait D{} impl D for u8{} struct N; #[lang=\"owned_box\"] struct Rc<T:?Z>(*const T); impl<T:?Z+Un<U>,U:?Z> Cu<Rc<U>> for Rc<T>{} trait M<'i>{type T:?Z;} struct C; impl<'i> M<'i> for C{type T=dyn D+'i;} struct P<'i,C:M<'i>>(Rc<C::T>); impl<'i,C:M<'i>> P<'i,C>{fn en(&self,r:Rc<C::T>){}} fn any<T>()->T{loop{}} fn same<T>(a:T,b:T){}",
    };
    object.row("fn f(p:&P<'_,C>,r:Rc<u8>){p.en(r)}", null);
    object.row("fn f(p:&P<'_,C>,r:Rc<N>){p.en(r)}", .unsatisfied_bound);
    object.row("fn f(b:u8){let a=any(); let d:&dyn D=&a; same(a,b)}", null);
    object.row("fn f(b:N){let a=any(); let d:&dyn D=&a; same(a,b)}", .unsatisfied_bound);
    try object.end();
}

test "rust.body an element or a last expression that a macro gives with a false cfg is gone" {
    const t = testing;
    const head = "macro_rules! m { ($(#[$a:meta])* { $e:expr }) => { $(#[$a])* { $e } } } ";
    try t.expect(try accepts(head ++
        "fn f() -> [u8; 2] { [m!(#[cfg(any())] { Gone::A }), m!(#[cfg(all())] { 1 }), #[cfg(all())] m!({ 2 }), #[cfg(all())] m!(#[cfg(any())] { Gone::B })] }"));
    try t.expect(try accepts(head ++ "fn f() { g(m!(#[cfg(any())] { Gone::A }), m!({ 1 })) } fn g(_: u8) {}"));
    try t.expect(!try accepts(head ++ "fn f() -> [u8; 2] { [m!(#[cfg(any())] { 1 }), m!(#[cfg(all())] { 1 })] }"));
    // The last expression of a block is optional too.
    try t.expect(try accepts(head ++
        "macro_rules! n { () => { m!(#[cfg(any())] { Gone::A }) } } fn f(x: u8) { m!(#[cfg(any())] { Gone::A }) } fn g(x: u8) { if true { n!() } }"));
    try t.expect(try accepts(head ++
        "fn f(x: u8) -> u8 { return 1; m!(#[cfg(any())] { Gone::A }) } fn g(x: u8) -> u8 { m!(#[cfg(all())] { 1 }) }"));
    try t.expect(!try accepts(head ++ "fn f(x: u8) -> u8 { 1u8; m!(#[cfg(any())] { Gone::A }) }"));
    // An element keeps its `#[cfg]` through `$e:expr`, as in `vec!`.
    try t.expect(try accepts(head ++
        "macro_rules! l { ($($e:expr),*) => { [$($e),*] } } fn f() -> [u8; 2] { l!(1, #[cfg(any())] Gone::A, #[cfg(all())] 2) }"));
}

test "rust.body a variant behind a written type matches through a reference, and a closure for any lifetime can name one" {
    var path: Table = .{ .after = " #[lang=\"sized\"] trait Z{} enum H{P,Q,V(u8)} type A=H; impl H{const K:u8=1;}" };
    path.row("fn f(h:&H)->u8{match h{<H>::P=>1,<A>::Q=>2,_=>3}}", null);
    path.row("fn f(h:H)->u8{match h{<H>::P=>1,_=>3}}", null);
    path.row("fn f(h:u8)->u8{match h{<H>::K=>1,_=>3}}", null);
    path.row("fn f(h:&u8)->u8{match h{<H>::K=>1,_=>3}}", .mismatched_types);
    path.row("fn f(h:&u8)->u8{match h{<H>::P=>1,_=>3}}", .mismatched_types);
    path.row("fn f(h:&H)->u8{match h{<H>::V(x)=>1,_=>3}}", true);
    try path.end();
    var closure: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"tuple_trait\"] trait Tu{} #[lang=\"fn_once\"] #[rustc_paren_sugar] trait FnOnce<A:Tu>{#[lang=\"fn_once_output\"] type Output;} #[lang=\"fn_mut\"] #[rustc_paren_sugar] trait FnMut<A:Tu>:FnOnce<A>{} #[lang=\"fn\"] #[rustc_paren_sugar] trait Fn<A:Tu>:FnMut<A>{} fn g<'s,F:Fn(&u8,&'s u8)->&'s u8>(f:F){}",
    };
    closure.row("fn f<'a>(s:&'a u8){g(|x:&u8,y:&'a u8|->&'a u8{s})}", null);
    closure.row("fn f<'a>(s:&'a u8){g(|x:&u8,y:&'a u16|->&'a u8{s})}", .call_inputs);
    try closure.end();
    var general: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"tuple_trait\"] trait Tu{} #[lang=\"fn_once\"] #[rustc_paren_sugar] trait FnOnce<A:Tu>{#[lang=\"fn_once_output\"] type Output;} #[lang=\"fn_mut\"] #[rustc_paren_sugar] trait FnMut<A:Tu>:FnOnce<A>{} #[lang=\"fn\"] #[rustc_paren_sugar] trait Fn<A:Tu>:FnMut<A>{} struct M<T>(T); trait O<D,A>{} impl<T:FnOnce(A)->u8,A> O<M<A>,(A,)> for T{} impl<T:FnOnce(&A)->u8,A> O<M<&'static A>,(&'static A,u8)> for T{} fn o<D,A,F:O<D,A>>(d:D,f:F){} trait P{} impl<T:FnOnce(&u8)->u8> P for T{} fn p<F:P>(f:F){} fn h<F:FnOnce(&u8)->u8>(f:F){}",
    };
    general.row("fn f<A>(d:M<A>){o(d,move|a:A|1u8)}", null);
    general.row("fn f(){p(|a:&u8|1u8)}", null);
    general.row("fn f(){p(|a:u8|1u8)}", .call_inputs);
    general.row("fn f(){p(|a|1u8)}", .unsatisfied_bound);
    general.row("fn f<'x>(s:&'x u8){p(|a:&'x u8|1u8)}", .unsatisfied_bound);
    general.row("fn f(){let g=|a:&u8|1u8; h(g)}", null);
    general.row("fn f<'x>(s:&'x u8){let g=|a:&'x u8|1u8; h(g)}", .unsatisfied_bound);
    try general.end();
}

test "rust.body what a value's own parts say comes before what a bound in scope would choose" {
    const base =
        " #[lang=\"sized\"] trait Z{} #[lang=\"copy\"] trait Cp{} impl Cp for u8{} #[lang=\"tuple_trait\"] trait Tu{} #[lang=\"fn_once\"] #[rustc_paren_sugar] trait FnOnce<A:Tu>{#[lang=\"fn_once_output\"] type Output;} #[lang=\"fn_mut\"] #[rustc_paren_sugar] trait FnMut<A:Tu>:FnOnce<A>{} #[lang=\"fn\"] #[rustc_paren_sugar] trait Fn<A:Tu>:FnMut<A>{} ";
    var record: Table = .{ .after = base ++
        "trait It{type I;} trait S{} impl S for u8{} impl S for u16{} struct R<T>{a:T,b:T} impl<A:S> It for R<A>{type I=A;} fn k<X:It>(x:X)->X::I{loop{}}" };
    record.row("fn f<T>(v:T)->u8 where R<T>:It{k(R{a:1,b:2})}", null);
    record.row("fn f<T>(v:T)->T where R<T>:It<I=T>{k(R{a:v,b:loop{}})}", null);
    record.row("fn f<T>(v:T)->bool where R<T>:It{k(R{a:1u8,b:2})}", .mismatched_types);
    try record.end();
    var result: Table = .{ .after = base ++
        "impl u8{fn n(self)->u8{self}} fn fold<B,F:FnMut(B,bool)->B>(b:B,f:F)->B{b}" };
    result.row("fn f()->u8{fold(0,|n,c|->u8{n.n()})}", null);
    result.row("fn f()->u8{fold((0,true),|(n,b),c|->(u8,bool){(n.n(),b)}).0}", null);
    result.row("fn f(){fold(true,|n,c|->u8{1});}", true);
    try result.end();
    var capture: Table = .{ .after = base ++
        "#[lang=\"index\"] trait Index<I>{type Output:?Z; fn index(&self,i:I)->&Self::Output;} struct V<T>(T); trait Ix<T>{type O;} impl<T> Ix<T> for usize{type O=T;} impl<T,I:Ix<T>> Index<I> for V<T>{type Output=I::O; fn index(&self,i:I)->&I::O{loop{}}} struct W{v:V<u8>} fn g<F:Fn()->u32>(f:F){}" };
    capture.row("fn f(w:&W,i:usize){g(||w.v[i] as u32)}", null);
    capture.row("fn f(w:&W,i:usize){g(||w.v[i])}", true);
    capture.row("fn f(v:V<u8>,i:usize)->u8{let h=|i|{let n=v[i]; v[i]}; h(i)}", null);
    capture.row("fn f(v:V<u8>,i:bool)->u8{let h=|i|v[i]; h(i)}", .unsatisfied_bound);
    try capture.end();
    // What a closure captures, and so its kind, waits for a type that only later code names.
    var late: Table = .{ .after = base ++
        "enum Q<T>{S(T),E} impl<T:Cp> Cp for Q<T>{} struct N; fn c<F:FnMut()>(f:F){} fn g<F:Fn()>(f:F){}" };
    late.row("fn f()->Q<u8>{let x=Q::E; let h=||x; let y=h(); let z:Q<u8>=h(); y}", null);
    late.row("fn f()->Q<u8>{let x=Q::E; let h=||{let k=||x; k()}; h(); h()}", null);
    late.row("fn f()->Q<u8>{let mut x=Q::E; let y=Q::E; let h=||{x=y;}; c(h); x}", null);
    late.row("fn f()->Q<N>{let mut x=Q::E; let y=Q::E; let h=||{x=y;}; c(h); x}", .closure_kind);
    late.row("fn f()->Q<u8>{let mut x=Q::E; let y=Q::E; let h=||{x=y;}; g(h); x}", .closure_kind);
    late.row("fn f()->Q<u8>{let mut x=Q::E; let y=Q::E; g(||{x=y;}); x}", .fixed_assignment);
    late.row("fn f(x:N){g(||{let y=x;});}", .moved_capture);
    late.row("fn f(){let mut x=1; c(||{x=2;}); g(||{x+=1;});}", .fixed_assignment);
    late.row("fn f(){let mut x=1; g(||{let y=&mut x;});}", .fixed_borrow);
    late.row("fn f(x:N){let h=||{let y=x;}; c(h);}", .closure_kind);
    late.row("fn f(){let x=Q::E; let h=||x; h();}", .type_annotations_needed);
    try late.end();
    // `&V<?A>` is a `&[?X]` before anything says what `A` is.
    var through: Table = .{ .after = base ++
        "#[lang=\"deref\"] trait De{#[lang=\"deref_target\"] type Target:?Z; fn deref(&self)->&Self::Target;} trait Ar{type I;} impl<T> Ar for [T;4]{type I=T;} impl<T> Ar for [T;8]{type I=T;} struct V<A:Ar>(A::I); impl<A:Ar> De for V<A>{type Target=[A::I]; fn deref(&self)->&[A::I]{loop{}}} fn r(x:&[u8]){}" };
    through.row("fn f()->V<[u8;4]>{let v=V(1); r(&v); v}", null);
    through.row("fn f()->V<[u8;4]>{let v=V(1u8); let n=&v[0]; v}", null);
    through.row("fn f()->V<[u16;4]>{let v=V(loop{}); r(&v); v}", true);
    through.row("fn f(){let v=V(1u8); r(&v);}", .undecided_bound);
    try through.end();
    // Only a pattern that must match every value says that an unknown type is an array.
    var sliced: Table = .{ .after = base ++
        "fn mk<T>()->T{loop{}} trait S<const N:usize,X>{const D:Self;} impl<const N:usize,X> S<N,X> for (){const D:()=();} " };
    sliced.row("fn f()->u8{let [a,b]=mk();let c:u8=a;b}", null);
    sliced.row("fn f()->u8{let ([a,_],n)=(mk(),1u8);a}", null);
    sliced.row("fn f(){let [a]=mk();let c:u8=a;let d:[bool;1]=[a];}", true);
    sliced.row("fn f(){let _:()=S::<3,u8>::D;}", null);
    sliced.row("fn f(){let _:()=S::<3>::D;}", true);
    sliced.row("fn f(){let _=<()>::D::<u8>;}", true);
    try sliced.end();
    // A generated table: each part of the search asks only the arms that can match there.
    var text: ArrayList(u8) = .empty;
    defer text.deinit(testing.allocator);
    try text.appendSlice(testing.allocator, "fn f(x:&[u8])->u8{match x{");
    for (0..1600) |i| {
        try text.print(testing.allocator, "[{d},{d},{d}]=>1,", .{ i / 40 + 97, i % 40 + 97, i * 7 % 256 });
    }
    const arms = text.items.len;
    var listed: Table = .{ .after = base };
    try text.appendSlice(testing.allocator, "_=>0}}");
    listed.row(text.items, null);
    text.shrinkRetainingCapacity(arms);
    try text.appendSlice(testing.allocator, "}}");
    listed.row(text.items, .non_exhaustive);
    try listed.end();
}

test "rust.types an impl's value for an associated type answers before what the trait declares of it" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} struct A; struct B; struct C; trait Ad<R>{type O;} impl Ad<A> for A{type O=B;} impl Ad<A> for B{type O=C;} trait S{type P;} impl S for A{type P=u8;} impl S for B{type P=u8;} impl S for C{type P=u8;} trait M:Z{type C:Ad<Self,O=Self::U>; type U:S;} impl<T:Ad<A>> M for T where T::O:S+Ad<T>,<T::O as Ad<T>>::O:S{type C=T::O; type U=<Self::C as Ad<T>>::O;} trait K{} impl K for u8{} fn k<T:K>(){}",
    };
    t.row("fn f(){k::<<<A as M>::U as S>::P>()}", null);
    t.row("fn f(x:<A as M>::U)->C{x}", null);
    t.row("fn f(x:<A as M>::U)->B{x}", .mismatched_types);
    t.row("fn f<T:M>(x:<T::C as Ad<T>>::O)->T::U{x}", null);
    t.row("fn f<T:M>(x:<T::C as Ad<T>>::O)->T::C{x}", .mismatched_types);
    try t.end();
}

// rustc says the same of each: a block ends its tail's temporaries where the edition that wrote it does.
test "rust.flow a macro's block keeps the edition of the crate that wrote the macro" {
    const dep =
        "#[lang=\"sized\"] pub trait Sized{} #[lang=\"copy\"] pub trait Copy{} impl Copy for i32{} #[macro_export] macro_rules! tail{($x:expr)=>{{let n=1; pass(&$x)}}} #[macro_export] macro_rules! same{($x:expr)=>{$x}}";
    const own = " fn made()->i32{1} fn pass(x:&i32)->&i32{x} fn take(x:&i32)->i32{1}";
    inline for (.{
        .{ "fn f()->i32{take(dep::tail!(made()))}", true },
        .{ "fn f()->i32{take(dep::same!({let n=1; pass(&made())}))}", false },
        .{ "macro_rules! mine{($x:expr)=>{{let n=1; pass(&$x)}}} fn f()->i32{take(mine!(made()))}", false },
    }) |row|
        try testing.expectEqual(row[1], try acceptsFrom(dep, row[0] ++ own));
}

// The body of a closure needs the types of its inputs, which a bound may say only in part or through other traits.
test "rust.body a closure's inputs come through a supertrait, an object's supertrait and an impl that waits" {
    const base =
        " #[lang=\"sized\"] trait Z{} #[lang=\"tuple_trait\"] trait Tu{} #[lang=\"fn_once\"] #[rustc_paren_sugar] trait FnOnce<A:Tu>{#[lang=\"fn_once_output\"] type Output;} #[lang=\"fn_mut\"] #[rustc_paren_sugar] trait FnMut<A:Tu>:FnOnce<A>{} #[lang=\"fn\"] #[rustc_paren_sugar] trait Fn<A:Tu>:FnMut<A>{} struct N; impl N{fn n(&self)->u8{0}} ";
    var bound: Table = .{ .after = base ++
        "trait Uf<A>:FnMut(A)->Self::R{type R;} impl<A,R,T:FnMut(A)->R> Uf<A> for T{type R=R;} trait Up<A>:Uf<A>{} impl<A,T:Uf<A>> Up<A> for T{} fn u<A,F:Uf<A>>(a:A,f:F)->F::R{loop{}} fn w<A,F:Up<A>>(a:A,f:F){}" };
    bound.row("fn f()->u8{u(N,|x|x.n())}", null);
    bound.row("fn f(){w(N,|x|x.n())}", null);
    bound.row("fn f()->N{u(N,|x|x.n())}", .mismatched_types);
    bound.row("fn f()->u8{u(N,|x|x.m())}", .no_method);
    try bound.end();
    var object: Table = .{ .after = base ++
        "#[lang=\"unsize\"] trait Us<T:?Z>{} #[lang=\"coerce_unsized\"] trait Cu<T:?Z>{} impl<'a,'b:'a,T:?Z+Us<U>,U:?Z> Cu<&'a U> for &'b T{} trait Fm:for<'a> Fn(&'a N)->u8{} impl<F:for<'a> Fn(&'a N)->u8> Fm for F{}" };
    object.row("fn f(){let x:&dyn Fm=&|k|k.n();}", null);
    object.row("fn f(){let x:&dyn Fm=&|k|k.m();}", .no_method);
    try object.end();
    var waits: Table = .{ .after = base ++
        "trait P<I>{type O;} struct V<I,T>(T,*const I); fn v<I,T>(t:T)->V<I,T>{loop{}} impl<I,T> P<I> for V<I,T>{type O=T;} struct Th<A,F>(A,F); impl<A,M,F,I> P<I> for Th<A,F> where F:FnMut(&mut A::O)->M,A:P<I>,M:P<I>{type O=M::O;} struct Mp<A,F>(A,F); impl<A,B,C,F,I> P<I> for Mp<A,F> where A:P<I,O=B>,F:FnMut(B)->C{type O=C;} fn th<I,A:P<I>,M:P<I>,F:FnMut(&mut A::O)->M>(a:A,f:F)->Th<A,F>{loop{}} fn mp<I,A:P<I>,C,F:FnMut(A::O)->C>(a:A,f:F)->Mp<A,F>{loop{}}" };
    waits.row("fn f<I>()->impl P<I,O=u8>{mp(th(v(true),|s|v(N)),|n|n.n())}", null);
    waits.row("fn f<I>()->impl P<I,O=u8>{mp(th(v(true),|s|v(N)),|n|n)}", true);
    waits.row("fn f<I>()->impl P<I,O=u8>{mp(th(v(true),|s|v(N)),|n|n.m())}", .no_method);
    try waits.end();
    var item: Table = .{ .after = base ++
        "#[lang=\"iterator\"] trait It{type Item;} impl<I:It> It for &mut I{type Item=I::Item;} struct Ub<T>(*const T); trait Cp{} impl Cp for u64{} impl Cp for u32{} impl<T:Cp> It for Ub<T>{type Item=T;} fn g<I:It<Item=u64>>(i:I){} fn made<T:Cp>()->Ub<T>{loop{}}" };
    item.row("fn f(){let mut r=made(); g(&mut r); let x:Ub<u64>=r;}", null);
    item.row("fn f(){let mut r=made(); g(&mut r);}", null);
    item.row("fn f(){let mut r=made(); g(&mut r); let x:Ub<u32>=r;}", .mismatched_types);
    try item.end();
}

// rustc says the same of each: the bound in scope hides the impls also where the goal has variables.
test "rust.body a bound's argument, or an associated type's value, chooses among the impls of a path" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} struct M<T,R,S>(T,R,S); struct Dy; struct K<const N:usize>; trait Nm{} impl<const N:usize> Nm for K<N>{} struct A; struct Ar<T,const N:usize>([T;N]); struct Vs<T>(*const T); trait Al<R>{type B<T>;} impl<const N:usize> Al<K<N>> for A{type B<T>=Ar<T,N>;} impl Al<Dy> for A{type B<T>=Vs<T>;} type O<T,R>=M<T,R,<A as Al<R>>::B<T>>; impl<T,R:Nm> O<T,R> where A:Al<R>{fn n(x:T)->Self{loop{}}} impl<T> O<T,Dy> where A:Al<Dy>{fn n(k:usize,x:T)->Self{loop{}}} trait Ad{type O:Nm;} #[lang=\"coerce_unsized\"] trait Cu<T>{} struct P<T,D>(T,D); impl<T,D> P<T,D> where A:Al<D>{fn of(m:O<T,D>)->Self{loop{}}}",
    };
    t.row("fn f<T,D:Nm>(x:T)->P<T,D> where A:Al<D>{P::of(O::n(x))}", null);
    t.row("fn f<T,D:Nm>(x:T)->O<T,D> where A:Al<D>{let v=O::n(x); v}", null);
    t.row("fn f<T,D:Nm,E:Nm>(x:T)->O<T,D> where A:Al<D>+Al<E>{O::n(x)}", .ambiguous_method);
    t.row("fn f<T,D:Nm>(x:T,h:fn(O<T,Dy>)) where A:Al<D>{h(O::n(x))}", true);
    t.row("fn f<T,D:Ad>(x:T) where A:Al<D::O>{O::<T,D::O>::n(x);}", null);
    t.row("fn f<T,D:Ad>(x:T) where A:Al<D::O>{O::<T,D::O>::n(1,x);}", .argument_count);
    // The bound that says a value is one of two, and says nothing of the other.
    t.row(
        "fn f<T,D:Nm,E:Nm>(m:O<T,E>)->O<T,E> where A:Al<D,B<T>=u8>+Al<E>{same(m)} fn same<T,D>(m:O<T,D>)->O<T,D> where A:Al<D>{m}",
        null,
    );
    t.row(
        "fn f<T,D:Nm,E:Nm>(m:O<T,E>)->O<T,D> where A:Al<D,B<T>=u8>+Al<E>{same(m)} fn same<T,D>(m:O<T,D>)->O<T,D> where A:Al<D>{m}",
        true,
    );
    try t.end();
}

// The variables of a closure's signature are in no goal's type. Trying it for each new fact made twice the nest cost 3.6
// times the work.
test "rust.body a goal about a closure waits for the variables of its signature" {
    const decl =
        \\ #[lang="sized"] trait Sized{} #[lang="copy"] trait Copy{} impl Copy for u8{}
        \\ #[lang="fn_once"] #[rustc_paren_sugar] trait FnOnce<A>{#[lang="fn_once_output"] type Output;} #[lang="fn_mut"] #[rustc_paren_sugar] trait FnMut<A>:FnOnce<A>{}
        \\ trait Parser<I>{type Output; fn then<N,F>(self,f:F)->Then<Self,F> where Self:Sized,F:FnMut(Self::Output)->N,N:Parser<I>{loop{}} fn map<B,F>(self,f:F)->Map<Self,F> where Self:Sized,F:FnMut(Self::Output)->B{loop{}}}
        \\ struct Then<P,F>(P,F); struct Map<P,F>(P,F); struct Any<I>(I); fn any<I>()->Any<I>{loop{}} impl<I> Parser<I> for Any<I>{type Output=u8;}
        \\ impl<I,P:Parser<I>,N:Parser<I>,F:FnMut(P::Output)->N> Parser<I> for Then<P,F>{type Output=N::Output;} impl<I,P:Parser<I>,B,F:FnMut(P::Output)->B> Parser<I> for Map<P,F>{type Output=B;}
    ;
    const t = testing;
    var count: [3]usize = undefined;
    for ([_]usize{ 2, 4, 8 }, &count) |depth, *n| {
        var src: ArrayList(u8) = .empty;
        defer src.deinit(t.allocator);
        try src.appendSlice(t.allocator, "fn f()->impl Parser<u8,Output=u8>{");
        for (0..depth) |i| try src.print(t.allocator, "any().then(move |x{d}| ", .{i});
        try src.appendSlice(t.allocator, "any()");
        for (0..depth) |i| try src.print(t.allocator, ".map(move |y{d}| y{d}))", .{ i, i });
        try src.appendSlice(t.allocator, "}" ++ decl);
        n.* = (try tries(src.items)).goals;
    }
    // Each goal is tried once or twice. Their number still grows faster than the program: a call around a nest
    // asks about all of it for a new variable.
    try t.expect(count[1] < 3 * count[0] and count[2] < 3 * count[1]);
}

// The type of each adapter is whole here, and only the signatures of the closures are the body's own. Each call asked
// about the whole chain before it again.
test "rust.body a chain of adapters asks about each one a fixed number of times" {
    const decl =
        \\ #[lang="sized"] trait Sized{} #[lang="copy"] trait Copy{} impl Copy for u8{}
        \\ #[lang="fn_once"] #[rustc_paren_sugar] trait FnOnce<A>{#[lang="fn_once_output"] type Output;} #[lang="fn_mut"] #[rustc_paren_sugar] trait FnMut<A>:FnOnce<A>{}
        \\ trait Iter{type Item; fn map<B,F>(self,f:F)->Map<Self,F> where Self:Sized,F:FnMut(Self::Item)->B{loop{}} fn count(self)->u8 where Self:Sized{loop{}}}
        \\ struct Map<P,F>(P,F); struct Few; impl Iter for Few{type Item=u8;} impl<B,P:Iter,F:FnMut(P::Item)->B> Iter for Map<P,F>{type Item=B;}
    ;
    const t = testing;
    var count: [3]usize = undefined;
    for ([_]usize{ 24, 48, 96 }, &count) |depth, *n| {
        var src: ArrayList(u8) = .empty;
        defer src.deinit(t.allocator);
        try src.appendSlice(t.allocator, "fn f()->u8{Few");
        for (0..depth) |_| try src.appendSlice(t.allocator, ".map(|x| x)");
        try src.appendSlice(t.allocator, ".count()}" ++ decl);
        n.* = (try tries(src.items)).proofs;
    }
    errdefer debug.print("proofs {any}\n", .{count});
    try t.expect(count[2] - count[1] < 5 * (count[1] - count[0]) / 2);
}

test "rust.body a function's signature names its own associated types, an object has impls, and a deref waits for what a goal says" {
    const base =
        " #[lang=\"sized\"] trait Z{} #[lang=\"tuple_trait\"] trait Tu{} #[lang=\"fn_once\"] #[rustc_paren_sugar] trait FnOnce<A:Tu>{#[lang=\"fn_once_output\"] type Output;} #[lang=\"fn_mut\"] #[rustc_paren_sugar] trait FnMut<A:Tu>:FnOnce<A>{} #[lang=\"fn\"] #[rustc_paren_sugar] trait Fn<A:Tu>:FnMut<A>{} ";
    var item: Table = .{ .after = base ++
        "trait V{type P;} struct I<P>(P); impl<P> V for I<P>{type P=P;} fn p<C:V>(c:&mut C,p:C::P){} fn q<C:V>(c:&mut C,p:u8){} fn w<C:V,L:Fn(&mut C,C::P)>(c:&mut C,l:L){} fn x<C:V,L:Fn(&mut I<C::P>,C::P)>(c:&mut C,l:L){}" };
    item.row("fn f<C:V>(c:&mut C){w(c,p); x(c,p)}", null);
    item.row("fn f<C:V>(c:&mut C){w(c,q)}", true);
    item.row("fn f<C:V>(c:&mut C){x(c,q)}", true);
    try item.end();
    var object: Table = .{ .after = base ++
        "trait As<T>{fn r(&self)->&T;} trait Tr{} trait Cv{} struct C<T>(T); impl<T:Cv> As<C<T>> for dyn Tr{fn r(&self)->&C<T>{loop{}}} impl<T:Cv> As<C<T>> for C<T>{fn r(&self)->&C<T>{self}}" };
    object.row("fn f<T:Cv>(s:&dyn Tr)->&C<T>{s.r().r()}", null);
    object.row("fn f<T:Cv>(s:&dyn Tr)->&T{s.r().r()}", true);
    try object.end();
    var deref: Table = .{ .after = base ++
        "#[lang=\"deref\"] trait Deref{#[lang=\"deref_target\"] type Target:?Z; fn deref(&self)->&Self::Target;} struct M<R>(R); struct A{x:u8} struct B{y:u8} struct Two; struct Three; impl Deref for M<Two>{type Target=A; fn deref(&self)->&A{loop{}}} impl Deref for M<Three>{type Target=B; fn deref(&self)->&B{loop{}}} struct S; trait Sm<X,Y>{type R;} impl<X> Sm<X,X> for S{type R=X;} fn c<X,Y>(x:&M<X>,y:&M<Y>)->M<<S as Sm<X,Y>>::R> where S:Sm<X,Y>{loop{}}" };
    deref.row("fn f(a:&M<Three>)->u8{let m=c(a,a); m.y}", null);
    deref.row("fn f(a:&M<Three>)->u8{let m=c(a,a); m.x}", .no_field);
    // The projection inside the pointer is a type of its own on the way to the wanted one.
    const class =
        " struct Bx<T>(T); impl<T> Deref for Bx<T>{type Target=T; fn deref(&self)->&T{loop{}}} trait Cl{type S;} struct No(u8); struct Su(No); impl Deref for Su{type Target=No; fn deref(&self)->&No{loop{}}} impl Cl for No{type S=Su;} struct Me{s:Bx<<No as Cl>::S>}";
    deref.row("fn f(m:&Me)->&No{&m.s}" ++ class, null);
    deref.row("fn f(m:&Me)->&Su{&m.s}" ++ class, null);
    deref.row("fn f<'a>(m:&'a Me,n:&'a No,b:bool)->&'a No{let mut r=n; r=match b{true=>n,_=>&m.s}; r}" ++ class, null);
    deref.row("fn f(m:&Me)->&u8{&m.s}" ++ class, true);
    try deref.end();
}

// rustc says the same of each.
test "rust.body a closure called for any lifetime learns what an associated type in its arguments is" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Sized{} #[lang=\"copy\"] trait Copy{} impl Copy for u8{} #[lang=\"fn_once\"] #[rustc_paren_sugar] trait FnOnce<A>{#[lang=\"fn_once_output\"] type Output;} #[lang=\"fn_mut\"] #[rustc_paren_sugar] trait FnMut<A>:FnOnce<A>{} trait Parser<I>{type Output; fn then<N,F>(self,f:F)->Then<Self,F> where Self:Sized,F:FnMut(Self::Output)->N,N:Parser<I>{loop{}} fn part<N,F>(self,f:F)->Part<Self,F> where Self:Sized,F:for<'r> FnMut(&'r mut Self::Output)->N,N:Parser<I>{loop{}} fn map<B,F>(self,f:F)->Map<Self,F> where Self:Sized,F:FnMut(Self::Output)->B{loop{}}} struct Then<P,F>(P,F); struct Part<P,F>(P,F); struct Map<P,F>(P,F); struct Any<I>(I); struct Tok; impl Tok{fn go(&self)->u8{1}} fn any<I>()->Any<I>{loop{}} impl<I> Parser<I> for Any<I>{type Output=Tok;} impl<I,P:Parser<I>,N:Parser<I>,F:FnMut(P::Output)->N> Parser<I> for Then<P,F>{type Output=N::Output;} impl<I,P:Parser<I>,N:Parser<I>,F:FnMut(&mut P::Output)->N> Parser<I> for Part<P,F>{type Output=N::Output;} impl<I,P:Parser<I>,B,F:FnMut(P::Output)->B> Parser<I> for Map<P,F>{type Output=B;}",
    };
    t.row("fn f()->impl Parser<u8,Output=u8>{any().part(|_| any()).map(|l| l.go())}", null);
    t.row("fn f()->impl Parser<u8,Output=u8>{any().map(|x| x).part(|_| any()).map(|l| l.go())}", null);
    t.row(
        "fn f()->impl Parser<u8,Output=u8>{any().part(|b| {b.go(); any()}).part(|b| {b.go(); any().map(|t| t.go())})}",
        null,
    );
    t.row(
        "fn f()->impl Parser<u8,Output=u8>{let g=||any().map(|x| x).part(move |b| {b.go(); any()}); g().part(move |b| {b.go(); g().map(|l| l.go())})}",
        null,
    );
    t.row("fn f()->impl Parser<u8,Output=u8>{any().part(|b| any()).map(|l| l.no())}", .no_method);
    // Each adapter asks for the parser inside it more than once.
    t.row(
        "fn f()->impl Parser<u8,Output=u8>{any().map(|x| x).map(|x| x).map(|x| x).map(|x| x).map(|x| x).map(|x| x).map(|x| x).map(|x| x).map(|x| x).map(|l| l.go())}",
        null,
    );
    t.row(
        "fn f()->impl Parser<u8,Output=u8>{any().then(|_| any()).then(|_| any()).then(|_| any()).then(|_| any()).then(|_| any()).then(|_| any()).then(|_| any()).then(|_| any()).then(|_| any()).map(|l| l.go())}",
        null,
    );
    t.row(
        "fn f()->impl Parser<u8,Output=u8>{any().then(|_| any().map(|x| x)).part(|b| {b.go(); any()}).then(|_| any().map(|x| x)).part(|b| {b.go(); any()}).then(|_| any().map(|x| x)).part(|b| {b.go(); any()}).map(|l| l.go())}",
        null,
    );
    // The parser's input is a variable until the end, so nothing about the nest is final before that. A goal asks for
    // what is new to it, and not for the whole nest: that took 60 proofs a goal at this depth.
    for ([_][]const u8{ ".map(|x| x)", ".then(|_| any())" }) |adapter| {
        var src: ArrayList(u8) = .empty;
        defer src.deinit(testing.allocator);
        try src.appendSlice(testing.allocator, "fn f()->impl Parser<u8,Output=u8>{any()");
        for (0..8) |_| try src.appendSlice(testing.allocator, adapter);
        try src.print(testing.allocator, ".map(|l| l.go())}}{s}", .{t.after});
        const n = try tries(src.items);
        try testing.expect(n.proofs < 8 * n.goals);
    }
    try t.end();
}

// rustc says the same of each, with `o(..)` written as `.await`.
test "rust.body a call through an AsyncFn bound returns a future of what the bound says" {
    const fns =
        "#[lang=\"tuple_trait\"] trait Tu{} #[lang=\"fn_once\"] #[rustc_paren_sugar] trait FnOnce<A:Tu>{#[lang=\"fn_once_output\"] type Output; fn call_once(self,a:A)->Self::Output;} #[lang=\"fn_mut\"] #[rustc_paren_sugar] trait FnMut<A:Tu>:FnOnce<A>{fn call_mut(&mut self,a:A)->Self::Output;} #[lang=\"fn\"] #[rustc_paren_sugar] trait Fn<A:Tu>:FnMut<A>{fn call(&self,a:A)->Self::Output;}" ++
        " #[lang=\"async_fn_once\"] #[rustc_paren_sugar] trait AsyncFnOnce<A:Tu>{#[lang=\"call_once_future\"] type CallOnceFuture:Fu<Output=Self::Output>; #[lang=\"async_fn_once_output\"] type Output; fn async_call_once(self,a:A)->Self::CallOnceFuture;}" ++
        " #[lang=\"async_fn_mut\"] #[rustc_paren_sugar] trait AsyncFnMut<A:Tu>:AsyncFnOnce<A>{#[lang=\"call_ref_future\"] type CallRefFuture<'a>:Fu<Output=Self::Output> where Self:'a; fn async_call_mut(&mut self,a:A)->Self::CallRefFuture<'_>;}" ++
        " #[lang=\"async_fn\"] #[rustc_paren_sugar] trait AsyncFn<A:Tu>:AsyncFnMut<A>{fn async_call(&self,a:A)->Self::CallRefFuture<'_>;}";
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"copy\"] trait Cp{} impl Cp for u8{} #[lang=\"future_trait\"] trait Fu{#[lang=\"future_output\"] type Output;} " ++ fns ++
            " struct N; impl N{fn n(self)->u8{0}} fn o<F:Fu>(f:F)->F::Output{loop{}} fn g<R>(f:impl AsyncFn(N)->R)->R{loop{}} fn h<R,Fut:Fu<Output=R>>(f:impl Fn(N)->Fut)->R{loop{}} #[lang=\"clone\"] trait Cl{fn clone(&self)->Self;} impl Cl for u8{fn clone(&self)->u8{0}} struct D; impl Cl for D{fn clone(&self)->D{D}} fn cl<T:Cl>(t:T){} fn cp<T:Cp>(t:T){} fn see<T>(t:&T){}",
    };
    t.row("fn f(mut c:impl AsyncFnMut(u8)->N)->u8{o(c(1)).n()}", null);
    t.row("fn f(c:impl AsyncFnOnce(u8)->N)->u8{o(c(1)).n()}", null);
    t.row("fn f(c:&impl AsyncFn(u8)->N)->u8{o(c(1)).n()}", null);
    t.row("fn f(c:impl AsyncFn(&u8)->N)->u8{let v=1; o(c(&v)).n()}", null);
    t.row("fn f(c:impl AsyncFn()){o(c())}", null);
    t.row("fn f(c:impl AsyncFn(u8)->N)->N{c(1)}", true);
    t.row("fn f(c:impl AsyncFn(u8)->N)->u8{o(c(1))}", true);
    t.row("fn f(c:impl AsyncFn(u8)->N){c(N);}", true);
    t.row("fn f(c:impl AsyncFn(u8)->N+Fn(u8)->bool)->bool{c(1)}", null);
    t.row("fn f(){let x:u8=g(async|n|n.n());}", null);
    t.row("fn f(){let x:N=g(async|n|n.n());}", true);
    t.row("fn f(){let x:u8=h(async|n|n.n());}", null);
    t.row("fn f(){let x:N=h(async|n|n.n());}", true);
    t.row("fn f(){let x:u8=g(|n|async{n.n()});}", error.InferredMethodReceiver);
    // Only what a later call asks of the future says what the closure's body gives.
    const never =
        " trait Ro{type C;} fn m2<H:Ro,R>(h:H,f:impl AsyncFnOnce(W<H::C>)->W<R>)->impl Fu<Output=W<R>>{pe()} struct Pe<T>(T); impl<T> Fu for Pe<T>{type Output=T;} fn pe<T>()->Pe<T>{loop{}} struct W<R>(R); fn need(f:impl Fu<Output=W<u8>>){} fn m<R>(f:impl AsyncFnOnce(N)->W<R>)->impl Fu<Output=W<R>>{pe()} ";
    t.row("fn f(){need(m(|_|pe()))}" ++ never, null);
    t.row("fn f(){let x=m(|_|pe()); need(x);}" ++ never, null);
    t.row("fn f(){let (n,x)=(1u8,m(|_|pe())); need(x);}" ++ never, null);
    t.row("fn f<H:Ro>(h:H){let x=m2(h,|_|pe()); need(x);}" ++ never, null);
    t.row("fn f(){need(m(|_|pe::<W<bool>>()))}" ++ never, true);
    t.row("fn f(){need(m(p1))} fn p1<T>(n:N)->Pe<T>{loop{}}" ++ never, null);
    t.row("fn f(){need(m(p1))} fn p1<T>(n:u8)->Pe<T>{loop{}}" ++ never, true);
    // An async closure is cloned and copied as its captures are.
    t.row("fn f(x:u8,d:D){cl(async move||{see(&d)}); cp(async move||{see(&x)}); cp(async||{see(&x)});}", null);
    t.row("fn f(d:D){let c=async move||{see(&d)}; let e=c.clone(); cl(c); cl(e);}", null);
    t.row("fn f(n:N){cl(async||{see(&n)});}", null);
    t.row("fn f(n:N){cl(async move||{see(&n)});}", .unsatisfied_bound);
    t.row("fn f(d:D){cp(async move||{see(&d)});}", .unsatisfied_bound);
    t.row("fn f(mut n:u8){cl(async||{n=1;});}", .unsatisfied_bound);
    // What a pointer returns has a size, to be called through a trait.
    t.row("fn f(p:fn(N)->dyn Fu<Output=u8>){let x:u8=g(p);}", .unsatisfied_bound);
    t.row("fn f(p:fn(N)->dyn Fu<Output=u8>){q(p);} fn q<F:FnOnce<(N,)>>(f:F){}", .unsatisfied_bound);
    t.row("fn f(p:fn(N)->&'static dyn Fu<Output=u8>){q(p);} fn q<F:FnOnce<(N,)>>(f:F){}", null);
    // No function returns `dyn Fu`, so its pointer cannot be called.
    t.row("fn f(c:fn()->dyn Fu<Output=u8>){k(c)} fn k(f:impl AsyncFn()->u8){}", true);
    t.row("fn f(c:fn()->dyn Fu<Output=u8>){k(c)} fn k<F:Fn<()>>(f:F){}", true);
    t.row("fn f(c:fn()->&'static dyn Fu<Output=u8>){k(c)} fn k<F:Fn<()>>(f:F){}", null);
    try t.end();
}

test "rust.types a type without variables is told apart from the bounds in scope outside their own proofs" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Sized{} struct T; struct U<A,B>(A,B); struct B0; struct B1; struct W; trait Bit{} impl Bit for B0{} impl Bit for B1{} trait Uns{} impl Uns for T{} impl<A:Uns,B:Bit> Uns for U<A,B>{} trait Dbg{} impl Dbg for T{} impl<A:Dbg,B> Dbg for U<A,B>{} trait Q{type O;} trait Add<R>{type Output;} trait Sub<R>{type Output;} trait Mul<R>{type Output;} type Sum<A,B>=<A as Add<B>>::Output; type Prod<A,B>=<A as Mul<B>>::Output; type Df<A,B>=<A as Sub<B>>::Output; impl Add<B0> for T{type Output=T;} impl Add<B1> for T{type Output=U<T,B1>;} impl<A:Uns,B:Bit> Add<B0> for U<A,B>{type Output=U<A,B>;} impl<A:Uns> Add<B1> for U<A,B0>{type Output=U<A,B1>;} impl<A:Uns> Add<B1> for U<A,B1> where A:Add<B1>,Sum<A,B1>:Uns{type Output=U<Sum<A,B1>,B0>;} impl<A:Uns> Add<A> for T{type Output=A;} impl<A:Uns,B:Bit> Add<T> for U<A,B>{type Output=U<A,B>;} impl<A:Uns,R:Uns> Add<U<R,B0>> for U<A,B0> where A:Add<R>{type Output=U<Sum<A,R>,B0>;} impl<A:Uns,R:Uns> Add<U<R,B1>> for U<A,B0> where A:Add<R>{type Output=U<Sum<A,R>,B1>;} impl<A:Uns,R:Uns> Add<U<R,B0>> for U<A,B1> where A:Add<R>{type Output=U<Sum<A,R>,B1>;} impl<A:Uns,R:Uns> Add<U<R,B1>> for U<A,B1> where A:Add<R>,Sum<A,R>:Add<B1>{type Output=U<Sum<Sum<A,R>,B1>,B0>;} trait Le{type O;} impl Le for T{type O=T;} impl<A:Uns+Le,B:Bit> Le for U<A,B> where A::O:Add<B1>,Sum<A::O,B1>:Uns{type O=Sum<A::O,B1>;} impl<R> Mul<R> for T{type Output=T;} impl<A:Uns+Mul<R>,R> Mul<R> for U<A,B0>{type Output=U<Prod<A,R>,B0>;} impl<A:Uns+Mul<R>,R:Uns> Mul<R> for U<A,B1> where U<Prod<A,R>,B0>:Add<R>{type Output=Sum<U<Prod<A,R>,B0>,R>;} trait Size:Uns+Dbg{} impl<A:Uns+Dbg+Le> Size for A where A::O:Uns{} trait En:Size{type E:Size;} impl<A:Size+Mul<N6>> En for A where Prod<A,N6>:Size{type E=Prod<A,N6>;} trait Ve<K>:En{type E2:Size;} impl<A:En,K:Size> Ve<K> for A where A::E:Mul<K>,Prod<A::E,K>:Size{type E2=Prod<A::E,K>;} type Ev<A,K>=<A as Ve<K>>::E2; trait Pa{type K:Size; type D:Ve<Self::K>; type V:Size;} type N6=U<U<U<T,B1>,B1>,B0>; type N9=U<U<U<U<U<U<U<T,B1>,B0>,B0>,B1>,B0>,B1>,B1>; fn need<X:Uns>(){} fn put<X:Uns>(x:X)->X{x}",
    };
    t.row(
        "fn f<P:Pa>(x:Ev<N9,P::K>)->Ev<N9,P::K> where M:Mul<P::K>,Prod<M,P::K>:Size+Add<N6>,Ev<P::D,P::K>:Add<P::V>,Sum<Ev<P::D,P::K>,P::V>:Size+Sub<Ev<P::D,P::K>,Output=P::V>,Ev<N9,P::K>:Add<N6>,Sum<Ev<N9,P::K>,N6>:Size+Sub<Ev<N9,P::K>,Output=N6> {need::<<N9 as Le>::O>(); put(x)} type M=U<U<U<U<U<U<U<U<U<T,B1>,B1>,B1>,B0>,B0>,B0>,B0>,B1>,B0>;",
        null,
    );
    t.row(
        "fn f<P:Pa>(x:Ev<N9,P::K>)->Ev<N9,P::K> where M:Mul<P::K>,Prod<M,P::K>:Size {put(x)} type M=U<U<U<U<U<U<U<U<U<T,B1>,B1>,B1>,B0>,B0>,B0>,B0>,B1>,B0>;",
        null,
    );
    t.row(
        "fn f<P:Pa>(x:Ev<N9,P::K>)->Ev<N9,P::K> where N9:Ve<P::K>,Ev<N9,P::K>:Add<N6>,Sum<Ev<N9,P::K>,N6>:Size+Sub<Ev<N9,P::K>,Output=N6> {need::<<N9 as Le>::O>(); put(x)}",
        null,
    );
    t.row(
        "fn f<P:Pa>()where N9:Mul<P::K>,Prod<N9,P::K>:Size+Add<N6>,Sum<Prod<N9,P::K>,N6>:Size {need::<Sum<Prod<N9,P::K>,N6>>(); need::<<N9 as Le>::O>()}",
        null,
    );
    t.row("fn f<P:Pa>()where N9:Mul<P::K>,Prod<N9,P::K>:Size {need::<Prod<N9,P::K>>()}", null);
    t.row("fn f<P:Pa>()where N9:Mul<P::K> {need::<<N9 as Le>::O>()}", null);
    try t.end();
}

test "rust.solve path arguments that name no type" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Sized{} struct A<'a,T>(&'a T); impl<'a,T> A<'a,T>{fn new(t:&'a T)->Self{A(t)}} trait Tr<U=u8>{fn g()->u8;} impl Tr for u8{fn g()->u8{1}} impl Tr<u16> for u8{fn g()->u8{1}} trait Need<U>{fn g()->u8;} impl Need<u16> for u8{fn g()->u8{1}} fn id<T>(t:T)->T{t} ",
    };
    t.row("fn f(x:&u8)->A<'_,u8>{A::<>::new(x)}", null);
    t.row("fn f(x:&u8)->A<'_,u8>{A::<>(x)}", null);
    t.row("fn f(x:&u8)->A<'_,u16>{A::<>::new(x)}", .mismatched_types);
    t.row("fn f()->u8{id::<>(2)}", null);
    // Two impls fit: only the default of `U` decides.
    t.row("fn f()->u8{<u8 as Tr<>>::g()}", null);
    t.row("fn f()->u8{<u8 as Tr>::g()}", null);
    t.row("fn f()->u8{<u8 as Need<>>::g()}", .wrong_generic_count);
    try t.end();
}

test "rust.solve Self of an impl for a projection" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Sized{} trait See{fn f(&self)->u8;} trait Made{fn f()->Self;} trait Into{fn f(self)->Self;} trait Of{type It;} struct X; impl Of for X{type It=E;} struct Y; impl Of for Y{type It=P;} enum E{A,B(u8),C{n:u8}} struct P(u8,u8);",
    };
    t.row("impl See for <X as Of>::It{fn f(&self)->u8{match *self{Self::A=>0,Self::B(x)=>x,Self::C{n}=>n}}}", null);
    t.row("impl See for <X as Of>::It{fn f(&self)->u8{match self{Self::A=>0,Self::B(x)=>*x,Self::C{n}=>*n}}}", null);
    t.row(
        "impl See for <X as Of>::It{fn f(&self)->u8{match *self{Self::A=>0,Self::B(x)=>true,_=>0}}}",
        .mismatched_types,
    );
    t.row("impl Made for <X as Of>::It{fn f()->Self{Self::C{n:1}}}", null);
    t.row("impl Made for <X as Of>::It{fn f()->Self{Self::B(1)}}", null);
    t.row("impl Into for <Y as Of>::It{fn f(self)->Self{let Self(a,b)=self; Self(b,a)}}", null);
    t.row("impl Into for <Y as Of>::It{fn f(self)->Self{let Self{0:a,..}=self; Self{0:a,1:a}}}", null);
    try t.end();
}

test "rust.solve the only impl that is left gives another value" {
    var t: Table = .{
        .after = " #[lang=\"sized\"] trait Sized{} trait Of{type It;} struct A(u8); struct M(u8); impl Of for M{type It=A;} struct G<T>(T); struct AG<T>(T); impl<T:Of> Of for G<T>{type It=AG<T>;}" ++
            " trait De<T>{} impl De<M> for <M as Of>::It{} impl<T:Of> De<G<T>> for <G<T> as Of>::It{} fn de<T>(v:&impl De<T>)->T{loop{}}" ++
            " struct H<T>(T); impl<T:Of> Of for H<T>{type It=T::It;} struct B(u8); trait Se<T>{} impl Se<M> for <M as Of>::It{} impl<T:Of> Se<H<T>> for <H<T> as Of>::It{} fn se<T>(v:&impl Se<T>)->T{loop{}}",
    };
    t.row("fn f(a:&A)->u8{de(a).0}", null);
    t.row("fn f(a:&A)->u16{de(a).0}", .mismatched_types);
    t.row("fn f(a:&AG<M>)->u8{let G(m)=de(a); m.0}", null);
    t.row("fn f(a:&B){de(a);}", .unsatisfied_bound);
    // `<H<?T> as Of>::It` can be any type.
    t.row("fn f(a:&A)->M{se(a)}", null);
    t.row("fn f(a:&A){se(a);}", .undecided_bound);
    try t.end();
}

test "rust.types.solve a refutation that runs out takes steps in proportion to the limit" {
    // typenum's division: every round asks for a longer remainder, and which impl goes on waits for a value that is
    // open.
    const source =
        \\ fn f(){let n=any(); last(&n); let _:u8=n;}
        \\ #[lang="sized"] trait Sized{} struct U<T>(T); struct V<T>(T); struct Less; struct Equal; struct Greater; struct Done;
        \\ trait Cmp{type O;} impl Cmp for u8{type O=Done;} impl Cmp for u16{type O=Less;}
        \\ trait Div<N,R>{} trait If<N,R,C>{} impl<N:Cmp,R> Div<N,R> for () where ():If<N,U<R>,<N as Cmp>::O>{}
        \\ impl<N:Cmp,R> If<N,R,Less> for () where ():Div<N,R>{} impl<N:Cmp,R> If<N,R,Equal> for () where ():Div<N,V<R>>{}
        \\ impl<N:Cmp,R> If<N,R,Greater> for () where ():Div<N,(R,)>{} impl<N,R> If<N,R,Done> for (){}
        \\ fn any<T>()->T{loop{}} fn last<N:Cmp>(_:&N) where ():Div<N,()>{}
    ;
    const short = try tries("#![recursion_limit=\"16\"]" ++ source);
    const long = try tries("#![recursion_limit=\"64\"]" ++ source);
    try testing.expectEqual(short.goals, long.goals);
    try testing.expect(long.proofs < 6 * short.proofs);
}

test "rust.body a bound without variables that rests on itself is not taken apart" {
    const decl =
        " #[lang=\"sized\"] trait Sized{} trait T<R>:Sized{type P:T<R,P=Self>;} trait I<L:T<R>,R>:T<R,P=<L::P as T<R>>::P>{} impl<L,R> I<L,R> for R where L:T<R>,R:T<R,P=<L::P as T<R>>::P>{} impl<L,R> T<R> for L where L:T<R>,R:I<L,R>{type P=R;} fn t<L:T<R>,R>(r:L)-><L::P as T<R>>::P{loop{}}";
    try testing.expectEqual(.endless_goal, try check("fn f(){let s:u16=t::<_,u16>(1u8);}" ++ decl));
}

test "rust.types.solve text and format call the same non-const function" {
    const macros =
        \\#[macro_export] #[rustc_diagnostic_item="format_macro"]
        \\macro_rules! format { ($fmt:literal) => { allocate() } }
    ;
    const header = "const fn f()->u8 {";
    const tail = "} fn allocate()->u8{1} #[lang=\"sized\"] trait Sized{}";
    try testing.expectEqual(.not_const, try withStd(macros, header ++ "f\"text\"" ++ tail));
    const call = header ++ "format!(\"text\")" ++ tail;
    try testing.expectEqual(.not_const, try withStd(macros, call));
    for ([_]Edition{ .rust2024, .blaze }) |edition|
        try testing.expectEqual(.not_const, try checkIn(edition, macros ++ call));
}

test "rust.body declarative attribute keeps derives and associated functions" {
    var table: Table = .{
        .in = .{ .dep = "#![feature(macro_attr)] #[macro_export] macro_rules! w { attr() ($($i:tt)*) => {$($i)*}; }" },
        .before = "#![feature(macro_attr)] ",
        .after = " #[lang=\"sized\"] trait Z{} #[lang=\"clone\"] #[rustc_diagnostic_item=\"Clone\"] trait Clone { fn clone(&self)->Self; } #[rustc_builtin_macro] macro Clone($i:item){}",
    };
    table.row("fn f(s:&S)->S{s.clone()} #[derive(Clone)] #[dep::w] struct S;", null);
    table.row("fn f(s:&S)->S{s.clone()} #[dep::w] #[derive(Clone)] struct S;", null);
    table.row("fn f(s:&S)->S{s.clone()} #[cfg_attr(all(),derive(Clone),dep::w)] struct S;", null);
    table.row("fn f(s:&S)->S{s.clone()} #[dep::w] #[derive(Clone)] #[dep::w] struct S;", null);
    table.row("fn f(s:&S)->S{s.clone()} #[dep::w] struct S;", true);
    table.row("fn f()->u8{S::g()} struct S; impl S { #[dep::w] fn g()->u8{1} }", null);
    table.row("fn f<T:A>()->u8{T::g()} trait A { #[dep::w] fn g()->u8; }", null);
    try table.end();
}

test "rust.solve try_as_dyn requires an object without projection bounds" {
    var t: Table = .{ .after =
        \\ #[lang="sized"] trait Sized{}
        \\ #[lang="try_as_dyn"] #[rustc_deny_explicit_impl] trait Marker<'a>{}
        \\ trait Form{} trait With{type Part;} auto trait Send{}
        \\ fn need<'a,T:Marker<'a>+?Sized>(){}
    };
    t.row("fn f(){need::<dyn Form>(); need::<dyn Form+Send>();}", null);
    t.row("fn f(){need::<u8>();}", .unsatisfied_bound);
    t.row("fn f(){need::<[u8]>();}", .unsatisfied_bound);
    t.row("fn f(){need::<dyn With<Part=u8>>();}", .unsatisfied_bound);
    t.items("impl Marker<'static> for u8{}", "E0322");
    try t.end();
}

test "rust.items implied bounds follow the edition of the header" {
    const traits = "#[lang=\"sized\"] pub trait Sized{} pub trait Read{type Item;} ";
    var cases: Table = .{ .in = .{
        .dep = traits ++ "pub struct Wrapper<I:Read>(pub I);",
        .older = .rust2021,
        .edition = .blaze2027,
    } };
    const header = "fn f<I>(x:&dep::Wrapper<I>){}";
    cases.items(header, null);
    cases.items("fn total<I>(it:dep::Wrapper<I>)->I::Item{loop{}}", null);
    cases.items("fn f<I>(x:&[(dep::Wrapper<I>,u8)])->I::Item{loop{}}", null);
    cases.items("fn f(x:&dep::Wrapper<u8>){}", "E0277");
    cases.items("type Field<I>(dep::Wrapper<I>)", "E0277");
    cases.items(
        "type Field(dep::Wrapper<_>)",
        "E0121: an anonymous parameter requires a function input or an impl header",
    );
    cases.in = .{ .dep = traits ++ "pub type Wrapper<I:Read>(pub I)", .older = .blaze2027, .edition = .rust2021 };
    cases.items(header, "E0277");
    cases.items("fn f(x:&dep::Wrapper<_>){}", "E0121");
    try cases.end();
}

test "rust.items implied bounds resolve associated types in the header" {
    var cases: Table = .{
        .in = .{ .edition = .blaze2027 },
        .after = "#[lang=\"sized\"] trait Sized{} trait Read{type Item;} type Wrapper<I:Read>(I)" ++
            "trait Other{type Item;} type Second<T:Other>(T) trait Source<T:Read>{} type Local<T>(T)",
    };
    cases.items("impl<I> Wrapper<I>{fn total()->I::Item{loop{}}}", null);
    cases.items("impl<I> Source<I> for Local<I>{}", null);
    cases.items(
        "type N<const K:usize>() trait Inspect{fn inspect(n:N<_>);} impl Inspect for u8{fn inspect(n:N<_>){}}",
        null,
    );
    cases.items(
        "#![feature(adt_const_params,generic_const_parameter_types)] type N<T,const K:T>(T) fn inspect(n:N<u8,_>){}",
        null,
    );
    cases.items("fn arrays(a:&[u8;_],b:&[u8;_]){}", null);
    cases.items("trait Child<I>:Source<I>{fn total()->I::Item;}", null);
    cases.items("fn f<I>(a:&Wrapper<I>,b:&Wrapper<I>)->I::Item{loop{}}", null);
    cases.items("fn f<I>(a:&Wrapper<I>,b:&Second<I>)->I::Item{loop{}}", "E0221");
    cases.items("trait Tr<B>{type Out;} type C<A:Tr<B>,B>(A,B) fn f<A>(_:C<A,A::Out>){}", "E0391");
    cases.items("trait Tr<B>{type Out;} type C<A:Tr<u8>,B>(A,B) fn f<A>(_:C<A,A::Out>){}", null);
    cases.items("type W<T>(T) where T:Read fn f<A>(_:W<A>)->A::Item{loop{}}", null);
    cases.items("type W<T> = Wrapper<T>; fn f<A>(_:W<A>)->A::Item{loop{}}", "E0220");
    try cases.end();
}

test "rust.body anonymous parameters are independent and inferred at the call" {
    const pool = "trait Allocator{fn id(self)->u32;} type Pool<T,A:Allocator>(T,A)";
    var cases: Table = .{
        .in = .{ .edition = .blaze2027 },
        .after = "#[lang=\"sized\"] trait Sized{} #[lang=\"copy\"] trait Copy{} impl Copy for u8{} " ++
            @import("items/written.zig").receivers ++ pool,
    };
    cases.row("impl<T> Pool<T,_>{fn alloc_id(self)->u32{self.1.id()}}", null);
    cases.row("fn len(pool:&Pool<_,_>)->usize{pool.len()} impl<T> Pool<T,_>{fn len(self)->usize{0}}", null);
    cases.row("fn f(){take::<u8>(1u8,true,2u8)} fn take<T>(a:T,b:_,c:_){}", null);
    cases.row("fn f(){take::<u8,bool>(1u8,true)} fn take<T>(a:T,b:_){}", .wrong_generic_count);
    cases.row("fn f(a:&N<2>,b:&N<3>){take(a,b)} type N<const K:usize>() fn take(a:&N<_>,b:&N<_>){}", null);
    cases.row("fn f(a:&N<2>){a.read()} type N<const K:usize>() impl N<_>{fn read(self){}}", null);
    cases.row("fn f(a:&N<2>){take::<2>(a)} type N<const K:usize>() fn take(a:&N<_>){}", .wrong_generic_count);
    cases.in.implied_by = "Pool";
    cases.row("fn f(){let _=make::<u8>();} fn make<A>()->Pool<u8,A>{loop{}}", .unsatisfied_bound);
    try cases.end();
}

test "rust.names found names leave scoped names and pattern bindings alone" {
    var table: Table = .{ .in = .{ .edition = .blaze2027 }, .after = " #[lang=\"sized\"] trait Sized{}" };
    table.row("fn f()->u8{let n=3u8;n} mod a{pub const n:bool=true;}", null);
    table.row("fn f(x:u8)->u8{match x{N=>N}} mod a{pub const N:bool=true;}", null);
    const pair = "mod a{pub fn pick()->u8{1}} mod b{pub fn pick()->bool{false}}";
    table.row("fn f()->u8{pick()} use a::pick;" ++ pair, null);
    table.row("fn f()->u8{pick()} use a::*;" ++ pair, null);
    table.row("fn f()->u8{pick()} fn pick()->u8{0}" ++ pair, null);
    table.row("fn f()->u8{pick()}" ++ pair, error.NameFault);
    table.row("fn f()->N{N} mod a{pub type N=u8;} mod b{pub const N:u8=7;}", null);
    table.row("fn f(_:Array<WIDTH>){} type Array<const N:usize>() mod a{pub const WIDTH:usize=7;}", null);
    table.row("fn f()->u8{pick()} mod a{pub fn pick()->u8{1}} mod b{pub use crate::a::pick;}", null);
    table.row("fn f()->u8{pick()} mod a{pub(self) fn pick()->u8{1}}", null);
    table.row("fn f()->u8{pick()} mod a{pub(self) use crate::original as pick;} fn original()->u8{1}", error.NameFault);
    // No mark makes a function private in this edition.
    table.row("fn f()->u8{pick()} mod a{pub(self) fn pick()->u8{1}}", null);
    table.row("fn f()->u8{pick()} mod a{pub(crate) fn pick()->u8{1}}", null);
    table.row("fn f()->u8{pick()} mod a{pub fn pick()->u8{1}} mod b{#[deprecated] pub fn pick()->bool{true}}", null);
    table.row(
        "fn f()->u8{pick()} mod a{pub fn original()->u8{1}} mod b{#[doc(hidden)] pub use crate::a::original as pick;}",
        error.NameFault,
    );
    table.row("fn f()->u8{fs::read()} mod a{pub mod fs{pub fn read()->u8{1}}}", null);
    table.row("fn f()->u8{Map::new()} mod a{pub type Map() impl Map{pub fn new()->u8{1}}}", null);
    // The name is found, and the edition refuses the call.
    table.row("fn f()->u8{number!()} mod a{pub macro number(){7u8}}", error.NameFault);
    table.row("fn f()->u8{number!()} mod a{pub macro number(){7u8}} mod b{pub macro number(){9u8}}", error.NameFault);
    table.row("fn f()->u8{fs::read()} mod a{pub mod fs{pub fn read()->u8{1}}} mod b{pub mod fs{}}", error.NameFault);
    table.row("fn f()->u8{fs::read()} mod fs{} mod a{pub mod fs{pub fn read()->u8{1}}}", error.NameFault);
    const missing = "fn f()->u8{pick()} mod a{pub fn pick()->u8{1}}";
    table.row(missing, null);
    table.row("fn f()->u8{pikk()} mod a{pub fn pick()->u8{1}}", error.NameFault);
    for ([_]Edition{ .rust2015, .rust2018, .rust2021, .rust2024, .blaze }) |edition| {
        table.in.edition = edition;
        table.row(missing, error.NameFault);
    }
    try table.end();
}

test "rust.names found methods require an applicable trait and yield to ordinary lookup" {
    const call = "fn f(x:X)->u8{x.size()} ";
    const one = "mod a{pub trait Measure{fn size(self)->u8;} impl Measure for crate::X{fn size(self)->u8{1}}}";
    const other = "mod b{pub trait Count{fn size(self)->bool;} impl Count for crate::X{fn size(self)->bool{false}}}";
    var table: Table = .{ .in = .{ .edition = .blaze2027 }, .after = "type X() #[lang=\"sized\"] trait Sized{}" };
    table.row(call ++ one, null);
    table.row(call ++ one ++ "mod b{pub trait Count{fn size(self)->bool;}}", null);
    table.row(call ++ one ++ "mod b{pub use crate::a::Measure;}", null);
    table.row(call ++ one ++ other, .ambiguous_method);
    table.row(call ++ "use a::Measure;" ++ one ++ other, null);
    table.row(call ++ one ++ other ++ "impl X{fn size(self)->u8{0}}", null);
    table.row("fn f<T:Measure>(x:T)->u8{x.size()}" ++ one, null);
    table.in.dep =
        "pub mod measures { pub trait Width { fn width(self)->u8; } impl Width for u8 { fn width(self)->u8{self} } }";
    table.row("fn f()->u8{1u8.width()}", null);
    try table.end();
}

test "rust.names found names consider std and direct dependencies together" {
    const S = []const u8;
    const Input = struct {
        fn read(_: mem.Allocator, file: S) !S {
            if (mem.eql(u8, file, "std.rs")) return
            \\pub mod prelude { pub mod rust_2024 { pub struct Ready; } }
            \\#[prelude_import] use crate::prelude::rust_2024::*;
            \\pub mod collections { pub struct HashMap; }
            ;
            if (mem.eql(u8, file, "a.rs")) return
            \\pub struct Shared; pub struct Only;
            \\mod private { pub struct Secret; }
            \\pub(crate) struct Restricted;
            \\#[doc(hidden)] pub struct Hidden;
            \\#[deprecated] pub struct Old;
            \\#[unstable(feature="future",issue="none")] pub struct Future;
            ;
            if (mem.eql(u8, file, "b.rs")) return "pub struct Shared; pub struct Ready;";
            return error.UnexpectedFile;
        }
    };
    var arena = heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(@import("../symbols.zig").Symbols);
    try symbols.init(a);
    const lib = try rust.names.build(a, .{
        .symbols = symbols,
        .file = "std.rs",
        .name = "std",
        .id = @fromBackingInt(0),
        .read = Input.read,
        .edition = .rust2024,
    });
    const left = try rust.names.build(a, .{
        .symbols = symbols,
        .file = "a.rs",
        .name = "left",
        .id = @fromBackingInt(1),
        .read = Input.read,
        .edition = .rust2024,
    });
    const right = try rust.names.build(a, .{
        .symbols = symbols,
        .file = "b.rs",
        .name = "right",
        .id = @fromBackingInt(2),
        .read = Input.read,
        .edition = .rust2024,
    });
    for ([_]*const rust.names.Crate{ &lib, &left, &right }) |c| try testing.expectEqual(0, c.faults().len);
    for ([_]struct { source: S, missing: bool = false, paths: []const S = &.{}, searched: bool = true }{
        .{ .source = "fn f(_:Only,_:HashMap,_:Ready){} mod m{pub type Ready()}" },
        .{ .source = "fn f(_:Shared){}", .paths = &.{ "left::Shared", "right::Shared" } },
        .{
            .source = "fn f(_:HashMap){} mod m{pub type HashMap()}",
            .paths = &.{ "crate::m::HashMap", "std::collections::HashMap" },
        },
        .{
            .source = "mod m{pub type HashMap()} fn f(_:HashMap){}",
            .paths = &.{ "crate::m::HashMap", "std::collections::HashMap" },
        },
        .{ .source = "fn f(_:HashMap){} type HashMap()", .searched = false },
        .{ .source = "fn f(_:Ready){} mod m{pub type Ready()}", .searched = false },
        .{ .source = "fn f(_:Secret){}", .missing = true },
        .{ .source = "fn f(_:Restricted){}", .missing = true },
        .{ .source = "fn f(_:Hidden){}", .missing = true },
        .{ .source = "fn f(_:Old){}", .missing = true },
        // Blaze has every unstable feature, with or without a line for it.
        .{ .source = "fn f(_:Future){}" },
        .{ .source = "#![feature(future)] fn f(_:Future){}" },
        .{ .source = "fn f(_:collections){}", .missing = true },
    }) |case| {
        errdefer debug.print("{s}\n", .{case.source});
        const root = try rust.names.build(a, .{
            .symbols = symbols,
            .file = "main.rs",
            .name = "sample",
            .id = @fromBackingInt(3),
            .read = Input.read,
            .source = case.source,
            .edition = .blaze2027,
            .libraries = &.{&lib},
            .deps = &.{ .{ .name = "right", .crate = &right }, .{ .name = "left", .crate = &left } },
        });
        try testing.expectEqual(@as(usize, @intFromBool(case.missing or case.paths.len != 0)), root.faults().len);
        try testing.expectEqual(case.searched, root.discovery.?.index != null);
        for (case.paths) |path| try testing.expect(mem.indexOf(u8, root.faults()[0].text, path) != null);
    }
}

test "rust.names the writer's edition and resolved crate decide which macros may run" {
    const t = testing;
    const Fake = @import("../names/proc.zig").Fake;
    const S = []const u8;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const symbols = try a.create(rust.names.Symbols);
    try symbols.init(a);
    defer symbols.deinit();
    const library =
        \\pub mod pre { pub mod rust_2015 {} pub mod rust_2018 {} pub mod rust_2021 {} pub mod rust_2024 {} }
        \\#[prelude_import] use crate::pre::rust_2024::*;
        \\#[macro_export] macro_rules! vec { () => { 1 } }
        \\#[macro_export] #[rustc_builtin_macro(concat)] macro_rules! concat { () => {} }
        \\#[macro_export] macro_rules! println { () => { $crate::vec!() } }
        \\#[macro_export] macro_rules! assert { () => { () } }
        \\#[macro_export] macro_rules! matches { () => { true } }
        \\#[macro_export] macro_rules! write { () => { () } }
        \\#[macro_export] macro_rules! repeat { ($x:expr) => { ($x, $x) } }
        \\#[macro_export] macro_rules! nested { () => {{ macro_rules! inner { () => { 1 } } inner!() }} }
        \\#[rustc_diagnostic_item="Copy"] #[lang="copy"] pub trait Copy {}
        \\#[rustc_builtin_macro(Copy)] pub macro Copy($t:item){}
    ;
    const dep = try rust.names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(0),
        .name = "dep",
        .file = "#[macro_export] macro_rules! vec { () => { 1 } } fn internal(){vec!();}",
        .read = Fake.read,
        .edition = .rust2024,
    });
    const proc = try rust.names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(1),
        .name = "m",
        .file = Fake.macros,
        .read = Fake.read,
        .edition = .rust2021,
        .proc_macro_target = true,
    });
    const lib = try rust.names.build(a, .{
        .symbols = symbols,
        .id = @fromBackingInt(2),
        .name = "std",
        .file = library,
        .read = Fake.read,
        .edition = .rust2024,
    });
    for ([_]*const rust.names.Crate{ &dep, &proc, &lib }) |c| try t.expectEqual(0, c.faults().len);

    const Case = struct { source: S, names: []const S = &.{}, target: bool = false, runs: usize = 0 };
    for ([_]Case{
        .{ .source = "fn f(){println!();vec!();assert!();matches!();write!();nested!();}" },
        .{ .source = "#[derive(std::Copy)] struct Value;" },
        .{ .source = "macro_rules! unused { () => {} }", .names = &.{"unused"} },
        .{ .source = "macro_rules! vec { () => { 1 } } fn f(){vec!();}", .names = &.{ "vec", "vec" } },
        .{ .source = "#![feature(decl_macro)] pub macro idle() {}", .names = &.{"idle"} },
        .{ .source = "#[macro_use] mod x {}", .names = &.{"macro_use"} },
        .{ .source = "#[macro_export] macro_rules! out { () => {} }", .names = &.{ "macro_export", "out" } },
        .{ .source = "#[cfg(test)] fn f(){ macro_rules! local { () => {} } }", .names = &.{"local"} },
        // The expression inside the call in a REPL cell.
        .{
            .source = "fn show(x:u8){} fn main(){show({ macro_rules! twice { ($e:expr) => { ($e, $e) } } twice!(4u8).0 })}",
            .names = &.{ "twice", "twice" },
        },
        .{ .source = "extern crate dep; fn f(){dep::vec!();}", .names = &.{"vec"} },
        .{ .source = "extern crate dep; use dep::vec as println; fn f(){println!();}", .names = &.{"println"} },
        .{ .source = "extern crate dep; fn f(){repeat!(dep::vec!());}", .names = &.{"vec"} },
        .{ .source = "extern crate dep; fn f(){concat!(dep::vec!());}", .names = &.{"vec"} },
        .{ .source = "extern crate m; m::build!{struct A;}", .names = &.{"build"}, .runs = 1 },
        .{ .source = "extern crate m; #[m::wrap] struct A;", .names = &.{"wrap"}, .runs = 1 },
        .{ .source = "extern crate m; use m::wrap as go; #[go] struct A;", .names = &.{"go"}, .runs = 1 },
        .{ .source = "extern crate m; #[derive(m::Show)] struct A;", .names = &.{"Show"}, .runs = 1 },
        .{ .source = "#[proc_macro] pub fn make() {}", .names = &.{"make"} },
        .{ .source = "pub struct Target;", .target = true },
    }) |case| {
        for ([_]Edition{ .rust2015, .rust2018, .rust2021, .rust2024, .blaze, .blaze2027 }) |edition| {
            var fake: Fake = .{ .a = a };
            const source = try @import("../syntax/spelled.zig").spelled(a, edition, case.source);
            const c = try rust.names.build(a, .{
                .symbols = symbols,
                .id = @fromBackingInt(3),
                .name = "client",
                .file = source,
                .read = Fake.read,
                .edition = edition,
                .proc_macro_target = case.target,
                .libraries = &.{&lib},
                .deps = &.{ .{ .name = "m", .crate = &proc }, .{ .name = "dep", .crate = &dep } },
                .cfg = .{ .flags = &.{"test"} },
                .expander = .{ .context = &fake, .run = Fake.run },
            });
            errdefer debug.print("{t} {s}\n", .{ edition, case.source });
            errdefer for (c.faults()) |f| debug.print("{t} {s}\n", .{ f.code, f.text });
            const restricted = edition == .blaze2027;
            try t.expectEqual(if (restricted) 0 else case.runs, fake.inputs.items.len);
            try t.expectEqual(
                if (restricted) case.names.len + @as(usize, @intFromBool(case.target)) else 0,
                c.faults().len,
            );
            for (c.faults()) |f| {
                try t.expectEqual(.compile_error, f.code);
                try t.expect(mem.find(u8, f.text, "user macros") != null);
                if (case.target) continue;
                const spot = try c.find(f.place, @backingInt(f.token)) orelse return error.MissingLocation;
                const word = source[spot.offset..][0..spot.len];
                for (case.names) |name| {
                    if (mem.eql(u8, name, word)) break;
                } else return error.WrongMacroName;
            }
        }
    }
}

test "rust.names blaze-2027 refuses the same macros from startup, simulation and other dependencies" {
    const t = testing;
    const Fake = @import("../names/proc.zig").Fake;
    const S = []const u8;
    const names = [_]S{
        "main",                  "test",                  "path", "var",
        "__bstd_test_assert_eq", "__bstd_test_assert_ne", "id",   "newtype",
        "format_in",             "extra",
    };
    for ([_]S{ "blaze_entry", "blaze_sim_test", "other" }) |provider| {
        var arena = heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const symbols = try a.create(rust.names.Symbols);
        try symbols.init(a);
        defer symbols.deinit();
        var definitions: ArrayList(u8) = .empty;
        try definitions.appendSlice(a, "#![feature(macro_attr)]\n");
        for (names) |name| {
            try definitions.print(
                a,
                "#[macro_export] macro_rules! {s} {{ attr() ($i:item) => {{$i}}; () => {{}}; }}\n",
                .{name},
            );
        }
        const dep = try rust.names.build(a, .{
            .symbols = symbols,
            .id = @fromBackingInt(0),
            .name = provider,
            .file = definitions.items,
            .read = Fake.read,
            .edition = .rust2024,
        });
        try t.expectEqual(0, dep.faults().len);
        for (names) |name| {
            if (mem.eql(u8, provider, "blaze_entry") and mem.eql(u8, name, "test")) continue;
            if (mem.eql(u8, provider, "blaze_sim_test") and mem.eql(u8, name, "main")) continue;
            var call: ArrayList(u8) = .empty;
            if (mem.eql(u8, name, "main") or mem.eql(u8, name, "test")) {
                try call.print(a, "#![feature(macro_attr)] #[{s}::{s}] fn f() {{}}", .{ provider, name });
            } else {
                try call.print(a, "{s}::{s}!();", .{ provider, name });
            }
            for ([_]Edition{ .rust2024, .blaze2027 }) |edition| {
                errdefer debug.print("{t} {s}\n", .{ edition, call.items });
                const c = try rust.names.build(a, .{
                    .symbols = symbols,
                    .id = @fromBackingInt(1),
                    .name = "client",
                    .file = call.items,
                    .read = Fake.read,
                    .edition = edition,
                    .deps = &.{.{ .name = provider, .crate = &dep }},
                });
                if (edition == .rust2024) {
                    try t.expectEqual(0, c.faults().len);
                    continue;
                }
                try t.expectEqual(1, c.faults().len);
                const f = c.faults()[0];
                try t.expectEqual(.compile_error, f.code);
                try t.expect(mem.find(u8, f.text, "user macros") != null);
                const spot = try c.find(f.place, @backingInt(f.token)) orelse return error.MissingLocation;
                try t.expectEqualStrings(name, call.items[spot.offset..][0..spot.len]);
            }
        }
    }
}

test "rust.flow Blaze calls a Rust async function or method for its output" {
    const library =
        \\#[lang="sized"] pub trait Sized {}
        \\#[lang="copy"] pub trait Copy {}
        \\#[lang="drop"] pub trait Drop {}
        \\#[lang="future_trait"] pub trait Future { #[lang="future_output"] type Output; }
        \\#[lang="wait_future"] pub fn drive<F:Future<Output=T>,T>(f:F)->T { loop {} }
        \\pub async fn number()->u32 { 41 }
        \\pub struct Source;
        \\impl Source { pub async fn read(&self)->u32 { 42 } }
    ;
    for ([_][]const u8{ "fn f()->u32 { dep::number() }", "fn f()->u32 { dep::Source.read() }" }) |source| {
        const result = try told(run(.flow, .{ .edition = .blaze2027, .dep = library }, source));
        try testing.expect(result.accepted);
    }
}

test "rust.calls labels must name the corresponding parameter" {
    var cases: Table = .{
        .in = .{ .edition = .blaze2027 },
        .after = "fn take(value: u8, r#for: u8) {} #[lang=\"sized\"] trait Sized {}",
    };
    cases.row("fn f(){take(1, for: 2)}", null);
    cases.row("fn f(){take(1, value: 2)}", error.DuplicateRecordField);
    cases.row("fn f(){take(1, unknown: 2)}", error.UnknownParameter);
    try cases.end();
}

test "rust.contracts a sampled scalar bound keeps the guard and exports no caller fact" {
    _ = try told(run(.body, .{ .edition = .blaze2027, .sampled_bound = true },
        \\#[blaze::ensures(|out| *out < 2)]
        \\fn f(x: u32) -> u32 { let y = x & 255; (y * y) & 3 }
    ));
}

test "rust.contracts search respects requirements and distinguishes a sample from a proof" {
    // The proof of the subscripts does not run in an edition of Rust, which says nothing for a condition.
    _ = try told(run(
        .body,
        .{ .edition = .rust2024, .expected_failure = "f(5)" },
        "#[blaze::ensures(|out| *out != 5)] pub fn f(x: u64) -> u64 { x }",
    ));
    _ = try told(run(.body, .{ .edition = .blaze2027, .expected_failure = "f(42)" },
        \\#[blaze::requires(x > 41)]
        \\#[blaze::ensures(|out| *out < 42)]
        \\fn f(x: u32) -> u32 { x }
    ));
    _ = try told(run(.body, .{ .edition = .blaze2027, .expected_failure = "" },
        \\#[blaze::ensures(|out| *out != 1000000 || x == 1000000)]
        \\fn f(x: u32) -> u32 { x }
    ));
}

test "rust.contracts a condition after the signature is searched as the attribute is" {
    for ([_]struct { []const u8, []const u8 }{
        .{ "fn f(x: u32) -> u32 requires x > 41 ensures result < 42 { x }", "f(42)" },
        .{ "fn f(x: u8) -> u8 ensures result < 9 { if x == 7 { return 9 } 1 }", "f(7)" },
        // Of a function that can fail, a condition judges the value and not the error.
        .{ "fn f(x: u8) -> u8 ! u8 ensures result != 7 { if x == 3 { fail 7 } if x > 200 { return 1 } x }", "f(7)" },
        .{ "fn f(x: u8) -> u8 ! u8 ensures result != 3 { if x == 3 { fail 3 } x }", "" },
        .{ "fn f(x: u8) -> u8 ensures result == before(x) { if x == 7 { return 0 } x }", "f(7)" },
        .{ "fn f(x: u32) -> u32 ensures result == before(x & 3) { x & 3 }", "" },
    }) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        _ = try told(run(
            .body,
            .{ .edition = .blaze2027, .expected_failure = case[1] },
            try mem.concat(
                heap.page_allocator,
                u8,
                &.{
                    case[0],
                    " type Outcome<T, E> { #[lang=\"Ok\"] Good(T) | #[lang=\"Err\"] Bad(E) } #[lang=\"sized\"] trait Sized {}",
                },
            ),
        ));
    }
}

test "rust.contracts a claim over a slice is tried on small slices" {
    const slices =
        \\pub mod pre { pub mod rust_2024 { pub use crate::Iterator; } } #[prelude_import] use crate::pre::rust_2024::*;
        \\#[lang="sized"] pub trait Sized {} #[lang="copy"] pub trait Copy {} impl Copy for u8 {} impl Copy for i32 {} impl Copy for usize {} impl Copy for bool {} impl<T> Copy for &T {}
        \\impl<T> [T] { #[lang="slice_len_fn"] pub fn len(&self) -> usize { 0 } }
        \\pub enum Option<T> { #[lang="None"] None, #[lang="Some"] Some(T) }
        \\#[lang="iterator"] pub trait Iterator { type Item; #[lang="next"] fn next(&mut self) -> Option<Self::Item>; }
        \\pub trait IntoIterator { type Item; type IntoIter: Iterator<Item = Self::Item>; #[lang="into_iter"] fn into_iter(self) -> Self::IntoIter; }
        \\impl<I: Iterator> IntoIterator for I { type Item = I::Item; type IntoIter = I; fn into_iter(self) -> I { self } }
        \\#[lang="Range"] pub struct Range<T> { pub start: T, pub end: T } impl Iterator for Range<usize> { type Item = usize; fn next(&mut self) -> Option<usize> { Option::None } }
        \\pub struct Iter<'a, T>(&'a [T]); impl<'a, T> Iterator for Iter<'a, T> { type Item = &'a T; fn next(&mut self) -> Option<&'a T> { Option::None } }
        \\impl<'a, T> IntoIterator for &'a [T] { type Item = &'a T; type IntoIter = Iter<'a, T>; fn into_iter(self) -> Iter<'a, T> { Iter(self) } }
    ;
    const search =
        " { let mut lo = 0; let mut hi = xs.len(); while lo < hi { let mid = lo + (hi - lo) / 2; if xs[mid] < x { lo = mid + 1; } else { hi = mid; } } lo }";
    for ([_]struct { []const u8, []const u8 }{
        // The place may be behind the last element, which the empty slice shows first.
        .{ "fn find(xs: [u8], x: u8) -> usize ensures result < xs.len()" ++ search, "find([], 0)" },
        .{
            "fn find(xs: [u8], x: u8) -> usize requires xs.len() > 0 ensures result < xs.len()" ++ search,
            "find([0], 1)",
        },
        .{
            "fn find(xs: &[u8], x: u8) -> usize requires xs.len() > 1 ensures result < 2" ++ search,
            "find(&[0, 0], 1)",
        },
        .{ "fn find(xs: [u8], x: u8) -> usize ensures result <= xs.len()" ++ search, "" },
        // Loops over a range and over the elements, `break`, `continue`, an early `return` and a cast.
        .{
            "fn last(xs: [i32]) -> i32 ensures result != 0 || xs.len() == 0 { let mut y = 0; for i in 0..xs.len() { y = xs[i]; } y }",
            "last([0])",
        },
        .{
            "fn at(xs: [u8], x: u8) -> usize ensures result < xs.len() { for i in 0..xs.len() { if xs[i] == x { return i } } xs.len() }",
            "at([], 0)",
        },
        .{
            "fn count(xs: [bool]) -> u8 ensures result < 2 { let mut n = 0; for x in xs { if !*x { continue } n += 1; } n }",
            "count([true, true])",
        },
        .{
            "fn first(xs: [u8]) -> usize ensures result != 1 { let mut i = 0; loop { if i == xs.len() { break } if xs[i] > 200 { break } i += 1; } i }",
            "first([0])",
        },
        .{ "fn low(xs: [i32]) -> u8 requires xs.len() == 1 ensures result != 255 { xs[0] as u8 }", "low([-1])" },
        // A value that changes is not what it was on entry.
        .{ "fn down(move mut x: u8) -> u8 ensures result == before(x) { if x > 3 { x -= 1; } x }", "down(4)" },
    }) |case| {
        errdefer debug.print("{s}\n", .{case[0]});
        _ = try told(run(
            .body,
            .{ .edition = .blaze2027, .library = true, .standard = true, .dep = slices, .expected_failure = case[1] },
            case[0],
        ));
    }
}

test "rust.contracts reflect the fields of a user record" {
    _ = try told(run(.body, .{ .edition = .blaze2027, .expected_failure = "same(Pair { left: true, right: false })" },
        \\#[blaze::ensures(|out| *out)]
        \\fn same(pair: Pair) -> bool { pair.left == pair.right }
        \\type Pair(pub left: bool, pub right: bool)
    ));
    // A record that its function may change is not a value to try.
    _ = try told(run(.body, .{ .edition = .blaze2027, .expected_failure = "" },
        \\#[blaze::ensures(|out| *out)]
        \\fn same(mut pair: Pair) -> bool { pair.left == pair.right }
        \\type Pair(pub left: bool, pub right: bool)
    ));
}

test "rust.contracts search can interpret a user predicate" {
    _ = try told(run(.body, .{ .edition = .blaze2027, .expected_failure = "identity(7)" },
        \\#[blaze::ensures(|out| allowed(*out))]
        \\fn identity(x: u8) -> u8 { x }
        \\fn allowed(n: u8) -> bool { n != 7 }
    ));
}

test "rust.laws shrink a false Boolean function" {
    _ = try told(run(.body, .{ .edition = .blaze2027, .expected_failure = "identity(7)" },
        \\#[blaze::law]
        \\fn identity(x: u8) -> bool { x != 7 }
    ));
}

test "rust.laws prove regrouping through user functions on large domains" {
    _ = try told(run(.body, .{ .edition = .blaze2027, .proven_law = true },
        \\#[blaze::law]
        \\fn order(a: u64, b: u64, c: u64) -> bool { merge(a, merge(b, c)) == merge(merge(c, a), b) }
        \\fn merge(x: u64, y: u64) -> u64 { x | y }
    ));
    _ = try told(run(.body, .{ .edition = .blaze2027, .proven_law = true },
        \\#[blaze::law]
        \\fn order(a: i32, b: i32, c: i32) -> bool { pick(a, pick(b, c)) == pick(pick(c, a), b) }
        \\fn pick(x: i32, y: i32) -> i32 { if x < y { x } else { y } }
    ));
}

test "rust.laws check a default trait predicate against the selected implementation" {
    _ = try told(run(.body, .{ .edition = .blaze2027, .trait_failure = "accepts(7)" },
        \\trait Check: Sized {
        \\    fn valid(x: Self) -> bool;
        \\    #[blaze::law]
        \\    fn accepts(x: Self) -> bool { Self::valid(x) }
        \\}
        \\impl Check for u8 { fn valid(x: Self) -> bool { x != 7 } }
        \\#[lang="sized"] trait Sized {}
    ));
}

test "rust.body array literals coerce heterogeneous references across deref" {
    const defs =
        \\ #[lang="sized"] trait Sized {}
        \\ #[lang="unsize"] trait Unsize<T: ?Sized> {}
        \\ #[lang="coerce_unsized"] trait CoerceUnsized<T> {}
        \\ impl<'a, 'b: 'a, T: ?Sized + Unsize<U>, U: ?Sized> CoerceUnsized<&'a U> for &'b T {}
        \\ #[lang="deref"] trait Deref { #[lang="deref_target"] type Target: ?Sized; fn deref(&self) -> &Self::Target; }
        \\ #[lang="deref_mut"] trait DerefMut: Deref { fn deref_mut(&mut self) -> &mut Self::Target; }
        \\ struct Text;
        \\ impl Deref for Text { type Target = str; fn deref(&self) -> &str { loop {} } }
        \\ struct Buf;
        \\ impl Deref for Buf { type Target = [u8]; fn deref(&self) -> &[u8] { loop {} } }
        \\ struct MyBox<T>(T);
        \\ impl<T> Deref for MyBox<T> { type Target = T; fn deref(&self) -> &T { &self.0 } }
        \\ struct MutBox<T>(T);
        \\ impl<T> Deref for MutBox<T> { type Target = T; fn deref(&self) -> &T { &self.0 } }
        \\ impl<T> DerefMut for MutBox<T> { fn deref_mut(&mut self) -> &mut T { &mut self.0 } }
        \\ struct A(B); struct B(C); struct C;
        \\ impl Deref for A { type Target = B; fn deref(&self) -> &B { &self.0 } }
        \\ impl Deref for B { type Target = C; fn deref(&self) -> &C { &self.0 } }
        \\ fn take_slice(_: &[&str]) {}
        \\ fn take_array(_: &[&str; 2]) {}
        \\ fn take_bytes(_: &[&[u8]]) {}
        \\ fn take_generic<T>(_: &[T]) {}
        \\ fn take_array_generic<T>(_: [T; 2]) {}
        \\ fn take_nested(_: &[&[&str]]) {}
        \\ fn take_c(_: &[&C]) {}
        \\ fn take_ref_unsized<T: ?Sized>(_: &[&T]) {}
        \\ fn take_pair<T>(_: &[T], _: T) {}
        \\ fn take_const_arr<T, const N: usize>(_: &[T; N]) {}
        \\ fn take_tuple<T>(_: (T, T)) {}
        \\ fn fn_a() {}
        \\ fn fn_b() {}
    ;
    var table: Table = .{ .after = defs };
    table.row("fn f(s: Text) { take_slice(&[&s, \"lit\"]); take_slice(&[\"lit\", &s]); }", null);
    table.row("fn f(s: Text) { take_array(&[&s, \"lit\"]); take_array(&[\"lit\", &s]); }", null);
    table.row("fn f(s: Text) { let _: &[&str] = &[&s, \"lit\"]; let _: [&str; 2] = [&s, \"lit\"]; }", null);
    table.row("fn f(v: Buf, b: &[u8]) { take_bytes(&[&v, b]); take_bytes(&[&v, &[1u8, 2u8]]); }", null);
    table.row("fn f(s: Text) { take_nested(&[&[&s, \"lit\"]]); take_nested(&[&[\"lit\", &s]]); }", null);
    table.row("fn f(a: A, b: B, c: C) { take_c(&[&a, &b, &c]); }", null);
    table.row("fn f(s: Text) { take_generic(&[&s, \"lit\"]); take_generic(&[\"lit\", &s]); }", null);
    table.row("fn f(s: Text) { take_array_generic([&s, \"lit\"]); take_const_arr(&[&s, \"lit\"]); }", null);
    table.row("fn f(s: Text) { take_tuple(([\"a\"], [&s])); }", null);
    table.row("fn f(s: Text) { let _: &[_] = &[&s, \"lit\"]; let _: [_; 2] = [&s, \"lit\"]; }", null);
    table.row("fn f(v: Buf, b: &[u8]) { take_generic(&[&v, b]); }", null);
    table.row("fn f(s1: Text, s2: Text) { let xs = [&s1, &s2, \"lit\"]; let _: [&str; 3] = xs; }", null);
    table.row("fn f(s: Text) { let rs = &s; let xs = [&rs, \"lit\"]; let _: [&str; 2] = xs; }", null);
    table.row("fn f(s: Text) { take_generic(&[&[&s, \"lit\"]]); take_generic(&[&[\"lit\", &s]]); }", null);
    table.row("fn f<S: Deref<Target = str>>(s: S) { take_generic(&[&s, \"lit\"]); }", null);
    table.row("fn f(mut s: Text) { take_slice(&[&mut s, \"lit\"]); take_generic(&[&mut s, \"lit\"]); }", null);
    table.row("fn f(mut b: MutBox<i32>, mut x: i32) { take_generic(&[&mut b, &mut x]); }", null);
    table.row("fn f(mut b: MyBox<i32>, x: i32) { let xs = [&mut b, &x]; let _: [&i32; 2] = xs; }", null);
    table.row("fn f(b: MyBox<i32>, x: i32) { take_generic(&[&b, &x]); }", null);
    table.row("fn f() { take_generic(&[fn_a, fn_b]); }", null);
    table.row("fn f(a: &[u8; 2], b: &[u8]) { take_generic(&[a, b]); }", null);
    table.row("fn f(mut x: i32, y: i32) { take_generic(&[&mut x, &y]); }", null);
    table.row("fn f() { take_pair(&[return], 1i32); let xs = [return]; let _: [i32; 1] = xs; }", null);
    table.row("fn f() { take_generic(&[return]); }", null);
    table.row("fn f(s: Text) { take_ref_unsized(&[\"lit\", &s]); }", null);
    table.row("fn f(s: Text) { take_ref_unsized(&[&s, \"lit\"]); }", typed.Code.mismatched_types);
    table.row("fn f() { let _ = [&1i32, \"lit\"]; }", typed.Code.mismatched_types);
    table.row("fn f(mut s: Text, mut n: i32) { let _ = [&mut s, &mut n]; }", typed.Code.mismatched_types);
    table.row("fn f(b: MyBox<i32>, mut x: i32) { let _ = [&b, &mut x]; }", typed.Code.mismatched_types);
    table.row("fn f(mut b: MyBox<i32>, mut x: i32) { let _ = [&mut b, &mut x]; }", typed.Code.unsatisfied_bound);
    table.row("fn f(a: A, b: B, c: C) { let _ = [&a, &b, &c]; }", typed.Code.mismatched_types);
    table.row("fn f(s: Text) { take_pair(&[&s], \"x\"); }", typed.Code.mismatched_types);
    try table.end();
}

test "rust.body array deref join handles projections, numeric literals and move semantics" {
    const defs =
        \\ #[lang="sized"] trait Sized {}
        \\ #[lang="unsize"] trait Unsize<T: ?Sized> {}
        \\ #[lang="coerce_unsized"] trait CoerceUnsized<T> {}
        \\ impl<'a, 'b: 'a, T: ?Sized + Unsize<U>, U: ?Sized> CoerceUnsized<&'a U> for &'b T {}
        \\ #[lang="deref"] trait Deref { #[lang="deref_target"] type Target: ?Sized; fn deref(&self) -> &Self::Target; }
        \\ struct Text;
        \\ impl Deref for Text { type Target = str; fn deref(&self) -> &str { loop {} } }
        \\ struct Buf;
        \\ impl Deref for Buf { type Target = [u8]; fn deref(&self) -> &[u8] { loop {} } }
        \\ struct MyBox<T>(T);
        \\ impl<T> Deref for MyBox<T> { type Target = T; fn deref(&self) -> &T { &self.0 } }
        \\ enum Opt<T> { None, Some(T) }
        \\ trait HasSlice<'a> { type Out; }
        \\ impl<'a> HasSlice<'a> for u8 { type Out = &'a [&'a str]; }
        \\ fn take_proj<'a, X: HasSlice<'a>>(_: X, _: X::Out) {}
        \\ trait HasElem<'a> { type Elem; }
        \\ impl<'a> HasElem<'a> for u8 { type Elem = &'a [u8]; }
        \\ fn take_elem_proj<'a, X: HasElem<'a>>(_: X, _: &[X::Elem]) {}
        \\ trait HasByteSlice<'a> { type Out; }
        \\ impl<'a> HasByteSlice<'a> for u8 { type Out = &'a [&'a [u8]]; }
        \\ fn take_generic<T>(_: &[T]) {}
    ;
    var table: Table = .{ .after = defs };
    table.row("fn f(b: MyBox<u8>) { let xs = [&b, &2]; let _: [&u8; 2] = xs; take_generic(&[&b, &2]); }", null);
    table.row("fn f(b: MyBox<u8>) { let xs = [&2, &b]; let _: [&u8; 2] = xs; }", null);
    table.row("fn f(x: u8) { let b = MyBox(1); let xs = [&b, &x]; let _: [&u8; 2] = xs; }", null);
    table.row("fn f(b: MyBox<f32>) { let xs = [&b, &2.0]; let _: [&f32; 2] = xs; }", null);
    table.row("fn f(b: MyBox<u8>) { let _ = [&b, &2.0]; }", typed.Code.mismatched_types);
    table.row("fn f(s: Text, p: &<Text as Deref>::Target) { let xs = [&s, p]; let _: [&str; 2] = xs; }", null);
    table.row("fn f(p: &<Buf as Deref>::Target) { let xs = [&[1u8, 2], p]; let _: [&[u8]; 2] = xs; }", null);
    table.row("fn f(s: Text) { take_proj(0u8, &[&s, \"lit\"]); }", null);
    table.row("fn f(v: Buf) { take_elem_proj(0u8, &[&v, &[1u8, 2u8]]); }", null);
    table.row("fn f(v: Buf) { let _: Opt<<u8 as HasByteSlice<'_>>::Out> = Opt::Some(&[&v, &[1u8, 2u8]]); }", null);
    table.row("fn f(s: Text) { let _: Opt<&[&str]> = Opt::Some(&[&s, \"lit\"]); }", null);
    try table.end();
    const move_defs =
        \\ #[lang="sized"] trait Sized {}
        \\ #[lang="copy"] trait Copy {}
        \\ #[lang="drop"] trait Drop {}
        \\ fn take_gen<T>(_: [T; 1]) {}
        \\ fn take_con(_: [&mut i32; 1]) {}
    ;
    try testing.expect(!try accepts("fn f() { let mut v = 0; let x = &mut v; take_gen([x]); *x = 1; }" ++ move_defs));
    try testing.expect(!try accepts("fn f() { let mut v = 0; let x = &mut v; let _a = [x]; *x = 1; }" ++ move_defs));
    try testing.expect(try accepts("fn f() { let mut v = 0; let x = &mut v; take_con([x]); *x = 1; }" ++ move_defs));
    try testing.expect(try accepts("fn f() { let mut v = 0; let x = &mut v; let y = 1; let _a = [x, &y]; *x = 1; }" ++
        move_defs));
}
