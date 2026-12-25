//! Every rung over the pinned library and the most downloaded crates, saved as a ledger.
//! Times are summed worker durations. File coverage uses the source buffers loaded by names.
//! A partial score runs what an earlier ledger has against a crate, and a tenth of the rest in turn.
//! What it skips keeps its old rows under an age: it counts as neither ok nor lost.
const std = @import("std");
const builtin = @import("builtin");
const ledger = @import("ledger.zig");
const Rung = @import("mod.zig").Rung;
const names = @import("names.zig");
const united = @import("together.zig");
const carry_mod = @import("carry.zig");
const parts = @import("parts.zig");
const system = @import("system.zig");
const now = @import("../accel/platform.zig").now;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const ArrayList = std.ArrayList;
const EnumArray = std.EnumArray;
const EnumSet = std.EnumSet;
const StringArrayHashMapUnmanaged = std.StringArrayHashMapUnmanaged;
const StringHashMapUnmanaged = std.StringHashMapUnmanaged;
const fmt = std.fmt;
const fs = std.fs;
const heap = std.heap;
const mem = std.mem;
const rungs = [_]Rung{ .graph, .lex, .syntax, .names, .items, .bodies, .flow, .code };
const units = EnumArray(Rung, S).init(.{
    .graph = "roots",
    .lex = "files",
    .syntax = "files",
    .names = "paths",
    .items = "defs",
    .bodies = "bodies",
    .flow = "bodies",
    .code = "instances",
    .run = "programs",
    .reject = "errors",
    .tests = "tests",
});

const Blocker = struct {
    rung: Rung,
    mark: ledger.Mark,
    text: S,
    hits: usize = 0,
    sole: usize = 0,

    fn less(_: void, l: Blocker, r: Blocker) bool {
        if (l.sole != r.sole) return l.sole > r.sole;
        if (l.hits != r.hits) return l.hits > r.hits;
        if (l.rung != r.rung) return @backingInt(l.rung) < @backingInt(r.rung);
        return mem.lessThan(u8, l.text, r.text);
    }
};

pub const Report = struct {
    a: A,
    table: ledger.Table = .initFill(.empty),

    fn summarize(report: *Report, w: *Io.Writer, previous: ?*const ledger.Table) !void {
        try w.writeAll(
            "Every crate counted here compiles with rustc, so each `wrong` is a bug of ours. blocked: something before it failed.\n",
        );
        try w.print("{s:<8}{s:<10}{s:<8}{s:>9}{s:>8}{s:>8}{s:>9}{s:>10}{s:>9}{s:>11}{s:>9}  clean roots before\n", .{
            "rung",  "units",     "group",   "ok", "gap", "wrong", "blocked", "total",
            "clean", "worker ms", "G instr",
        });
        var blockers: StringArrayHashMapUnmanaged(Blocker) = .empty;
        for (rungs) |rung| {
            for (std.enums.values(ledger.Group)) |group| {
                const roots = report.table.getPtr(group);
                const measured = for (roots.values()) |*root| {
                    if (root.age == 0 and !root.class.apart() and root.cells.getPtrConst(rung).measured) break true;
                } else false;
                if (!measured) continue;
                var sum: ledger.Cell = .{};
                var marks: EnumArray(ledger.Mark, u64) = .initFill(0);
                var ok: u64 = 0;
                var clean: usize = 0;
                var clean_before: usize = 0;
                var scored: usize = 0;
                for (roots.keys(), roots.values()) |name, *root| {
                    if (root.age != 0 or root.class.apart()) continue;
                    scored += 1;
                    const cell = root.cells.get(rung);
                    sum.total += cell.total;
                    sum.done += cell.done;
                    sum.ns += cell.ns;
                    sum.instructions += cell.instructions;
                    ok += root.rows.ok.getPtrConst(rung).items.len;
                    clean += @intFromBool(root.clean(rung));
                    if (previous) |old| {
                        if (old.getPtrConst(group).getPtr(name)) |before| {
                            clean_before += @intFromBool(before.clean(rung));
                        }
                    }
                    var reasons: StringArrayHashMapUnmanaged(ledger.Mark) = .empty;
                    for (root.rows.bad.items) |row| {
                        if (row.rung == rung) {
                            marks.getPtr(row.mark).* += row.n;
                            if (row.mark != .blocked) try reasons.put(report.a, row.reason, row.mark);
                        }
                    }
                    for (reasons.keys(), reasons.values()) |reason, mark| {
                        const e = try blockers.getOrPut(
                            report.a,
                            try fmt.allocPrint(report.a, "{t} {s}", .{ rung, reason }),
                        );
                        if (!e.found_existing) e.value_ptr.* = .{ .rung = rung, .text = reason, .mark = mark };
                        e.value_ptr.hits += 1;
                        e.value_ptr.sole += @intFromBool(reasons.count() == 1);
                    }
                }
                // An item can be answered and still break a rule, so its rows decide, not the answers.
                const good = switch (rung) {
                    .items, .bodies, .flow => ok,
                    .lex, .syntax, .graph, .names, .code, .run, .reject, .tests => sum.done,
                };
                const known = good + marks.get(.gap) + marks.get(.wrong);
                const blocked = switch (rung) {
                    .items, .bodies, .flow, .code => sum.total -| known,
                    .lex, .syntax, .graph, .names, .run, .reject, .tests => marks.get(.blocked),
                };
                try w.print("{t:<8}{s:<10}{t:<8}{d:>9}{d:>8}{d:>8}{d:>9}{d:>10}{d:>5}/{d:<3}{d:>11}", .{
                    rung,    units.get(rung),             group,
                    good,    marks.get(.gap),             marks.get(.wrong),
                    blocked, sum.total,                   clean,
                    scored,  sum.ns / std.time.ns_per_ms,
                });
                if (sum.instructions != 0) {
                    try w.print("{d:>9.1}  ", .{@as(f64, @floatFromInt(sum.instructions)) / 1e9});
                } else {
                    try w.print("{s:>9}  ", .{"-"});
                }
                if (previous != null) try w.print("{d}\n", .{clean_before}) else try w.writeAll("-\n");
            }
        }
        mem.sortUnstable(Blocker, blockers.values(), {}, Blocker.less);
        try w.writeAll("Top blockers by roots unlocked on that rung (sole / affected)\n");
        for (blockers.values()[0..@min(5, blockers.count())]) |b| {
            try w.print("  {d}/{d} {t} {t} ", .{ b.sole, b.hits, b.mark, b.rung });
            for (b.text[0..@min(100, b.text.len)]) |ch| try w.writeByte(if (ch < 32 or ch == 127) '?' else ch);
            try w.writeByte('\n');
        }
    }
};

/// The goal: crates with nothing against them, and nothing against a crate that they need.
fn whole(a: A, w: *Io.Writer, table: *const ledger.Table, stage: Stage) !void {
    const roots = table.getPtrConst(.corpus);
    var scored: usize = 0;
    var clean: EnumArray(Rung, usize) = .initFill(0);
    var all: usize = 0;
    var without: usize = 0;
    var unharmed: usize = 0;
    var away: usize = 0;
    var classes: EnumArray(ledger.Class, usize) = .initFill(0);
    // By the crate that they wait for, with nothing else against them.
    var waiting: StringArrayHashMapUnmanaged(usize) = .empty;
    var waits: usize = 0;
    var old: usize = 0;
    var unscored: usize = 0;
    for (roots.values()) |*root| {
        if (!root.class.apart() and passedAlone(root, stage) and !passed(root, stage)) {
            const first = for (rungs) |rung| {
                if (names.covers(stage, rung) and root.waits.get(rung).len != 0) break root.waits.get(rung);
            } else unreachable;
            (try waiting.getOrPutValue(a, first, 0)).value_ptr.* += 1;
            if (root.age == 0) waits += 1 else old += 1;
        }
        if (root.age != 0) continue;
        scored += 1;
        classes.getPtr(root.class).* += 1;
        if (root.class.apart()) continue;
        away += @intFromBool(root.system.len != 0);
        if (root.without.len != 0) {
            without += 1;
            unharmed += @intFromBool(passed(root, stage));
            continue;
        }
        for (rungs) |rung| clean.getPtr(rung).* += @intFromBool(root.clean(rung));
        if (!passed(root, stage)) continue;
        all += 1;
        var needed: ledger.Needed = .{ .table = table, .root = root };
        while (needed.next()) |_| {}
        unscored += @intFromBool(needed.unscored != 0);
    }
    try w.print("whole crates of {d} scored:", .{scored});
    for (rungs) |rung| if (names.covers(stage, rung)) try w.print(" {t} {d}", .{ rung, clean.get(rung) });
    try w.print(", on all of these {d}", .{all});
    if (without != 0) {
        try w.print(
            "; apart from those, {d} without a system library of this machine, {d} of them with nothing else against them",
            .{ without, unharmed },
        );
    }
    if (away != 0) try w.print("; {d} of the scored for another system that they are for", .{away});
    for ([_]ledger.Class{ .source, .system, .toolchain, .other_features, .script_features }, [_]S{
        "refused by its source",
        "for a system we do not have",
        "for the library of another nightly",
        "needs other features",
        "with a build script that refuses its defaults here",
    }) |class, text| {
        const n = classes.get(class);
        if (n == 0) continue;
        try w.print("; {d} {s} ({s}):", .{
            n,
            text,
            if (class.apart())
                "not in the counts"
            else if (class == .script_features)
                "scored with other features"
            else
                "scored with those of docs.rs",
        });
        for (roots.keys(), roots.values()) |name, *root| {
            if (root.age == 0 and root.class == class) try w.print(" {s}", .{name});
        }
    }
    if (scored != roots.count()) try w.print("; {d} more were whole when last scored", .{roots.count() - scored - old});
    if (unscored != 0) {
        try w.print(
            "; {d} of the whole ones need crates that are not in this score, so of those only what they use is known",
            .{unscored},
        );
    }
    if (waiting.count() != 0) {
        try w.print("; blocked: {d} with nothing against them but a crate that they need:", .{waits + old});
        const Sort = struct {
            of: []const usize,

            pub fn lessThan(s: @This(), x: usize, y: usize) bool {
                return s.of[x] > s.of[y];
            }
        };
        waiting.sort(Sort{ .of = waiting.values() });
        for (waiting.keys(), waiting.values(), 0..) |name, n, i| {
            if (i == 10) {
                try w.print(" and {d} more crates", .{waiting.count() - i});
                break;
            }
            try w.print("{s} {d} wait for {s}", .{ if (i == 0) "" else ",", n, name });
        }
    }
    try w.writeByte('\n');
    const library = table.getPtrConst(.sysroot);
    if (library.count() == 0) return;
    var good: usize = 0;
    for (library.values()) |*root| good += @intFromBool(root.without.len == 0 and passed(root, stage));
    try w.print("whole crates of the library: {d} of {d}", .{ good, library.count() });
    if (good != library.count()) {
        try w.writeAll("; not answered themselves:");
        for (library.keys(), library.values()) |name, *root| {
            if (!passedAlone(root, stage)) try w.print(" {s}", .{name});
        }
    }
    try w.writeByte('\n');
}

const Stage = names.Stage;

/// Nothing is against it on any rung that `stage` measures.
fn passed(root: *const ledger.Root, stage: Stage) bool {
    for (rungs) |rung| if (names.covers(stage, rung) and root.waits.get(rung).len != 0) return false;
    return passedAlone(root, stage);
}

/// What `stage` measures.
fn covered(stage: Stage) EnumSet(Rung) {
    var set: EnumSet(Rung) = .empty;
    for (rungs) |rung| if (names.covers(stage, rung)) set.insert(rung);
    return set;
}

/// The same, whatever is against the crates that it needs. Scoring it again would say no more.
fn passedAlone(root: *const ledger.Root, stage: Stage) bool {
    return passedOn(root, covered(stage));
}

fn passedOn(root: *const ledger.Root, set: EnumSet(Rung)) bool {
    if (root.rows.bad.items.len != 0) return false;
    for (std.enums.values(Rung)) |rung| if (set.contains(rung) and !root.answered(rung)) return false;
    return true;
}

/// What a partial score need not run while the inputs are the same: what passed last time. A tenth of that runs
/// all the same, the longest unscored first, so that ten rounds see everything.
pub fn choose(a: A, since: *const ledger.Table, all: []const S, set: EnumSet(Rung)) !StringHashMapUnmanaged(u64) {
    const Old = struct {
        name: S,
        inputs: u64,
        age: u32,
        hash: u64,

        fn before(_: void, x: @This(), y: @This()) bool {
            return if (x.age != y.age) x.age > y.age else x.hash < y.hash;
        }
    };
    var old: ArrayList(Old) = .empty;
    for (all) |name| {
        const root = since.getPtrConst(.corpus).getPtr(name) orelse continue;
        if (root.inputs == 0 or !passedOn(root, set)) continue;
        try old.append(a, .{
            .name = name,
            .inputs = root.inputs,
            .age = root.age,
            .hash = std.hash.Wyhash.hash(0, name),
        });
    }
    mem.sortUnstable(Old, old.items, {}, Old.before);
    var out: StringHashMapUnmanaged(u64) = .empty;
    for (old.items[(old.items.len + 9) / 10 ..]) |x| try out.put(a, x.name, x.inputs);
    return out;
}

/// Scores the crates that have nothing for the asked system on the ones that they are for. `file` is the ledger's.
fn elsewhere(a: A, io: Io, opts: Options, file: S, base: S, w: *Io.Writer, table: *ledger.Table) !void {
    const roots = table.getPtr(.corpus);
    const asked = try a.alloc([]const S, roots.count());
    var most: usize = 0;
    for (asked, roots.values()) |*to, *root| {
        to.* = if (root.age != 0) &.{} else try system.others(a, try manifest(a, io, root), root, opts.target);
        most = @max(most, to.len);
    }
    // How many other systems the source refuses too.
    const refusals = try a.alloc(usize, roots.count());
    @memset(refusals, 0);
    var lost: usize = 0;
    for (0..most) |turn| {
        var groups: StringArrayHashMapUnmanaged(ArrayList(S)) = .empty;
        for (roots.keys(), roots.values(), asked) |name, *root, list| {
            if (turn >= list.len or root.system.len != 0) continue;
            const group = try groups.getOrPutValue(a, list[turn], .empty);
            try group.value_ptr.append(a, name);
        }
        for (groups.keys(), groups.values()) |triple, names_here| {
            try w.print("{d} crates that have nothing for {s}: {s}\n", .{ names_here.items.len, opts.target, triple });
            var workers: parts.Workers = try .init(
                a,
                io,
                opts.corpus,
                try fmt.allocPrint(a, "{s}.{s}", .{ file, triple }),
                opts.stage,
                opts.limit,
                names_here.items.len,
                w,
            );
            workers.target = triple;
            workers.together = opts.together;
            var part: ledger.Table = .initFill(.empty);
            // The library itself is scored for this machine.
            part.set(.sysroot, table.get(.sysroot));
            parts.score(a, &workers, base, names_here.items, opts.jobs, opts.limit, w, &part) catch |err| switch (err) {
                // The crates keep what they have here.
                error.ScorerMadeNoProgress, error.ScorerFailed => try w.print("NOT SCORED on {s}: {t}\n", .{
                    triple,
                    err,
                }),
                else => return err,
            };
            for (part.getPtr(.corpus).keys(), part.getPtr(.corpus).values()) |name, *new| {
                const old = roots.getPtr(name) orelse return error.IncompleteScore;
                const here = if (old.rows.bad.items.len == 0) "it is empty" else old.rows.bad.items[0].reason;
                if (system.dropped(old, new)) |why| {
                    lost += 1;
                    if (new.class == .source) refusals[roots.getIndex(name).?] += 1;
                    if (new.class == .tried_features and old.class == .ours) old.class = new.class;
                    try w.print("  {s}: the score on {s} is dropped: {s}; here: {s}\n", .{ name, triple, why, here });
                    continue;
                }
                try w.print("  {s} on {s}; here: {s}\n", .{ name, triple, here });
                old.* = new.*;
                old.system = triple;
            }
            workers.remove();
        }
    }
    if (lost != 0) try w.print("{d} scores on other systems were dropped, for the reasons above\n", .{lost});
    if (!mem.eql(u8, opts.target, system.here)) return;
    for (roots.values(), asked, refusals) |*root, list, refused| {
        if (root.age != 0 or root.system.len != 0) continue;
        // Such a crate often refuses the others by a compile_error of its own.
        if (try system.lacking(a, try manifest(a, io, root), root)) {
            root.class = .system;
        } else if (root.class == .source and (list.len == 0 or refused != list.len)) root.class = .ours;
    }
}

fn manifest(a: A, io: Io, root: *const ledger.Root) !S {
    return Io.Dir.cwd().readFileAlloc(io, try fs.path.join(a, &.{ root.dir, "Cargo.toml" }), a, .limited(16 << 20));
}

/// Fills in the crates that did not run, one round older.
pub fn carry(table: *ledger.Table, since: *const ledger.Table, all: []const S, w: *Io.Writer) !void {
    var n: usize = 0;
    const roots = table.getPtr(.corpus);
    for (all) |name| {
        const root = roots.getPtr(name) orelse return error.IncompleteScore;
        if (root.age == 0) continue;
        root.* = since.getPtrConst(.corpus).get(name) orelse return error.IncompleteScore;
        root.age += 1;
        // What its rows rest on is not among the answers of this score.
        root.built = 0;
        if (n == 0) try w.writeAll("skipped:");
        if (n < 300) try w.print(" {s}", .{name});
        n += 1;
    }
    if (n > 300) try w.print(" and {d} more", .{n - 300});
    if (n != 0) {
        try w.print(
            "\n{d} crates were skipped. They passed when last scored, from the same inputs, and count as nothing below.\n",
            .{n},
        );
    }
}

/// Places in the list of the most downloaded crates, from 1, both ends included.
pub const Ranks = struct {
    first: usize = 1,
    last: usize,

    pub fn parse(text: S) !Ranks {
        const dash = mem.indexOfScalar(u8, text, '-') orelse return error.InvalidRanks;
        const r: Ranks = .{
            .first = fmt.parseInt(usize, text[0..dash], 10) catch return error.InvalidRanks,
            .last = fmt.parseInt(usize, text[dash + 1 ..], 10) catch return error.InvalidRanks,
        };
        return if (r.first == 0 or r.first > r.last) error.InvalidRanks else r;
    }

    /// The start keeps the name that it had: `300`.
    pub fn name(r: Ranks, a: A) !S {
        return if (r.first == 1)
            fmt.allocPrint(a, "{d}", .{r.last})
        else
            fmt.allocPrint(a, "{d}-{d}", .{ r.first, r.last });
    }

    pub fn packagesIn(r: Ranks, a: A, io: Io, corpus: S) ![]const names.Package {
        var packages: ArrayList(names.Package) = .empty;
        if (!try names.ranked(a, io, corpus, r.last, &packages) or packages.items.len != r.last) {
            return error.IncompleteCorpus;
        }
        var seen: StringHashMapUnmanaged(void) = .empty;
        for (packages.items) |pkg| {
            if ((try seen.getOrPut(a, fs.path.basename(pkg.root))).found_existing) return error.DuplicateCorpusPackage;
        }
        return packages.items[r.first - 1 ..];
    }
};

/// Of `packages` those that `text` names, a line each; `#` begins a comment. A name that is not there is an error.
fn listed(a: A, packages: []const names.Package, text: S, w: *Io.Writer) ![]const names.Package {
    var wanted: std.array_hash_map.String(bool) = .empty;
    var lines = mem.tokenizeAny(u8, text, "\r\n");
    while (lines.next()) |line| if (line[0] != '#') try wanted.put(a, line, false);
    var out: ArrayList(names.Package) = .empty;
    for (packages) |p| {
        const found = wanted.getPtr(fs.path.basename(p.root)) orelse continue;
        found.* = true;
        try out.append(a, p);
    }
    for (wanted.keys(), wanted.values()) |name, found| {
        if (!found) {
            try w.print("{s} is not in the corpus\n", .{name});
            try w.flush();
            return error.UnknownCrate;
        }
    }
    return if (out.items.len == 0) error.NoCrates else out.items;
}

test "rust.session a score of listed crates keeps their rank and refuses a name that is not there" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const packages = [_]names.Package{
        .{ .root = "/c/a-1", .base = "/c" },
        .{ .root = "/c/b-2", .base = "/c" },
        .{ .root = "/c/c-3", .base = "/c" },
    };
    var out: Io.Writer.Allocating = .init(a);
    const some = try listed(a, &packages, "# two\nc-3\na-1\n", &out.writer);
    try t.expectEqual(2, some.len);
    try t.expectEqualStrings("/c/a-1", some[0].root);
    try t.expectEqualStrings("/c/c-3", some[1].root);
    try t.expectError(error.UnknownCrate, listed(a, &packages, "a-1\nd-4\n", &out.writer));
    try t.expectEqualStrings("d-4 is not in the corpus\n", out.written());
    try t.expectError(error.NoCrates, listed(a, &packages, "# none\n", &out.writer));
}

test "rust.session a score of some ranks has a ledger of its own" {
    const t = std.testing;
    const some = try Ranks.parse("301-1000");
    try t.expectEqual(Ranks{ .first = 301, .last = 1000 }, some);
    for ([_]Ranks{ some, .{ .last = 300 } }, [_]S{ "301-1000", "300" }) |r, expected| {
        const got = try r.name(t.allocator);
        defer t.allocator.free(got);
        try t.expectEqualStrings(expected, got);
    }
    for ([_]S{ "", "300", "0-3", "4-3", "-3", "1-", "a-b" }) |bad| {
        try t.expectError(error.InvalidRanks, Ranks.parse(bad));
    }
}

pub const Options = struct {
    corpus: S,
    ranks: Ranks,
    /// A file with the names of the crates of these ranks to score; the others are left out.
    crates: ?S = null,
    jobs: u32,
    /// One before `.code` has a ledger of its own.
    stage: Stage,
    /// What the crates and the library compile for.
    target: S = system.here,
    /// Without it the ledger lies beside the corpus, and the one it replaces stays beside it.
    output: ?S = null,
    /// The ledger that a partial score goes on from.
    since: ?S = null,
    /// A ledger whose code rows are taken over where the code rung would get the same input. Every crate is scored up
    /// to that rung. See `carry.zig`.
    from: ?S = null,
    /// Where the forms of each crate's code go. See `sample.zig`.
    forms: ?S = null,
    /// G instructions for one crate on all rungs.
    limit: u32 = 300,
    /// Scores also the crates whose build scripts and macros have not run, which then fail for that.
    without_outputs: bool = false,
    /// Where the checked bodies and graphs of earlier scores lie, and those of this one go. Null: each is made.
    bodies: ?S = null,
    /// A file of together.zig: each package has one build, with the features that all roots ask of it. Such a ledger
    /// has a name of its own and is compared with no other.
    together: ?S = null,
};

/// Crates of one project have most dependencies in common, and the store for those has a limit. So each comes right
/// after the first of those whose names begin with the same word.
fn byFamily(a: A, all: []S) !void {
    var first: StringHashMapUnmanaged(usize) = .empty;
    for (all, 0..) |name, i| _ = try first.getOrPutValue(a, family(name), i);
    mem.sort(S, all, &first, struct {
        fn before(of: *const StringHashMapUnmanaged(usize), x: S, y: S) bool {
            return of.get(family(x)).? < of.get(family(y)).?;
        }
    }.before);
}

fn family(name: S) S {
    return name[0 .. mem.findAny(u8, name, "-_") orelse name.len];
}

test "rust.session a score takes the crates of one project together" {
    var arena = heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var all = [_]S{ "syn-2.0.1", "gix-ref-1.0.0", "serde-1.0.0", "gix-0.1.0", "syn_mid-0.6.0", "gixy-1.0.0" };
    try byFamily(arena.allocator(), &all);
    for ([_]S{
        "syn-2.0.1",
        "syn_mid-0.6.0",
        "gix-ref-1.0.0",
        "gix-0.1.0",
        "serde-1.0.0",
        "gixy-1.0.0",
    }, all) |want, name| {
        try std.testing.expectEqualStrings(want, name);
    }
}

const StorePass = enum { empty, seeded };

/// Never accept a pre-existing directory as evidence of an empty store. Only the first score writes bodies.
pub fn verifyStore(a: A, io: Io, opts: Options, dir: S, w: *Io.Writer) !u8 {
    if (names.depthOf(opts.stage) == null) return error.StoreNeedsBodies;
    try Io.Dir.cwd().createDir(io, dir, .default_dir);
    var paths: EnumArray(StorePass, S) = undefined;
    for (std.enums.values(StorePass)) |pass| {
        const path = try fs.path.join(a, &.{ dir, if (pass == .empty) "empty.ledger" else "seeded.ledger" });
        paths.set(pass, path);
        var config = opts;
        config.bodies = dir;
        config.output = path;
        try w.print("store {t} target {s} jobs {d}\n", .{ pass, opts.target, opts.jobs });
        var arena = heap.ArenaAllocator.init(heap.page_allocator);
        defer arena.deinit();
        const status = try scoreOne(arena.allocator(), io, config, w, pass);
        if (status != 0) return status;
    }
    return @import("compare.zig").identical(a, io, paths.get(.empty), paths.get(.seeded), w);
}

/// Count buffers opened from source files, not generated macro bodies or the files on disk.
fn reportPass(
    w: *Io.Writer,
    pass: StorePass,
    made: u64,
    read: u64,
    roots: *const ledger.Roots,
    ranked: []const names.Package,
    first: usize,
) !bool {
    try w.print("store {t} made {d} read {d}\n", .{ pass, made, read });
    var complete = true;
    for (ranked, first..) |pkg, rank| {
        const name = fs.path.basename(pkg.root);
        const root = roots.getPtr(name) orelse continue;
        const files = root.cells.get(.lex);
        if (!files.measured or root.age != 0) {
            try w.print("store {t} rank {d} {s} files unmeasured\n", .{ pass, rank, name });
            complete = false;
        } else try w.print("store {t} rank {d} {s} files {d}\n", .{ pass, rank, name, files.total });
    }
    if (pass == .seeded and read == 0) {
        try w.writeAll("no body was read from the seed\n");
        return false;
    }
    return complete;
}

test "rust.session verified store needs fresh ranks and actual body reuse" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var out: Io.Writer.Allocating = .init(a);
    const ranked = [_]names.Package{
        .{ .root = "/c/a-1", .base = "/c" },
        .{ .root = "/c/b-2", .base = "/c" },
        .{ .root = "/c/c-3", .base = "/c" },
    };
    var roots: ledger.Roots = .empty;
    // Finish in reverse order and leave the middle package out of the requested fixture list.
    for ([_]usize{ 2, 0 }) |i| {
        var root: ledger.Root = .{ .dir = ranked[i].root };
        root.cells.set(.lex, .{ .measured = true, .total = i + 1 });
        try roots.put(a, fs.path.basename(root.dir), root);
    }
    try t.expect(try reportPass(&out.writer, .empty, 10, 0, &roots, &ranked, 71));
    try t.expectEqualStrings(
        "store empty made 10 read 0\nstore empty rank 71 a-1 files 1\nstore empty rank 73 c-3 files 3\n",
        out.written(),
    );
    try t.expect(!try reportPass(&out.writer, .seeded, 10, 0, &roots, &ranked, 71));
    try t.expect(try reportPass(&out.writer, .seeded, 1, 9, &roots, &ranked, 71));
    roots.getPtr("a-1").?.age = 1;
    try t.expect(!try reportPass(&out.writer, .seeded, 1, 9, &roots, &ranked, 71));
    roots.getPtr("a-1").?.age = 0;
    roots.getPtr("a-1").?.cells.set(.lex, .{});
    try t.expect(!try reportPass(&out.writer, .seeded, 1, 9, &roots, &ranked, 71));
}

test "rust.session verified store refuses mixed inputs and an existing store" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var out: Io.Writer.Allocating = .init(a);
    const command = @import("mod.zig").command;
    const verify = "--verify-store=.";
    for ([_]S{ "--since=old", "--from=old", "--ledger=old", "--bodies=old", "--forms=old" }) |flag| {
        try t.expectError(
            error.VerifyStoreNeedsIndependentScores,
            command(a, t.io, &.{ "--score", ".", verify, flag }, &out.writer),
        );
    }
    try t.expectError(
        error.StoreNeedsBodies,
        command(a, t.io, &.{ "--score", ".", verify, "--rung=items" }, &out.writer),
    );
    try t.expectError(
        error.PathAlreadyExists,
        command(a, t.io, &.{ "--score", ".", verify, "--crates=list" }, &out.writer),
    );
}

pub fn run(a: A, io: Io, opts: Options, w: *Io.Writer) !u8 {
    return scoreOne(a, io, opts, w, null);
}

fn scoreOne(a: A, io: Io, opts: Options, w: *Io.Writer, pass: ?StorePass) !u8 {
    const files = @import("../project/files.zig");
    const stage = opts.stage;
    const corpus = opts.corpus;
    const home = fs.path.dirname(corpus) orelse return error.MissingHome;
    const own = mem.eql(u8, opts.target, system.here);
    const file = opts.output orelse
        try fmt.allocPrint(a, "{s}/ladder-{s}{s}{s}{s}{s}{s}.ledger", .{
            home,
            try opts.ranks.name(a),
            if (stage == .code) "" else ".",
            if (stage == .code) "" else @tagName(stage),
            if (own) "" else ".",
            if (own) "" else opts.target,
            if (opts.together == null) "" else ".together",
        });
    const together: ?united.Together = if (opts.together) |from| try united.load(a, io, from) else null;
    const builds: ledger.Builds = if (together) |x| x.id else ledger.own_builds;
    for ([_]?S{ opts.since, opts.from }) |other| {
        if (other) |from| if (!mem.eql(u8, &builds, &try ledger.buildsOf(io, from))) return error.OtherBuilds;
    }
    const old = try fmt.allocPrint(a, "{s}.before", .{file});
    const since: ?ledger.Table = if (opts.since) |from| try ledger.load(a, io, from) else null;
    const in_ranks = try opts.ranks.packagesIn(a, io, corpus);
    const chosen = if (opts.crates) |list|
        try listed(a, in_ranks, try Io.Dir.cwd().readFileAlloc(io, list, a, .limited(1 << 20)), w)
    else
        in_ranks;
    const all = try a.alloc(S, chosen.len);
    for (all, chosen) |*name, pkg| name.* = fs.path.basename(pkg.root);
    try byFamily(a, all);

    if (!opts.without_outputs) {
        const found = try @import("outputs.zig").count(
            a,
            io,
            corpus,
            in_ranks[0].base,
            try @import("outputs.zig").here(a, chosen, opts.target),
            if (together) |*x| &x.features else null,
            opts.jobs,
        );
        if (found) |c| try c.print(w) else try w.writeAll("no build script ran with the keys of this source\n");
        if (found == null or !found.?.enough()) {
            try w.writeAll(
                "not scored: those crates would fail for want of the outputs. Run zig build host-scripts && zig-out/bin/blaze-ladder --scripts ~/.blaze/corpus [--all], or score with --without-outputs\n",
            );
            return 1;
        }
    }

    var report: Report = .{ .a = a };
    const start = now();
    const dir = try fmt.allocPrint(a, "{s}.part", .{file});
    try w.print(
        "Until the end, {s}/journal has the crates that are done; --plan, --slow, --rows and --since read it.\n",
        .{dir},
    );
    try w.flush();
    var workers: parts.Workers = try .init(a, io, corpus, dir, stage, opts.limit, all.len, w);
    workers.target = opts.target;
    workers.bodies = opts.bodies;
    workers.seed_only = pass == .seeded;
    workers.together = opts.together;
    workers.answers = stage == .code;
    workers.from = opts.from;
    workers.forms = opts.forms;
    if (opts.forms) |at| Io.Dir.cwd().deleteFile(io, at) catch |err| if (err != error.FileNotFound) return err;
    if (since) |*s| workers.unless = try choose(a, s, all, covered(stage));
    try parts.score(a, &workers, chosen[0].base, all, opts.jobs, opts.limit, w, &report.table);
    const wall = now() - start;
    if (report.table.getPtr(.corpus).count() != all.len) return error.IncompleteScore;
    // A second target can replace the root that a file count is supposed to describe.
    if (pass == null) try elsewhere(a, io, opts, file, chosen[0].base, w, &report.table);
    const libs = report.table.getPtr(.sysroot).count();
    try w.print("{t}  {d} sysroot units  {d} roots  {d:.2} s wall", .{
        builtin.mode,
        libs,
        all.len,
        @as(f64, @floatFromInt(wall)) / std.time.ns_per_s,
    });
    if (builtin.os.tag == .macos or builtin.os.tag == .linux) {
        const rss = std.posix.getrusage(std.posix.rusage.CHILDREN).maxrss;
        try w.print("  {d} MiB peak RSS", .{@divTrunc(rss, if (builtin.os.tag == .macos) 1048576 else 1024)});
    } else try w.writeAll("  peak RSS unavailable");
    try w.writeByte('\n');
    try workers.spent.print(w);
    if (since) |*s| try carry(&report.table, s, all, w);
    ledger.settle(&report.table);
    const cwd = Io.Dir.cwd();
    const replaced = try files.hasFile(io, file);
    const taken: ?ledger.All = if (opts.from) |from| try ledger.loadAll(a, io, from) else null;
    const kept = try workers.kept();
    if (taken) |x| {
        if (!carry_mod.Old.serves(x.answers, kept)) {
            try w.writeAll(
                "nothing was taken over: that score is by a compiler with another code rung, or kept no answers\n",
            );
        }
    }
    const previous: ?ledger.Table = since orelse
        if (taken) |x|
            x.table
        else if (replaced and mem.eql(u8, &builds, &try ledger.buildsOf(io, file)))
            try ledger.load(a, io, file)
        else
            null;
    if (replaced) try cwd.rename(file, cwd, old, io);
    if (together) |x| {
        try w.print(
            "One build per package, with features {x}: compare it with no score that has other builds.\n",
            .{x.id[0..4]},
        );
    }
    try report.summarize(w, if (previous) |*p| p else null);
    try ledger.save(a, io, file, &report.table, builds, try carry_mod.Old.pack(a, kept));
    if (previous) |*p| {
        _ = try @import("compare.zig").print(a, w, p, &report.table, false);
        try w.print("saved {s}; the previous score is {s}\n", .{ file, opts.since orelse opts.from orelse old });
    } else try w.print("saved {s}\n", .{file});
    try whole(a, w, &report.table, stage);
    workers.remove();
    if (pass) |p| {
        if (!try reportPass(
            w,
            p,
            workers.spent.made,
            workers.spent.read,
            report.table.getPtrConst(.corpus),
            in_ranks,
            opts.ranks.first,
        )) {
            return 1;
        }
    }
    return 0;
}

test "rust.session a partial score runs what failed and a tenth of the rest, the oldest first" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var all: ArrayList(S) = .empty;
    var since: ledger.Table = .initFill(.empty);
    for (0..23) |i| {
        const name = try fmt.allocPrint(a, "c{d}", .{i});
        try all.append(a, name);
        // The last one is new.
        if (i == 22) continue;
        var root: ledger.Root = .{ .dir = name, .inputs = i + 1 };
        for (rungs) |rung| root.cells.getPtr(rung).* = .{ .measured = true, .done = 1, .total = 1 };
        if (i == 3) try root.rows.bad.append(a, .{ .key = 1, .rung = .flow, .mark = .gap, .reason = "x" });
        if (i == 4) root.cells.getPtr(.code).done = 0;
        if (i == 5) root.cells.getPtr(.code).measured = false;
        try since.getPtr(.corpus).put(a, name, root);
    }
    var seen: StringHashMapUnmanaged(void) = .empty;
    for (0..10) |round| {
        const same = try choose(a, &since, all.items, covered(.code));
        // 19 passed, so two of them run; and four that did not or are new.
        try t.expectEqual(17, same.count());
        var next: ledger.Table = .initFill(.empty);
        for (all.items) |name| {
            const old = since.getPtr(.corpus).get(name);
            var root = old orelse ledger.Root{ .dir = name, .inputs = 1 };
            root.age = 0;
            if (same.get(name)) |inputs| {
                try t.expectEqual(old.?.inputs, inputs);
                root = .{ .dir = name, .age = 1 };
            } else try seen.put(a, name, {});
            try next.getPtr(.corpus).put(a, name, root);
        }
        var out = Io.Writer.Allocating.init(a);
        try carry(&next, &since, all.items, &out.writer);
        try t.expect(mem.indexOf(u8, out.written(), "\n17 crates were skipped.") != null);
        out.clearRetainingCapacity();
        try whole(a, &out.writer, &next, .flow);
        try t.expect(mem.endsWith(u8, out.written(), "; 17 more were whole when last scored\n"));
        try t.expect(mem.startsWith(
            u8,
            out.written(),
            "whole crates of 6 scored: graph 5 lex 5 syntax 5 names 5 items 5 bodies 5 flow 4, ",
        ));
        try t.expectEqual(23, next.getPtr(.corpus).count());
        var report: Report = .{ .a = a, .table = next };
        try report.summarize(&out.writer, &since);
        if (round == 0) try t.expect(mem.indexOf(u8, out.written(), "   3/6  ") != null);
        since = next;
    }
    try t.expectEqual(23, seen.count());
    // Up to flow, c4 and c5 pass too: all but c3, the new one that was never whole, and three of 21.
    try t.expectEqual(18, (try choose(a, &since, all.items, covered(.flow))).count());
}

test "rust.session score counts a crate without its system library apart from the whole ones" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var table: ledger.Table = .initFill(.empty);
    const roots = table.getPtr(.corpus);
    for ([_]S{ "", "x >= 2 (x-sys)", "x >= 2 (x-sys)" }, [_]S{ "a", "b", "c" }) |without, name| {
        var root: ledger.Root = .{ .dir = name, .without = without };
        for (rungs) |rung| root.cells.getPtr(rung).* = .{ .measured = true, .done = 1, .total = 1 };
        if (name[0] == 'c') root.cells.getPtr(.flow).done = 0;
        try roots.put(a, name, root);
    }
    var out = Io.Writer.Allocating.init(a);
    try whole(a, &out.writer, &table, .flow);
    try t.expectEqualStrings(
        "whole crates of 3 scored: graph 1 lex 1 syntax 1 names 1 items 1 bodies 1 flow 1, on all of these 1; apart from those, 2 without a system library of this machine, 1 of them with nothing else against them\n",
        out.written(),
    );
    // Even one that is empty here is not whole.
    for (roots.values(), [_]ledger.Class{ .other_features, .source, .system }) |*root, class| {
        root.* = .{ .dir = root.dir, .cells = root.cells, .class = class };
    }
    out.clearRetainingCapacity();
    try whole(a, &out.writer, &table, .names);
    try t.expectEqualStrings(
        "whole crates of 3 scored: graph 1 lex 1 syntax 1 names 1, on all of these 1; 1 refused by its source (not in the counts): b; 1 for a system we do not have (not in the counts): c; 1 needs other features (scored with those of docs.rs): a\n",
        out.written(),
    );
}

test "rust.session score, plan and compare count no crate as whole that waits for another" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tables: [2]ledger.Table = @splat(.initFill(.empty));
    for (&tables, 0..) |*table, later| {
        // The library's own crates and one of the corpus lose their build outputs in the second score.
        for ([_]struct { ledger.Group, S, ledger.Needs }{
            .{ .sysroot, "libc", .initFill(&.{}) },
            .{ .sysroot, "std", .init(.{ .sysroot = &.{"libc"}, .corpus = &.{} }) },
            .{ .corpus, "user", .init(.{ .sysroot = &.{ "libc", "std" }, .corpus = &.{} }) },
        }) |case| {
            var root: ledger.Root = .{ .dir = "/x", .needs = case[2] };
            for (rungs) |rung| root.cells.set(rung, .{ .measured = true, .done = 1, .total = 1 });
            if (later == 1 and mem.eql(u8, case[1], "libc")) {
                try root.rows.bad.append(a, .{
                    .key = 1,
                    .rung = .names,
                    .mark = .gap,
                    .reason = "gap: build outputs",
                });
            }
            try table.getPtr(case[0]).put(a, case[1], root);
        }
        ledger.settle(table);
    }
    var out = Io.Writer.Allocating.init(a);
    errdefer std.debug.print("{s}", .{out.written()});
    try whole(a, &out.writer, &tables[0], .names);
    try t.expectEqualStrings(
        "whole crates of 1 scored: graph 1 lex 1 syntax 1 names 1, on all of these 1\nwhole crates of the library: 2 of 2\n",
        out.written(),
    );
    out.clearRetainingCapacity();
    try whole(a, &out.writer, &tables[1], .names);
    try t.expectEqualStrings(
        "whole crates of 1 scored: graph 1 lex 1 syntax 1 names 0, on all of these 0; blocked: 1 with nothing against them but a crate that they need: 1 wait for libc\nwhole crates of the library: 0 of 2; not answered themselves: libc\n",
        out.written(),
    );
    out.clearRetainingCapacity();
    var lost = Io.Writer.Allocating.init(a);
    try t.expectEqual(0, try @import("plan.zig").print(a, &out.writer, &lost.writer, &tables[1], 1));
    for ([_]S{
        "0 of 1 crates are whole up to code. 1 causes stop 1, 0 have no cause.",
        "names gap: build outputs (stops 1)",
    }) |text| {
        try t.expect(mem.indexOf(u8, out.written(), text) != null);
    }
    out.clearRetainingCapacity();
    const compare = @import("compare.zig").print;
    try t.expect(try compare(a, &out.writer, &tables[0], &tables[1], false));
    for ([_]S{
        "LOST names gap: build outputs: 1 in 1 crates",
        "WAITS names blocked by libc: 2 in 2 crates",
        "1 lost, 0 gap->wrong, 2 waiting",
    }) |text| {
        try t.expect(mem.indexOf(u8, out.written(), text) != null);
    }
    out.clearRetainingCapacity();
    // Nothing new: it waited before.
    try t.expect(!try compare(a, &out.writer, &tables[1], &tables[1], false));
}

test "rust.session score counts gaps apart from errors and ranks single blockers" {
    const t = std.testing;
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var report: Report = .{ .a = a };
    for ([_]S{ "/x/a", "/x/b", "/x/c" }, 0..) |dir, i| {
        var root: ledger.Root = .{ .dir = dir };
        root.cells.getPtr(.bodies).* = .{ .measured = true, .done = 1, .total = 4 };
        try root.rows.ok.getPtr(.bodies).append(a, 1);
        try root.rows.bad.append(a, .{ .key = 2, .rung = .bodies, .mark = .wrong, .path = "f", .reason = "one" });
        if (i == 0) {
            try root.rows.bad.append(a, .{ .key = 3, .rung = .bodies, .mark = .gap, .path = "g", .reason = "two" });
        }
        try report.table.getPtr(.corpus).put(a, fs.path.basename(dir), root);
    }
    var out = Io.Writer.Allocating.init(a);
    try report.summarize(&out.writer, null);
    errdefer std.debug.print("{s}", .{out.written()});
    try t.expect(mem.indexOf(u8, out.written(), "2/3 wrong bodies one") != null);
    var fields = mem.tokenizeScalar(
        u8,
        out.written()[mem.indexOf(u8, out.written(), "bodies  bodies    corpus").?..],
        ' ',
    );
    for ([_]S{ "bodies", "bodies", "corpus", "3", "1", "3", "5", "12", "0/3", "0", "-" }) |want| {
        try t.expectEqualStrings(want, fields.next().?);
    }
    try t.expectError(error.AllRequiresScore, @import("mod.zig").command(a, t.io, &.{"--all"}, &out.writer));
    try t.expectError(
        error.RungHasNoScore,
        @import("mod.zig").command(a, t.io, &.{ "--score", "--rung=lex" }, &out.writer),
    );
}
