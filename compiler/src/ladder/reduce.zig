//! Makes one failing function into a small program that fails for the same reason.
//! blaze-ladder-dev --reduce ROOT ITEM --rung=bodies|flow [--jobs=2] [--trace]
//!   ROOT  a package directory, or one .rs file
//!   ITEM  a path suffix (`imp::Foo::bar`), a definition number from --failures,
//!         or `@reason`: the shortest function that fails for that reason
//! A candidate counts only if rustc accepts it and we still refuse the function for
//! the same reason, so every result is a valid program that we refuse. A .rs file
//! that rustc refuses and we accept is reduced the other way round.
//! rustc sees one file: no build script and no procedural macro ever runs.
const std = @import("std");
const rust = @import("../rust/mod.zig");
const graph = @import("../rust/package/mod.zig");
const t = @import("../rust/syntax/tree.zig");
const tt = @import("../rust/names/tt.zig");
const parser = @import("../rust/syntax/parse.zig");
const defs = @import("../rust/names/defs.zig");
const ty = @import("../rust/types/ty.zig");
const names = @import("names.zig");
const pool = @import("../fast/work_pool.zig");
const render = @import("render.zig");
const ladder = @import("mod.zig");
const session = rust.session;
const now = @import("../accel/platform.zig").now;
const Library = @import("../project/library.zig").Library;
const Replay = @import("../project/replay.zig").Replay;
const project = @import("../project/package.zig");
const Crate = rust.names.Crate;
const Def = rust.ids.Def;
const Edit = render.Edit;
const A = std.mem.Allocator;
const Io = std.Io;
const S = []const u8;
const I = t.Index;
const ArrayList = std.ArrayList;
const fmt = std.fmt;
const heap = std.heap;
const mem = std.mem;
const meta = std.meta;
const testing = std.testing;

threadlocal var text: S = "";

fn given(a: A, file: S) anyerror!S {
    if (!mem.eql(u8, file, "entry.rs")) return error.FileNotFound;
    return a.dupe(u8, text);
}

/// Holds what one body needs to be checked, in the program's own arena.
const Bodies = struct {
    a: A,
    db: *session.Database,
    q: session.Database.Worker,
    local: ty.Types.Local = undefined,
    cache: @import("../rust/types/solve/root.zig").Cache = .{},
    flow: bool,

    fn init(b: *Bodies, a: A, db: *session.Database, flow: bool) !void {
        b.* = .{ .a = a, .db = db, .q = db.worker(a, 0), .flow = flow };
        b.q.query_scratch = a;
        try b.local.init(a);
        if (!db.indexed) b.q.buildIndex() catch |err| switch (err) {
            error.Reported, error.Cycle => if (!db.indexed) return error.NoIndex,
            else => return err,
        };
    }

    /// Null when the body passes the rung.
    fn reason(b: *Bodies, d: Def) !?S {
        const prior = b.q.faults.items.len;
        return b.check(d) catch |err| switch (err) {
            error.OutOfMemory => return err,
            else => if (b.q.faults.items.len > prior) b.q.text(b.q.faults.items[prior].reason) else @errorName(err),
        };
    }

    fn check(b: *Bodies, d: Def) !?S {
        const root = b.db.crates.unkept[d.crate];
        b.q.current = root.options.id;
        const ts: ty.Types = .{ .global = b.db.types.global, .local = &b.local };
        var cost: rust.check.Cost = .{};
        return switch (try rust.check.body(b.a, ts, &b.q, &b.cache, d, if (b.flow) .flow else .types, &cost)) {
            .ok => null,
            .typed => |fs| @tagName(fs[0].code),
            .flow => |f| @tagName(f.code),
        };
    }
};

fn nameToken(tree: *const t.Tree, n: I) ?t.Token {
    return switch (tree.get(n)) {
        inline .item_fn, .item_const, .item_static => |x| x.name,
        else => null,
    };
}

const Verdict = struct {
    /// Null: we accept the item. Not known when the program does not reach it.
    reason: ?S = null,
    reached: bool = false,
    faults: usize = 0,
};

/// `line` is where rustc first complains.
const Refusal = struct {
    ok: bool,
    code: S,
    line: S = "",

    fn fromRustc(term: std.process.Child.Term, stderr: S) !Refusal {
        // An interrupted compiler may already have printed the diagnostic we seek.
        if (term != .exited) return error.RustcInterrupted;
        if (term.exited == 0) return .{ .ok = true, .code = "" };
        if (term.exited != 1) return error.RustcAbnormalExit;
        const at = mem.indexOf(u8, stderr, "error[") orelse {
            if (mem.indexOf(u8, stderr, "error:") == null) return error.RustcMissingDiagnostic;
            return .{ .ok = false, .code = "", .line = stderr[0..@min(stderr.len, 300)] };
        };
        const end = mem.indexOfScalarPos(u8, stderr, at, '\n') orelse stderr.len;
        const line = if (mem.lastIndexOfScalar(u8, stderr[0..at], '\n')) |b| b + 1 else 0;
        return .{ .ok = false, .code = stderr[at..end], .line = stderr[line..end] };
    }
};

test "rust.session reducer needs a completed rustc verdict even after a diagnostic" {
    const diagnostic = "entry.rs:1:2: error[E0308]: mismatched types\n";
    try testing.expect((try Refusal.fromRustc(.{ .exited = 0 }, "")).ok);
    const refused = try Refusal.fromRustc(.{ .exited = 1 }, diagnostic);
    try testing.expect(!refused.ok);
    try testing.expectEqualStrings("error[E0308]: mismatched types", refused.code);
    try testing.expect(!(try Refusal.fromRustc(.{ .exited = 1 }, "error: expected item")).ok);
    try testing.expectError(error.RustcMissingDiagnostic, Refusal.fromRustc(.{ .exited = 1 }, ""));
    try testing.expectError(error.RustcAbnormalExit, Refusal.fromRustc(.{ .exited = 101 }, diagnostic));
    try testing.expectError(error.RustcInterrupted, Refusal.fromRustc(.{ .signal = .ABRT }, diagnostic));
}

const Lane = struct {
    arena: heap.ArenaAllocator,
    asked: usize = 0,
    compiled: usize = 0,
    ours: u64 = 0,
    theirs: u64 = 0,
};

/// Both judges of a candidate, and what they must keep saying.
const Oracle = struct {
    a: A,
    io: Io,
    lib: *const Library,
    rustc: S,
    dir: S,
    edition: rust.ids.Edition,
    cfg: @import("../rust/names/cfg.zig").Set,
    env: []const @import("../rust/names/builtin.zig").Env,
    flow: bool,
    /// Our reason; null when rustc is the one that refuses.
    want: ?S,
    /// rustc's code in that case.
    code: S = "",
    lanes: []Lane,
    workers: ?*pool.WorkPool,
    trace: bool = false,

    fn crate(o: *const Oracle, a: A, src: S, front: *session.Session) !*const Crate {
        front.* = try session.Session.init(a, o.lib.front.crates.items);
        front.base = o.lib.db;
        text = src;
        defer text = "";
        return front.add(.{
            .id = @fromBackingInt(@as(u32, @intCast(front.crates.items.len))),
            .symbols = front.symbols,
            .libraries = front.libraries,
            .edition = o.edition,
            .name = "entry",
            .file = "entry.rs",
            .read = given,
            .cfg = o.cfg,
            .env = o.env,
        });
    }

    /// `at` is where the item's name starts.
    fn ours(o: *const Oracle, a: A, src: S, at: usize) !Verdict {
        var front: session.Session = undefined;
        const c = try o.crate(a, src, &front);
        var v: Verdict = .{ .faults = c.faults().len };
        const starts = c.sources()[0].tokens.starts.?;
        const d = for (0..c.rows.len) |i| {
            const d = try Def.init(c.options.id, @intCast(i));
            const p = c.row(d).place;
            if (@backingInt(p.buffer) != 0 or !rust.check.hasBody(c, d, c.row(d).kind)) continue;
            if (starts.at(@backingInt(nameToken(c.ast(p.buffer), p.node).?)) == at) break d;
        } else return v;
        const db = try a.create(session.Database);
        db.* = try front.queries(1);
        var b: Bodies = undefined;
        try b.init(a, db, o.flow);
        v.reached = true;
        v.reason = try b.reason(d);
        return v;
    }

    fn theirs(o: *const Oracle, a: A, src: S, slot: usize) !Refusal {
        const file = try fmt.allocPrint(a, "{s}/{d}.rs", .{ o.dir, slot });
        try Io.Dir.cwd().writeFile(o.io, .{ .sub_path = file, .data = src });
        var args: ArrayList(S) = .empty;
        try args.appendSlice(
            a,
            &.{
                o.rustc,
                "--crate-type=lib",
                "--emit=metadata",
                "--cap-lints=allow",
                "--error-format=short",
                "--crate-name=entry",
                "--edition",
                if (o.edition == .blaze) "2024" else o.edition.name(),
                "-o",
                try fmt.allocPrint(a, "{s}/{d}.rmeta", .{ o.dir, slot }),
            },
        );
        for (o.cfg.flags) |f| try args.appendSlice(a, &.{ "--cfg", f });
        for (o.cfg.features) |f| try args.appendSlice(a, &.{ "--cfg", try fmt.allocPrint(a, "feature=\"{s}\"", .{f}) });
        try args.append(a, file);
        const res = try std.process.run(a, o.io, .{
            .argv = args.items,
            .stdout_limit = .limited(1 << 20),
            .stderr_limit = .limited(16 << 20),
        });
        return Refusal.fromRustc(res.term, res.stderr);
    }

    fn sameCode(o: *const Oracle, r: Refusal) bool {
        if (r.code.len == 0) return false;
        const n = mem.indexOfScalar(u8, o.code, ']') orelse o.code.len;
        return !r.ok and mem.startsWith(u8, r.code, o.code[0..n]);
    }

    /// Asks us first: we answer in a fraction of rustc's time.
    fn holds(o: *const Oracle, lane: usize, src: S, at: usize, faults: usize) !bool {
        const l = &o.lanes[lane];
        _ = l.arena.reset(.{ .retain_with_limit = 64 << 20 });
        const a = l.arena.allocator();
        const start = now();
        l.asked += 1;
        const v = o.ours(a, src, at) catch |err| {
            l.ours += now() - start;
            if (err == error.OutOfMemory) return err;
            return false;
        };
        l.ours += now() - start;
        if (!v.reached or v.faults > faults) return false;
        if (o.want) |want| {
            if (v.reason == null or !mem.eql(u8, v.reason.?, want)) return false;
        } else if (v.reason != null) return false;
        const other = now();
        defer l.theirs += now() - other;
        l.compiled += 1;
        const r = try o.theirs(a, src, lane);
        return if (o.want != null) r.ok else o.sameCode(r);
    }
};

const Unit = struct { node: I, edit: Edit };

/// The program so far. Each accepted step is printed and parsed again.
const State = struct {
    a: A,
    o: *const Oracle,
    src: S,
    at: usize,
    faults: usize = 0,
    symbols: *tt.Symbols,
    view: tt.View = undefined,
    tree: t.Tree = undefined,
    item: I = .none,
    /// What rustc runs while it compiles: `loop {}` there never ends.
    evaluated: []bool = &.{},

    fn load(s: *State) !void {
        s.view = try tt.lex(s.a, s.symbols, s.src, s.o.edition);
        const parsed = try parser.parse(s.a, &s.view.tokens, .file, 0);
        if (parsed.tree.faults().len != 0) return error.PrintedProgramDoesNotParse;
        s.tree = parsed.tree;
        const starts = s.view.tokens.starts.?;
        s.item = for (1..s.tree.len()) |i| {
            const n: I = @fromBackingInt(@as(u32, @intCast(i)));
            const name = switch (s.tree.tag(n)) {
                .item_fn, .item_const, .item_static => nameToken(&s.tree, n).?,
                else => continue,
            };
            if (starts.at(@backingInt(name)) == s.at) break n;
        } else return error.LostItem;
        s.evaluated = try s.a.alloc(bool, s.tree.len());
        @memset(s.evaluated, false);
        s.evaluation(.none, false);
    }

    fn evaluation(s: *State, n: I, outer: bool) void {
        @setEvalBranchQuota(100_000);
        s.evaluated[@backingInt(n)] = outer;
        switch (s.tree.get(n)) {
            inline else => |x, tag| inline for (comptime meta.fieldNames(@TypeOf(x))) |f| {
                const F = @FieldType(@TypeOf(x), f);
                const starts = comptime mem.eql(u8, f, "len") or
                    mem.eql(u8, f, "discriminant") or
                    tag == .arg_const or
                    tag == .item_const or
                    tag == .item_static;
                const on = outer or
                    starts or
                    (tag == .item_fn and x.flags.is_const) or
                    (tag == .block and x.kind == .const_);
                if (F == I) {
                    if (@field(x, f) != .none) s.evaluation(@field(x, f), on);
                } else if (F == t.List) for (s.tree.list(@field(x, f))) |c| s.evaluation(c, on);
            },
        }
    }

    const Printed = struct { src: S, at: usize };

    fn print(s: *const State, a: A, edits: []const Edit) !?Printed {
        var r: render.Render = .init(a, &s.tree, s.view);
        r.edits = edits;
        r.want = .{ .buffer = @fromBackingInt(0), .node = s.item };
        r.root() catch |err| return if (err == error.OutOfMemory) err else null;
        return .{ .src = r.out.items, .at = r.at orelse return null };
    }

    const Trial = struct {
        s: *const State,
        units: []const Unit,
        on: []const bool,
        /// Each candidate adds one range of units to those already on.
        ranges: []const [2]usize,
        good: []bool,
        failed: []?anyerror,

        fn one(x: *const Trial, i: usize, w: *pool.WorkerCtx) void {
            x.try_(i, w.worker_id) catch |err| {
                x.failed[i] = err;
            };
        }

        fn try_(x: *const Trial, i: usize, lane: usize) !void {
            var arena = heap.ArenaAllocator.init(heap.smp_allocator);
            defer arena.deinit();
            const a = arena.allocator();
            const edits = try a.alloc(Edit, x.s.tree.len());
            @memset(edits, .keep);
            for (x.units, x.on, 0..) |u, on, k| {
                if (on or (k >= x.ranges[i][0] and k < x.ranges[i][1])) edits[@backingInt(u.node)] = u.edit;
            }
            const p = try x.s.print(a, edits) orelse return;
            if (p.src.len >= x.s.src.len and mem.eql(u8, p.src, x.s.src)) return;
            x.good[i] = try x.s.o.holds(lane, p.src, p.at, x.s.faults);
        }
    };

    fn round(s: *State, a: A, units: []const Unit, on: []const bool, ranges: []const [2]usize) ![]bool {
        const good = try a.alloc(bool, ranges.len);
        @memset(good, false);
        const failed = try a.alloc(?anyerror, ranges.len);
        @memset(failed, null);
        const trial: Trial = .{ .s = s, .units = units, .on = on, .ranges = ranges, .good = good, .failed = failed };
        if (s.o.workers) |p| p.parallelFor(ranges.len, &trial, Trial.one) else for (0..ranges.len) |i| {
            trial.try_(i, 0) catch |err| {
                failed[i] = err;
            };
        }
        for (failed) |f| if (f) |err| return err;
        return good;
    }

    /// Turns on as many units as the oracle allows: large groups first, then
    /// halves. Groups that pass alone are joined and asked once more.
    fn shrink(s: *State, units: []const Unit, what: S) !bool {
        if (units.len == 0) return false;
        const start = now();
        defer if (s.o.trace) {
            var sum: [2]usize = @splat(0);
            for (s.o.lanes) |l| sum = .{ sum[0] + l.asked, sum[1] + l.compiled };
            std.debug.print("{s}: {d} edits, {d} bytes left, {d} asked, {d} compiled so far, {d} ms\n", .{
                what,   units.len, s.src.len,
                sum[0], sum[1],    (now() - start) / 1_000_000,
            });
        };
        var arena = heap.ArenaAllocator.init(heap.smp_allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const on = try a.alloc(bool, units.len);
        @memset(on, false);
        var size = units.len;
        var any = false;
        while (true) {
            var ranges: ArrayList([2]usize) = .empty;
            var from: usize = 0;
            while (from < units.len) : (from += size) {
                const end = @min(units.len, from + size);
                if (mem.indexOfScalar(bool, on[from..end], false) != null) try ranges.append(a, .{ from, end });
            }
            const good = try s.round(a, units, on, ranges.items);
            var passed: ArrayList([2]usize) = .empty;
            for (ranges.items, good) |r, ok| if (ok) try passed.append(a, r);
            any = try s.join(a, units, on, passed.items) or any;
            if (size == 1) break;
            size = (size + 1) / 2;
        }
        if (any) try s.commit(a, units, on);
        return any;
    }

    fn join(s: *State, a: A, units: []const Unit, on: []bool, passed: []const [2]usize) anyerror!bool {
        if (passed.len == 0) return false;
        const trial = try a.dupe(bool, on);
        for (passed) |r| @memset(trial[r[0]..r[1]], true);
        const alone = mem.indexOfScalar(bool, on, true) == null and passed.len == 1;
        if (alone or (try s.round(a, units, trial, &.{.{ 0, 0 }}))[0]) {
            @memcpy(on, trial);
            return true;
        }
        if (passed.len == 1) return false;
        const left = try s.join(a, units, on, passed[0 .. passed.len / 2]);
        return try s.join(a, units, on, passed[passed.len / 2 ..]) or left;
    }

    fn commit(s: *State, a: A, units: []const Unit, on: []const bool) !void {
        const edits = try a.alloc(Edit, s.tree.len());
        @memset(edits, .keep);
        for (units, on) |u, x| {
            if (x) {
                edits[@backingInt(u.node)] = u.edit;
            }
        }
        const p = (try s.print(s.a, edits)).?;
        s.src = p.src;
        s.at = p.at;
        try s.load();
    }

    const Pass = enum { items, bodies, statements, parts, expressions, children, types };

    fn candidates(s: *const State, a: A, pass: Pass) ![]const Unit {
        var out: ArrayList(Unit) = .empty;
        try s.collect(a, &out, pass, .none);
        return out.items;
    }

    fn class(tag: t.Tag) enum { item, statement, expression, type_, pattern, other } {
        const n = @tagName(tag);
        if (mem.startsWith(u8, n, "item_")) return .item;
        if (mem.startsWith(u8, n, "stmt_") or tag == .arm) return .statement;
        if (mem.startsWith(u8, n, "expr_") or tag == .block or tag == .lit) {
            return if (tag == .expr_struct_field) .other else .expression;
        }
        if (mem.startsWith(u8, n, "ty_")) return .type_;
        if (mem.startsWith(u8, n, "pat_")) return if (tag == .pat_field) .other else .pattern;
        return .other;
    }

    const optional = [_]S{
        "vis",  "else_",    "guard", "init", "default", "trait", "discriminant",
        "base", "generics", "args",  "ret",  "output",  "body",  "value",
        "ty",   "sub",      "pat",
    };

    fn isOptional(comptime field: S) bool {
        @setEvalBranchQuota(100_000);
        return for (optional) |o| {
            if (mem.eql(u8, o, field)) break true;
        } else false;
    }

    fn collect(s: *const State, a: A, out: *ArrayList(Unit), pass: Pass, n: I) anyerror!void {
        switch (s.tree.get(n)) {
            inline else => |x, tag| {
                const P = @TypeOf(x);
                if (pass == .bodies and tag == .item_fn) {
                    // An opaque result needs a body that names its type.
                    if (n != s.item and x.body != .none) {
                        try out.append(a, .{
                            .node = x.body,
                            .edit = .{ .text = if (x.flags.is_const) "{ panic!() }" else "{ loop {} }" },
                        });
                    }
                }
                if (pass == .children and comptime class(tag) == .expression) {
                    inline for (comptime meta.fieldNames(P)) |f| {
                        if (@FieldType(P, f) == I) {
                            const c = @field(x, f);
                            if (c != .none and class(s.tree.tag(c)) == .expression) {
                                try out.append(a, .{ .node = n, .edit = .{ .child = c } });
                            }
                        } else if (@FieldType(P, f) == t.List) {
                            for (s.tree.list(@field(x, f))) |c| {
                                if (class(s.tree.tag(c)) == .expression) {
                                    try out.append(a, .{ .node = n, .edit = .{ .child = c } });
                                }
                                if (s.tree.tag(c) == .arm) {
                                    try out.append(a, .{ .node = n, .edit = .{ .child = s.tree.as(.arm, c).body } });
                                }
                                if (s.tree.tag(c) == .stmt_expr) {
                                    try out.append(a, .{
                                        .node = n,
                                        .edit = .{ .child = s.tree.as(.stmt_expr, c).value },
                                    });
                                }
                            }
                        }
                    }
                }
                inline for (comptime meta.fieldNames(P)) |f| {
                    if (@FieldType(P, f) == I) {
                        const c = @field(x, f);
                        if (c != .none) {
                            try s.offer(a, out, pass, c, false, comptime isOptional(f));
                            try s.collect(a, out, pass, c);
                        }
                    } else if (@FieldType(P, f) == t.List) {
                        for (s.tree.list(@field(x, f))) |c| {
                            try s.offer(a, out, pass, c, true, true);
                            try s.collect(a, out, pass, c);
                        }
                    }
                }
            },
        }
    }

    fn offer(s: *const State, a: A, out: *ArrayList(Unit), pass: Pass, n: I, listed: bool, droppable: bool) !void {
        const tag = s.tree.tag(n);
        const k = class(tag);
        switch (pass) {
            .bodies, .children => {},
            .items => if (listed and (k == .item or tag == .use_tree)) try out.append(a, .{ .node = n, .edit = .drop }),
            .statements => if (listed and k == .statement) try out.append(a, .{ .node = n, .edit = .drop }),
            .parts => if (droppable and
                k != .item and
                k != .statement and
                tag != .doc and
                tag != .segment and
                !(tag == .block and !listed and s.isBody(n))) try out.append(a, .{ .node = n, .edit = .drop }),
            .expressions => if (k == .expression and !s.diverges(n))
                try out.append(a, .{
                    .node = n,
                    .edit = .{
                        .text = if (s.evaluated[@backingInt(n)])
                            (if (tag == .block) "{ panic!() }" else "panic!()")
                        else if (tag == .block)
                            "{ loop {} }"
                        else
                            "loop {}",
                    },
                }),
            .types => switch (k) {
                .type_ => {
                    if (tag == .ty_self_implicit or s.isUnit(n)) return;
                    try out.append(a, .{ .node = n, .edit = .{ .text = "()" } });
                    if (s.inner(n)) |c| try out.append(a, .{ .node = n, .edit = .{ .child = c } });
                },
                .pattern => if (tag != .pat_wild and tag != .pat_rest)
                    try out.append(a, .{ .node = n, .edit = .{ .text = "_" } }),
                else => {},
            },
        }
    }

    /// The item's own body stays, or there is nothing left to refuse.
    fn isBody(s: *const State, n: I) bool {
        return s.tree.tag(s.item) == .item_fn and s.tree.as(.item_fn, s.item).body == n;
    }

    fn isUnit(s: *const State, n: I) bool {
        return s.tree.tag(n) == .ty_tuple and s.tree.as(.ty_tuple, n).elems.len == 0;
    }

    fn inner(s: *const State, n: I) ?I {
        return switch (s.tree.get(n)) {
            .ty_ref => |x| x.ty,
            .ty_ptr => |x| x.ty,
            .ty_slice => |x| x.elem,
            .ty_array => |x| x.elem,
            .ty_paren => |x| x.ty,
            .ty_path => |x| blk: {
                const segs = s.tree.list(s.tree.as(.path, x.path).segments);
                if (segs.len == 0) break :blk null;
                const args = s.tree.as(.segment, segs[segs.len - 1]).args;
                if (args == .none or s.tree.tag(args) != .angle_args) break :blk null;
                for (s.tree.list(s.tree.as(.angle_args, args).args)) |g| {
                    if (class(s.tree.tag(g)) == .type_) break :blk g;
                }
                break :blk null;
            },
            else => null,
        };
    }

    /// `loop {}` or a block of it.
    fn diverges(s: *const State, n: I) bool {
        return switch (s.tree.get(n)) {
            .expr_macro => |x| s.view.word(@backingInt(s.tree.token(x.path)))[0] == 'p' and x.args.start == x.args.end,
            .expr_loop => |x| s.tree.as(.block, x.body).stmts.len == 0,
            .block => |x| blk: {
                const l = s.tree.list(x.stmts);
                if (l.len == 0) break :blk true;
                if (l.len != 1 or s.tree.tag(l[0]) != .stmt_expr) break :blk false;
                const v = s.tree.as(.stmt_expr, l[0]).value;
                break :blk s.diverges(v);
            },
            else => false,
        };
    }

    /// Items that the function does not lead to, found through the resolved names.
    fn unreached(s: *const State, a: A) ![]const Unit {
        var front: session.Session = undefined;
        const c = s.o.crate(a, s.src, &front) catch return &.{};
        var reach: Reach = .{
            .a = a,
            .c = c,
            .tree = &s.tree,
            .owner = try a.alloc(I, s.tree.len()),
            .keep = try a.alloc(bool, s.tree.len()),
        };
        return reach.run(s.item);
    }

    fn run(s: *State) !void {
        {
            var arena = heap.ArenaAllocator.init(heap.smp_allocator);
            defer arena.deinit();
            const a = arena.allocator();
            _ = try s.shrink(try s.candidates(a, .bodies), "other bodies");
            _ = try s.shrink(try s.unreached(a), "unreached");
        }
        // Every repeated pass consumes at least one source byte. Worker speed never bounds the search.
        while (true) {
            const before = s.src.len;
            for (std.enums.values(Pass)) |p| {
                var arena = heap.ArenaAllocator.init(heap.smp_allocator);
                defer arena.deinit();
                _ = try s.shrink(try s.candidates(arena.allocator(), p), @tagName(p));
            }
            if (s.src.len >= before) return;
        }
    }
};

/// Which items the function needs, from the names that resolve to them.
const Reach = struct {
    a: A,
    c: *const Crate,
    tree: *const t.Tree,
    /// The innermost item around each node.
    owner: []I,
    keep: []bool,
    todo: ArrayList(I) = .empty,
    items: ArrayList(I) = .empty,

    fn isItem(tag: t.Tag) bool {
        return mem.startsWith(u8, @tagName(tag), "item_");
    }

    fn own(r: *Reach, n: I, by: I) !void {
        r.owner[@backingInt(n)] = by;
        const next = if (isItem(r.tree.tag(n))) n else by;
        if (next == n) try r.items.append(r.a, n);
        try r.each(n, struct {
            fn f(x: *Reach, c: I, o: I) anyerror!void {
                try x.own(c, o);
            }
        }.f, next);
    }

    fn each(r: *Reach, n: I, comptime f: fn (*Reach, I, I) anyerror!void, arg: I) anyerror!void {
        switch (r.tree.get(n)) {
            inline else => |x| inline for (comptime meta.fieldNames(@TypeOf(x))) |name| {
                const F = @FieldType(@TypeOf(x), name);
                if (F == I) {
                    if (@field(x, name) != .none) try f(r, @field(x, name), arg);
                } else if (F == t.List) for (r.tree.list(@field(x, name))) |c| try f(r, c, arg);
            },
        }
    }

    fn mark(r: *Reach, start: I) !void {
        var n = start;
        while (n != .none and !r.keep[@backingInt(n)]) : (n = r.owner[@backingInt(n)]) {
            r.keep[@backingInt(n)] = true;
            try r.todo.append(r.a, n);
        }
    }

    /// The item of this file that holds a definition, through macro output if need be.
    fn home(r: *const Reach, d: Def) ?I {
        if (d == Def.none or d.owner() != r.c.options.id) return null;
        var p = r.c.row(d).place;
        while (r.c.sources()[@backingInt(p.buffer)].from == .call) p = r.c.sources()[@backingInt(p.buffer)].from.call;
        // The crate's own tree has more nodes: attributes that cfg_attr made.
        if (p.node == .none or @backingInt(p.node) >= r.owner.len) return null;
        const n = if (isItem(r.tree.tag(p.node))) p.node else r.owner[@backingInt(p.node)];
        return if (n == .none) null else n;
    }

    fn target(r: *const Reach, n: I) ?Def {
        const res = r.c.path(.{ .buffer = @fromBackingInt(0), .node = n }) orelse return null;
        return switch (res.res) {
            .def, .self_type, .self_constructor => |d| d,
            else => null,
        };
    }

    fn visit(r: *Reach, n: I, _: I) anyerror!void {
        // An inner item is reached by its own name, and a container by none of its members.
        if (isItem(r.tree.tag(n))) {
            const by = r.owner[@backingInt(n)];
            const with = by != .none and switch (r.tree.tag(by)) {
                .item_trait, .item_impl => r.tree.tag(n) == .item_type or
                    r.tree.tag(by) == .item_trait or
                    r.tree.as(.item_impl, by).trait != .none,
                else => false,
            };
            if (with) try r.mark(n);
            return;
        }
        if (r.target(n)) |d| if (r.home(d)) |i| try r.mark(i);
        try r.each(n, visit, .none);
    }

    fn named(r: *Reach, n: I, _: I) anyerror!void {
        if (r.target(n)) |d| {
            if (r.home(d)) |i| {
                if (!r.keep[@backingInt(i)]) return error.NotKept;
            }
        }
        try r.each(n, named, .none);
    }

    fn run(r: *Reach, item: I) ![]const Unit {
        @memset(r.keep, false);
        @memset(r.owner, .none);
        for (r.tree.list(r.tree.as(.root, .none).items)) |n| try r.own(n, .none);
        try r.mark(item);
        while (true) {
            while (r.todo.pop()) |n| try r.each(n, visit, .none);
            // An impl can matter once its trait and its type are both kept.
            for (r.items.items) |n| {
                if (r.tree.tag(n) == .item_impl and !r.keep[@backingInt(n)]) {
                    const x = r.tree.as(.item_impl, n);
                    var ok = true;
                    for ([_]I{ x.trait, x.self }) |h| if (h != .none) r.named(h, .none) catch |err| {
                        if (err != error.NotKept) return err;
                        ok = false;
                    };
                    if (ok) try r.mark(n);
                }
            }
            if (r.todo.items.len == 0) break;
        }
        var out: ArrayList(Unit) = .empty;
        for (r.items.items) |n| switch (r.tree.tag(n)) {
            // An import may name what a kept item needs. The item pass decides.
            .item_macro_rules, .item_macro, .item_extern_crate => {},
            .item_use => try r.uses(&out, r.tree.as(.item_use, n).tree, n),
            else => if (!r.keep[@backingInt(n)]) try out.append(r.a, .{ .node = n, .edit = .drop }),
        };
        return out.items;
    }

    /// An import of something dropped goes with it.
    fn uses(r: *Reach, out: *ArrayList(Unit), n: I, whole: I) !void {
        const x = r.tree.as(.use_tree, n);
        if (x.kind == .nested) {
            for (r.tree.list(x.children)) |c| try r.uses(out, c, c);
            return;
        }
        const d = r.target(n) orelse return;
        const i = r.home(d) orelse return;
        if (!r.keep[@backingInt(i)]) try out.append(r.a, .{ .node = whole, .edit = .drop });
    }
};

/// A package with its dependencies, resolved on top of the library.
const Whole = struct {
    front: session.Session,
    root: *const Crate,
    db: *session.Database,

    fn load(w: *Whole, a: A, io: Io, lib: *const Library, dir: S) !void {
        var cache = try project.registry(a, io, graph.corpus_date);
        var replay = try Replay.open(a, io, std.fs.path.dirname(cache.src_dir).?, null);
        defer if (replay) |*r| r.close();
        const p = try project.Package.open(a, lib, &cache, if (replay) |*r| .{ .stored = r } else null, .{
            .dir = dir,
            .backing = heap.smp_allocator,
            .roots = &.{ std.fs.path.dirname(dir) orelse dir, cache.src_dir },
            .goal = .main,
        });
        w.front = p.front;
        w.root = p.plan.built[p.roots[0]].?;
        w.db = try a.create(session.Database);
        w.db.* = try w.front.queries(1);
    }

    fn flatten(w: *const Whole, a: A, item: defs.Place) !State.Printed {
        const base = w.front.libraries.len;
        const all = w.front.crates.items[base..];
        const paths = try a.alloc(S, all.len);
        for (all, paths, 0..) |c, *p, i| {
            const twice = for (all[0..i]) |o| {
                if (mem.eql(u8, o.options.name, c.options.name)) break true;
            } else false;
            p.* = if (c == w.root)
                "crate"
            else if (twice)
                try fmt.allocPrint(a, "crate::{s}_{d}", .{ c.options.name, i })
            else
                try fmt.allocPrint(a, "crate::{s}", .{c.options.name});
        }
        var out: ArrayList(u8) = .empty;
        var at: ?usize = null;
        for (0..all.len + 1) |i| {
            // The root first: its attributes open the file.
            if (i != 0 and all[i - 1] == w.root) continue;
            const c = if (i == 0) w.root else all[i - 1];
            var owners: std.AutoHashMapUnmanaged(defs.Place, Def) = .empty;
            for (0..c.rows.len) |j| {
                if (c.rows.items(.kind)[j] != .constructor) {
                    try owners.put(a, c.rows.items(.place)[j], try Def.init(c.options.id, @intCast(j)));
                }
            }
            const zero: rust.ids.Buffer = @fromBackingInt(0);
            var r: render.Render = .init(a, c.ast(zero), c.view(zero));
            r.flat = .{
                .base = base,
                .root = w.root.options.id,
                .paths = paths,
                .owners = &owners,
                .crate = c,
                .crates = all,
            };
            if (i == 0) r.want = item;
            if (i != 0) {
                try out.appendSlice(
                    a,
                    try fmt.allocPrint(a, "#[macro_use] pub mod {s} {{\n", .{paths[i - 1]["crate::".len..]}),
                );
                for (r.tree.list(r.tree.as(.root, .none).items)) |n| {
                    if (c.active(.{ .buffer = zero, .node = n })) {
                        try r.node(n);
                        try r.out.append(a, '\n');
                    }
                }
            } else try r.root();
            if (r.at) |p| at = out.items.len + p;
            try out.appendSlice(a, r.out.items);
            if (i != 0) try out.appendSlice(a, "}\n");
        }
        return .{ .src = out.items, .at = at orelse return error.GapItemInsideMacroOutput };
    }
};

fn pathOf(a: A, c: *const Crate, d: Def) !S {
    var parts: ArrayList(S) = .empty;
    var i = d;
    while (i != Def.none and i.index != 0) : (i = c.row(i).parent) {
        const row = c.row(i);
        const name = if (row.kind == .impl) try selfName(a, c, i) else c.text(row.name);
        if (name.len != 0) try parts.append(a, name);
    }
    mem.reverse(S, parts.items);
    return mem.join(a, "::", parts.items);
}

/// The last name in an impl's self type.
fn selfName(_: A, c: *const Crate, d: Def) !S {
    const p = c.row(d).place;
    const tree = c.ast(p.buffer);
    if (tree.tag(p.node) != .item_impl) return "";
    const self = tree.as(.item_impl, p.node).self;
    if (tree.tag(self) != .ty_path) return "";
    const segs = tree.list(tree.as(.path, tree.as(.ty_path, self).path).segments);
    return if (segs.len == 0) "" else c.view(p.buffer).word(@backingInt(tree.token(segs[segs.len - 1])));
}

fn find(a: A, c: *const Crate, b: *Bodies, item: S, w: *Io.Writer) !Def {
    if (item.len == 0) return error.EmptyItem;
    var found: ArrayList(Def) = .empty;
    const number = fmt.parseInt(u64, item, 16) catch null;
    var best: usize = std.math.maxInt(usize);
    for (0..c.rows.len) |i| {
        const d = try Def.init(c.options.id, @intCast(i));
        if (!rust.check.hasBody(c, d, c.row(d).kind)) continue;
        if (item[0] == '@') {
            const reason = try b.reason(d) orelse continue;
            if (!mem.eql(u8, reason, item[1..])) continue;
            const p = c.row(d).place;
            const size = extent(c.ast(p.buffer), p.node);
            if (size >= best) continue;
            best = size;
            found.clearRetainingCapacity();
            try found.append(a, d);
            continue;
        }
        const path = try pathOf(a, c, d);
        const suffix = mem.endsWith(u8, path, item) and (path.len == item.len or path[path.len - item.len - 1] == ':');
        // A definition number counts only the item: the crate's own number depends on the run.
        if (suffix or
            (item.len == 12 and number != null and @as(u32, @truncate(number.?)) == @as(u32, @truncate(d.raw()))))
        {
            try found.append(a, d);
        }
    }
    if (found.items.len == 1) return found.items[0];
    for (found.items) |d| try w.print("{x:0>12} {s}\n", .{ d.raw(), try pathOf(a, c, d) });
    return if (found.items.len == 0) error.NoSuchItem else error.AmbiguousItem;
}

fn extent(tree: *const t.Tree, n: I) usize {
    var total: usize = 1;
    switch (tree.get(n)) {
        inline else => |x| inline for (comptime meta.fieldNames(@TypeOf(x))) |name| {
            const F = @FieldType(@TypeOf(x), name);
            if (F == I) {
                if (@field(x, name) != .none) total += extent(tree, @field(x, name));
            } else if (F == t.List) {
                for (tree.list(@field(x, name))) |c| {
                    total += extent(tree, c);
                }
            }
        },
    }
    return total;
}

const Options = struct { rung: ladder.Rung = .bodies, jobs: u32 = 0, trace: bool = false };

pub fn command(_: A, io: Io, args: []const S, w: *Io.Writer) !u8 {
    var opts: Options = .{};
    var words: [2]S = undefined;
    var n: usize = 0;
    for (args) |arg| {
        if (mem.startsWith(u8, arg, "--rung=")) {
            opts.rung = meta.stringToEnum(ladder.Rung, arg["--rung=".len..]) orelse return error.UnknownRung;
        } else if (mem.startsWith(u8, arg, "--jobs=")) {
            opts.jobs = try fmt.parseInt(u32, arg["--jobs=".len..], 10);
        } else if (mem.eql(u8, arg, "--trace")) {
            opts.trace = true;
        } else if (mem.startsWith(u8, arg, "-")) {
            return error.UnknownFlag;
        } else {
            if (n == 2) return error.ExpectedRootAndItem;
            words[n] = arg;
            n += 1;
        }
    }
    if (n != 2) return error.ExpectedRootAndItem;
    return run(io, words[0], words[1], opts, w);
}

fn run(io: Io, root: S, item: S, opts: Options, w: *Io.Writer) !u8 {
    if (opts.rung != .bodies and opts.rung != .flow) return error.GapReduceRung;
    var arena = heap.ArenaAllocator.init(heap.smp_allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const start = now();
    const lease = if (opts.jobs == 1) null else try pool.acquirePool(io, opts.jobs);
    defer if (lease) |l| l.release();
    const lib = try a.create(Library);
    lib.* = try .load(a, a, io, .own, if (lease) |l| l.pool else null);
    const loaded = now();

    const lanes = try a.alloc(Lane, if (lease) |l| l.pool.threadCount() else 1);
    for (lanes) |*l| l.* = .{ .arena = .init(heap.smp_allocator) };
    defer for (lanes) |*l| l.arena.deinit();
    const dir = try fmt.allocPrint(a, "/tmp/blaze-reduce-{d}", .{@import("../store/gc.zig").processId()});
    try Io.Dir.cwd().createDirPath(io, dir);
    defer Io.Dir.cwd().deleteTree(io, dir) catch {};
    var o: Oracle = .{
        .a = a,
        .io = io,
        .lib = lib,
        .rustc = try std.fs.path.join(a, &.{ try @import("../rust/rustc.zig").toolchain(a, io), "bin", "rustc" }),
        .dir = dir,
        .edition = .rust2024,
        .cfg = .{},
        .env = &.{},
        .flow = opts.rung == .flow,
        .trace = opts.trace,
        .want = null,
        .lanes = lanes,
        .workers = if (lease) |l| l.pool else null,
    };

    var first: State.Printed = undefined;
    var name: S = undefined;
    if (mem.endsWith(u8, root, ".rs")) {
        const src = try Io.Dir.cwd().readFileAlloc(io, root, a, .limited(16 << 20));
        var front: session.Session = undefined;
        const c = try o.crate(a, src, &front);
        const db = try a.create(session.Database);
        db.* = try front.queries(1);
        var b: Bodies = undefined;
        try b.init(a, db, o.flow);
        const d = try find(a, c, &b, item, w);
        const p = c.row(d).place;
        if (@backingInt(p.buffer) != 0) return error.GapItemInsideMacroOutput;
        first = .{
            .src = src,
            .at = c.sources()[0].tokens.starts.?.at(@backingInt(nameToken(c.ast(p.buffer), p.node).?)),
        };
        o.want = try b.reason(d);
        name = try pathOf(a, c, d);
    } else {
        const whole = try a.create(Whole);
        try whole.load(a, io, lib, try Io.Dir.cwd().realPathFileAlloc(io, root, a));
        o.edition = whole.root.options.edition;
        o.cfg = whole.root.expansion_only.cfg;
        o.env = whole.root.expansion_only.env;
        var b: Bodies = undefined;
        try b.init(a, whole.db, o.flow);
        const d = try find(a, whole.root, &b, item, w);
        o.want = try b.reason(d) orelse {
            try w.print("{s}: no fault at {t}\n", .{ item, opts.rung });
            return 1;
        };
        name = try pathOf(a, whole.root, d);
        first = try whole.flatten(a, whole.root.row(d).place);
    }

    const v = o.ours(a, first.src, first.at) catch |err|
        return stop(w, io, first.src, "our reading of the one-file program fails", @errorName(err));
    const r = try o.theirs(a, first.src, 0);
    if (o.want) |want| {
        if (!v.reached) return stop(w, io, first.src, "the one-file program lost the item", name);
        if (v.reason == null or !mem.eql(u8, v.reason.?, want)) {
            return stop(w, io, first.src, "in one file the reason changes to", v.reason orelse "none");
        }
        if (!r.ok) return stop(w, io, first.src, "rustc refuses the one-file program", r.line);
    } else {
        if (r.ok) return stop(w, io, first.src, "nothing to reduce", "rustc and we both accept it");
        if (r.code.len == 0) return stop(w, io, first.src, "rustc refuses it without an error code", r.line);
        o.code = r.code;
    }

    var s: State = .{
        .a = a,
        .o = &o,
        .src = first.src,
        .at = first.at,
        .faults = v.faults,
        .symbols = lib.front.symbols,
    };
    try s.load();
    const ready = now();
    try s.run();
    const done = now();
    var total: Lane = .{ .arena = undefined };
    for (lanes) |l| {
        total.asked += l.asked;
        total.compiled += l.compiled;
        total.ours += l.ours;
        total.theirs += l.theirs;
    }
    try w.print("// {s}: {s}\n// {d} of {d} bytes. {d} candidates, {d} to rustc. {d} ms library, {d} ms crate, {d} ms reduction ({d} ms ours, {d} ms rustc, on {d} threads)\n{s}", .{
        name,                           o.want orelse o.code,         s.src.len,
        first.src.len,                  total.asked,                  total.compiled,
        (loaded - start) / 1_000_000,   (ready - loaded) / 1_000_000, (done - ready) / 1_000_000,
        total.ours / 1_000_000,         total.theirs / 1_000_000,     lanes.len,
        mem.trimStart(u8, s.src, "\n"),
    });
    return 0;
}

fn stop(w: *Io.Writer, io: Io, src: S, what: S, why: S) !u8 {
    const file = "/tmp/blaze-reduce-failed.rs";
    try Io.Dir.cwd().writeFile(io, .{ .sub_path = file, .data = src });
    try w.print("not reduced: {s}: {s}\nthe program is in {s}\n", .{ what, why, file });
    return 2;
}
