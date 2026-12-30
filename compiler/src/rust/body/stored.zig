//! The one home of a checked body. A definition is lowered and checked once per database;
//! the bodies rung, closure signatures, borrow checking and instances all read that result.
//!
//! What a result depends on, and so what a key that outlives the database has to hold:
//! - the definition's syntax after expansion, with every name in it resolved. This includes the
//!   anonymous constants inside, which are checked with it, and the traits in scope at each block;
//! - the edition of its crate and its `recursion_limit` (`recursion.zig`);
//! - each item answer the check read, by (definition, topic): `types/cache.zig` answers them all;
//! - each lookup in the impl index, by its key and not by what it found: a new impl changes an
//!   answer that was empty;
//! - the value of each constant that a type names, and so the bodies that evaluation read;
//! - `obligations`, which is set for the whole database.
//! `types/reads.zig` records them for the program's own crates, so that `reuse.zig` can tell which bodies
//! an edit leaves right. Terms and symbols are ids of the session's interners.
//!
//! A body of the library belongs to the library's database, which every program of a run shares. The
//! rules of Rust let it depend on nothing above: the library was checked before any program existed.
//! `types/cache.zig` holds the check to that.
const std = @import("std");
const hir = @import("hir.zig");
const typed = @import("typed.zig");
const Refusal = @import("../state.zig").Refusal;
const ids = @import("../ids.zig");
const ty = @import("../types/ty.zig");
const query = @import("../types/query.zig");
const show = @import("../types/show.zig");
const memo = @import("../types/cache.zig");
const squeeze = @import("../../fast/squeeze.zig");
const portable = @import("../types/portable.zig");
const Def = ids.Def;
const Closure = @import("../items/signature.zig").Closure;
const CrateDatabase = @import("../items/mod.zig").CrateDatabase;
const Worker = CrateDatabase.Worker;
const Solved = @import("../types/solve/root.zig").Cache;
const Left = checking.Left;
const error_set = @import("../items/error_set.zig");
const lowering = @import("lower/mod.zig");
const checking = @import("check/mod.zig");
const A = std.mem.Allocator;
const Str = []const u8;
const fold = @import("../types/fold.zig");
const ArrayList = std.ArrayList;
const heap = std.heap;
const mem = std.mem;
const meta = std.meta;

/// The error argument after inference, including an inferred union.
pub fn failure(q: *Worker, ts: ty.Types, output: ty.Ty) ?ty.Ty {
    if (ts.tag(output) != .adt) return null;
    const adt = ts.get(output).adt;
    if (adt.def != (error_set.result(q) orelse return null)) return null;
    const args = ts.items(adt.args);
    return if (args.len == 2) args[1].term() else null;
}

pub const Checked = union(enum) {
    body: Kept,
    /// The program is wrong here, or uses something the checker has no support for. Never empty, the first found first.
    faults: []const Fault,
    refused: Refused,

    /// `ty_nodes` and `capabilities` are empty: only the check reads them.
    pub const Body = struct { h: hir.Body, t: typed.Typed };
    /// Everyone who opens a stored body. Whoever is new here has to say in `owing` which bodies it reads, and an open
    /// by a reader that a body does not expect fails whether its bytes are still there or not.
    pub const Reader = enum { judge, contracts, graph, graph_in_const, closures, suspended, instances, file };
    pub const Readers = struct {
        bits: Bits,

        pub const Bits = @Int(.unsigned, mem.alignForward(usize, std.enums.values(Reader).len, 8));
        pub const all: Bits = std.math.maxInt(Bits);

        pub fn of(who: std.enums.EnumFieldStruct(Reader, bool, null)) Readers {
            var bits: Bits = 0;
            inline for (comptime std.enums.values(Reader)) |r| {
                if (@field(who, @tagName(r))) {
                    bits |= bit(r);
                }
            }
            return .{ .bits = bits };
        }

        fn bit(r: Reader) Bits {
            return @as(Bits, 1) << @backingInt(r);
        }
    };
    /// A body as it waits for its readers. Flow reads it once or twice in a run, so it is kept squeezed, with
    /// what others ask without opening it.
    pub const Kept = struct {
        /// Empty once every reader has been here.
        bytes: Str,
        /// The readers still to come. Only `Database.passing` has bodies that not all may read.
        owed: std.atomic.Value(Readers.Bits) = .init(Readers.all),
        /// The file that has `bytes`, with numbers of its own. No image has one.
        from: ?*portable.Record = null,
        /// Of `hir.Body`.
        unrolled: u32,
        has_contracts: bool = false,
        /// Whether the type of a part names a projection, which only the arguments decide.
        projects: bool,
        opaque_defs: []const typed.Opaque,
        /// Whether items can ask about closures in it.
        closures: bool,
        /// The types that the check gave the anonymous constants inside. Whoever maps the body gives them again.
        expects: []const Expect = &.{},
        /// The opaque types that its expressions name. See `flow/endless.zig`.
        hides: []const Def,

        pub const Expect = struct { def: Def, ty: ty.Ty };
        pub const unsaved = .{ "from", "owed" };

        /// The body in the memory of `a`, for `reader`, who calls `leave` after its last look.
        pub fn open(k: *const Kept, a: A, reader: Reader) (portable.Record.Error || error{GapPassedBody})!Body {
            if (k.owed.load(.acquire) & Readers.bit(reader) == 0) return error.GapPassedBody;
            if (k.from) |record| return record.one(a, Body, k.bytes);
            var r: squeeze.Reader = .{ .by = {}, .bytes = k.bytes };
            return r.one(a, Body);
        }

        /// `reader` does not open it again. The last one frees it.
        pub fn leave(kept: *const Kept, db: *const CrateDatabase, reader: Reader) void {
            const passing = db.passing orelse return;
            if (passing.until == .file or kept.from != null) return;
            // A stored answer is read by many and changed only here.
            const k: *Kept = @constCast(kept);
            const before = k.owed.fetchAnd(~Readers.bit(reader), .acq_rel);
            if (before != Readers.bit(reader)) return;
            passing.until.readers.free(k.bytes);
            k.bytes = &.{};
        }

        /// What a reader that looks once needs.
        pub fn take(
            k: *const Kept,
            a: A,
            db: *const CrateDatabase,
            reader: Reader,
        ) (portable.Record.Error || error{GapPassedBody})!Body {
            defer k.leave(db, reader);
            return k.open(a, reader);
        }

        /// What the bytes in a file or an image hold.
        pub const squeezed = [_]type{ Front, Body };
        pub const Front = struct {
            has_contracts: bool,
            unrolled: u32,
            projects: bool,
            opaque_defs: []const typed.Opaque,
            closures: bool,
            expects: []const Expect,
            hides: []const Def,
        };

        /// What is known without opening it.
        pub fn outside(k: *const Kept) Front {
            return .{
                .has_contracts = k.has_contracts,
                .unrolled = k.unrolled,
                .projects = k.projects,
                .opaque_defs = k.opaque_defs,
                .closures = k.closures,
                .expects = k.expects,
                .hides = k.hides,
            };
        }

        pub fn write(k: *const Kept, w: *portable.Writer, scratch: A, item: u32) !void {
            const body = try k.open(scratch, .file);
            var front = w.bytes(scratch);
            try front.one(Front, &k.outside());
            var rest = w.bytes(scratch);
            try rest.one(Body, &body);
            try w.row(item, .checked, &.{ front.bytes.items, rest.bytes.items });
        }

        /// `a` lives as long as the answer, whose bytes stay in the file.
        pub fn read(r: *portable.Record, a: A, item: u32) portable.Record.Error!?Kept {
            const found = r.find(item, .checked) orelse return null;
            const front = try r.one(a, Front, found.front);
            const out: Kept = .{
                .bytes = found.rest,
                .from = r,
                .has_contracts = front.has_contracts,
                .unrolled = front.unrolled,
                .projects = front.projects,
                .opaque_defs = front.opaque_defs,
                .closures = front.closures,
                .expects = front.expects,
                .hides = front.hides,
            };
            if (squeeze.marked) {
                // Opened once, so that later nobody finds that it cannot be read.
                var arena = heap.ArenaAllocator.init(r.ts.allocator());
                defer arena.deinit();
                _ = out.open(arena.allocator(), .file) catch |err| switch (err) {
                    error.GapPassedBody => unreachable,
                    else => |e| return e,
                };
            }
            return out;
        }
    };
    /// `typed.Fault` with its types as text, because they can name variables of the check.
    pub const Fault = struct {
        origin: hir.Origin,
        /// `typed.Fault.body`.
        body: Def,
        record_hint: Str = "",
        replacement: ids.Symbol = .empty,
        code: typed.Code,
        left: Str,
        right: Str,
        name: ids.Symbol,
        member: bool,
        implied_by: Def = .none,
        wrapper: Wrapper = .none,
        capture: ?ty.Ty = null,

        /// For who asks for the body and leaves this at its own definition.
        pub fn reason(f: Fault, a: A) A.Error!Str {
            return Refusal.write(a, @tagName(f.code), f.left);
        }
    };
    pub const Refused = struct {
        err: anyerror,
        /// The first fault that a query reported during the check.
        cause: ?memo.Fault,
        /// What the failure comes from, reported during the check or before.
        why: ?memo.Fault = null,

        fn blame(r: Refused) ?memo.Fault {
            return r.why orelse r.cause;
        }

        /// Reports the cause again, unless this read ran the check and so has just reported it.
        /// `prior` is the number of faults before the read.
        pub fn recall(r: Refused, q: *Worker, prior: usize) A.Error!void {
            if (q.faults.items.len == prior) if (r.cause) |f| try q.note(f);
            q.why = r.blame();
        }

        /// The refusal of a question about `owner` that its body answers.
        pub fn answer(r: Refused, q: *Worker, owner: Def) query.Error {
            const err = q.failed(owner, r.err);
            if (r.err == error.Reported) q.why = r.blame();
            return err;
        }

        /// For a caller that shows every fault of the worker: the cause is among them once.
        pub fn list(r: Refused, q: *Worker) A.Error!void {
            q.why = r.blame();
            const cause = r.cause orelse return;
            for (q.faults.items) |f| {
                if (f.same(cause)) return;
            }
            try q.note(cause);
        }
    };
};

/// `error.Cycle` when the check of `d` is what asks.
pub fn checked(q: *Worker, d: Def) query.Error!*const Checked {
    return @ptrCast(@alignCast(try q.checked(d)));
}

/// Memory that a worker's checks share. A check can need the value of a constant, whose body is
/// checked meanwhile, so it is emptied only between outermost checks.
pub const Room = struct {
    /// Of `solved` and of the room itself: tables of megabytes for each worker, which are not worth keeping.
    tables: heap.ArenaAllocator,
    solved: Solved,
    arena: heap.ArenaAllocator,
    local: ty.Types.Local,
    depth: u32,

    pub fn enter(q: *Worker) A.Error!*Room {
        const room: *Room = if (q.checker) |known| @ptrCast(@alignCast(known)) else new: {
            const backing = q.query_scratch orelse q.a;
            var tables: heap.ArenaAllocator = .init(backing);
            errdefer tables.deinit();
            const room = try tables.allocator().create(Room);
            room.solved = .{
                .wide = try .create(tables.allocator()),
                .sources = if (q.reads != null) try .create(tables.allocator(), .wide) else null,
            };
            room.arena = .init(backing);
            room.depth = 0;
            try room.local.init(backing);
            // Nothing takes from it after this.
            room.tables = tables;
            q.checker = room;
            break :new room;
        };
        if (room.depth == 0) {
            _ = room.arena.reset(.{ .retain_with_limit = @import("../../fast/arena.zig").scratch_kept });
            // Its memory grows in chunks, and the bodies after this one find most of its terms there.
            if (room.local.next_chunk.load(.monotonic) > 64) {
                const backing = room.local.allocator();
                room.local.deinit();
                room.local.init(backing) catch |err| {
                    var tables = room.tables;
                    room.arena.deinit();
                    q.checker = null;
                    tables.deinit();
                    return err;
                };
            }
        }
        room.depth += 1;
        return room;
    }
};

/// Frees what the checks and the constants in types used, of the worker and of those below that it borrowed. Results
/// stay.
pub fn release(q: *Worker) void {
    if (q.lent) |w| release(w);
    q.giveBack();
    if (q.evaluator_memory) |memory| {
        for (memory) |*arena| arena.deinit();
        (q.query_scratch orelse q.a).destroy(memory);
        q.evaluator_memory = null;
        q.evaluator = null;
    }
    const room: *Room = @ptrCast(@alignCast(q.checker orelse return));
    std.debug.assert(room.depth == 0);
    var tables = room.tables;
    room.arena.deinit();
    room.local.deinit();
    q.checker = null;
    tables.deinit();
}

/// Releases the workers that programs above `db` used. None of these programs runs any more.
pub fn dismiss(db: *CrateDatabase) void {
    for (db.idle.items) |w| release(w);
    db.idle = .empty;
    if (db.above) |above| above.dismiss(db);
}

/// A check of the body of one definition in the room of a worker.
pub const Stay = struct {
    room: *Room,
    ts: ty.Types,
    /// An outer check may have lent the worker its own interner.
    crate: ids.Crate,
    lender: ty.Types,

    pub fn begin(q: *Worker, d: Def) A.Error!Stay {
        const room = try Room.enter(q);
        defer {
            q.current = d.owner();
            q.types = q.db.types;
        }
        return .{
            .room = room,
            .ts = .{ .global = q.db.types.global, .local = &room.local },
            .crate = q.current,
            .lender = q.types,
        };
    }

    pub fn end(s: Stay, q: *Worker) void {
        q.current = s.crate;
        q.types = s.lender;
        s.room.depth -= 1;
    }
};

/// Computes the answer of the topic `checked`.
pub fn compute(q: *Worker, d: Def) query.Error!query.Stored {
    // Who keeps what a check read has to run it.
    if (q.reads == null) {
        if (q.db.recordOf(d, .checked)) |record| {
            if (try record.miss(?Checked.Kept, Checked.Kept.read(record, q.a, d.index))) |found| {
                for (found.expects) |x| try q.expectOf(d, x.def, x.ty);
                const out = try q.a.create(Checked);
                out.* = .{ .body = found };
                return .{ .kind = .checked, .body = out, .final = true, .mapped = true };
            }
        }
    }
    if (@import("builtin").is_test) _ = q.db.checks[q.db.position(d)].fetchAdd(1, .monotonic);
    const at: Stay = try .begin(q, d);
    defer at.end(q);
    const room = at.room;
    const ts = at.ts;
    const mark = q.mark();
    const cycles = q.cycles;
    const out = try q.a.create(Checked);
    var final = true;
    if (run(room.arena.allocator(), ts, q, d, &room.solved)) |b| {
        if (b.t.faults.len == 0) {
            // The room's interner is emptied, so a term of it must not get out.
            if (!lent(b.t)) {
                var kept = try pack(q.a, if (q.db.passing) |p| p.of(d, .graph) else q.a, room.arena.allocator(), ts, b);
                var expects: ArrayList(Checked.Kept.Expect) = .empty;
                try expected(q, room.arena.allocator(), d, &expects);
                if (q.db.passing) |passing| switch (passing.until) {
                    .readers => |r| kept.owed = .init(owing(q, d, b, r.judged[d.crate]).bits),
                    .file => {},
                };
                kept.expects = try q.a.dupe(Checked.Kept.Expect, expects.items);
                out.* = .{ .body = kept };
            } else out.* = .{ .refused = .{ .err = error.GapUnsettledBody, .cause = null } };
        } else {
            out.* = .{ .faults = try spelled(q, ts, d, b.t.faults) };
            final = q.cycles == cycles;
        }
    } else |err| {
        if (err == error.OutOfMemory) return error.OutOfMemory;
        // A body with a fault says no errors, so there is no signature to check it against.
        if (try unsaid(room.arena.allocator(), ts, q, d, &room.solved, err)) |faults| {
            q.forget(mark);
            out.* = .{ .faults = try spelled(q, ts, d, faults) };
        } else out.* = .{ .refused = .{ .err = err, .cause = q.since(mark), .why = q.behind(err) } };
        final = q.cycles == cycles and err != error.Cycle;
    }
    // A failure that met a cycle depends on where the cycle was entered, so it is not remembered.
    return .{ .kind = .checked, .body = out, .final = final };
}

/// The faults of a body for which `errors` was refused, which are why its check ended with `err`.
fn unsaid(a: A, ts: ty.Types, q: *Worker, d: Def, solved: *Solved, err: anyerror) A.Error!?[]const typed.Fault {
    if (err != error.Reported or q.kind(d) != .fn_ and q.kind(d) != .assoc_fn) return null;
    const hole = error_set.hole(q, d) catch |e| return if (e == error.OutOfMemory) error.OutOfMemory else null;
    if (hole == null) return null;
    const found = leave(a, ts, q, d, solved) catch |e| return if (e == error.OutOfMemory) error.OutOfMemory else null;
    return switch (found) {
        .faults => |faults| faults,
        .errors => null,
    };
}

// One insertion, deletion, substitution or adjacent transposition.
pub fn nearName(a: Str, b: Str) bool {
    if (a.len > b.len) return nearName(b, a);
    if (b.len - a.len > 1) return false;
    var i: usize = 0;
    while (i < a.len and a[i] == b[i]) i += 1;
    if (a.len != b.len) return mem.eql(u8, a[i..], b[i + 1 ..]);
    if (i == a.len) return false;
    return mem.eql(u8, a[i + 1 ..], b[i + 1 ..]) or
        (i + 1 < a.len and a[i] == b[i + 1] and a[i + 1] == b[i] and mem.eql(u8, a[i + 2 ..], b[i + 2 ..]));
}

fn recordHint(q: *Worker, ts: ty.Types, f: typed.Fault, left: Str, right: Str) A.Error!Str {
    if (f.record_owner != .empty and f.name != .empty) {
        const owner = q.text(f.record_owner);
        const field = q.text(f.name);
        const print = std.fmt.allocPrint;
        if (f.code == .not_a_struct_field) {
            if (f.replacement != .empty) {
                return print(q.a, "`{s}` has no field `{s}`. Did you mean `{s}`?", .{
                    owner,
                    field,
                    q.text(f.replacement),
                });
            }
            return print(q.a, "`{s}` has no field `{s}`", .{ owner, field });
        }
        if (f.code == .missing_field) return print(q.a, "missing field `{s}` of `{s}`", .{ field, owner });
        if (f.code == .private_member) return print(q.a, "field `{s}` of `{s}` is private", .{ field, owner });
        if (f.code == .duplicate_field) return print(q.a, "field `{s}` of `{s}` is given twice", .{ field, owner });
        if (f.code == .mismatched_types) {
            return print(q.a, "field `{s}` of `{s}` expects `{s}`, found `{s}`", .{ field, owner, right, left });
        }
    }
    switch (f.exit) {
        .failure => return "an exit gives the value here: write `fail e` to return an error, not `Err(e)`",
        .value => return "an exit gives the value here: write `x`, not `Ok(x)`",
        .no, .other => {},
    }
    if (f.code != .mismatched_types or ts.tag(f.a) != .tuple or ts.tag(f.b) != .tuple) return "";
    const actual = ts.get(f.a).tuple.names;
    const wanted = ts.get(f.b).tuple.names;
    if (actual == .empty or wanted == .empty or actual == wanted) return "";
    return fieldDifference(q.a, q.text(actual), q.text(wanted));
}

fn fieldDifference(a: A, actual: Str, wanted: Str) A.Error!Str {
    var out: ArrayList(u8) = .empty;
    var missing = false;
    var want = mem.tokenizeScalar(u8, wanted, ',');
    while (want.next()) |name| {
        var have = mem.tokenizeScalar(u8, actual, ',');
        while (have.next()) |given| {
            if (mem.eql(u8, given, name)) break;
        } else {
            try out.appendSlice(a, if (missing) ", " else "missing fields ");
            try out.appendSlice(a, name);
            missing = true;
        }
    }
    var have = mem.tokenizeScalar(u8, actual, ',');
    var unknown = false;
    while (have.next()) |given| {
        var options = mem.tokenizeScalar(u8, wanted, ',');
        var near: ?Str = null;
        while (options.next()) |name| {
            if (mem.eql(u8, given, name)) break;
            if (near == null and nearName(given, name)) near = name;
        } else {
            if (out.items.len != 0) try out.appendSlice(a, ". ");
            try out.appendSlice(a, "unknown field ");
            try out.appendSlice(a, given);
            if (near) |name| {
                try out.appendSlice(a, ", did you mean ");
                try out.appendSlice(a, name);
                try out.append(a, '?');
            }
            unknown = true;
        }
    }
    if (unknown) {
        try out.appendSlice(a, " Available fields are ");
        try out.appendSlice(a, wanted[1..]);
    }
    return out.toOwnedSlice(a);
}

test "record field errors list omissions and suggest a transposition" {
    const a = std.testing.allocator;
    const msg = try fieldDifference(a, ",widht", ",height,width");
    defer a.free(msg);
    try std.testing.expectEqualStrings(
        "missing fields height, width. unknown field widht, did you mean width? Available fields are height,width",
        msg,
    );
}

fn leftText(q: *Worker, ts: ty.Types, f: typed.Fault) A.Error!Str {
    if (f.code == .sealed_field or f.code == .private_type or f.code == .newer_method) return q.text(f.name);
    const shown = try text(q, ts, f.a);
    if (f.code == .unsatisfied_bound and ts.tag(f.a) == .each_field) {
        const base = ts.items(ts.get(f.a).each_field.args)[0].term();
        if (ts.tag(base) == .param and ts.get(base).param.name != .empty)
            return mem.concat(q.a, u8, &.{ "add `where ", shown, "` to the caller" });
    }
    return shown;
}

fn spelled(q: *Worker, ts: ty.Types, d: Def, faults: []const typed.Fault) A.Error![]const Checked.Fault {
    const out = try q.a.alloc(Checked.Fault, faults.len);
    for (out, faults) |*to, f| {
        std.debug.assert(f.body != Def.none);
        const left = try leftText(q, ts, f);
        const right = if (f.code == .end_error) q.text(f.name) else try text(q, ts, f.b);
        to.* = .{
            .origin = f.origin,
            .body = f.body,
            .code = f.code,
            .left = left,
            .record_hint = try recordHint(q, ts, f, left, right),
            .replacement = f.replacement,
            .implied_by = f.implied_by,
            .right = right,
            .name = f.name,
            .member = f.member,
            .wrapper = Wrapper.forFault(q, ts, d, f),
            .capture = if (f.code == .moved_capture and f.a != ty.Term.err and !f.a.isLocal()) f.a else null,
        };
    }
    return out;
}

fn leave(a: A, ts: ty.Types, q: *Worker, d: Def, solved: *Solved) anyerror!Left {
    return analyze(.errors, a, ts, q, d, solved);
}

/// The errors that the body of `d` returns, as one type: what `_` in its `Result<T, _>` stands for.
pub fn errors(q: *Worker, d: Def) query.Error!ty.Ty {
    const at: Stay = try .begin(q, d);
    defer at.end(q);
    const found = leave(at.room.arena.allocator(), at.ts, q, d, &at.room.solved) catch |err| return switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        error.Cycle => error.Cycle,
        else => q.failed(d, err),
    };
    const list = switch (found) {
        .errors => |list| list,
        .faults => |fs| {
            const f = fs[0];
            const reason = try Refusal.write(q.a, @tagName(f.code), try leftText(q, at.ts, f));
            return q.inBody(d, f.body, f.code.state(), reason);
        },
    };
    for (list) |t| if (try nameless(at.room.arena.allocator(), at.ts, t))
        return q.failAt(
            d,
            try error_set.hole(q, d) orelse .none,
            "E0121 an error of this function has a type without a name, which no caller can write: give it a type with one",
        );
    return switch (list.len) {
        0 => .never,
        1 => list[0],
        else => @import("../items/unions.zig").merged(q, d, list),
    };
}

/// Whether `t` has the type of a function, a closure or a coroutine in it.
fn nameless(a: A, ts: ty.Types, t: ty.Ty) A.Error!bool {
    var walk: struct {
        a: A,
        ts: ty.Types,
        found: bool = false,
        seen: std.AutoHashMapUnmanaged(ty.Term, void) = .empty,

        pub fn visit(w: *@This(), x: ty.Term) anyerror!ty.Term {
            if (w.found or (try w.seen.getOrPut(w.a, x)).found_existing) return x;
            w.found = switch (w.ts.tag(x)) {
                .closure, .coroutine, .coroutine_closure, .fn_def => true,
                else => false,
            };
            return if (w.found) x else fold.mapChildren(w.ts, x, w);
        }
    } = .{ .a = a, .ts = ts };
    _ = walk.visit(t) catch return error.OutOfMemory;
    return walk.found;
}

/// Whether constants or inherited overflow checks run another graph of `d` than the crate's own code does: with the
/// overflow checks that its own code has not.
pub fn twice(q: *Worker, d: Def) bool {
    return (q.kind(d) == .fn_ or q.kind(d) == .assoc_fn) and !@import("written.zig").overflows(q, d);
}

/// Who will read the body `b` of `d`, in a program that keeps bodies for its readers only.
fn owing(q: *Worker, d: Def, b: Checked.Body, judged: bool) Checked.Readers {
    return .of(.{
        .judge = judged,
        .contracts = b.h.hasContracts(),
        .graph = true,
        // The first graph takes this back where one serves both: whether it does is not asked for each body.
        .graph_in_const = q.kind(d) == .fn_ or q.kind(d) == .assoc_fn,
        .closures = b.t.closures.len != 0,
        .suspended = for (b.t.closures) |cl| {
            if (cl.coroutine != null or cl.task.len != 0) break true;
        } else false,
        .instances = (q.db.quotes and b.t.closures.len != 0) or b.h.unrolled != 0 or q.db.obligations,
        .file = false,
    });
}

/// Reads the body at `row` from its file from now on, or keeps it in memory that stays. `bytes` are those of the file.
pub fn settle(a: A, db: *CrateDatabase, row: usize, record: ?*portable.Record, bytes: ?Str) A.Error!void {
    const kept = held(db, row) orelse return;
    kept.from = if (bytes != null) record.? else null;
    kept.bytes = bytes orelse try a.dupe(u8, kept.bytes);
}

/// The body at `row` if no file has it.
fn held(db: *CrateDatabase, row: usize) ?*Checked.Kept {
    const answer = db.memo.found(.checked, row) orelse return null;
    const known: *Checked = @ptrCast(@alignCast(@constCast(answer.body)));
    return if (known.* == .body and known.body.from == null) &known.body else null;
}

pub fn run(a: A, ts: ty.Types, q: *Worker, d: Def, solved: *Solved) anyerror!Checked.Body {
    return analyze(.body, a, ts, q, d, solved);
}

const Purpose = enum { body, errors };

fn analyze(
    comptime purpose: Purpose,
    a: A,
    ts: ty.Types,
    q: *Worker,
    d: Def,
    solved: *Solved,
) anyerror!(if (purpose == .body) Checked.Body else Left) {
    const home = q.bodySource(d);

    const h = try a.create(hir.Body);
    // Each retry fixes at least one source site. Check the expansion from scratch
    // so only the chosen calls leave obligations.
    var choices: lowering.Choices = .{};
    while (true) {
        choices.pending.clearRetainingCapacity();
        h.* = try lowering.lowerWithChoices(a, home, d, home.symbols, &choices);
        if (purpose == .errors) return checking.leaving(a, ts, q, h, solved, &choices) catch |err| {
            if (err == error.RelowerBody) continue;
            return err;
        };
        const result = checking.checkWithChoices(a, ts, q, h, solved, &choices) catch |err| {
            if (err == error.RelowerBody) continue;
            return err;
        };
        return .{ .h = h.*, .t = result };
    }
}

/// Keep the relation while both terms are still live. Two items can print the same name.
pub const Wrapper = enum {
    none,
    ok,
    some,
    propagate,
    receiver,
    cell_option,
    file_only,

    fn forFault(q: *Worker, ts: ty.Types, d: Def, f: typed.Fault) Wrapper {
        const mismatch = f.code == .mismatched_types;
        // `Err(e)?` would have the type and not the meaning.
        if (f.exit == .failure or f.exit == .value) return .none;
        if (!mismatch and f.code != .no_method and f.code != .no_field and f.code != .not_dereferencable) return .none;
        if (mismatch) {
            const relation = of(q, ts, f.a, f.b);
            if (relation != .propagate) return relation;
        }
        const actual = containerKind(q, ts, f.a);
        if (actual == .none) return .none;
        const output = containerKind(q, ts, f.output);
        // The generated entry point returns an io::Result. A missing Option
        // there becomes a cell error. A nested function keeps its own residual.
        if (actual == .some and
            output == .ok and
            !f.closure and
            q.parent(d) == q.db.crates.inReuseKey()[d.crate].table.root and
            mem.eql(u8, q.text(q.name(d)), "main"))
        {
            return .cell_option;
        }
        if (output != actual) return if (mismatch) .file_only else .none;
        // The trial checks FromResidual and the operation on the payload.
        return if (mismatch) .propagate else .receiver;
    }

    fn of(q: anytype, ts: ty.Types, actual: ty.Term, want: ty.Term) Wrapper {
        if (actual == ty.Term.err or want == ty.Term.err) return .none;
        const wrap = outer(q, ts, want, actual);
        if (wrap != .none) return wrap;
        return if (outer(q, ts, actual, want) != .none) .propagate else .none;
    }

    fn outer(q: anytype, ts: ty.Types, container: ty.Term, value: ty.Term) Wrapper {
        if (ts.tag(container) != .adt) return .none;
        const adt = ts.get(container).adt;
        const args = ts.items(adt.args);
        if (args.len == 0 or !matches(ts, args[0].term(), value)) return .none;
        return containerKind(q, ts, container);
    }

    fn containerKind(q: anytype, ts: ty.Types, container: ty.Term) Wrapper {
        if (container == ty.Term.err or ts.tag(container) != .adt) return .none;
        const def = ts.get(container).adt.def;
        if (q.lang(.Ok)) |d| if (q.parent(d) == def) return .ok;
        if (q.lang(.Some)) |d| if (q.parent(d) == def) return .some;
        return .none;
    }

    fn matches(ts: ty.Types, payload: ty.Term, value: ty.Term) bool {
        if (payload == value) return true;
        if (ts.tag(value) != .infer) return false;
        const kind = ts.get(value).infer.kind;
        return switch (ty.primOf(payload) orelse return false) {
            .bool, .char, .str, .never => false,
            .i8, .i16, .i32, .i64, .i128, .isize, .u8, .u16, .u32, .u64, .u128, .usize => kind == .int,
            .f16, .f32, .f64, .f128 => kind == .float,
        };
    }
};

fn text(q: *Worker, ts: ty.Types, t: ty.Term) A.Error!Str {
    if (t == ty.Term.err) return "";
    var out: std.Io.Writer.Allocating = .init(q.a);
    defer out.deinit();
    show.write(&out.writer, ts, q, t) catch return error.OutOfMemory;
    return q.a.dupe(u8, out.written());
}

fn pack(a: A, passing: A, scratch: A, ts: ty.Types, b: Checked.Body) A.Error!Checked.Kept {
    var kept = b;
    kept.h.ty_nodes = &.{};
    kept.h.capabilities = &.{};
    kept.t.ty_nodes = &.{};
    const projects = for ([_][]const ty.Ty{ kept.t.expr_ty, kept.t.pat_ty, kept.t.local_ty }) |column| {
        if (for (column) |t| {
            if (ts.flags(t).has_alias) break true;
        } else false) break true;
    } else false;
    var w: squeeze.Writer = .{ .by = {}, .a = scratch };
    try w.one(Checked.Body, &kept);
    return .{
        .bytes = try passing.dupe(u8, w.bytes.items),
        .has_contracts = kept.h.hasContracts(),
        .unrolled = kept.h.unrolled,
        .projects = projects,
        .closures = kept.t.closures.len != 0,
        .opaque_defs = try a.dupe(typed.Opaque, kept.t.opaque_defs),
        .hides = try hidden(a, scratch, ts, &kept.t),
    };
}

/// The constants inside `d` that have a type from their use, in the order of the source.
fn expected(q: *Worker, a: A, d: Def, out: *ArrayList(Checked.Kept.Expect)) A.Error!void {
    // The library's have none: see `expectOf`.
    if (q.db.base) |b| if (d.crate < b.offsets.len) return;
    for (q.children(d)) |x| switch (q.kind(x)) {
        .closure, .anon_const => {
            const t: ty.Ty = @fromBackingInt(q.db.expected[q.db.position(x)].load(.acquire));
            if (q.kind(x) == .anon_const and t != ty.Term.err) try out.append(a, .{ .def = x, .ty = t });
            try expected(q, a, x, out);
        },
        else => {},
    };
}

/// The opaque types that the expressions of a body name, each once: what `Kept.hides` is.
fn hidden(a: A, scratch: A, ts: ty.Types, t: *const typed.Typed) A.Error![]const Def {
    if (t.closures.len == 0 and t.opaque_defs.len == 0) return &.{};
    var names: Names = .{ .a = scratch, .ts = ts };
    for (t.expr_ty) |x| _ = names.visit(x) catch return error.OutOfMemory;
    return a.dupe(Def, names.found.keys());
}

const Names = struct {
    a: A,
    ts: ty.Types,
    seen: std.AutoHashMapUnmanaged(ty.Term, void) = .empty,
    found: std.array_hash_map.Auto(Def, void) = .empty,

    pub fn visit(n: *Names, t: ty.Term) anyerror!ty.Term {
        if (!n.ts.flags(t).has_alias or (try n.seen.getOrPut(n.a, t)).found_existing) return t;
        if (n.ts.tag(t) == .alias and n.ts.get(t).alias.kind == .opaque_) {
            try n.found.put(n.a, n.ts.get(t).alias.def, {});
        }
        return fold.mapChildren(n.ts, t, n);
    }
};

/// Whether `v` names a term of the check's own interner.
pub fn lent(v: anytype) bool {
    const V = @TypeOf(v);
    if (V == ty.Term) return v.isLocal();
    switch (@typeInfo(V)) {
        .pointer => |p| {
            if (comptime !terms(p.child)) return false;
            if (p.size == .one) return lent(v.*);
            for (v) |x| if (lent(x)) return true;
            return false;
        },
        .optional => return if (v) |x| lent(x) else false,
        .@"struct" => {
            inline for (comptime meta.fieldNames(V)) |name| {
                if (comptime terms(@FieldType(V, name))) {
                    if (lent(@field(v, name))) return true;
                }
            }
            return false;
        },
        .@"union" => switch (v) {
            inline else => |x| return if (comptime terms(@TypeOf(x))) lent(x) else false,
        },
        else => return false,
    }
}

fn terms(comptime V: type) bool {
    @setEvalBranchQuota(10_000);
    if (V == ty.Term) return true;
    switch (@typeInfo(V)) {
        .pointer => |p| return terms(p.child),
        .optional => |o| return terms(o.child),
        .@"struct", .@"union" => {
            inline for (comptime meta.fieldNames(V)) |name| if (terms(@FieldType(V, name))) return true;
            return false;
        },
        else => return false,
    }
}

/// Whether values of `V` hold memory of the check.
fn points(comptime V: type) bool {
    @setEvalBranchQuota(10_000);
    switch (@typeInfo(V)) {
        .pointer => return true,
        .optional => |o| return points(o.child),
        .array => |x| return points(x.child),
        .@"struct", .@"union" => {
            inline for (comptime meta.fieldNames(V)) |name| if (points(@FieldType(V, name))) return true;
            return false;
        },
        else => return false,
    }
}

/// The same value in memory of its own, without room to grow.
pub fn copy(a: A, v: anytype) A.Error!@TypeOf(v) {
    const V = @TypeOf(v);
    if (comptime !points(V)) return v;
    switch (@typeInfo(V)) {
        .pointer => |p| switch (p.size) {
            .slice => {
                if (v.len == 0) return &.{};
                const out = try a.dupe(p.child, v);
                if (comptime points(p.child)) {
                    for (out) |*x| {
                        x.* = try copy(a, x.*);
                    }
                }
                return out;
            },
            .one => {
                const out = try a.create(p.child);
                out.* = try copy(a, v.*);
                return out;
            },
            else => @compileError("a stored body cannot hold " ++ @typeName(V)),
        },
        .optional => return if (v) |x| try copy(a, x) else null,
        .array => {
            var out = v;
            for (&out) |*x| x.* = try copy(a, x.*);
            return out;
        },
        .@"struct" => {
            var out = v;
            inline for (comptime meta.fieldNames(V)) |name| @field(out, name) = try copy(a, @field(v, name));
            return out;
        },
        .@"union" => switch (v) {
            inline else => |x, tag| return @unionInit(V, @tagName(tag), try copy(a, x)),
        },
        else => comptime unreachable,
    }
}

/// The checked body of `owner`, for a question that has no answer without it.
pub fn sound(q: *Worker, owner: Def) query.Error!*const Checked.Kept {
    return switch ((try checked(q, owner)).*) {
        .body => |*b| b,
        .faults => |fs| q.inBody(owner, fs[0].body, fs[0].code.state(), try fs[0].reason(q.a)),
        .refused => |r| r.answer(q, owner),
    };
}

fn taken(q: *Worker, captures: []const typed.Capture) !ty.List {
    const args = try q.a.alloc(ty.Arg, captures.len);
    defer q.a.free(args);
    for (captures, args) |cap, *arg| arg.* = .of(.ty, cap.ty);
    return q.db.types.list(args);
}

/// What items ask about closures: only the checked body of their owner knows it.
pub fn closures(q: *Worker, owner: Def) query.Error![]const Closure {
    const kept = try sound(q, owner);
    if (!kept.closures) return &.{};
    var arena = heap.ArenaAllocator.init(q.query_scratch orelse q.a);
    defer arena.deinit();
    const body = kept.take(arena.allocator(), q.db, .closures) catch |err|
        return if (err == error.OutOfMemory) error.OutOfMemory else q.failed(owner, err);
    var out: ArrayList(Closure) = try .initCapacity(q.a, body.t.closures.len);
    for (body.t.closures) |cl| {
        const task = if (cl.task.len != 0) cl.task[0] else cl;
        try out.append(q.a, .{
            .def = cl.def,
            .value = .{
                .kind = cl.kind,
                .signature = .{
                    .regions = cl.signature.regions,
                    .sig = cl.signature.sig,
                    .constness = cl.signature.constness,
                    .bound = cl.signature.bound,
                    .has_self = false,
                },
                .captures = try taken(q, cl.captures),
                .moved = cl.moved,
            },
            .coroutine = if (task.coroutine) |kind|
                .{
                    .kind = kind,
                    .resume_ty = task.resume_ty,
                    .yield_ty = task.yield_ty,
                    .output = task.return_ty,
                    .captures = try taken(q, task.captures),
                    .taken = try copy(q.a, cl.taken),
                }
            else
                null,
        });
        if (cl.moved == null) continue;
        var other = out.items[out.items.len - 1];
        const captures = try taken(q, cl.task[1].captures);
        other.def = cl.task[1].def;
        other.value = .{ .kind = .fn_once, .signature = other.value.signature, .captures = captures };
        other.coroutine.?.captures = captures;
        other.coroutine.?.taken = &.{};
        try out.append(q.a, other);
    }
    mem.sortUnstable(Closure, out.items, {}, Closure.before);
    return out.items;
}

/// `Kept.hides` of the body of `d`. One that is refused is refused where it stands, and names none.
pub fn opaques(q: *Worker, d: Def) query.Error![]const Def {
    return switch ((try checked(q, d)).*) {
        .body => |*kept| kept.hides,
        .faults, .refused => &.{},
    };
}

/// The type that a body gives the opaque type `def`, in the parameters that name `def`.
pub fn revealed(q: *Worker, def: Def) query.Error!ty.Ty {
    return reveal(q, def) catch |err| switch (err) {
        error.OutOfMemory => error.OutOfMemory,
        error.Cycle => error.Cycle,
        else => q.failed(def, err),
    };
}

/// `revealed` with the name of what failed.
pub fn reveal(q: *Worker, def: Def) anyerror!ty.Ty {
    const owner = query.definer(q, def) orelse return error.GapOpaqueDefinition;
    switch (q.kind(owner)) {
        // For a trait's method, what its own body gives: the impl that `Self` selects can have another.
        .fn_, .assoc_fn => return (try valueOf(q, owner, def)).ty,
        .type_alias => {},
        else => return error.GapOpaqueDefinition,
    }
    var known: ?ty.Ty = null;
    for (q.opaqueOwners(owner)) |d| {
        const t = try aliased(q, d, def, try q.identity(owner));
        if (known) |k| if (k != t) return error.GapOpaqueInstantiation;
        known = t;
    }
    return known orelse error.GapOpaqueDefinition;
}

/// What the body of `owner` itself gives the opaque type `def`.
pub fn hides(q: *Worker, owner: Def, def: Def) anyerror!ty.Ty {
    return (try valueOf(q, owner, def)).ty;
}

fn valueOf(q: *Worker, owner: Def, def: Def) anyerror!typed.Opaque {
    switch ((try checked(q, owner)).*) {
        .body => |*b| for (b.opaque_defs) |found| if (found.def == def) return found,
        .faults => |fs| return q.inBody(owner, fs[0].body, fs[0].code.state(), try fs[0].reason(q.a)),
        .refused => |r| return r.answer(q, owner),
    }
    return error.GapOpaqueDefinition;
}

/// The value that `owner` gives the opaque type `def` of an alias. It is in the parameters of `owner`,
/// and the names that `owner` gave the alias's own say which of `args` each is.
fn aliased(q: *Worker, owner: Def, def: Def, args: ty.List) anyerror!ty.Ty {
    const ts = q.types;
    const found = try valueOf(q, owner, def);
    const named = ts.items(found.args orelse return error.GapOpaqueDefinition);
    const given = ts.items(args);
    if (named.len != given.len) return error.GapOpaqueDefinition;
    const own = ts.items(try q.identity(owner));
    if (own.len != (try q.generics(owner)).count()) return error.GapOpaqueDefinition;
    const out = try q.a.alloc(ty.Arg, own.len);
    defer q.a.free(out);
    for (out, own) |*slot, param| {
        // The body's check refused a value with a parameter that the alias does not name, so this one is not in it.
        slot.* = if (param.sort == .region) .of(.region, .re_erased) else param;
        if (param.sort != .region) {
            for (named, given) |name, arg| {
                if (name.term() == param.term()) {
                    slot.* = arg;
                }
            }
        }
    }
    return fold.subst(ts, found.ty, try ts.list(out));
}

test "rust E0308 needs the language variant and matching payload" {
    const t = std.testing;
    const Q = struct {
        fn lang(_: @This(), comptime item: query.LangItem) ?Def {
            return .{ .crate = 0, .index = if (item == .Some) 1 else 2 };
        }

        fn parent(_: @This(), variant: Def) ?Def {
            return .{ .crate = 0, .index = variant.index + 2 };
        }
    };
    const global = try t.allocator.create(ty.Global);
    defer t.allocator.destroy(global);
    try global.init(t.allocator);
    defer global.deinit();
    const ts: ty.Types = .{ .global = global };
    const data: ty.Term = .prim(.i32);
    const args = try ts.list(&.{.of(.ty, data)});
    const option = try ts.make(.{ .adt = .{ .def = .{ .crate = 0, .index = 3 }, .args = args } });
    const result = try ts.make(.{ .adt = .{
        .def = .{ .crate = 0, .index = 4 },
        .args = try ts.list(&.{ .of(.ty, data), .of(.ty, .unit) }),
    } });
    const other = try ts.make(.{ .adt = .{ .def = .{ .crate = 0, .index = 5 }, .args = args } });
    try t.expect(Wrapper.of(Q{}, ts, data, option) == .some);
    try t.expect(Wrapper.of(Q{}, ts, data, result) == .ok);
    try t.expect(Wrapper.of(Q{}, ts, result, data) == .propagate);
    try t.expect(Wrapper.of(Q{}, ts, data, other) == .none);
    try t.expect(Wrapper.of(Q{}, ts, .unit, result) == .none);
}
