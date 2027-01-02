//! Packages that this compiler checked in full, so that a second `blaze check` with nothing changed answers before it
//! reads the library or any crate. A record has every file that the check read or looked for; one for each place in a
//! fixed table, so they need no cleaning. Losing one costs one check.
//!
//! A source file whose tokens are the same as before counts as unchanged, unless something could see more than those:
//! who asked for a line or for the spaces between tokens, or included the text. A procedural macro that wants its place
//! asks for the line, and one that was given all files of its package leaves no record.
const std = @import("std");
const files = @import("files.zig");
const project = @import("package.zig");
const publication = @import("../store/publication.zig");
const add = @import("../store/file_hash.zig").add;
const Uses = @import("replay.zig").Uses;
const Team = @import("../fast/team.zig").Team;
const tokensOf = @import("../rust/syntax/source.zig").digest;
const Crate = @import("../rust/names/crate.zig").Crate;
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const Hash = std.crypto.hash.Blake3;
const Identity = files.Witness.Identity;
const ArrayList = std.ArrayList;
const StringHashMapUnmanaged = std.StringHashMapUnmanaged;
const mem = std.mem;
const fs = std.fs;
const heap = std.heap;
const slots = 1 << 12;
const Head = extern struct {
    /// Of all that follows.
    sum: [32]u8 = undefined,
    key: [32]u8,
    count: u64,
    /// Bytes of `Uses` in JSON, which come first.
    uses: u64,
    unchecked_lints: u64,
    /// Whether built outputs are settled too (`0` for `check` and frontend-only build records).
    outputs_settled: u64 = 0,
};

/// After the name of a file and a zero.
const Row = extern struct {
    is: Identity,
    tokens: [32]u8,
    kind: Kind,

    pub const Kind = enum(u64) {
        /// Nothing was there.
        missing,
        /// Each byte counts.
        file,
        /// `tokens` stands for it.
        tokens,
        /// A program that a build wrote.
        program,
        /// A source of which only `Crate.lines` see more than its tokens. Each byte counts, but `splice.zig` can edit
        /// it.
        lines,

        /// One that the tests of a build start.
        started,
        /// Code for a running program.
        module,

        /// Whether the check goes on from what an earlier one read when only such files changed.
        pub fn editable(k: Kind) bool {
            return switch (k) {
                .tokens, .lines => true,
                .missing, .file, .program, .started, .module => false,
            };
        }

        /// Outputs written by a build rather than source inputs read by the front end.
        pub fn isOutput(k: Kind) bool {
            return switch (k) {
                .program, .started, .module => true,
                .missing, .file, .tokens, .lines => false,
            };
        }
    };
};

/// What a build wrote.
pub const Programs = struct {
    /// What was asked for.
    made: []const S = &.{},
    /// The package's own programs, which its tests start.
    started: []const S = &.{},
    /// What running programs load.
    modules: []const S = &.{},
};

pub const Settled = struct {
    io: Io,
    home: S,
    slot: u16,
    key: [32]u8,
    /// What the record said of each file, for the tokens of those that `keep` finds unchanged. It does not say what
    /// changed: only `Held` does.
    known: StringHashMapUnmanaged(Row) = .empty,
    /// What `holds` found that a build wrote.
    built: Programs = .{},
    /// A check with no errors can still owe the user a warning on every hit.
    unchecked_lints: bool = false,
    /// Whether the loaded record also settled built output files.
    outputs_settled: bool = false,
    /// Front-end plain sources snapshotted before lowering queries line numbers for panic locations.
    noted_plain: ?StringHashMapUnmanaged(Source) = null,

    /// `base` is the key of the library's names, and `by` the compiler. Files and what the library's own scripts left
    /// are not part of the key, but in the record. `build` says what was built, and is empty for a check.
    pub fn of(
        io: Io,
        home: S,
        base: [32]u8,
        by: [32]u8,
        ready: *const project.Ready,
        dir: S,
        file: ?S,
        build: S,
    ) Settled {
        const plan = &ready.plan;
        var name = Hash.init(.{});
        for ([_]S{ dir, file orelse "", build }) |s| add(&name, s);
        var first: [32]u8 = undefined;
        name.final(&first);
        var h = Hash.init(.{});
        for ([_]S{ "settled check 8", &base, &by, &first, if (plan.printed) |p| p.dir else "" }) |s| add(&h, s);
        for (ready.keys, plan.needed) |*key, needed| add(&h, if (needed) key else "");
        // What a macro answers follows from its program, its tokens and the files that the record has.
        if (plan.macros) |m| {
            for ([_]?*const @TypeOf(m.*){ m, if (m.own) |own| own.macros else null }) |given| {
                const macros = given orelse continue;
                add(&h, macros.tools);
                for (macros.ids) |*id| add(&h, if (id.*) |*x| x else "");
            }
        }
        var key: [32]u8 = undefined;
        h.final(&key);
        return .{ .io = io, .home = home, .slot = mem.readInt(u16, first[0..2], .little) % slots, .key = key };
    }

    fn path(s: Settled, a: A) !S {
        return std.fmt.allocPrint(a, "{s}/.blaze/store/settled-1/{x:0>3}", .{ s.home, s.slot });
    }

    /// All files of a check without a fault, each compared with what it is now. Only `holds` makes one, after it looked
    /// at every file, so nobody can take a comparison that was given up for one that found nothing.
    pub const Compared = struct {
        /// Every file that the check read or looked for.
        files: StringHashMapUnmanaged(Row),
        /// Those of `files` that say something else now. Empty when reusing an unchanged build for unread tests.
        edited: StringHashMapUnmanaged(void),
    };
    pub const Held = union(enum) { no, edited: Compared, yes };

    /// Whether the check with this key found nothing, and none of its files changed since, or only sources. `corpus`
    /// has the outputs of the library's scripts, and `reader` reads the sources of the package.
    pub fn holds(s: *Settled, a: A, corpus: S, reader: files.Reader, team: Team) !Held {
        const bytes = try publication.read(s.io, Io.Dir.cwd(), try s.path(a), a, .@"1") orelse return .no;
        if (bytes.len < @sizeOf(Head)) return .no;
        const head = mem.bytesToValue(Head, bytes[0..@sizeOf(Head)]);
        if (!mem.eql(u8, &head.key, &s.key) or !mem.eql(u8, &head.sum, &sum(bytes[32..]))) return .no;
        if (head.unchecked_lints > 1 or head.outputs_settled > 1) return error.CorruptCheckRecord;
        s.unchecked_lints = head.unchecked_lints == 1;
        s.outputs_settled = head.outputs_settled == 1;
        const count = std.math.cast(usize, head.count) orelse return error.CorruptCheckRecord;
        if (count > bytes.len / @sizeOf(Row)) return error.CorruptCheckRecord;
        const rows = try a.alloc(struct { file: S, at: usize, row: Row }, count);
        const looks = try a.alloc(files.Witness.Known, count);
        if (head.uses > bytes.len - @sizeOf(Head)) return error.CorruptCheckRecord;
        var at: usize = @sizeOf(Head) + @as(usize, @intCast(head.uses));
        const uses = std.json.parseFromSliceLeaky(Uses, a, bytes[@sizeOf(Head)..at], .{}) catch
            return error.CorruptCheckRecord;
        if (!try uses.current(a, s.io, corpus)) return .no;
        for (rows, looks) |*row, *x| {
            const end = mem.findScalarPos(u8, bytes, at, 0) orelse return error.CorruptCheckRecord;
            if (bytes.len - end - 1 < @sizeOf(Row)) return error.CorruptCheckRecord;
            row.* = .{
                .file = bytes[at..end],
                .at = end + 1,
                .row = mem.bytesToValue(Row, bytes[end + 1 ..][0..@sizeOf(Row)]),
            };
            x.* = .{ .file = row.file, .is = if (row.row.kind == .missing) null else row.row.is };
            at = end + 1 + @sizeOf(Row);
        }
        if (at != bytes.len) return error.CorruptCheckRecord;
        try files.Witness.compare(a, s.io, looks, team);
        try s.known.ensureTotalCapacity(a, @intCast(rows.len));
        for (rows) |row| s.known.putAssumeCapacity(row.file, row.row);
        var again = false;
        var output_changed = false;
        for (rows, looks) |row, x| {
            if (x.changed) {
                again = true;
                if (row.row.kind.isOutput()) {
                    output_changed = true;
                } else if (!row.row.kind.editable()) {
                    return .no;
                }
            }
        }
        if (!again) {
            var made: ArrayList(S) = .empty;
            var started: ArrayList(S) = .empty;
            var modules: ArrayList(S) = .empty;
            for (rows) |row| switch (row.row.kind) {
                .program => try made.append(a, row.file),
                .started => try started.append(a, row.file),
                .module => try modules.append(a, row.file),
                .missing, .file, .tokens, .lines => {},
            };
            s.built = .{ .made = made.items, .started = started.items, .modules = modules.items };
            return .yes;
        }
        var edited: StringHashMapUnmanaged(void) = .empty;
        for (rows, looks) |*row, x| {
            if (x.changed) {
                if (row.row.kind.isOutput()) continue;
                var witness: files.Witness = .{ .a = a, .io = s.io };
                var again_ = reader;
                again_.witness = &witness;
                if (row.row.kind == .lines) {
                    try edited.put(a, row.file, {});
                    continue;
                }
                // Whoever checks it reads it again and says why it cannot be read.
                const text_ = again_.ofAny(a, row.file) catch |err| return if (err == error.OutOfMemory) err else .no;
                const tokens = try tokensOf(a, text_) orelse return .no;
                if (!mem.eql(u8, &tokens, &row.row.tokens)) {
                    try edited.put(a, row.file, {});
                    continue;
                }
                row.row.is = witness.files.get(row.file).?.?;
                bytes[row.at..][0..@sizeOf(Row)].* = mem.toBytes(row.row);
            }
        }
        if (edited.count() != 0 or output_changed) return .{ .edited = .{ .files = s.known, .edited = edited } };
        bytes[0..32].* = sum(bytes[32..]);
        try publication.write(s.io, Io.Dir.cwd(), try s.path(a), &.{bytes}, .{ .kind = .private, .make_path = true });
        return .yes;
    }

    /// `bytes` are null where the crate is from an image and nobody read the file.
    const Source = struct { bytes: ?S, lines: bool = false };

    /// The files that their tokens stand for in all of `crates`, but for `lines`, by name. Not for a check with
    /// `Macros.sawAll`.
    fn plain(a: A, crates: []const *const Crate) !StringHashMapUnmanaged(Source) {
        var out: StringHashMapUnmanaged(Source) = .empty;
        for (crates) |c| {
            var texts = c.texts.iterator();
            while (texts.next()) |entry| {
                const x = entry.value_ptr;
                if (c.sources()[@backingInt(entry.key_ptr.*)].from == .file) {
                    if (x.bytes != null or !x.fixed) try out.put(a, x.file, .{ .bytes = x.bytes });
                }
            }
        }
        for (crates) |c| {
            for (c.raw.items) |file| _ = out.remove(file);
            var texts = c.texts.valueIterator();
            while (texts.next()) |x| {
                if (x.placed) |placed| {
                    if (placed.load(.monotonic)) {
                        _ = out.remove(x.file);
                    }
                }
            }
            var lines = c.lines.keyIterator();
            while (lines.next()) |file| {
                if (out.getPtr(c.texts.getPtr(file.*).?.file)) |x| {
                    x.lines = true;
                }
            }
        }
        return out;
    }

    /// Snapshots front-end plain sources before code generation calls `Crate.find` for panic locations.
    pub fn noteSources(s: *Settled, a: A, crates: []const *const Crate) !void {
        s.noted_plain = try plain(a, crates);
    }

    /// Only for a check that found and skipped nothing. With `built`, the programs of a build, a source file's tokens
    /// cannot stand for it because a program embeds line numbers, so editable sources are marked `.lines` instead.
    pub fn keep(
        s: *const Settled,
        a: A,
        uses: Uses,
        w: *const files.Witness,
        crates: []const *const Crate,
        built: ?Programs,
    ) !void {
        try s.write(a, uses, w, crates, built, built != null);
    }

    /// Records the front-end file manifest of a build whose outputs could not be settled (e.g. external linking,
    /// skipped unchanged test binaries, or a downstream codegen error), so the companion `ProgramImage` stays usable
    /// without short-circuiting output rebuilds.
    pub fn keepFrontend(
        s: *const Settled,
        a: A,
        uses: Uses,
        w: *const files.Witness,
        crates: []const *const Crate,
    ) !void {
        try s.write(a, uses, w, crates, null, true);
    }

    fn write(
        s: *const Settled,
        a: A,
        uses: Uses,
        w: *const files.Witness,
        crates: []const *const Crate,
        built: ?Programs,
        embed_lines: bool,
    ) !void {
        if (w.unsure) return;
        const shapes = s.noted_plain orelse try plain(a, crates);
        var out: ArrayList(u8) = .empty;
        const library = try std.json.Stringify.valueAlloc(a, uses, .{});
        try out.appendSlice(a, mem.asBytes(&Head{
            .key = s.key,
            .count = w.files.count() + if (built) |b| b.made.len + b.started.len + b.modules.len else 0,
            .uses = library.len,
            .unchecked_lints = @intFromBool(s.unchecked_lints),
            .outputs_settled = @intFromBool(built != null),
        }));
        try out.appendSlice(a, library);
        for (w.files.keys(), w.files.values()) |file, is| {
            try out.appendSlice(a, file);
            try out.append(a, 0);
            var row = mem.zeroes(Row);
            if (is) |x| {
                row.is = x;
                row.kind = .file;
                if (shapes.get(file)) |source| {
                    if (embed_lines or source.lines) {
                        row.kind = .lines;
                    } else {
                        const old = s.known.get(file);
                        if (if (old != null and old.?.kind == .tokens and std.meta.eql(old.?.is, x))
                            old.?.tokens
                        else if (source.bytes) |b|
                            try tokensOf(a, b)
                        else
                            null) |tokens|
                        {
                            row.kind = .tokens;
                            row.tokens = tokens;
                        }
                    }
                }
            }
            try out.appendSlice(a, mem.asBytes(&row));
        }
        if (built) |b| {
            inline for (.{
                .{ b.made, Row.Kind.program },
                .{ b.started, Row.Kind.started },
                .{ b.modules, Row.Kind.module },
            }) |kind| {
                for (kind[0]) |file| {
                    try out.appendSlice(a, file);
                    try out.append(a, 0);
                    var row = mem.zeroes(Row);
                    row.is = .of(try Io.Dir.cwd().statFile(s.io, file, .{}));
                    row.kind = kind[1];
                    try out.appendSlice(a, mem.asBytes(&row));
                }
            }
        }
        out.items[0..32].* = sum(out.items[32..]);
        try publication.write(s.io, Io.Dir.cwd(), try s.path(a), &.{out.items}, .{
            .kind = .private,
            .make_path = true,
        });
    }

    fn sum(bytes: S) [32]u8 {
        var out: [32]u8 = undefined;
        Hash.hash(bytes, &out, .{});
        return out;
    }
};

test "rust.check a package is settled until a file that its check read or missed changes" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.createDirPath(t.io, "app/src");
    try tmp.dir.createDirPath(t.io, "dep/src/part");
    try tmp.dir.createDirPath(t.io, "assets");
    const Write = struct { S, S };
    const all = [_]Write{
        .{ "Cargo.toml", "[workspace]\nmembers=['app']\n" },
        .{
            "app/Cargo.toml",
            "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n[dependencies]\ndep={path='../dep'}\n",
        },
        .{ "dep/Cargo.toml", "[package]\nname='dep'\nversion='1.0.0'\nedition='2021'\n" },
        .{ "app/src/main.rs", "fn main() { dep::f() }" },
        .{ "dep/src/lib.rs", "mod part; pub fn f() {}" },
        .{ "dep/src/part/mod.rs", "" },
    };
    for (all) |f| try tmp.dir.writeFile(t.io, .{ .sub_path = f[0], .data = f[1] });
    const macros =
        "#[rustc_builtin_macro] macro_rules! line { () => {} } #[rustc_builtin_macro] macro_rules! concat { () => {} } #[rustc_builtin_macro] macro_rules! include_str { () => {} }\n";
    // Each case starts from a record of the state before it.
    for ([_]struct {
        write: ?Write = null,
        delete: ?S = null,
        base: u8 = 0,
        asked: bool = false,
        settled: bool = false,
    }{
        .{ .settled = true },
        .{ .write = .{ "app/src/main.rs", "fn main() { dep::f(); }" } },
        // As long as before.
        .{ .write = .{ "dep/src/lib.rs", "mod part; pub fn g() {}" } },
        .{ .write = .{ "dep/src/part.rs", "" } },
        .{ .delete = "dep/src/part/mod.rs" },
        .{ .write = .{ "dep/Cargo.toml", "[package]\nname='dep'\nversion='1.0.1'\nedition='2021'\n" } },
        .{ .base = 1 },
        // Nothing says any more whether the library's script still has the same program.
        .{ .asked = true },
        // Nothing reads it.
        .{ .write = .{ "dep/src/other.rs", "" }, .settled = true },
        // The same tokens. The file afterwards is the one that the record has.
        .{ .write = .{ "app/src/main.rs", "// one\nfn main() {\n dep::f(); }" }, .settled = true },
        .{ .write = .{ "app/src/main.rs", "/// one\nfn main() {\n dep::f(); }" } },
        // Without the library, which has the macros.
        .{ .write = .{ "app/src/main.rs", macros ++ "fn main() { line!(); dep::f(); }" } },
        .{ .write = .{ "app/src/main.rs", "\n" ++ macros ++ "fn main() { line!(); dep::f(); }" } },
        .{ .write = .{ "dep/src/lib.rs", "// another file\nmod part; pub fn g() {}" }, .settled = true },
        .{ .write = .{ "app/src/main.rs", macros ++ "fn main() { include_str!(\"../../dep/src/lib.rs\"); }" } },
        .{ .write = .{ "dep/src/lib.rs", "// its text is read\nmod part; pub fn g() {}" } },
        .{ .write = .{
            "app/src/main.rs",
            macros ++ "fn main() { concat!(include_str!(\"../../dep/src/lib.rs\")); }",
        } },
        .{ .write = .{ "dep/src/lib.rs", "mod part; pub fn g() {}" } },
        // Of no package.
        .{ .write = .{ "assets/a.txt", "one" }, .settled = true },
        .{ .write = .{ "assets/b.txt", "one" }, .settled = true },
        .{ .write = .{ "app/src/main.rs", macros ++ "fn main() { include_str!(\"../../assets/a.txt\"); }" } },
        .{ .write = .{ "assets/b.txt", "two" }, .settled = true },
        .{ .write = .{ "assets/a.txt", "two" } },
        .{ .delete = "assets/a.txt" },
        .{ .write = .{ "app/src/main.rs", "fn main() {}" } },
        .{ .write = .{ "dep/src/part/mod.rs", "" } },
        .{ .write = .{ "dep/src/part/mod.rs", "/*" } },
    }, 0..) |case, i| {
        errdefer std.debug.print("case {d}\n", .{i});
        var cache = try project.registry(a, t.io, null);
        const dir = try fs.path.join(a, &.{ root, "app" });
        const o: project.Options = .{ .dir = dir, .backing = t.allocator, .goal = .targets };
        const before: project.Ready = try .of(a, &cache, null, o);
        const uses: Uses = if (case.asked)
            .{ .programs = &.{.{ .id = @splat(200), .by = @as([32]u8, @splat(1)) }} }
        else
            .{};
        var witness: files.Witness = .{ .a = a, .io = t.io };
        var opened = try before.open(a, null, t.io, o, &witness);
        opened.release();
        var record: Settled = .of(t.io, root, @splat(0), @splat(0), &before, dir, null, "");
        // What an older record knows of the files is still true.
        _ = try record.holds(a, root, before.reader(t.io), .{});
        record.unchecked_lints = i % 2 == 0;
        try record.keep(a, uses, &witness, try opened.made(a), null);
        if (case.write) |f| try tmp.dir.writeFile(t.io, .{ .sub_path = f[0], .data = f[1] });
        if (case.delete) |f| try tmp.dir.deleteFile(t.io, f);
        cache = try project.registry(a, t.io, null);
        // It has no store.
        const corpus = root;
        const after: project.Ready = try .of(a, &cache, null, o);
        var now: Settled = .of(t.io, root, @splat(case.base), @splat(0), &after, dir, null, "");
        try t.expectEqual(case.settled, try now.holds(a, corpus, after.reader(t.io), .{}) == .yes);
        if (!case.settled) continue;
        try t.expectEqual(record.unchecked_lints, now.unchecked_lints);
        // Every byte counts, and so does every length of a write that stopped early.
        const file = try now.path(a);
        const whole = try Io.Dir.cwd().readFileAlloc(t.io, file, a, .unlimited);
        for (0..whole.len) |n| {
            try Io.Dir.cwd().writeFile(t.io, .{ .sub_path = file, .data = whole[0..n] });
            try t.expectEqual(.no, try now.holds(a, corpus, after.reader(t.io), .{}));
            const wrong = try a.dupe(u8, whole);
            wrong[n] ^= 1;
            try Io.Dir.cwd().writeFile(t.io, .{ .sub_path = file, .data = wrong });
            try t.expectEqual(.no, try now.holds(a, corpus, after.reader(t.io), .{}));
        }
    }
}

test "rust.check a package whose constant reads its line is not settled after its edit was undone" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.createDirPath(t.io, "src");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "Cargo.toml",
        .data = "[package]\nname='line'\nversion='1.0.0'\nedition='2024'\n",
    });
    const below = "#![feature(no_core)] #![no_core] " ++ @import("../rust/tests/programs.zig").items ++
        \\#[lang="copy"] trait Copy {} impl Copy for u32 {} impl Copy for &'static Location<'static> {}
        \\#[lang="panic_location"] struct Location<'a> { filename: &'a str, line: u32, col: u32 }
        \\#[rustc_intrinsic] const fn caller_location() -> &'static Location<'static>;
        \\#[track_caller] const fn line() -> u32 { caller_location().line }
        \\
    ;
    // Right only where the constant stands on the line after `below`.
    const on = std.fmt.comptimePrint("{d}", .{comptime mem.count(u8, below, "\n") + 1});
    const right = below ++ "const LINE: u32 = line(); pub fn here() -> [u8; LINE as usize] { [0; " ++ on ++
        "] } fn main() {}";
    for ([_]struct { S, u8 }{ .{ "", 0 }, .{ "// moved\n", 1 }, .{ "", 0 }, .{ "// moved\n", 1 } }, 0..) |step, n| {
        errdefer std.debug.print("step {d}\n", .{n});
        const before, const status = step;
        try tmp.dir.writeFile(t.io, .{ .sub_path = "src/main.rs", .data = try mem.concat(a, u8, &.{ before, right }) });
        var cache = try project.registry(a, t.io, null);
        const o: project.Options = .{ .dir = root, .backing = t.allocator, .goal = .targets };
        const ready: project.Ready = try .of(a, &cache, null, o);
        var record: Settled = .of(t.io, root, @splat(0), @splat(0), &ready, root, null, "");
        try t.expect(try record.holds(a, root, ready.reader(t.io), .{}) != .yes);
        var witness: files.Witness = .{ .a = a, .io = t.io };
        var opened = try ready.open(a, null, t.io, o, &witness);
        defer opened.release();
        var db = try opened.front.queries(1);
        const report = try @import("verdicts.zig").judge(
            a,
            t.allocator,
            t.io,
            &db,
            try opened.crates(a),
            &opened.plan,
            .{ .home = root, .base = @splat(0) },
            null,
            .{},
            .flow,
            null,
            null,
        );
        try t.expectEqual(status, report.status());
        if (status == 0) try record.keep(a, .{}, &witness, try opened.made(a), null);
    }
}

test "rust.check a build is settled until a byte of its sources or its program changes" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.createDirPath(t.io, "src");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "Cargo.toml",
        .data = "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/main.rs", .data = "fn main() {}" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app", .data = "program" });
    const program = try fs.path.join(a, &.{ root, "app" });
    for ([_]struct { file: ?S = null, data: ?S = "", build: S = "one", settled: bool = false }{
        .{ .settled = true },
        .{ .build = "" },
        .{ .build = "two" },
        // The same tokens, but a panic would name another line.
        .{ .file = "src/main.rs", .data = "\nfn main() {}" },
        .{ .file = "app", .data = "another" },
        .{ .file = "app", .data = null },
    }, 0..) |case, i| {
        errdefer std.debug.print("case {d}\n", .{i});
        var cache = try project.registry(a, t.io, null);
        const o: project.Options = .{ .dir = root, .backing = t.allocator, .goal = .targets };
        const ready: project.Ready = try .of(a, &cache, null, o);
        var witness: files.Witness = .{ .a = a, .io = t.io };
        var opened = try ready.open(a, null, t.io, o, &witness);
        opened.release();
        const record: Settled = .of(t.io, root, @splat(0), @splat(0), &ready, root, null, "one");
        try record.keep(a, .{}, &witness, &.{}, .{ .made = &.{program}, .started = &.{program} });
        if (case.file) |file| {
            if (case.data) |data| {
                try tmp.dir.writeFile(t.io, .{ .sub_path = file, .data = data });
            } else {
                try tmp.dir.deleteFile(t.io, file);
            }
        }
        var now: Settled = .of(t.io, root, @splat(0), @splat(0), &ready, root, null, case.build);
        try t.expectEqual(case.settled, try now.holds(a, root, ready.reader(t.io), .{}) == .yes);
        try t.expectEqual(@as(usize, @intFromBool(case.settled)), now.built.made.len);
        if (case.settled) {
            for ([_][]const S{ now.built.made, now.built.started }) |one| try t.expectEqualStrings(program, one[0]);
        }
    }
}

test "rust.reuse a built settled record marks plain sources as editable lines without skipping byte edits" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    try tmp.dir.createDirPath(t.io, "src");
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "Cargo.toml",
        .data = "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/main.rs", .data = "fn main() {}" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app", .data = "program" });
    const program = try fs.path.join(a, &.{ root, "app" });
    const main_rs = try fs.path.join(a, &.{ root, "src", "main.rs" });

    var cache = try project.registry(a, t.io, null);
    const o: project.Options = .{ .dir = root, .backing = t.allocator, .goal = .targets };
    const ready: project.Ready = try .of(a, &cache, null, o);
    var witness: files.Witness = .{ .a = a, .io = t.io };
    var opened = try ready.open(a, null, t.io, o, &witness);
    opened.release();
    try witness.note(try fs.path.join(a, &.{ root, "Cargo.toml" }));
    var record: Settled = .of(t.io, root, @splat(0), @splat(0), &ready, root, null, "test-build");
    const made_crates = try opened.made(a);
    try record.noteSources(a, made_crates);
    // Simulate lowering querying panic locations (`Text.place`), which mutates `placed` after front-end checking.
    for (made_crates) |c| {
        var texts = c.texts.valueIterator();
        while (texts.next()) |x| _ = x.place(0);
    }
    try record.keep(a, .{}, &witness, made_crates, .{ .made = &.{program} });

    // Unchanged build still hits `.yes`.
    var same: Settled = .of(t.io, root, @splat(0), @splat(0), &ready, root, null, "test-build");
    try t.expect(try same.holds(a, root, ready.reader(t.io), .{}) == .yes);

    // Modifying only the built output binary must not return `.yes`, and yields zero-edit `.edited` for ProgramImage.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app", .data = "changed-program" });
    var bin_only: Settled = .of(t.io, root, @splat(0), @splat(0), &ready, root, null, "test-build");
    switch (try bin_only.holds(a, root, ready.reader(t.io), .{})) {
        .edited => |cmp| {
            try t.expectEqual(0, cmp.edited.count());
            try t.expect(cmp.files.get(program).?.kind.isOutput());
        },
        else => return error.ExpectedEdited,
    }

    // Leading newline changes line numbers: must NOT hit `.yes`, and must yield `.edited` so ProgramImage can splice.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/main.rs", .data = "\nfn main() {}" });
    var shifted: Settled = .of(t.io, root, @splat(0), @splat(0), &ready, root, null, "test-build");
    switch (try shifted.holds(a, root, ready.reader(t.io), .{})) {
        .edited => |cmp| {
            try t.expectEqual(1, cmp.edited.count());
            try t.expect(cmp.edited.contains(main_rs));
            try t.expectEqual(Row.Kind.lines, cmp.files.get(main_rs).?.kind);
            try t.expect(cmp.files.get(program).?.kind.isOutput());
        },
        else => return error.ExpectedEdited,
    }

    // Modifying a non-editable manifest input still rejects splicing (`.no`).
    try tmp.dir.writeFile(t.io, .{
        .sub_path = "Cargo.toml",
        .data = "[package]\nname='app'\nversion='1.0.1'\nedition='2021'\n",
    });
    var changed_manifest: Settled = .of(t.io, root, @splat(0), @splat(0), &ready, root, null, "test-build");
    try t.expect(try changed_manifest.holds(a, root, ready.reader(t.io), .{}) == .no);
}
