//! Packages that this compiler checked in full, so that a second `blaze check` with nothing changed answers before it
//! reads the library or any crate. A record has every file that the check read or looked for; one for each place in a
//! fixed table, so they need no cleaning. Losing one costs one check.
//!
//! A source file whose tokens are the same as before counts as unchanged, unless something could see more than those:
//! who asked for a line or included the text. A procedural macro that wants its place asks for the line. One that was
//! given all files of its package can answer by any of them, so the record has what the package was. All other files
//! count by their bytes and by where they lie.
const std = @import("std");
const files = @import("files.zig");
const project = @import("package.zig");
const publication = @import("../store/publication.zig");
const file_hash = @import("../store/file_hash.zig");
const host = @import("../rust/host/cache.zig");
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
const debug = std.debug;
const fs = std.fs;
const mem = std.mem;
const meta = std.meta;
const slots = 1 << 12;
const Head = extern struct {
    /// Of all that follows.
    sum: [32]u8 = undefined,
    key: [32]u8,
    count: u64,
    /// Bytes of `Uses` in JSON, which come first.
    uses: u64,
    unchecked_lints: u64,
};

/// After the name of a file and a zero.
const Row = extern struct {
    is: Identity,
    tokens: [32]u8,
    kind: Kind,

    pub const Kind = enum(u64) {
        /// Nothing was there.
        missing,
        /// Each byte counts. `tokens` is what `Whole` says of it, or zero.
        file,
        /// `tokens` stands for it.
        tokens,
        /// A program that a build wrote.
        program,
        /// A source of which only `Crate.lines` see more than its tokens. As `file`, but `splice.zig` can edit it.
        lines,

        /// One that the tests of a build start.
        started,
        /// Code for a running program.
        module,
        /// The directory of a package. `tokens` stands for all in it.
        tree,

        /// Whether the check goes on from what an earlier one read when only such files changed.
        pub fn editable(k: Kind) bool {
            return switch (k) {
                .tokens, .lines => true,
                .missing, .file, .program, .started, .module, .tree => false,
            };
        }

        fn whole(k: Kind) bool {
            return k == .file or k == .lines;
        }
    };
};

/// All that a build can see of a file: its bytes and where it lies.
const Whole = struct {
    is: Identity,
    digest: [32]u8,

    /// Null for what is no file or changes meanwhile.
    fn of(io: Io, file: S) !?Whole {
        const cwd = Io.Dir.cwd();
        // Opening something else can wait for ever.
        if ((try cwd.statFile(io, file, .{})).kind != .file) return null;
        const it = try cwd.openFile(io, file, .{});
        defer it.close(io);
        const is: Identity = .of(try it.stat(io));
        var h = Hash.init(.{});
        var buf: [Io.Dir.max_path_bytes]u8 = undefined;
        file_hash.add(&h, buf[0..try it.realPath(io, &buf)]);
        h.update(&try file_hash.ofOpen(io, it));
        if (!meta.eql(is, Identity.of(try it.stat(io)))) return null;
        return .{ .is = is, .digest = file_hash.finish(&h) };
    }
};
const unread: [32]u8 = @splat(0);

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
    /// Digests of files that an earlier command read.
    hashes: ?*host.Known = null,
    /// What `holds` found that a build wrote.
    built: Programs = .{},
    /// A check with no errors can still owe the user a warning on every hit.
    unchecked_lints: bool = false,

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
        for ([_]S{ dir, file orelse "", build }) |s| text(&name, s);
        var first: [32]u8 = undefined;
        name.final(&first);
        var h = Hash.init(.{});
        for ([_]S{ "settled check 8", &base, &by, &first, if (plan.printed) |p| p.dir else "" }) |s| text(&h, s);
        for (ready.keys, plan.needed) |*key, needed| text(&h, if (needed) key else "");
        // What a macro answers follows from its program, its tokens and the files that the record has.
        if (plan.macros) |m| {
            for ([_]?*const @TypeOf(m.*){ m, if (m.own) |own| own.macros else null }) |given| {
                const macros = given orelse continue;
                text(&h, macros.tools);
                for (macros.ids) |*id| text(&h, if (id.*) |*x| x else "");
            }
        }
        var key: [32]u8 = undefined;
        h.final(&key);
        return .{
            .io = io,
            .home = home,
            .slot = mem.readInt(u16, first[0..2], .little) % slots,
            .key = key,
            .hashes = if (plan.macros) |m| m.known() else null,
        };
    }

    fn text(h: *Hash, s: S) void {
        h.update(mem.asBytes(&@as(u64, s.len)));
        h.update(s);
    }

    fn path(s: Settled, a: A) !S {
        return std.fmt.allocPrint(a, "{s}/.blaze/store/settled-1/{x:0>3}", .{ s.home, s.slot });
    }

    /// All files of a check without a fault, each compared with what it is now. Only `holds` makes one, after it looked
    /// at every file, so nobody can take a comparison that was given up for one that found nothing.
    pub const Compared = struct {
        /// Every file that the check read or looked for.
        files: StringHashMapUnmanaged(Row),
        /// Those of `files` that say something else now. Never empty.
        edited: StringHashMapUnmanaged(void),
        /// Packages that a macro could read, none of which changed.
        trees: Trees,
    };
    const Trees = std.StringArrayHashMapUnmanaged([32]u8);
    pub const Held = union(enum) { no, edited: Compared, yes };

    /// Whether the check with this key found nothing, and none of its files changed since, or only sources. `corpus`
    /// has the outputs of the library's scripts, and `reader` reads the sources of the package.
    pub fn holds(s: *Settled, a: A, corpus: S, reader: files.Reader, team: Team) !Held {
        const bytes = try publication.read(s.io, Io.Dir.cwd(), try s.path(a), a, .@"1") orelse
            return no("there is no record", "");
        if (bytes.len < @sizeOf(Head)) return no("the record is damaged", "");
        const head = mem.bytesToValue(Head, bytes[0..@sizeOf(Head)]);
        if (!mem.eql(u8, &head.key, &s.key)) return no("the record is of another compiler, plan or program", "");
        if (!mem.eql(u8, &head.sum, &sum(bytes[32..]))) return no("the record is damaged", "");
        if (head.unchecked_lints > 1) return error.CorruptCheckRecord;
        s.unchecked_lints = head.unchecked_lints == 1;
        const count = std.math.cast(usize, head.count) orelse return error.CorruptCheckRecord;
        if (count > bytes.len / @sizeOf(Row)) return error.CorruptCheckRecord;
        var trees: Trees = .empty;
        const all = try a.alloc(Noted, count);
        const all_looks = try a.alloc(files.Witness.Known, count);
        var n: usize = 0;
        if (head.uses > bytes.len - @sizeOf(Head)) return error.CorruptCheckRecord;
        var at: usize = @sizeOf(Head) + @as(usize, @intCast(head.uses));
        const uses = std.json.parseFromSliceLeaky(Uses, a, bytes[@sizeOf(Head)..at], .{}) catch
            return error.CorruptCheckRecord;
        if (!try uses.current(a, s.io, corpus)) return no("the outputs of the library's scripts changed", "");
        for (0..count) |_| {
            const end = mem.findScalarPos(u8, bytes, at, 0) orelse return error.CorruptCheckRecord;
            if (bytes.len - end - 1 < @sizeOf(Row)) return error.CorruptCheckRecord;
            const row = mem.bytesToValue(Row, bytes[end + 1 ..][0..@sizeOf(Row)]);
            if (row.kind == .tree) try trees.put(a, bytes[at..end], row.tokens) else {
                all[n] = .{ .file = bytes[at..end], .at = end + 1, .row = row };
                all_looks[n] = .{ .file = all[n].file, .is = if (row.kind == .missing) null else row.is };
                n += 1;
            }
            at = end + 1 + @sizeOf(Row);
        }
        const rows, const looks = .{ all[0..n], all_looks[0..n] };
        if (at != bytes.len) return error.CorruptCheckRecord;
        try files.Witness.compare(a, s.io, looks, team);
        try s.known.ensureTotalCapacity(a, @intCast(rows.len));
        for (rows) |row| s.known.putAssumeCapacity(row.file, row.row);
        var written = false;
        for (rows, looks) |*row, *x| {
            if (x.changed) {
                if (s.onlyWritten(row)) {
                    bytes[row.at..][0..@sizeOf(Row)].* = mem.toBytes(row.row);
                    x.changed = false;
                    written = true;
                } else if (!row.row.kind.editable()) return no("changed", row.file);
            }
        }
        for (trees.keys(), trees.values()) |dir, is| {
            if (!try s.same(a, dir, is)) return no("has another file, and a macro could read it", dir);
        }
        var edited: StringHashMapUnmanaged(void) = .empty;
        for (rows, looks) |*row, x| {
            if (x.changed) {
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
                written = true;
            }
        }
        if (edited.count() != 0) return .{ .edited = .{ .files = s.known, .edited = edited, .trees = trees } };
        if (written) {
            bytes[0..32].* = sum(bytes[32..]);
            try publication.write(s.io, Io.Dir.cwd(), try s.path(a), &.{bytes}, .{
                .kind = .private,
                .make_path = true,
            });
        }
        s.built = try programsOf(a, rows);
        return .yes;
    }

    /// A file of the record, and where its row starts.
    const Noted = struct { file: S, at: usize, row: Row };

    fn programsOf(a: A, rows: []const Noted) !Programs {
        var made: ArrayList(S) = .empty;
        var started: ArrayList(S) = .empty;
        var modules: ArrayList(S) = .empty;
        for (rows) |row| switch (row.row.kind) {
            .program => try made.append(a, row.file),
            .started => try started.append(a, row.file),
            .module => try modules.append(a, row.file),
            .missing, .file, .tokens, .lines => {},
            .tree => unreachable,
        };
        return .{ .made = made.items, .started = started.items, .modules = modules.items };
    }

    /// Whether another file has the same bytes in the same place, as after a checkout of another branch and back. Its
    /// identity then takes the place of the old one.
    fn onlyWritten(s: *Settled, row: *Noted) bool {
        if (!row.row.kind.whole() or mem.eql(u8, &row.row.tokens, &unread)) return false;
        // Whoever builds it says why it cannot be read.
        const now = (Whole.of(s.io, row.file) catch return false) orelse return false;
        if (!mem.eql(u8, &now.digest, &row.row.tokens)) return false;
        row.row.is = now.is;
        s.known.putAssumeCapacity(row.file, row.row);
        return true;
    }

    /// `is` is what `file` was when the build read it.
    fn wholeOf(s: *const Settled, file: S, is: Identity) [32]u8 {
        if (s.known.get(file)) |old| {
            if (old.kind.whole() and meta.eql(old.is, is) and !mem.eql(u8, &old.tokens, &unread)) return old.tokens;
        }
        const now = (Whole.of(s.io, file) catch return unread) orelse return unread;
        return if (meta.eql(now.is, is)) now.digest else unread;
    }

    /// Says with `BLAZE_WHY` what stands against a record.
    fn no(why: S, file: S) Held {
        if (@import("../fast/os_fast.zig").why()) {
            debug.print("not settled: {s}{s}{s}\n", .{ file, if (file.len == 0) "" else " ", why });
        }
        return .no;
    }

    fn same(s: *const Settled, a: A, dir: S, is: [32]u8) !bool {
        // Whoever builds it says why it cannot be read.
        const now = host.ofGrant(a, s.io, dir, s.hashes) catch |err|
            return if (err == error.OutOfMemory) err else false;
        return mem.eql(u8, &now, &is);
    }

    /// `bytes` are null where the crate is from an image and nobody read the file.
    const Source = struct { bytes: ?S, lines: bool = false };

    /// The files that their tokens stand for in all of `crates`, but for `lines`, by name. A macro can see more of
    /// them, and then their package has a row of its own.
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

    /// Only for a check that found and skipped nothing. With `built`, the programs of a build, the tokens of a file
    /// stand for nothing: a program has the lines of its panics.
    pub fn keep(
        s: *const Settled,
        a: A,
        uses: Uses,
        w: *const files.Witness,
        crates: []const *const Crate,
        built: ?Programs,
    ) !void {
        if (w.unsure) {
            _ = no("a file changed while it was read", "");
            return;
        }
        const shapes = if (built == null) try plain(a, crates) else StringHashMapUnmanaged(Source).empty;
        var out: ArrayList(u8) = .empty;
        const library = try std.json.Stringify.valueAlloc(a, uses, .{});
        try out.appendSlice(a, mem.asBytes(&Head{
            .key = s.key,
            .count = w.files.count() + w.trees.count() + if (built) |b|
                b.made.len + b.started.len + b.modules.len
            else
                0,
            .uses = library.len,
            .unchecked_lints = @intFromBool(s.unchecked_lints),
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
                    if (source.lines) {
                        row.kind = .lines;
                    } else {
                        const old = s.known.get(file);
                        if (if (old != null and old.?.kind == .tokens and meta.eql(old.?.is, x))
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
                if (row.kind.whole()) row.tokens = s.wholeOf(file, x);
            }
            try out.appendSlice(a, mem.asBytes(&row));
        }
        for (w.trees.keys(), w.trees.values()) |dir, is| {
            try out.appendSlice(a, dir);
            try out.append(a, 0);
            var row = mem.zeroes(Row);
            row.kind = .tree;
            row.tokens = is;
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
    var arena = std.heap.ArenaAllocator.init(t.allocator);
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
        // The same bytes.
        .{ .write = .{ "dep/src/lib.rs", "mod part; pub fn g() {}" }, .settled = true },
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
        errdefer debug.print("case {d}\n", .{i});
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

test "rust.check a package that a macro could read is settled until any file of it changes" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    for ([_]S{ "app/src", "dep/src" }) |dir| try tmp.dir.createDirPath(t.io, dir);
    for ([_][2]S{
        .{
            "app/Cargo.toml",
            "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n[dependencies]\ndep={path='../dep'}\n",
        },
        .{ "app/src/main.rs", "fn main() { dep::f() }" },
        .{ "dep/Cargo.toml", "[package]\nname='dep'\nversion='1.0.0'\nedition='2021'\n" },
        .{ "dep/src/lib.rs", "pub fn f() {}" },
    }) |f| try tmp.dir.writeFile(t.io, .{ .sub_path = f[0], .data = f[1] });
    const dep = try fs.path.join(a, &.{ root, "dep" });
    for ([_]struct { write: ?[2]S = null, delete: ?S = null, held: meta.Tag(Settled.Held) }{
        .{ .held = .yes },
        // No source, and nothing reads it.
        .{ .write = .{ "dep/notes", "one" }, .held = .no },
        .{ .write = .{ "dep/notes", "two" }, .held = .no },
        .{ .delete = "dep/notes", .held = .no },
        // The tokens are the same, and a macro can read more than those.
        .{ .write = .{ "dep/src/lib.rs", "// one\npub fn f() {}" }, .held = .no },
        // The macro cannot see this package.
        .{ .write = .{ "app/src/main.rs", "// one\nfn main() { dep::f() }" }, .held = .yes },
        .{ .write = .{ "app/notes", "one" }, .held = .yes },
        .{ .write = .{ "app/src/main.rs", "fn main() { dep::f(); }" }, .held = .edited },
    }, 0..) |case, i| {
        errdefer debug.print("case {d}\n", .{i});
        var cache = try project.registry(a, t.io, null);
        const dir = try fs.path.join(a, &.{ root, "app" });
        const o: project.Options = .{ .dir = dir, .backing = t.allocator, .goal = .targets };
        const ready: project.Ready = try .of(a, &cache, null, o);
        var witness: files.Witness = .{ .a = a, .io = t.io };
        const is = try host.ofGrant(a, t.io, dep, null);
        try witness.tree(dep, is);
        var opened = try ready.open(a, null, t.io, o, &witness);
        opened.release();
        var record: Settled = .of(t.io, root, @splat(0), @splat(0), &ready, dir, null, "");
        try record.keep(a, .{}, &witness, try opened.made(a), null);
        if (case.write) |f| try tmp.dir.writeFile(t.io, .{ .sub_path = f[0], .data = f[1] });
        if (case.delete) |f| try tmp.dir.deleteFile(t.io, f);
        const held = try record.holds(a, root, ready.reader(t.io), .{});
        try t.expectEqual(case.held, meta.activeTag(held));
        // The next record needs it, also where nobody asks the macro again.
        if (held == .edited) try t.expectEqual(is, held.edited.trees.get(dep).?);
        // It was something else for another macro.
        try witness.tree(dep, @splat(1));
        try t.expect(witness.unsure);
    }
}

test "rust.check a file is the same with the same bytes in the same place" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", t.allocator);
    defer t.allocator.free(root);
    const file = try fs.path.join(t.allocator, &.{ root, "link", "notes" });
    defer t.allocator.free(file);
    for ([_]S{ "one", "two" }) |dir| {
        try tmp.dir.createDirPath(t.io, dir);
        try tmp.dir.writeFile(t.io, .{ .sub_path = if (dir[0] == 'o') "one/notes" else "two/notes", .data = "text" });
    }
    var first: ?[32]u8 = null;
    for ([_]struct { to: S = "one", data: ?S = null, same: bool }{
        .{ .same = true },
        .{ .to = "two", .same = false },
        .{ .same = true },
        .{ .data = "text", .same = true },
        .{ .data = "next", .same = false },
    }, 0..) |case, i| {
        errdefer debug.print("case {d}\n", .{i});
        if (i != 0) try tmp.dir.deleteFile(t.io, "link");
        try tmp.dir.symLink(t.io, case.to, "link", .{ .is_directory = true });
        if (case.data) |data| {
            try tmp.dir.writeFile(t.io, .{ .sub_path = "new", .data = data });
            try tmp.dir.rename("new", tmp.dir, "one/notes", t.io);
        }
        const now = (try Whole.of(t.io, file)).?;
        if (first == null) first = now.digest;
        try t.expectEqual(case.same, mem.eql(u8, &first.?, &now.digest));
    }
    try t.expect(try Whole.of(t.io, root) == null);
}

test "rust.check a build is settled until a byte of its sources or its program changes" {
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
        .data = "[package]\nname='app'\nversion='1.0.0'\nedition='2021'\n",
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "src/main.rs", .data = "fn main() {}" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app", .data = "program" });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "notes", .data = "one" });
    const program = try fs.path.join(a, &.{ root, "app" });
    for ([_]struct { file: ?S = null, data: ?S = "", build: S = "one", settled: bool = false }{
        .{ .settled = true },
        // Another file with the same bytes.
        .{ .file = "src/main.rs", .data = "fn main() {}", .settled = true },
        .{ .file = "notes", .data = "one", .settled = true },
        .{ .file = "notes", .data = "two" },
        .{ .build = "" },
        .{ .build = "two" },
        // The same tokens, but a panic would name another line.
        .{ .file = "src/main.rs", .data = "\nfn main() {}" },
        .{ .file = "app", .data = "another" },
        .{ .file = "app", .data = null },
    }, 0..) |case, i| {
        errdefer debug.print("case {d}\n", .{i});
        var cache = try project.registry(a, t.io, null);
        const o: project.Options = .{ .dir = root, .backing = t.allocator, .goal = .targets };
        const ready: project.Ready = try .of(a, &cache, null, o);
        var witness: files.Witness = .{ .a = a, .io = t.io };
        var opened = try ready.open(a, null, t.io, o, &witness);
        opened.release();
        try witness.note(try fs.path.join(a, &.{ root, "notes" }));
        const record: Settled = .of(t.io, root, @splat(0), @splat(0), &ready, root, null, "one");
        try record.keep(a, .{}, &witness, &.{}, .{ .made = &.{program}, .started = &.{program} });
        if (case.file) |file| if (case.data) |data| {
            try tmp.dir.writeFile(t.io, .{ .sub_path = "new", .data = data });
            try tmp.dir.rename("new", tmp.dir, file, t.io);
        } else try tmp.dir.deleteFile(t.io, file);
        var now: Settled = .of(t.io, root, @splat(0), @splat(0), &ready, root, null, case.build);
        for (0..2) |_| try t.expectEqual(case.settled, try now.holds(a, root, ready.reader(t.io), .{}) == .yes);
        try t.expectEqual(@as(usize, @intFromBool(case.settled)), now.built.made.len);
        if (case.settled) {
            for ([_][]const S{ now.built.made, now.built.started }) |one| try t.expectEqualStrings(program, one[0]);
        }
    }
}
