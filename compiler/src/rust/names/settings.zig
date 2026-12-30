//! What a crate is given beside its text, in two parts. `Settings` is what the stages after its expansion read, and
//! `reuse.zig` has all of it in the key of what it keeps. `ExpansionOnly` is what only the expansion reads, such as
//! what a build script printed. All that it decided about one body stands in the expanded definitions, which are
//! compared one by one: a script that prints another value changes what is made from that value, and nothing else. Not
//! all of it is in a token, so the key of a verdict on a whole crate has `ExpansionOnly.hash` too.
const std = @import("std");
const ids = @import("../ids.zig");
const cfg = @import("cfg.zig");
const crate = @import("crate.zig");
const Options = crate.Options;
const PackageLimit = @import("../effect.zig").PackageLimit;
const A = std.mem.Allocator;
const Str = []const u8;
const mem = std.mem;
const meta = std.meta;

fn Given(comptime name: Str) type {
    return @FieldType(Options, name);
}

pub const Settings = struct {
    pub const unsaved = .{"read"};
    /// Not in the key: numbers, raw disk paths and stores of this run, and the crates around this one, which have keys
    /// of their own. `printed_file` holds the portable root path, and where `printed` counts for locations,
    /// `Crate.hashFiles` hashes each printed file name.
    pub const elsewhere = .{
        "symbols", "file", "id", "deps", "prelude", "libraries", "again", "shown", "printed",
    };

    symbols: Given("symbols"),
    file: Str,
    name: Str,
    id: ids.Crate,
    read: Given("read"),
    edition: ids.Edition,
    rust_version: Given("rust_version"),
    limit: Given("limit"),
    program: bool,
    proc_macro_target: bool,
    printed: Given("printed"),
    deps: Given("deps"),
    prelude: Given("prelude"),
    libraries: Given("libraries"),
    harness: bool,
    published: bool,
    overflowing: Given("overflowing"),
    again: bool,
    shown: Given("shown"),

    // What the later stages ask of the configuration, each answer by itself. Who needs another adds it here.
    /// The features of its package.
    features: []const Str,
    /// Null for one that does not exist: see `panics`.
    panic: ?@import("../package/cfg.zig").Panic,
    /// `+` and the like panic in this crate's code where the result does not fit.
    overflow: bool,
    /// Runtime checks for undefined behavior are enabled in this crate's code.
    ub_checks: bool,
    /// `target_os`.
    os: ?Str,
    /// Bytes of an address on the machine that the crate is made for.
    word: u8,
    /// The features of the processor that the crate is made for.
    processor: []const Str,
    /// The processor swaps sixteen bytes at once.
    wide_atomics: bool,
    package_name: Str,
    package_version: Str,
    /// `file` stripped of its worktree prefix when `printed` covers it, keeping the extension and workspace-relative
    /// identity for post-expansion reuse keys.
    printed_file: Str,

    pub fn of(a: A, o: Options) A.Error!Settings {
        var processor: std.ArrayList(Str) = .empty;
        for (o.cfg.values) |v| if (mem.eql(u8, v.key, "target_feature")) try processor.append(a, v.value);
        const made = .{
            .features = o.cfg.features,
            .panic = o.cfg.panic() catch null,
            .overflow = o.cfg.overflow(),
            .ub_checks = o.cfg.ubChecks(),
            .os = o.cfg.first("target_os"),
            .word = @as(u8, if (mem.eql(u8, o.cfg.first("target_pointer_width") orelse "64", "32")) 4 else 8),
            .processor = @as([]const Str, processor.items),
            .wide_atomics = for (o.cfg.values) |v| {
                if (mem.eql(u8, v.key, "target_has_atomic") and mem.eql(u8, v.value, "128")) break true;
            } else false,
            .package_name = variable(o, "CARGO_PKG_NAME"),
            .package_version = variable(o, "CARGO_PKG_VERSION"),
            .printed_file = if (o.printed) |p| try p.file(a, o.file) else o.file,
        };
        var s: Settings = undefined;
        inline for (comptime meta.fieldNames(Settings)) |name| {
            @field(s, name) = @field(if (comptime @hasField(Options, name)) o else made, name);
        }
        return s;
    }

    /// By content, which is the same in the next run while no address is.
    pub fn hash(s: *const Settings, h: anytype) void {
        hashed(s, h);
    }

    pub fn panics(s: *const Settings) error{InvalidCfg}!@import("../package/cfg.zig").Panic {
        return s.panic orelse error.InvalidCfg;
    }

    fn variable(o: Options, key: Str) Str {
        return for (o.env) |v| {
            if (mem.eql(u8, v.key, key)) break v.value;
        } else "";
    }
};

/// What only the expansion reads. The keys of the stored bodies and instances of the program's own crates lack it, so
/// none of those may follow from it. `verdicts.keys` has `cfg`, and so has all that is named by it: the verdict on a
/// whole crate, and what is stored for the crates below the program. The test below names who may read it.
pub const ExpansionOnly = struct {
    pub const unsaved = .{ "queue", "expander", "lane" };
    /// Not in the key of a verdict either. A new field is in it until it has a reason to be here.
    pub const elsewhere = .{
        // What the expansion took from these is in its tokens, the inputs of its builtins, its faults, the names in
        // `Attrs` or the names and lines of its files.
        "source", "env",       "outputs", "without",
        // Only linking reads these, and no verdict is about that.
        "links",  "link_dirs",
        // It belongs to this run.
        "unit",
    };

    source: Given("source"),
    queue: Given("queue") = null,
    /// The place in the plan of this run. A file that is refused there is a fault.
    unit: u32,
    cfg: cfg.Set,
    env: Given("env"),
    outputs: Given("outputs"),
    without: Given("without"),
    links: Given("links"),
    link_dirs: Given("link_dirs"),
    expander: Given("expander") = null,
    lane: Given("lane") = null,

    pub fn of(o: Options) ExpansionOnly {
        var u: ExpansionOnly = undefined;
        inline for (comptime meta.fieldNames(ExpansionOnly)) |name| @field(u, name) = @field(o, name);
        return u;
    }

    /// What decided about the expanded crate and stands in none of its tokens: `cfg` and `cfg_attr` leave the same ones
    /// whatever they decide.
    pub fn hash(u: *const ExpansionOnly, h: anytype) void {
        hashed(u, h);
    }
};

/// All of it but what is `elsewhere` or `unsaved`, by content.
fn hashed(s: anytype, h: anytype) void {
    const T = @TypeOf(s.*);
    inline for (comptime meta.fieldNames(T)) |name| {
        if (comptime !apart(T, name)) {
            const x = @field(s, name);
            // Where a limit is written only a report says.
            std.hash.autoHashStrat(h, if (@TypeOf(x) == PackageLimit) x.bits else x, .DeepRecursive);
        }
    }
}

fn apart(comptime T: type, comptime name: Str) bool {
    @setEvalBranchQuota(10_000);
    // An image of a crate does not have what is `unsaved`, and has the same key.
    for (T.elsewhere ++ T.unsaved) |x| if (mem.eql(u8, x, name)) return true;
    return false;
}

comptime {
    for (.{ Settings, ExpansionOnly }) |T| for (T.elsewhere ++ T.unsaved) |name| if (!@hasField(T, name))
        @compileError("no such option: " ++ name);
    for (meta.fieldNames(Options)) |name| if (@hasField(Settings, name) == @hasField(ExpansionOnly, name))
        @compileError("an option is in the key of a body or it is not: " ++ name);
}

/// To read the crate again.
pub fn options(c: *const crate.Crate) Options {
    var o: Options = undefined;
    inline for (comptime meta.fieldNames(Options)) |name| {
        @field(o, name) = @field(if (comptime @hasField(Settings, name)) c.options else c.expansion_only, name);
    }
    return o;
}

test "rust.names the key of the settings has their content and no address" {
    const t = std.testing;
    const Other = struct {
        fn digest(s: Settings) [32]u8 {
            var h: std.crypto.hash.Blake3 = .init(.{});
            s.hash(&h);
            var out: [32]u8 = undefined;
            h.final(&out);
            return out;
        }

        /// The same at another address.
        fn copy(a: A, x: anytype) !@TypeOf(x) {
            return switch (@TypeOf(x)) {
                Str => a.dupe(u8, x),
                []const Str => all: {
                    const out = try a.alloc(Str, x.len);
                    for (x, out) |from, *to| to.* = try a.dupe(u8, from);
                    break :all out;
                },
                ?Str => try a.dupe(u8, x.?),
                else => x,
            };
        }

        fn another(x: anytype) @TypeOf(x) {
            return switch (@TypeOf(x)) {
                bool => !x,
                u8 => x + 1,
                Str, ?Str => "another",
                []const Str => &.{ "one", "another" },
                ids.Edition => .rust2018,
                ?[3]u16 => .{ 1, 81, 1 },
                @import("../package/model.zig").Overflowing => .capped,
                PackageLimit => .{ .bits = x.bits + 1 },
                ?@import("../package/cfg.zig").Panic => null,
                else => |T| @compileError("give another " ++ @typeName(T)),
            };
        }
    };
    var arena: std.heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    var given: Settings = undefined;
    inline for (comptime meta.fieldNames(Settings)) |name| {
        if (comptime !apart(Settings, name)) {
            @field(given, name) = switch (@FieldType(Settings, name)) {
                bool => false,
                u8 => 8,
                Str, ?Str => "text",
                []const Str => &.{ "one", "two" },
                ids.Edition => .rust2024,
                ?[3]u16 => .{ 1, 81, 0 },
                @import("../package/model.zig").Overflowing => .wrong,
                PackageLimit => .{},
                else => .unwind,
            };
        }
    }
    const digest = Other.digest(given);
    inline for (comptime meta.fieldNames(Settings)) |name| {
        if (comptime !apart(Settings, name)) {
            errdefer std.debug.print("{s}\n", .{name});
            var next = given;
            @field(next, name) = try Other.copy(arena.allocator(), @field(given, name));
            try t.expectEqual(digest, Other.digest(next));
            @field(next, name) = Other.another(@field(given, name));
            try t.expect(!meta.eql(digest, Other.digest(next)));
        }
    }
}

test "rust.names only these files read what the key of a body lacks" {
    const t = std.testing;
    const readers = [_]struct { file: Str, why: Str }{
        .{ .file = "all_tests.zig", .why = "runs this test" },
        .{ .file = "rust/front.zig", .why = "gives it" },
        .{ .file = "project/recheck.zig", .why = "reads the crate again with an edit" },
        .{ .file = "project/verdicts.zig", .why = "has the configuration in the key of a verdict" },
        .{ .file = "project/archives.zig", .why = "links, and looks for the archives in each build" },
        .{ .file = "rust/world/mod.zig", .why = "shows the configuration to a person" },
        .{ .file = "ladder/reduce.zig", .why = "makes a smaller program of the same configuration" },
    };
    var arena: std.heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    var dir = try std.Io.Dir.cwd().openDir(t.io, "src", .{ .iterate = true });
    defer dir.close(t.io);
    var walk = try dir.walk(arena.allocator());
    var found: usize = 0;
    while (try walk.next(t.io)) |entry| {
        if (entry.kind != .file or !mem.endsWith(u8, entry.path, ".zig")) continue;
        const path = try @import("../paths.zig").slashed(arena.allocator(), entry.path);
        if (mem.startsWith(u8, path, "rust/names/")) continue;
        const text = try dir.readFileAlloc(t.io, entry.path, arena.allocator(), .limited(4 << 20));
        if (mem.find(u8, text, "expansion_only") == null and mem.find(u8, text, "settings.zig") == null) continue;
        errdefer std.debug.print(
            "{s} reads what a build script printed, and the key of a body does not say so\n",
            .{path},
        );
        for (readers) |r| {
            if (mem.eql(u8, r.file, path)) break;
        } else return error.ReadWithoutKey;
        found += 1;
    }
    try t.expectEqual(readers.len, found);
}

test "rust.names settings hash strips worktree prefix via printed while keeping extension and relative path" {
    const t = std.testing;
    var arena: std.heap.ArenaAllocator = .init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Fixture = struct {
        fn read(_: A, _: Str) !Str {
            return "";
        }

        fn digest(s: Settings) [32]u8 {
            var h: std.crypto.hash.Blake3 = .init(.{});
            s.hash(&h);
            var out: [32]u8 = undefined;
            h.final(&out);
            return out;
        }
    };
    var symbols: crate.Symbols = undefined;
    try symbols.init(a);
    const base: Options = .{
        .symbols = &symbols,
        .id = @fromBackingInt(0),
        .name = "app",
        .file = "/work/wt-a/src/lib.rs",
        .printed = .{ .dir = "/work/wt-a", .as = "" },
        .read = Fixture.read,
        .edition = .rust2024,
    };
    var wt_b = base;
    wt_b.file = "/other/wt-b/src/lib.rs";
    wt_b.printed = .{ .dir = "/other/wt-b", .as = "" };
    var blaze_ext = wt_b;
    blaze_ext.file = "/other/wt-b/src/lib.bl";
    var sibling = wt_b;
    sibling.file = "/other/wt-b/crates/b/src/lib.rs";

    const a_settings = try Settings.of(a, base);
    const b_settings = try Settings.of(a, wt_b);
    const bl_settings = try Settings.of(a, blaze_ext);
    const sib_settings = try Settings.of(a, sibling);

    try t.expectEqualStrings("src/lib.rs", a_settings.printed_file);
    try t.expectEqual(Fixture.digest(a_settings), Fixture.digest(b_settings));
    try t.expect(!meta.eql(Fixture.digest(a_settings), Fixture.digest(bl_settings)));
    try t.expect(!meta.eql(Fixture.digest(a_settings), Fixture.digest(sib_settings)));
}
