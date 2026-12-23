//! What a script of a package that is being edited depends on, as Cargo has it: with `rerun-if-changed`, only the files
//! that it names. An edit of another file then keeps the script's key, and nothing is compiled or run again.
//! A script without a local watch or environment directive depends on its whole package.
//! Other granted packages are always hashed separately. Published packages never change.
//! DIR/<seed> holds the digest of the package that the script saw, and then the digest and path of each file.
const std = @import("std");
const cache = @import("cache.zig");
const inputs = @import("script_inputs.zig");
const Known = @import("known.zig").Known;
const paths = @import("../paths.zig");
const Unit = @import("../package/units.zig").Unit;
const Directive = @import("directives.zig").Directive;
const Dir = std.Io.Dir;
const S = []const u8;
const A = std.mem.Allocator;
const Digest = [32]u8;

pub const Reruns = struct {
    script_inputs: ?*inputs.Report = null,
    a: A,
    io: std.Io,
    dir: Dir,
    /// Packages below these never change.
    published: []const S,
    known: ?*Known = null,
    /// By unit of the plan at hand.
    seen: std.AutoHashMapUnmanaged(usize, Seen) = .empty,
    /// By script: the package's digest that its key has.
    trees: std.AutoHashMapUnmanaged(Digest, Digest) = .empty,

    /// `seed` is the script's key without its package's files.
    const Seen = struct { seed: Digest, tree: Digest };

    /// Macros can read any file and name none.
    pub fn owns(r: *const Reruns, unit: Unit, siblings: usize, macros: bool) bool {
        if (unit.target.kind != .build or siblings != 0 or macros) return false;
        for (r.published) |dir| if (paths.below(dir, unit.package.dir) != null) return false;
        return true;
    }

    /// The digest that the package had when the script ran, if nothing changed that the script depends on.
    pub fn tree(r: *const Reruns, a: A, seed: Digest) !?Digest {
        const text = r.dir.readFileAlloc(r.io, &std.fmt.bytesToHex(seed, .lower), a, .limited(16 << 20)) catch |err| switch (err) {
            error.FileNotFound => return null,
            else => return err,
        };
        var lines = std.mem.splitScalar(u8, text, '\n');
        const was = try parse(lines.first());
        var observed: std.ArrayList(inputs.Observation) = .empty;
        while (lines.next()) |line| {
            if (line.len == 0) continue;
            if (line.len < 66 or line[64] != ' ') return error.CorruptHostStore;
            const subject = try r.state(a, line[65..]);
            if (!std.mem.eql(u8, &try parse(line[0..64]), &subject.digest)) return null;
            if (r.script_inputs) |report| try observed.append(report.a, subject);
        }
        if (r.script_inputs) |report| try report.watch(seed, observed.items, true);
        return was;
    }

    fn parse(hex: S) !Digest {
        var out: Digest = undefined;
        if (hex.len != 64) return error.CorruptHostStore;
        _ = std.fmt.hexToBytes(&out, hex) catch return error.CorruptHostStore;
        return out;
    }

    // statFile folds ENOTDIR into FileNotFound on Darwin. Recover the guest's
    // answer from the nearest existing ancestor, even for a nested missing path.
    fn blockedParent(r: *const Reruns, file: S) !bool {
        var path = file;
        while (std.fs.path.dirname(path)) |parent| {
            path = parent;
            const stat = Dir.cwd().statFile(r.io, parent, .{}) catch |err| switch (err) {
                error.FileNotFound => continue,
                error.NotDir => return true,
                else => return err,
            };
            return stat.kind != .directory;
        }
        return false;
    }

    fn state(r: *const Reruns, a: A, file: S) !inputs.Observation {
        // A script can distinguish a missing path from a non-directory parent.
        // An empty directory and an empty file also have the same content digest.
        var h = std.crypto.hash.Blake3.init(.{});
        const stat = Dir.cwd().statFile(r.io, file, .{}) catch |err| switch (err) {
            error.FileNotFound, error.NotDir => {
                const blocked = err == error.NotDir or try r.blockedParent(file);
                cache.add(&h, if (blocked) @errorName(error.NotDir) else @errorName(error.FileNotFound));
                return .{ .path = file, .kind = if (blocked) .not_directory else .missing, .digest = cache.finish(&h) };
            },
            else => return err,
        };
        cache.add(&h, @tagName(stat.kind));
        const contents = switch (stat.kind) {
            .directory => try cache.snapshot(a, r.io, file, .package, r.known),
            .file => try Known.file(r.known, r.io, Dir.cwd(), file),
            else => return error.UnsupportedHostFile,
        };
        cache.add(&h, &contents);
        return .{ .path = file, .kind = if (stat.kind == .directory) .directory else .file, .digest = cache.finish(&h) };
    }

    /// Unit `index` ran or was found. `compiled` are the files of its program.
    pub fn keep(r: *const Reruns, a: A, index: usize, unit: Unit, compiled: []const S, said: []const Directive) !void {
        const seen = r.seen.get(index) orelse return;
        var files: std.StringArrayHashMapUnmanaged(void) = .empty;
        var named = false;
        for (said) |d| switch (d) {
            .rerun_env => named = true,
            .rerun_path => |file| {
                const whole = try std.fs.path.resolveAlloc(a, &.{ unit.package.dir, file });
                // An unrecorded path must not opt the package into narrower reuse.
                if (!std.mem.eql(u8, whole, unit.package.dir) and paths.below(unit.package.dir, whole) == null) continue;
                try files.put(a, whole, {});
                named = true;
            },
            .cfg, .check_cfg, .env, .link_arg, .link_lib, .link_search, .err, .warning, .metadata => {},
        };
        if (!named) return;
        try files.put(a, try std.fs.path.join(a, &.{ unit.package.dir, "Cargo.toml" }), {});
        for (compiled) |file| try files.put(a, file, {});
        var text = std.Io.Writer.Allocating.init(a);
        text.writer.print("{x}\n", .{&seen.tree}) catch return error.OutOfMemory;
        var observed: std.ArrayList(inputs.Observation) = .empty;
        for (files.keys()) |file| {
            if (std.mem.findScalar(u8, file, '\n') != null) return;
            const subject = try r.state(a, file);
            text.writer.print("{x} {s}\n", .{ &subject.digest, file }) catch return error.OutOfMemory;
            if (r.script_inputs) |report| try observed.append(report.a, subject);
        }
        // Another tree was edited meanwhile, or is the one that this names already.
        if (!std.mem.eql(u8, &seen.tree, &try cache.snapshot(a, r.io, unit.package.dir, .package, r.known))) return;
        var file = try r.dir.createFileAtomic(r.io, &std.fmt.bytesToHex(seen.seed, .lower), .{ .replace = true });
        defer file.deinit(r.io);
        try file.file.writeStreamingAll(r.io, text.written());
        try file.replace(r.io);
        if (r.script_inputs) |report| try report.watch(seen.seed, observed.items, false);
    }
};

test "rust.host an edited package keeps a script's key until a file changes that the script named" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const base = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    for ([_]S{ "app", "kept" }) |name| try tmp.dir.createDirPath(t.io, name);
    const Put = struct {
        fn put(dir: Dir, name: S, text: S) !void {
            try dir.writeFile(t.io, .{ .sub_path = name, .data = text });
        }
    };
    for ([_]S{ "app/Cargo.toml", "app/build.rs", "app/helper.rs", "app/named", "app/lib.rs" }) |name| try Put.put(tmp.dir, name, "1");
    const app = try std.fs.path.join(a, &.{ base, "app" });
    const helper = try std.fs.path.join(a, &.{ app, "helper.rs" });
    const root = try std.fs.path.join(a, &.{ app, "build.rs" });
    const unit = Unit{ .package = .{ .dir = app, .name = "app", .version = "1.0.0" }, .target = .{ .kind = .build, .name = "build", .path = "build.rs" }, .root = root, .crate_name = "build", .edition = .rust2021, .features = &.{}, .cfgs = &.{}, .env = &.{}, .run_env = &.{}, .dependencies = &.{}, .build_script = null, .host = true, .harness = false };
    const kept = try tmp.dir.openDir(t.io, "kept", .{});
    defer kept.close(t.io);
    const Key = struct {
        fn of(b: A, r: *Reruns, u: Unit) !Digest {
            r.seen = .empty;
            var c: cache.Cache = .{ .arena = b, .runner = .{ .io = t.io, .worker = "" }, .reruns = r };
            var planner: @import("modules.zig").Planner = .{ .a = b, .io = t.io, .cache = &c };
            return planner.next(u, &.{}, null);
        }
    };
    var r: Reruns = .{ .a = a, .io = t.io, .dir = kept, .published = &.{} };
    const outside = Directive{ .rerun_path = try std.fs.path.join(a, &.{ base, "outside" }) };
    const said = [_]Directive{
        .{ .rerun_path = "named" },
        .{ .rerun_path = "absent" },
        .{ .rerun_path = "parent/nested/input" },
        outside,
    };
    const first = try Key.of(a, &r, unit);
    // One that names nothing depends on all.
    try r.keep(a, 0, unit, &.{ root, helper }, &.{.{ .cfg = "x" }});
    try Put.put(tmp.dir, "app/lib.rs", "2");
    const no_watch = try Key.of(a, &r, unit);
    try t.expect(!std.mem.eql(u8, &first, &no_watch));
    try r.keep(a, 0, unit, &.{ root, helper }, &.{outside});
    try Put.put(tmp.dir, "app/lib.rs", "changed");
    const second = try Key.of(a, &r, unit);
    try t.expect(!std.mem.eql(u8, &no_watch, &second));
    var buffer = std.Io.Writer.Allocating.init(a);
    var report: inputs.Report = .{ .a = a, .out = &buffer.writer };
    r.script_inputs = &report;
    const seed = r.seen.get(0).?.seed;
    try r.keep(a, 0, unit, &.{ root, helper }, &said);
    const fresh = report.watches.get(seed).?;
    try t.expect(!fresh.reused);
    try t.expectEqual(.missing, fresh.values[1].kind);
    try Put.put(tmp.dir, "app/lib.rs", "3");
    try t.expectEqual(second, try Key.of(a, &r, unit));
    const reused = report.watches.get(seed).?;
    try t.expect(reused.reused);
    try t.expectEqualDeep(fresh.values, reused.values);
    // The tree is not the one that the script saw, so it says nothing new about it.
    try r.keep(a, 0, unit, &.{root}, &said);
    // A missing parent and an existing non-directory parent give different errors on POSIX.
    if (@import("builtin").os.tag != .windows) {
        try Put.put(tmp.dir, "app/parent", "");
        try t.expect(!std.mem.eql(u8, &second, &try Key.of(a, &r, unit)));
        try tmp.dir.deleteFile(t.io, "app/parent");
    }
    for ([_]S{ "app/helper.rs", "app/build.rs", "app/Cargo.toml", "app/named", "app/absent" }) |name| {
        try Put.put(tmp.dir, name, "2");
        try t.expect(!std.mem.eql(u8, &second, &try Key.of(a, &r, unit)));
        if (std.mem.eql(u8, name, "app/absent")) continue;
        try Put.put(tmp.dir, name, "1");
        try t.expectEqual(second, try Key.of(a, &r, unit));
    }
    try Put.put(tmp.dir, "app/absent", "");
    const empty = try Key.of(a, &r, unit);
    try r.keep(a, 0, unit, &.{ root, helper }, &said);
    try tmp.dir.deleteFile(t.io, "app/absent");
    try tmp.dir.createDirPath(t.io, "app/absent");
    try t.expect(!std.mem.eql(u8, &empty, &try Key.of(a, &r, unit)));
    r.published = &.{base};
    try t.expect(!r.owns(unit, 0, false));
}
