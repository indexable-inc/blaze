//! A release is an ordinary store tree. Stage all targets before opening
//! the destination. Only the final object names the snapshot.
const std = @import("std");
const Io = std.Io;
const A = std.mem.Allocator;
const S = []const u8;
const cas = @import("../cas.zig");
const Id = cas.ContentId;
const tree = @import("../store/tree.zig");
const commands = @import("../project/commands.zig");
const Target = @import("../codegen/executable.zig").Target;
const Crate = @import("../rust/names/crate.zig").Crate;
const Worker = @import("../rust/session.zig").Database.Worker;
const mem = std.mem;
const Rows = std.ArrayList(tree.Entry);
const Object = struct { name: S, path: S, sha256: Id };

const Stage = struct {
    a: A,
    io: Io,
    dir: S,
    seen: std.AutoHashMapUnmanaged(Id, void) = .empty,
    objects: std.ArrayList(Object) = .empty,

    fn save(s: *Stage, prefix: S, bytes: S, root: bool) !Id {
        var hash = std.crypto.hash.Blake3.init(.{});
        hash.update(prefix);
        hash.update(bytes);
        var id: Id = undefined;
        hash.final(&id);
        if (!root and (try s.seen.getOrPut(s.a, id)).found_existing) return id;
        const name = try s.a.print("{s}{s}", .{ if (root) "root-" else "", cas.formatHex(id) });
        const path = try std.fs.path.join(s.a, &.{ s.dir, name });
        try @import("../store/publication.zig").write(s.io, Io.Dir.cwd(), path, &.{ prefix, bytes }, .{
            .kind = .private,
        });
        var sha = std.crypto.hash.sha2.Sha256.init(.{});
        sha.update(prefix);
        sha.update(bytes);
        try s.objects.append(s.a, .{ .name = name, .path = path, .sha256 = sha.finalResult() });
        return id;
    }

    fn file(s: *Stage, rows: *Rows, name: S, bytes: S) !void {
        try rows.append(s.a, .{ .name = try s.a.dupe(u8, name), .child = try s.save("\x00", bytes, false) });
    }

    fn less(_: void, x: tree.Entry, y: tree.Entry) bool {
        return mem.lessThan(u8, x.name, y.name);
    }

    fn folder(s: *Stage, rows: Rows, root: bool) !Id {
        mem.sort(tree.Entry, rows.items, {}, less);
        var n: usize = 0;
        for (rows.items) |row| {
            if (n != 0 and mem.eql(u8, rows.items[n - 1].name, row.name)) {
                if (!cas.idEql(rows.items[n - 1].child, row.child)) return error.ConflictingStoreRows;
                continue;
            }
            rows.items[n] = row;
            n += 1;
        }
        return s.save("", try tree.encode(s.a, rows.items[0..n]), root);
    }

    fn publish(s: *const Stage, destination: anytype) !void {
        for (s.objects.items) |obj| try destination.put(obj.name, obj.path, obj.sha256);
    }
};

const Build = struct {
    stage: *Stage,
    native: Rows = .empty,
    programs: Rows = .empty,
    definitions: Rows = .empty,
    signatures: Rows = .empty,
    failed: bool = false,
    has_program: bool = false,

    fn emit(ctx: *anyopaque, domain: Id, key: Id, bytes: S) void {
        const b: *Build = @ptrCast(@alignCast(ctx));
        if (b.failed) return;
        const name = cas.formatHex(cas.hashRaw(&(domain ++ key)));
        b.stage.file(&b.native, &name, bytes) catch {
            b.failed = true;
        };
    }

    pub fn program(b: *Build, path: S) !void {
        const s = b.stage;
        const bytes = try Io.Dir.cwd().readFileAlloc(s.io, path, s.a, .limited(512 << 20));
        defer s.a.free(bytes);
        try s.file(&b.programs, std.fs.path.basename(path), bytes);
    }

    pub fn write(b: *Build, a: A, dir: S, roots: []const *const Crate, _: *Worker, _: *Io.Writer) !u8 {
        const File = struct { text: S, path: Id, position: u32 = 0 };
        for (roots) |c| {
            b.has_program = b.has_program or c.options.program;
            var files: std.AutoHashMapUnmanaged(u32, File) = .empty;
            for (c.rows.items(.place)) |p| {
                if (p.node == .none) continue;
                const view = c.view(p.buffer);
                const starts = view.tokens.starts orelse continue;
                const x = @import("../rust/names/extent.zig").of(
                    a,
                    c.ast(p.buffer),
                    view,
                    p.node,
                ) catch |err| switch (err) {
                    error.NotAnItem => continue,
                    error.ItemDoesNotParse, error.OutOfMemory => return err,
                };
                const spot = try c.find(p, x.first) orelse continue;
                if (spot.expanded) continue;
                const slot = try files.getOrPut(a, @backingInt(p.buffer));
                if (!slot.found_existing) {
                    const paths = @import("../rust/paths.zig");
                    const relative = paths.below(dir, spot.file) orelse return error.SourceOutsideRelease;
                    slot.value_ptr.* = .{
                        .text = try spot.text.read(a, c.options.read),
                        .path = cas.hashRaw(try paths.slashed(a, relative)),
                    };
                }
                const file = slot.value_ptr;
                const text = file.text;
                if (x.end >= starts.len()) return error.InvalidDefinitionRange;
                const first = starts.at(x.first);
                const body = starts.at(x.body);
                const end = starts.at(x.end);
                if (first > body or body > end or end > text.len) return error.InvalidDefinitionRange;
                const word = if (x.name.unwrap()) |token| view.word(@backingInt(token)) else "item";
                // Body length and compiler buffer numbering must not rename
                // following declarations or change their signature table.
                const name = try a.print("{s}-{d}-{s}", .{ cas.formatHex(file.path), file.position, word });
                file.position += 1;
                try b.stage.file(&b.definitions, name, text[first..end]);
                try b.stage.file(&b.signatures, name, text[first..body]);
            }
        }
        return 0;
    }

    fn finish(b: *Build) !Id {
        const s = b.stage;
        var rows: Rows = .empty;
        inline for (.{ "definitions", "native", "programs", "signatures" }) |name| {
            try rows.append(s.a, .{ .name = name, .child = try s.folder(@field(b, name), false) });
        }
        return s.folder(rows, false);
    }
};

pub const usage = "blaze release [--stage DIR] [TARGET ...]";

pub fn run(init: std.process.Init, args: []const S, out: *Io.Writer, err: *Io.Writer) !u8 {
    const a = init.arena.allocator();
    const stage_only = args.len >= 2 and mem.eql(u8, args[0], "--stage");
    const targets = if (stage_only) args[2..] else args;
    var selected: std.EnumSet(Target) = .empty;
    if (targets.len == 0) selected.insert(Target.host orelse return error.UnknownTarget);
    for (targets) |word| {
        selected.insert(Target.parse(word) orelse
            return @import("../fast/command.zig").diagnose("usage: " ++ usage, .{}));
    }
    const dir = if (stage_only)
        args[1]
    else
        init.environ_map.get("BLAZE_RELEASE_DIR") orelse return error.MissingReleaseDirectory;
    try Io.Dir.cwd().createDir(init.io, dir, .default_dir);
    var s: Stage = .{ .a = a, .io = init.io, .dir = dir };
    var roots: Rows = .empty;
    var it = selected.iterator();
    while (it.next()) |target| {
        var b: Build = .{ .stage = &s };
        const read = try commands.inspectTarget(a, init.io, ".", null, target, err, &b);
        if (read != 0) return read;
        if (b.has_program) {
            var inventory: commands.Inventory = .{ .a = a, .stream = .{ .context = &b, .emit = Build.emit } };
            const status = try commands.buildWith(
                init.io,
                .{ .target = target, .inventory = &inventory },
                err,
                null,
                &b,
            );
            if (status != 0) return status;
            if (b.failed) return error.NativeExportFailed;
        } else {
            const status = try commands.checkTarget(init.io, ".", target, .fresh, err, null, false);
            if (status != 0) return status;
        }
        try roots.append(a, .{ .name = target.triple(), .child = try b.finish() });
    }
    const id = try s.folder(roots, true);
    if (!stage_only) {
        var github = try @import("release_github.zig").Github.open(init);
        try s.publish(&github);
    }
    try out.print("{s} {d} objects\n", .{ cas.formatHex(id), s.objects.items.len });
    return 0;
}

test "repeated content is staged once and loss before the root cannot publish a name" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    var s: Stage = .{ .a = a, .io = t.io, .dir = dir };
    var entries: Rows = .empty;
    try s.file(&entries, "b", "same");
    try s.file(&entries, "a", "same");
    const id = try s.folder(entries, true);
    try t.expectEqual(2, s.objects.items.len);
    try t.expectEqualStrings(&cas.formatHex(cas.hashRaw("\x00same")), s.objects.items[0].name);
    try t.expectEqualStrings(&cas.formatHex(id), s.objects.items[1].name[5..]);
    const Peer = struct {
        have: ?Id = null,
        lost: bool = true,
        uploads: u32 = 0,
        published: bool = false,

        fn put(p: *@This(), name: S, _: S, digest: Id) !void {
            if (mem.startsWith(u8, name, "root-")) {
                if (p.have == null) return error.MissingChild;
                p.published = true;
            } else if (p.have) |old| {
                if (!cas.idEql(old, digest)) return error.ConflictingAsset;
            } else {
                p.have = digest;
                p.uploads += 1;
                if (p.lost) return error.LostReply;
            }
        }
    };
    var peer: Peer = .{};
    try t.expectError(error.LostReply, s.publish(&peer));
    try t.expect(!peer.published);
    peer.lost = false;
    try s.publish(&peer);
    try t.expect(peer.published);
    try t.expectEqual(1, peer.uploads);
}
