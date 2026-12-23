//! Where the instances of a program's own crates lie between two builds: see `rust/kept.zig`. One file for each
//! program, among a fixed number that programs share, so they need no cleaning. One that finds another's starts from
//! nothing.
const std = @import("std");
const session = @import("../rust/session.zig");
const reuse = @import("../rust/reuse.zig");
const names = @import("../rust/names/crate.zig");
const mono = @import("../rust/mono/mod.zig");
const publication = @import("../store/publication.zig");
const Kept = @import("../rust/kept.zig").Kept;
const Team = @import("../fast/team.zig").Team;
const verdicts = @import("verdicts.zig");
const sources = @import("sources");
const Io = std.Io;
const A = std.mem.Allocator;
const Blake3 = std.crypto.hash.Blake3;

/// For the programs of one build, one after the other.
pub const Shelf = struct {
    io: Io,
    home: []const u8,
    own: *const verdicts.Own,
    /// Of the check, then of the programs before: who made an answer says what it was made from.
    past: ?reuse.Past = null,
    shared: Kept.Shared = .{},

    const slots = 1 << 8;

    pub const Place = struct { shelf: *Shelf, path: []const u8, kept: *Kept };

    /// Null where nobody says what the package is made from.
    pub fn open(s: *Shelf, a: A, backing: A, db: *session.Database, root: *const names.Crate, product: *const mono.Product, team: Team) !?Place {
        const from = s.own.place orelse return null;
        // Who is the last reader of a body frees it, so its instances are made one by one.
        if (db.passing) |p| if (p.until == .readers) return null;
        var h = Blake3.init(.{});
        h.update("instances 1");
        h.update(&from.name);
        h.update(std.mem.asBytes(&@as(u64, root.options.name.len)));
        h.update(root.options.name);
        h.update(std.mem.asBytes(&@as(u32, @backingInt(root.options.id))));
        h.update(if (product.target) |t| @tagName(t) else "");
        h.update(&.{ @backingInt(try root.options.cfg.panic()), @intFromBool(db.obligations) });
        var name: verdicts.Key = undefined;
        h.final(&name);
        h = .init(.{});
        h.update(&name);
        h.update(&sources.instances);
        h.update(&from.key);
        var key: verdicts.Key = undefined;
        h.final(&key);
        const path = try std.fmt.allocPrint(a, "{s}/.blaze/store/instances-1/{x:0>2}", .{ s.home, name[0] });
        comptime std.debug.assert(slots == 1 << 8);
        const bytes: []align(16) const u8 = Io.Dir.cwd().readFileAllocOptions(s.io, path, a, .limited(1 << 30), .@"16", null) catch |err| switch (err) {
            error.FileNotFound => &.{},
            else => return err,
        };
        if (s.past == null) s.past = s.own.past orelse .{ .key = from.key };
        const kept = try Kept.open(a, backing, db, &s.past.?, key, bytes, team);
        s.shared.join(kept, .{ .target = product.target, .panic = try root.options.cfg.panic(), .code = true, .obligations = db.obligations });
        return .{ .shelf = s, .path = path, .kept = kept };
    }

    /// After the program is linked, or was refused.
    pub fn close(p: Place, a: A, whole: bool) !void {
        const s = p.shelf;
        defer p.kept.close();
        if (!whole) p.kept.shared = null;
        s.past.?.facts = p.kept.reuse.facts;
        s.past.?.lanes = try p.kept.finish(a);
        if (!whole) return;
        const parts = try p.kept.save(a) orelse return;
        try publication.write(s.io, Io.Dir.cwd(), p.path, parts, .{ .kind = .private, .make_path = true });
    }
};
