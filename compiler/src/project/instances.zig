//! Where the instances of a program's own crates lie between two builds: see `rust/kept.zig`. One file for each
//! program, among a fixed number that programs share, so they need no cleaning. One that finds another's starts from
//! nothing.
const std = @import("std");
const session = @import("../rust/session.zig");
const reuse = @import("../rust/reuse.zig");
const names = @import("../rust/names/crate.zig");
const mono = @import("../rust/mono/mod.zig");
const publication = @import("../store/publication.zig");
const add = @import("../store/file_hash.zig").add;
const number = @import("../store/file_hash.zig").number;
const Kept = @import("../rust/kept.zig").Kept;
const Reads = @import("../rust/types/reads.zig").Reads;
const Team = @import("../fast/team.zig").Team;
const verdicts = @import("verdicts.zig");
const sources = @import("sources");
const Io = std.Io;
const A = std.mem.Allocator;
const Blake3 = std.crypto.hash.Blake3;

/// For the programs of one build, one after the other.
pub const Shelf = struct {
    /// Holds facts, shared records and their read lanes across the programs of one build.
    a: A,
    io: Io,
    home: []const u8,
    own: *const verdicts.Own,
    /// False for a single-program build, which has no later program to share with.
    share: bool = true,
    /// Of the check, then of the programs before: who made an answer says what it was made from.
    past: ?reuse.Past = null,
    /// Geometrically growing backing storage for `past.lanes` so repeated publication stays linear.
    lanes: std.ArrayList(*const Reads) = .empty,
    shared: Kept.Shared = .{},

    const slots = 1 << 8;

    pub const Place = struct { shelf: *Shelf, path: []const u8, kept: *Kept, private_crate: ?u32 };

    /// Null where nobody says what the package is made from.
    /// `scratch` is the per-program arena; anything that survives `close` lives in `s.a`.
    pub fn open(
        s: *Shelf,
        scratch: A,
        backing: A,
        db: *session.Database,
        root: *const names.Crate,
        product: *const mono.Product,
        team: Team,
        private_crate: ?u32,
    ) !?Place {
        const from = s.own.place orelse return null;
        // Who is the last reader of a body frees it, so its instances are made one by one.
        if (db.passing) |p| if (p.until == .readers) return null;
        var h = Blake3.init(.{});
        h.update("instances 2");
        h.update(&from.name);
        add(&h, root.options.name);
        number(&h, @backingInt(root.options.id));
        h.update(if (product.target) |t| @tagName(t) else "");
        const root_overflow = root.options.edition.isBlaze() or root.options.overflow;
        h.update(&.{
            @backingInt(try root.options.panics()),
            @intFromBool(db.obligations),
            @intFromBool(root_overflow),
            @intFromBool(root.options.ub_checks),
        });
        var name: verdicts.Key = undefined;
        h.final(&name);
        h = .init(.{});
        h.update(&name);
        h.update(&sources.instances);
        h.update(&from.key);
        var key: verdicts.Key = undefined;
        h.final(&key);
        const path = try std.fmt.allocPrint(scratch, "{s}/.blaze/store/instances-1/{x:0>2}", .{ s.home, name[0] });
        comptime std.debug.assert(slots == 1 << 8);
        const bytes: []align(16) const u8 = try publication.read(s.io, Io.Dir.cwd(), path, scratch, .@"16") orelse &.{};
        if (s.past == null) {
            s.past = s.own.past orelse .{ .key = from.key };
            if (s.past.?.lanes.len != 0) {
                try s.lanes.appendSlice(s.a, s.past.?.lanes);
                s.past.?.lanes = s.lanes.items;
            }
        }
        if (s.past.?.facts == null) {
            s.past.?.facts = try @import("../rust/facts.zig").Facts.read(s.a, backing, db, team);
        }
        const kept = try Kept.open(scratch, backing, db, &s.past.?, key, bytes, team);
        if (s.share) s.shared.join(kept, .{
            .target = product.target,
            .panic = try root.options.panics(),
            .code = true,
            .obligations = db.obligations,
            .overflow = root_overflow,
            .ub_checks = root.options.ub_checks,
        });
        return .{ .shelf = s, .path = path, .kept = kept, .private_crate = private_crate };
    }

    /// After the program is linked, or was refused.
    pub fn close(p: Place, scratch: A, whole: bool) !void {
        const s = p.shelf;
        defer p.kept.close();
        _ = try p.kept.finishLocal(scratch);
        if (!whole) return;
        if (s.share) try p.kept.publish(&s.shared, &s.past.?, &s.lanes, s.a, p.private_crate);
        const parts = try p.kept.save(scratch) orelse return;
        try publication.write(s.io, Io.Dir.cwd(), p.path, parts, .{ .kind = .private, .make_path = true });
    }
};
