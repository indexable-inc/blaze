//! The pinned standard library, which every package and every one-file program is built on.
const std = @import("std");
const Arena = @import("../fast/arena.zig");
const session = @import("../rust/session.zig");
const files = @import("files.zig");
const graph = @import("../rust/package/mod.zig");
const Uses = @import("replay.zig").Uses;
const WorkPool = @import("../fast/work_pool.zig").WorkPool;
const library_image = @import("library_image.zig");
const library_names = @import("library_names.zig");
const Dependencies = @import("dependencies.zig").Dependencies;
const A = std.mem.Allocator;
const S = []const u8;
pub const plan = library_names.plan;
const body = @import("../rust/body/mod.zig");
const Io = std.Io;

pub const Library = struct {
    front: session.Session,
    /// The system that it is for.
    triple: S = "",
    /// Null when the library came from an image.
    plan: ?session.Plan,
    /// The crates, on which `image` lies.
    names: ?library_names.Image = null,
    /// The answers of earlier builds.
    image: ?library_image.Image = null,
    /// Where `keep` writes.
    place: ?library_names.Place = null,
    /// Why there is an image, and it was not used.
    refused: ?anyerror = null,
    /// Why the image of the names was not written.
    unsaved: ?anyerror = null,
    /// The row and the bodies made of the last image that this process wrote. The next one goes on from there: with a
    /// row of its own, what was saved above the last would lie on an image that nobody has.
    written: struct { row: []const u64 = &.{}, bodies: u32 = 0 } = .{},
    /// The error in an answer that kept an image from being written, because no source names it.
    strange: ?anyerror = null,
    /// See `upcoming`.
    number: ?u64 = null,
    /// The outputs that its scripts have.
    uses: Uses = .{},
    /// What the program of this process has between the library and itself.
    dependencies: ?Dependencies = null,
    /// Of crates that are not in an image.
    memory: ?*Arena = null,
    /// Of crates above it that are not in an image either.
    strays: std.ArrayList(*Arena) = .empty,
    /// Set by `index`.
    db: ?*session.Database = null,
    graph_ns: u64 = 0,
    graph_instructions: u64 = 0,
    /// Of all crates together.
    names_instructions: u64 = 0,

    /// Every crate of the library in `dir` with its names. `home` holds outputs of its build scripts.
    pub fn open(a: A, backing: A, io: Io, dir: S, o: graph.Options, home: ?S, pool: ?*WorkPool) !Library {
        return of(try library_names.read(a, backing, io, dir, o, home, pool), o.target);
    }

    pub fn openLive(a: A, backing: A, io: Io, dir: S, o: graph.Options) !Library {
        const units = try library_names.plan(a, io, dir, o);
        return of(
            try library_names.fromReader(
                a,
                backing,
                units,
                .{ .io = io, .roots = &.{dir}, .transform = @import("live_effects.zig").source },
                null,
            ),
            o.target,
        );
    }

    /// The library that `units` describes. The outputs of its scripts are below `roots`, as its sources are.
    pub fn build(a: A, backing: A, io: Io, given: session.Plan, roots: []const S, pool: ?*WorkPool) !Library {
        // The last unit is what the others are for.
        return of(try library_names.build(a, backing, io, given, roots, pool), given.units[given.units.len - 1].triple);
    }

    fn of(r: library_names.Read, triple: S) Library {
        return .{
            .triple = triple,
            .front = .{
                .a = r.front.a,
                .symbols = r.front.symbols,
                .libraries = r.front.libraries,
                .crates = r.front.crates,
                .lane = r.front.lane,
            },
            .plan = r.plan,
            .uses = r.uses,
            .graph_ns = r.graph_ns,
            .graph_instructions = r.graph_instructions,
            .names_instructions = r.instructions,
        };
    }

    /// Finds the impls of the library. A few that it cannot place do not stop the programs on top.
    pub fn index(l: *Library, a: A, backing: A, lanes: u32) !session.Database.Worker {
        const db = try a.create(session.Database);
        db.* = try l.front.queries(lanes);
        l.db = db;
        var q = db.worker(a, 0);
        q.query_scratch = backing;
        q.buildIndex() catch |err| switch (err) {
            error.Reported, error.Cycle => if (!db.indexed) return error.IncompleteLibraryIndex,
            else => return err,
        };
        body.stored.release(&q);
        return q;
    }

    /// The library with all that earlier builds of this machine found out about it.
    pub fn load(a: A, backing: A, io: Io, o: graph.Options, pool: ?*WorkPool) !Library {
        const Maker = struct {
            a: A,
            backing: A,
            io: Io,
            dir: S,
            home: S,
            o: graph.Options,
            pool: ?*WorkPool,

            pub fn read(m: @This(), memory: A) !library_names.Read {
                return library_names.read(memory, m.backing, m.io, m.dir, m.o, m.home, m.pool);
            }

            pub fn current(m: @This(), uses: Uses) !bool {
                return uses.current(m.a, m.io, m.home);
            }
        };
        const maker: Maker = .{
            .a = a,
            .backing = backing,
            .io = io,
            .dir = try session.pinned(a),
            .home = try files.corpus(a),
            .o = o.library(),
            .pool = pool,
        };
        const lanes: u32 = if (pool) |p| @intCast(p.threadCount()) else 1;
        // An image is not mapped on Windows yet, so there none is written either.
        if (@import("builtin").os.tag == .windows) {
            var l = of(try maker.read(a), o.target);
            _ = try l.index(a, backing, lanes);
            return l;
        }
        const home = @import("../fast/os_fast.zig").home() orelse return error.MissingHome;
        const place: library_names.Place = try .of(
            a,
            io,
            home,
            maker.dir,
            o,
            try @import("replay.zig").identity(a, io, maker.home),
        );
        var l = try on(a, backing, place, maker, lanes);
        l.triple = o.target;
        return l;
    }

    /// The library whose names lie at `place`. `maker` reads them when none do, or when its scripts have other outputs.
    pub fn on(a: A, backing: A, place: library_names.Place, maker: anytype, lanes: u32) !Library {
        var refused: ?anyerror = null;
        var names = place.map(library_names.Image, a) catch |err| none: {
            refused = err;
            break :none null;
        };
        if (names) |x| {
            if (!try maker.current(x.root.uses)) {
                x.close();
                names = null;
            }
        }
        const lower = names orelse {
            // Until the image is mapped, which has the same.
            const memory = try backing.create(Arena);
            memory.* = .init(backing);
            const made = made: {
                errdefer {
                    memory.deinit();
                    backing.destroy(memory);
                }
                break :made try maker.read(memory.allocator());
            };
            var l = of(made, "");
            l.refused = refused;
            l.memory = memory;
            // With the address taken there is a good image, which another library of this process uses.
            if (refused == null or refused.? != error.ImageAddressTaken) {
                if (l.saved(a, backing, place, &made)) |x| {
                    const spent = l;
                    l.close();
                    var next = try answers(a, backing, place, x, lanes);
                    next.refused = refused orelse next.refused;
                    next.graph_ns = spent.graph_ns;
                    next.graph_instructions = spent.graph_instructions;
                    next.names_instructions = spent.names_instructions;
                    return next;
                } else |err| l.unsaved = err;
            }
            _ = try l.index(a, backing, lanes);
            return l;
        };
        return answers(a, backing, place, lower, lanes);
    }

    fn saved(
        l: *Library,
        a: A,
        backing: A,
        place: library_names.Place,
        made: *const library_names.Read,
    ) !library_names.Image {
        l.front.lane.release();
        const root: library_names.Root = .{
            .symbols = made.front.symbols,
            .uses = made.uses,
            .crates = made.front.crates.items,
        };
        return place.swap(
            library_names.Image,
            &l.strange,
            &.{},
            a,
            backing,
            &root,
            if (@import("builtin").is_test) 0 else 192 << 20,
        );
    }

    /// What is known about the crates in `lower`, or nothing yet.
    fn answers(a: A, backing: A, names_place: library_names.Place, lower: library_names.Image, lanes: u32) !Library {
        errdefer lower.close();
        const place = library_image.placeOf(names_place, lower);
        var crates: std.ArrayList(*const @import("../rust/names/crate.zig").Crate) = .empty;
        try crates.appendSlice(a, lower.root.crates);
        var l: Library = .{
            .front = .{
                .a = a,
                .symbols = lower.root.symbols,
                .libraries = &.{},
                .crates = crates,
                .lane = .init(backing),
            },
            .plan = null,
            .names = lower,
            .place = place,
            .uses = lower.root.uses,
        };
        l.image = library_image.load(place, lower, a, backing) catch |err| none: {
            l.refused = err;
            break :none null;
        };
        if (l.image) |x| {
            l.front.global = x.root.global;
            l.db = x.root.db;
        } else _ = try l.index(a, backing, lanes);
        return l;
    }

    /// Bytes to reserve for a first image. Only those that it fills cost anything, and growing copies all of them
    /// again.
    const usual: usize = if (@import("builtin").is_test) 0 else 128 << 20;

    /// What `keep` will add to the row of images. Names that were read above the library can lie on that image before
    /// there is one: their symbols are in it when it is written, and until then no image has the number.
    pub fn upcoming(l: *Library, io: Io) u64 {
        if (l.number == null) {
            var number: u64 = undefined;
            io.random(std.mem.asBytes(&number));
            l.number = number;
        }
        return l.number.?;
    }

    /// Writes what this build found out for the next one. Returns the size of a new image.
    pub fn keep(l: *Library, backing: A) !?usize {
        if (l.unsaved) |err| return err;
        const place = l.place orelse return null;
        const more = if (l.dependencies) |*d| d.grown() else false;
        const bodies = l.db.?.memo.bodies.load(.monotonic);
        const old: []const u64 = if (l.written.row.len != 0) l.written.row else if (l.image) |x| x.root.row else &.{};
        if (old.len != 0 and bodies == l.written.bodies and !more) return null;
        const row = try l.front.a.alloc(u64, old.len + 1);
        @memcpy(row[0..old.len], old);
        row[old.len] = l.upcoming(place.io);
        const size = try library_image.save(
            place,
            l.names.?,
            &l.strange,
            backing,
            .{ .global = l.front.global.?, .db = l.db.?, .symbols = .{ .it = l.front.symbols }, .row = row },
            if (l.image) |x| x.memory.len else usual,
        );
        l.written = .{ .row = row, .bodies = bodies };
        // Names from now on can have symbols that this image lacks.
        l.number = null;
        if (more) try l.dependencies.?.save(l, &l.strange, backing, row);
        return size;
    }

    /// Lets go of the dependencies of the last program. They can be in the memory of its build, which ends first.
    pub fn leave(l: *Library) void {
        if (l.dependencies) |*d| {
            body.stored.dismiss(d.db);
            d.bodies.close();
            d.close();
        }
        l.dependencies = null;
    }

    /// One library is open at a time. A process that ends anyway saves itself the time that this takes.
    pub fn close(l: *Library) void {
        const dismiss = body.stored.dismiss;
        l.leave();
        if (l.db) |db| dismiss(db);
        l.front.lane.deinit();
        for (l.strays.items) |memory| {
            const backing = memory.child_allocator;
            memory.deinit();
            backing.destroy(memory);
        }
        if (l.image) |x| x.close();
        if (l.names) |x| x.close();
        if (l.memory) |memory| {
            const backing = memory.child_allocator;
            memory.deinit();
            backing.destroy(memory);
        }
        l.* = undefined;
    }

    /// A session that sees the library and nothing that another program added. `backing` takes back what is freed, as
    /// an arena does not: the tables for one crate are often larger than the crate.
    pub fn program(l: *const Library, a: A, backing: A) !session.Session {
        var front = try session.Session.init(a, l.front.crates.items);
        front.lane = .init(backing);
        front.base = l.db;
        front.triple = l.triple;
        return front;
    }
};
