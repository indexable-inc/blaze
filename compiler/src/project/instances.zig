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
const os_fast = @import("../fast/os_fast.zig");
const Team = @import("../fast/team.zig").Team;
const verdicts = @import("verdicts.zig");
const sources = @import("sources");
const Io = std.Io;
const A = std.mem.Allocator;
const Blake3 = std.crypto.hash.Blake3;
const fmt = std.fmt;
const mem = std.mem;
const ArrayList = std.ArrayList;
const heap = std.heap;
const platform = @import("../accel/platform.zig");
const debug = std.debug;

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
    /// Shared bucket digests and definition-name positions built once per multi-target shelf.
    lookup: ?reuse.Lookup = null,
    /// Geometrically growing backing storage for `past.lanes` so repeated publication stays linear.
    lanes: ArrayList(*const Reads) = .empty,
    shared: Kept.Shared = .{},
    /// Per-`(path, key, limit)` shared library-prefix seed cache kept for the lifetime of this shelf.
    seed_states: ArrayList(SeedState) = .empty,
    /// Read-only mappings retained for loaded shelf seeds until `deinit`.
    mappings: ArrayList([]align(heap.page_size_min) const u8) = .empty,
    /// Borrowed database pointer captured on `open`, used when `finish` flushes deferred shared caches.
    db: ?*session.Database = null,

    const slots: u16 = 1 << 10;
    const lib_slots: u16 = 1 << 10;

    const SeedState = struct {
        path: []const u8,
        key: verdicts.Key,
        limit: usize,
        loaded: ?Kept.LoadedSeed = null,
        read_disk: bool = false,
        known_units: ?usize = null,
        probed: bool = false,
        dirty: bool = false,
        /// True when any target on this shelf omitted rebuilt library rows via `.scope` expecting `finish` to flush.
        scope_thin: bool = false,
        /// `s.lanes.items.len` watermark at the last successful `saveShared` write for this seed.
        saved_lanes: usize = 0,
        /// `s.shared.donors.items.len` watermark at the last successful `saveShared` write for this seed.
        saved_donors: usize = 0,
    };

    pub const Shared = struct {
        path: []const u8,
        key: verdicts.Key,
        limit: usize,
    };

    pub const Place = struct {
        shelf: *Shelf,
        path: []const u8,
        shared: ?Shared = null,
        kept: *Kept,
        private_crate: ?u32,
    };

    fn seedState(s: *Shelf, sh: Shared) !*SeedState {
        for (s.seed_states.items) |*state| {
            if (state.limit == sh.limit and mem.eql(u8, &state.key, &sh.key) and mem.eql(u8, state.path, sh.path)) {
                return state;
            }
        }
        try s.seed_states.append(s.a, .{
            .path = try s.a.dupe(u8, sh.path),
            .key = sh.key,
            .limit = sh.limit,
        });
        return &s.seed_states.items[s.seed_states.items.len - 1];
    }

    fn probeShared(
        io: Io,
        path: []const u8,
        db: *const session.Database,
        facts: *const @import("../rust/facts.zig").Facts,
        key: verdicts.Key,
        limit: usize,
    ) Io.Cancelable!?usize {
        const file = Io.Dir.cwd().openFile(io, path, .{}) catch |err|
            return if (err == error.Canceled) error.Canceled else null;
        defer file.close(io);
        const stat = file.stat(io) catch |err|
            return if (err == error.Canceled) error.Canceled else null;
        if (stat.kind != .file) return null;
        const file_size = std.math.cast(usize, stat.size) orelse return null;
        var front_buf: [Kept.header_probe_size]u8 align(16) = undefined;
        const got_front = file.readPositionalAll(io, &front_buf, 0) catch |err|
            return if (err == error.Canceled) error.Canceled else null;
        if (got_front < front_buf.len) return null;
        const front = Kept.probeSharedFront(db, facts, key, limit, file_size, &front_buf) orelse return null;
        var body_buf: [Kept.body_probe_size]u8 align(8) = undefined;
        const got_body = file.readPositionalAll(io, &body_buf, front.body_offset) catch |err|
            return if (err == error.Canceled) error.Canceled else null;
        if (got_body < body_buf.len) return null;
        if (!Kept.probeSharedBody(front.world_key, file_size - front.body_offset, &body_buf)) return null;
        return front.units;
    }

    fn sharedTarget(
        s: *const Shelf,
        scratch: A,
        db: *const session.Database,
        root: *const names.Crate,
        product: *const mono.Product,
        sp: verdicts.Own.Shared,
        panic_mode: anytype,
        root_overflow: bool,
    ) !?Shared {
        if (@backingInt(root.options.id) < sp.end) return null;
        var sh = Blake3.init(.{});
        sh.update("shared instances 1");
        sh.update(&sp.name);
        sh.update(if (product.target) |t| @tagName(t) else "");
        sh.update(&.{
            @backingInt(panic_mode),
            @intFromBool(db.obligations),
            @intFromBool(db.quotes),
            @intFromBool(root_overflow),
            @intFromBool(root.options.ub_checks),
        });
        var shared_name: verdicts.Key = undefined;
        sh.final(&shared_name);
        sh = .init(.{});
        sh.update(&shared_name);
        sh.update(&sources.instances);
        sh.update(&sp.key);
        var shared_key: verdicts.Key = undefined;
        sh.final(&shared_key);
        const world_key = Kept.sharedWorldKey(db, &s.past.?.facts.?, shared_key, sp.end);
        const slot = mem.readInt(u16, world_key[0..2], .little) % lib_slots;
        comptime debug.assert(lib_slots == 1 << 10);
        const shared_path = try fmt.allocPrint(
            scratch,
            "{s}/.blaze/store/instances-1/lib-{x:0>3}",
            .{ s.home, slot },
        );
        return .{ .path = shared_path, .key = shared_key, .limit = sp.end };
    }

    /// Returns this target's portable leaf identity key when `root` depends only on the shared library prefix
    /// `0 .. sp.end` and itself, so its `instances-1` slot stays stable when unrelated sibling targets change.
    fn isolatedTarget(s: *const Shelf, root: *const names.Crate, sp: verdicts.Own.Shared) ?verdicts.Key {
        const cid = @backingInt(root.options.id);
        if (cid < sp.end or cid - sp.end >= s.own.shared_targets.len) return null;
        const target_key = s.own.shared_targets[cid - sp.end];
        if (mem.allEqual(u8, &target_key, 0)) return null;
        for (root.options.deps) |dep| {
            const dep_id = @backingInt(dep.crate.options.id);
            if (dep_id >= sp.end and dep_id != cid) return null;
        }
        for (root.options.libraries) |lib| {
            const lib_id = @backingInt(lib.options.id);
            if (lib_id >= sp.end and lib_id != cid) return null;
        }
        for (root.foreign.items) |other| {
            if (other) |x| {
                const other_id = @backingInt(x.options.id);
                if (other_id >= sp.end and other_id != cid) return null;
            }
        }
        return target_key;
    }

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
        const isolated: ?struct { sp: verdicts.Own.Shared, target: verdicts.Key } = if (from.shared) |sp|
            if (s.isolatedTarget(root, sp)) |target_key| .{ .sp = sp, .target = target_key } else null
        else
            null;
        var h = Blake3.init(.{});
        if (isolated) |iso| {
            h.update("isolated instances 2");
            h.update(&iso.sp.name);
            h.update(&iso.target);
        } else {
            h.update("instances 2");
            h.update(&from.name);
        }
        add(&h, root.options.name);
        // `facts.zig` hashes `d.crate - f.crates` into root definition names, so per-target files stay valid whenever
        // this target keeps its crate ID (e.g. adding/removing later siblings) and fall back to `lib-*` if shifted.
        number(&h, @backingInt(root.options.id));
        h.update(if (product.target) |t| @tagName(t) else "");
        const root_overflow = root.options.edition.isBlaze() or root.options.overflow;
        const panic_mode = try root.options.panics();
        h.update(&.{
            @backingInt(panic_mode),
            @intFromBool(db.obligations),
            @intFromBool(root_overflow),
            @intFromBool(root.options.ub_checks),
        });
        var name: verdicts.Key = undefined;
        h.final(&name);
        h = .init(.{});
        h.update(&name);
        h.update(&sources.instances);
        h.update(if (isolated) |iso| &iso.sp.key else &from.key);
        var key: verdicts.Key = undefined;
        h.final(&key);
        const scope: reuse.Scope = if (isolated) |iso|
            .{ .limit = iso.sp.end, .extra = @backingInt(root.options.id) }
        else
            .{ .limit = db.crates.unkept.len };
        const slot = mem.readInt(u16, key[0..2], .little) % slots;
        const path = try fmt.allocPrint(scratch, "{s}/.blaze/store/instances-1/{x:0>3}", .{ s.home, slot });
        comptime debug.assert(slots == 1 << 10);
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
        if (s.share) _ = try s.ensureIndexedAndLookup(backing, db);
        const shared_info: ?Shared = if (from.shared) |sp|
            try s.sharedTarget(scratch, db, root, product, sp, panic_mode, root_overflow)
        else
            null;
        const share_options: @import("../rust/mono/record.zig").Options = .{
            .target = product.target,
            .panic = panic_mode,
            .code = true,
            .obligations = db.obligations,
            .overflow = root_overflow,
            .ub_checks = root.options.ub_checks,
        };
        s.db = db;
        // Flush any dirty shared-prefix seed caches before `s.shared.join` clears entries/donors on an options flip.
        if (s.share and s.shared.options != null and !std.meta.eql(s.shared.options.?, share_options)) {
            try s.flushShared(backing, team);
            for (s.seed_states.items) |*st| st.saved_donors = 0;
        }
        // Only decode LoadedSeed rows directly into `s.a` when `s.shared` will retain them (matching options), so
        // alternating options on one shelf never accumulate duplicate decoded copies in `s.a`.
        const shelf_decode: ?A = if (s.share and
            (s.shared.options == null or std.meta.eql(s.shared.options.?, share_options)))
            s.a
        else
            null;
        const kept = try s.openKept(scratch, backing, db, key, scope, path, shared_info, shelf_decode, team);
        if (s.share) s.shared.join(kept, share_options);
        return .{ .shelf = s, .path = path, .shared = shared_info, .kept = kept, .private_crate = private_crate };
    }

    fn mapFile(io: Io, path: []const u8) Io.Cancelable!?[]align(heap.page_size_min) const u8 {
        const file = Io.Dir.cwd().openFile(io, path, .{}) catch |err|
            return if (err == error.Canceled) error.Canceled else null;
        defer file.close(io);
        const stat = file.stat(io) catch |err|
            return if (err == error.Canceled) error.Canceled else null;
        if (stat.kind != .file) return null;
        const size = std.math.cast(usize, stat.size) orelse return null;
        if (size == 0) return null;
        return os_fast.mapReadOnly(file, io, size) catch |err|
            return if (err == error.Canceled) error.Canceled else null;
    }

    fn loadShelfSeed(
        s: *Shelf,
        backing: A,
        db: *session.Database,
        facts: @import("../rust/facts.zig").Facts,
        lookup: *reuse.Lookup,
        sh: Shared,
        team: Team,
    ) !*SeedState {
        const state = try s.seedState(sh);
        if (!state.read_disk) {
            state.read_disk = true;
            if (try mapFile(s.io, sh.path)) |m| {
                errdefer os_fast.releaseMapping(m);
                if (try Kept.loadSeed(
                    s.a,
                    backing,
                    db,
                    facts,
                    lookup,
                    sh.key,
                    sh.limit,
                    m,
                    team,
                    &s.lanes,
                )) |loaded| {
                    try s.mappings.append(s.a, m);
                    s.past.?.lanes = s.lanes.items;
                    state.loaded = loaded;
                    state.known_units = loaded.rows.count();
                    state.probed = true;
                } else {
                    os_fast.releaseMapping(m);
                }
            }
        }
        return state;
    }

    fn ensureIndexedAndLookup(s: *Shelf, backing: A, db: *session.Database) !*reuse.Lookup {
        if (!db.indexed) {
            const index_reads = try s.a.create(Reads);
            index_reads.* = Kept.freshReads(s.a, db);
            var q = db.worker(db.a, 0);
            q.reads = index_reads;
            q.query_scratch = backing;
            try q.buildIndex();
            index_reads.finish();
            if (index_reads.steps.items.len != 0) {
                try s.lanes.append(s.a, index_reads);
                s.past.?.lanes = s.lanes.items;
            }
        }
        if (s.lookup == null) {
            s.lookup = try reuse.Lookup.init(s.a, &s.past.?.facts.?);
        }
        return &s.lookup.?;
    }

    fn openKept(
        s: *Shelf,
        scratch: A,
        backing: A,
        db: *session.Database,
        key: verdicts.Key,
        scope: reuse.Scope,
        path: []const u8,
        shared_info: ?Shared,
        shelf_decode: ?A,
        team: Team,
    ) !*Kept {
        const facts = s.past.?.facts.?;
        const lookup: ?*reuse.Lookup = if (s.lookup) |*l| l else null;
        var own_mapping = try mapFile(s.io, path);
        errdefer if (own_mapping) |m| os_fast.releaseMapping(m);
        if (own_mapping) |m| {
            if (Kept.isThinFile(m) and shared_info != null) {
                const sh = shared_info.?;
                if (s.share) {
                    const state = try s.loadShelfSeed(backing, db, facts, lookup.?, sh, team);
                    const seed_ptr: ?*const Kept.LoadedSeed = if (state.loaded) |*l| l else null;
                    if (try Kept.tryOpenWithSeed(
                        scratch,
                        backing,
                        db,
                        &s.past.?,
                        facts,
                        lookup,
                        key,
                        scope,
                        m,
                        seed_ptr,
                        shelf_decode,
                        team,
                    )) |kept| {
                        kept.mapped = m;
                        own_mapping = null;
                        return kept;
                    }
                } else {
                    var seed_mapping = try mapFile(s.io, sh.path);
                    errdefer if (seed_mapping) |sm| os_fast.releaseMapping(sm);
                    var seed_box: ?*const Kept.LoadedSeed = null;
                    var active_lookup = lookup;
                    var local_lanes: ArrayList(*const Reads) = .empty;
                    var local_past = s.past.?;
                    if (seed_mapping) |sm| {
                        const lk = try s.ensureIndexedAndLookup(backing, db);
                        active_lookup = lk;
                        try local_lanes.appendSlice(scratch, s.past.?.lanes);
                        if (try Kept.loadSeed(
                            scratch,
                            backing,
                            db,
                            facts,
                            lk,
                            sh.key,
                            sh.limit,
                            sm,
                            team,
                            &local_lanes,
                        )) |loaded| {
                            local_past.lanes = local_lanes.items;
                            const box = try scratch.create(Kept.LoadedSeed);
                            box.* = loaded;
                            seed_box = box;
                        } else {
                            os_fast.releaseMapping(sm);
                            seed_mapping = null;
                        }
                    }
                    if (try Kept.tryOpenWithSeed(
                        scratch,
                        backing,
                        db,
                        &local_past,
                        facts,
                        active_lookup,
                        key,
                        scope,
                        m,
                        seed_box,
                        null,
                        team,
                    )) |kept| {
                        kept.mapped = m;
                        own_mapping = null;
                        kept.seed_mapped = seed_mapping;
                        seed_mapping = null;
                        return kept;
                    }
                    os_fast.releaseMapping(m);
                    own_mapping = null;
                    if (seed_box) |box| {
                        const kept = try Kept.openWithLoadedSeed(
                            scratch,
                            backing,
                            db,
                            &local_past,
                            key,
                            scope,
                            box,
                            null,
                            team,
                        );
                        kept.mapped = seed_mapping;
                        seed_mapping = null;
                        return kept;
                    }
                    return Kept.openEmpty(scratch, backing, db, &local_past, facts, active_lookup, key, scope, team);
                }
            } else if (try Kept.tryOpen(scratch, backing, db, &s.past.?, facts, lookup, key, scope, m, team)) |kept| {
                kept.mapped = m;
                own_mapping = null;
                return kept;
            }

            os_fast.releaseMapping(m);
            own_mapping = null;
        }
        const sh = shared_info orelse
            return Kept.openEmpty(scratch, backing, db, &s.past.?, facts, lookup, key, scope, team);
        if (!s.share) {
            var seed_mapping = try mapFile(s.io, sh.path);
            errdefer if (seed_mapping) |m| os_fast.releaseMapping(m);
            if (seed_mapping) |m| {
                const seed: Kept.Seed = .{ .key = sh.key, .bytes = m, .limit = sh.limit };
                if (try Kept.tryOpenSeed(
                    scratch,
                    backing,
                    db,
                    &s.past.?,
                    facts,
                    lookup,
                    key,
                    scope,
                    seed,
                    team,
                )) |kept| {
                    kept.mapped = m;
                    seed_mapping = null;
                    return kept;
                }
                os_fast.releaseMapping(m);
                seed_mapping = null;
            }
            return Kept.openEmpty(scratch, backing, db, &s.past.?, facts, lookup, key, scope, team);
        }
        const state = try s.loadShelfSeed(backing, db, facts, lookup.?, sh, team);
        if (state.loaded) |*loaded| {
            return Kept.openWithLoadedSeed(scratch, backing, db, &s.past.?, key, scope, loaded, shelf_decode, team);
        }
        return Kept.openEmpty(scratch, backing, db, &s.past.?, facts, lookup, key, scope, team);
    }

    fn saveSharedCache(s: *Shelf, p: Place, scratch: A, sh: Shared) !?Kept.SharedSaved {
        const existing: ?usize = if (p.kept.seed) |sd|
            sd.rows.count()
        else if (p.kept.reuse.from_seed)
            p.kept.rows.count()
        else
            try probeShared(s.io, sh.path, p.kept.db, &p.kept.reuse.facts, sh.key, sh.limit);
        // Shared library cache writes are opportunistic; non-OOM serialization or disk errors must never prevent
        // publishing to the in-memory shelf or saving the target's own cache file.
        const saved = p.kept.saveSharedWith(
            scratch,
            sh.key,
            sh.limit,
            existing,
            0,
            0,
            true,
            false,
        ) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            else => {
                if (platform.timing()) {
                    debug.print("shared instances save skipped: {t}\n", .{err});
                }
                return null;
            },
        } orelse return null;
        publication.write(s.io, Io.Dir.cwd(), sh.path, saved.parts, .{
            .kind = .private,
            .make_path = true,
        }) catch |err| switch (err) {
            error.Canceled => return error.Canceled,
            else => {
                if (platform.timing()) {
                    debug.print("shared instances write skipped: {t}\n", .{err});
                }
                return null;
            },
        };
        return saved;
    }

    fn flushShared(s: *Shelf, backing: A, team: Team) !void {
        if (!s.share) return;
        const db = s.db orelse return;
        const past = if (s.past) |*p| p else return;
        const facts = past.facts orelse return;
        const lookup = if (s.lookup) |*l| l else return;
        for (s.seed_states.items) |*st| {
            if (!st.dirty) continue;
            st.dirty = false;
            const force_refresh = st.scope_thin;
            st.scope_thin = false;
            if (!st.probed) {
                st.known_units = if (st.loaded) |l|
                    l.rows.count()
                else
                    try probeShared(s.io, st.path, db, &facts, st.key, st.limit);
                st.probed = true;
            }
            var write_arena: heap.ArenaAllocator = .init(backing);
            defer write_arena.deinit();
            const write_a = write_arena.allocator();
            const saved = Kept.saveSharedFromShelf(
                write_a,
                backing,
                db,
                facts,
                lookup,
                &s.shared,
                s.lanes.items,
                if (st.loaded) |*l| l else null,
                st.key,
                st.limit,
                st.known_units,
                st.saved_lanes,
                st.saved_donors,
                force_refresh,
                team,
            ) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => {
                    if (platform.timing()) {
                        debug.print("shared instances save skipped: {t}\n", .{err});
                    }
                    continue;
                },
            } orelse continue;
            publication.write(s.io, Io.Dir.cwd(), st.path, saved.parts, .{
                .kind = .private,
                .make_path = true,
            }) catch |err| switch (err) {
                error.Canceled => return error.Canceled,
                else => {
                    if (platform.timing()) {
                        debug.print("shared instances write skipped: {t}\n", .{err});
                    }
                    continue;
                },
            };
            st.known_units = saved.units;
            st.probed = true;
            st.saved_lanes = s.lanes.items.len;
            st.saved_donors = s.shared.donors.items.len;
            st.loaded = null;
            st.read_disk = false;
        }
    }

    /// Flushes deferred multi-target shared library-prefix caches once all targets in this shelf complete.
    pub fn finish(s: *Shelf, backing: A, team: Team) !void {
        try s.flushShared(backing, team);
    }

    /// Releases read-only seed mappings owned by this shelf. Must run before `s.a` is freed.
    pub fn deinit(s: *Shelf) void {
        for (s.mappings.items) |m| os_fast.releaseMapping(m);
        s.mappings = .empty;
    }

    /// After the program is linked, or was refused.
    pub fn close(p: Place, scratch: A, whole: bool) !void {
        const s = p.shelf;
        defer p.kept.close();
        _ = try p.kept.finishLocal(scratch);
        if (!whole) return;
        var thin: ?Kept.Thin = null;
        if (s.share) {
            try p.kept.publish(&s.shared, &s.past.?, &s.lanes, s.a, p.private_crate);
            if (p.shared) |sh| {
                const state = try s.seedState(sh);
                state.dirty = true;
                if (state.scope_thin or try p.kept.wantsScopeThin(scratch, sh.limit)) {
                    state.scope_thin = true;
                    thin = .{ .scope = .{
                        .world_key = Kept.sharedWorldKey(p.kept.db, &p.kept.reuse.facts, sh.key, sh.limit),
                        .limit = sh.limit,
                    } };
                } else {
                    thin = .{ .seed = {} };
                }
            }
        } else if (p.shared) |sh| {
            if (try s.saveSharedCache(p, scratch, sh)) |saved| {
                thin = .{ .written = .{ .graph_key = saved.graph_key, .names = saved.names } };
            } else if (p.kept.seed != null or p.kept.reuse.from_seed) {
                thin = .{ .seed = {} };
            }
        }
        const parts = try p.kept.saveThin(scratch, thin) orelse return;
        try publication.write(s.io, Io.Dir.cwd(), p.path, parts, .{ .kind = .private, .make_path = true });
    }
};

test "project.instances shared library prefix reuses instances-1 across binaries with sound invalidation" {
    const t = std.testing;
    const check = @import("../rust/check.zig");
    const ids = @import("../rust/ids.zig");
    const work = @import("../fast/work_pool.zig");
    const Unit = @import("../rust/package/mod.zig").Unit;

    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var fresh_tmp = t.tmpDir(.{});
    defer fresh_tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const base_src = @import("../rust/tests/programs.zig").items ++
        \\#[lang="copy"] pub trait Copy {}
        \\#[lang="drop"] pub trait Drop { fn drop(&mut self); }
    ;
    const lib_v1 =
        \\#![feature(intrinsics, rustc_attrs)]
        \\#[rustc_intrinsic] const fn overflow_checks() -> bool;
        \\pub trait Score { fn score(&self) -> i32; }
        \\pub struct Boxed { pub v: i32 }
        \\impl Score for Boxed { fn score(&self) -> i32 { self.v + 5 } }
        \\pub fn lib_one(x: i32) -> i32 { x + 1 }
        \\pub fn lib_two(x: i32) -> i32 { x + 2 }
        \\pub fn lib_three(x: i32) -> i32 { x + 3 }
        \\pub fn lib_id<T>(v: T) -> T { v }
        \\pub fn lib_score<T: Score>(v: T) -> i32 { v.score() }
        \\#[rustc_inherit_overflow_checks]
        \\pub fn lib_add(x: i32, y: i32) -> i32 { if overflow_checks() { 100 } else { 1 } }
    ;
    const lib_v2 =
        \\#![feature(intrinsics, rustc_attrs)]
        \\#[rustc_intrinsic] const fn overflow_checks() -> bool;
        \\pub trait Score { fn score(&self) -> i32; }
        \\pub struct Boxed { pub v: i32 }
        \\impl Score for Boxed { fn score(&self) -> i32 { self.v + 5 } }
        \\pub fn lib_one(x: i32) -> i32 { x + 1 }
        \\pub fn lib_two(x: i32) -> i32 { x + 200 }
        \\pub fn lib_three(x: i32) -> i32 { x + 3 }
        \\pub fn lib_id<T>(v: T) -> T { v }
        \\pub fn lib_score<T: Score>(v: T) -> i32 { v.score() }
        \\#[rustc_inherit_overflow_checks]
        \\pub fn lib_add(x: i32, y: i32) -> i32 { if overflow_checks() { 100 } else { 1 } }
    ;
    const State = struct {
        threadlocal var lib: []const u8 = "";
        threadlocal var bin: []const u8 = "";

        fn read(_: A, file: []const u8) ![]const u8 {
            if (mem.eql(u8, file, "base")) return base_src;
            if (mem.endsWith(u8, file, "src/lib.rs")) return lib;
            return bin;
        }
    };

    const BuildResult = struct {
        code: []const u8,
        checked_lib: usize,
        made_lib: usize,
        taken_lib: usize,
        made_bin: usize,
        from_seed: bool,
    };

    const Run = struct {
        fn build(
            out_a: A,
            io: Io,
            pool: *work.WorkPool,
            home: []const u8,
            bin_name: []const u8,
            lib_src: []const u8,
            bin_src: []const u8,
            overflow: bool,
        ) !BuildResult {
            var m_arena = heap.ArenaAllocator.init(t.allocator);
            defer m_arena.deinit();
            const m = m_arena.allocator();

            var base_s = try session.Session.init(m, &.{});
            const base_c = try base_s.add(.{
                .symbols = base_s.symbols,
                .id = @fromBackingInt(0),
                .name = "base",
                .file = "base",
                .read = State.read,
                .edition = .rust2024,
            });
            var base_db = try base_s.queries(@intCast(pool.threadCount()));
            var base_q = base_db.worker(m, 0);
            try base_q.buildIndex();

            const bin_path = try fmt.allocPrint(m, "src/bin/{s}.rs", .{bin_name});
            const lib_unit: Unit = .{
                .package = .{ .dir = "/ws", .workspace = "/ws", .name = "demo", .version = "1.0.0" },
                .primary = true,
                .target = .{ .kind = .lib, .name = "demo", .path = "src/lib.rs" },
                .crate_name = "demo",
                .root = "/ws/src/lib.rs",
                .edition = .rust2024,
                .features = &.{},
                .cfgs = &.{},
                .env = &.{},
                .run_env = &.{},
                .dependencies = &.{},
                .build_script = null,
                .host = false,
                .harness = false,
            };
            var bin_unit = lib_unit;
            bin_unit.target = .{ .kind = .bin, .name = bin_name, .path = bin_path };
            bin_unit.crate_name = bin_name;
            bin_unit.root = try fmt.allocPrint(m, "/ws/{s}", .{bin_path});
            bin_unit.cfgs = if (overflow) &.{"overflow_checks"} else &.{};
            bin_unit.dependencies = &.{.{ .unit = 0, .extern_name = "demo" }};
            const units = [_]Unit{ lib_unit, bin_unit };

            var plan = try session.Plan.init(m, &units, &.{1});
            plan.printed = .{ .dir = "/ws", .as = "" };
            State.lib = lib_src;
            State.bin = bin_src;
            var front = try session.Session.init(m, &.{base_c});
            front.base = &base_db;
            var roots: ArrayList(check.Root) = .empty;
            while (try plan.next(&front, State.read)) |c| try roots.append(m, .{ .crate = c });
            var db = try front.queries(@intCast(pool.threadCount()));
            const at: verdicts.At = .{ .home = home, .base = @splat(11) };
            var own: verdicts.Own = .{};
            const report = try verdicts.judge(
                m,
                t.allocator,
                io,
                &db,
                roots.items,
                &plan,
                at,
                &own,
                .{ .pool = pool },
                .graph,
                null,
                null,
            );
            if (report.status() != 0) {
                for (report.faults) |f| {
                    debug.print("instances test fault ({s}): {t} {s}\n", .{ bin_name, f.cause, f.reason });
                }
            }
            try t.expectEqual(0, report.status());
            var checked_lib: usize = 0;
            if (own.past) |past| {
                for (past.bodies) |d| {
                    const c = db.crates.unkept[d.crate];
                    if (c.column(d, .parent) != ids.Def.none and d.crate == 1) checked_lib += 1;
                }
            }

            var shelf: Shelf = .{ .a = m, .io = io, .home = home, .own = &own, .share = false };
            defer shelf.deinit();
            const root = plan.built[1].?;
            var product: mono.Product = .{
                .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
            };
            const place = (try shelf.open(m, t.allocator, &db, root, &product, .{ .pool = pool }, null)).?;
            product.kept = try place.kept.keeper();
            try mono.fromDatabase(m, &db, root, pool, &product, null);
            const from_seed = place.kept.reuse.from_seed;
            var made_lib: usize = 0;
            var taken_lib: usize = 0;
            var made_bin: usize = 0;
            for (place.kept.used.items) |x| {
                const d = db.types.get(x.key).fn_def.def;
                if (d.crate == 1) {
                    if (x.from == .made) made_lib += 1 else taken_lib += 1;
                } else if (d.crate == 2 and x.from == .made) {
                    made_bin += 1;
                }
            }
            try Shelf.close(place, m, true);
            const code = (try @import("../codegen/x86_64.zig").compileModule(m, &product.module, .native)).bytes.items;
            return .{
                .code = try out_a.dupe(u8, code),
                .checked_lib = checked_lib,
                .made_lib = made_lib,
                .taken_lib = taken_lib,
                .made_bin = made_bin,
                .from_seed = from_seed,
            };
        }
    };

    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const fresh_home = try fresh_tmp.dir.realPathFileAlloc(t.io, ".", a);

    // bin_a also instantiates demo::lib_id::<BinAOnly> to verify target-private generic args are excluded from lib-*.
    const bin_a_src =
        \\#![no_main]
        \\struct BinAOnly(i32);
        \\pub fn start(x: i32) -> i32 {
        \\    let local = demo::lib_id(BinAOnly(x));
        \\    demo::lib_one(local.0) + demo::lib_two(x) + demo::lib_three(x) +
        \\        demo::lib_score(demo::Boxed { v: x }) + demo::lib_add(x, 1)
        \\}
    ;
    const bin_b_src =
        \\#![no_main]
        \\fn helper_b(x: i32) -> i32 { x + 7 }
        \\pub fn start(x: i32) -> i32 {
        \\    demo::lib_one(x) + demo::lib_two(x) + demo::lib_three(x) +
        \\        demo::lib_score(demo::Boxed { v: x }) + demo::lib_add(x, 1) + helper_b(x)
        \\}
    ;
    const bin_small_src =
        \\#![no_main]
        \\pub fn start(x: i32) -> i32 { demo::lib_one(x) }
    ;
    const bin_impl_src =
        \\#![no_main]
        \\struct LocalItem(i32);
        \\impl demo::Score for LocalItem { fn score(&self) -> i32 { self.0 + 99 } }
        \\pub fn start(x: i32) -> i32 {
        \\    demo::lib_one(x) + demo::lib_score(demo::Boxed { v: x }) + demo::lib_score(LocalItem(x))
        \\}
    ;

    // 1. Cold build of bin_a populates shared checked-bodies-1 and shared instances-1.
    const res_a = try Run.build(a, t.io, lease.pool, home, "bin_a", lib_v1, bin_a_src, false);
    try t.expectEqual(@as(usize, 0), res_a.taken_lib);
    try t.expect(res_a.made_lib >= 5);

    // 2. Switching to bin_b (no edits) reuses 100% of shared library checked bodies & instances.
    const res_b = try Run.build(a, t.io, lease.pool, home, "bin_b", lib_v1, bin_b_src, false);
    const fresh_b = try Run.build(a, t.io, lease.pool, fresh_home, "bin_b", lib_v1, bin_b_src, false);
    try t.expect(res_b.from_seed);
    try t.expectEqual(@as(usize, 0), res_b.checked_lib);
    try t.expectEqual(@as(usize, 0), res_b.made_lib);
    try t.expect(res_b.taken_lib >= 5);
    try t.expectEqual(@as(usize, 2), res_b.made_bin);
    try t.expectEqualSlices(u8, fresh_b.code, res_b.code);

    // 3. Smaller bin_small must NOT clobber the larger shared instances-1 cache.
    const res_small = try Run.build(a, t.io, lease.pool, home, "bin_small", lib_v1, bin_small_src, false);
    try t.expect(res_small.from_seed);
    try t.expectEqual(@as(usize, 0), res_small.made_lib);
    const res_c = try Run.build(a, t.io, lease.pool, home, "bin_c", lib_v1, bin_b_src, false);
    try t.expect(res_c.from_seed);
    try t.expectEqual(@as(usize, 0), res_c.made_lib);
    try t.expect(res_c.taken_lib >= 5);

    // 4. Soundness: 1-line edit in demo::lib_two invalidates ONLY lib_two (not lib_one/lib_three/score/add).
    const res_edit = try Run.build(a, t.io, lease.pool, home, "bin_edit", lib_v2, bin_b_src, false);
    const fresh_edit = try Run.build(a, t.io, lease.pool, fresh_home, "bin_edit", lib_v2, bin_b_src, false);
    try t.expect(res_edit.from_seed);
    try t.expectEqual(@as(usize, 1), res_edit.checked_lib);
    try t.expectEqual(@as(usize, 1), res_edit.made_lib);
    try t.expect(res_edit.taken_lib >= 4);
    try t.expectEqualSlices(u8, fresh_edit.code, res_edit.code);

    // 5. Soundness: leaf target adding a trait impl produces bit-identical output to a fresh build.
    const res_impl = try Run.build(a, t.io, lease.pool, home, "bin_impl", lib_v1, bin_impl_src, false);
    const fresh_impl = try Run.build(a, t.io, lease.pool, fresh_home, "bin_impl", lib_v1, bin_impl_src, false);
    try t.expect(res_impl.from_seed);
    try t.expectEqualSlices(u8, fresh_impl.code, res_impl.code);

    // 6. Soundness: different overflow_checks isolates shared instances-1 and matches fresh overflow build.
    const bin_ovf_src = "#![no_main] pub fn start(x: i32) -> i32 { demo::lib_add(x, 1) }";
    const res_ovf = try Run.build(a, t.io, lease.pool, home, "bin_ovf", lib_v1, bin_ovf_src, true);
    const fresh_ovf = try Run.build(a, t.io, lease.pool, fresh_home, "bin_ovf", lib_v1, bin_ovf_src, true);
    const fresh_no_ovf = try Run.build(a, t.io, lease.pool, fresh_home, "bin_no_ovf", lib_v1, bin_ovf_src, false);
    try t.expect(!res_ovf.from_seed);
    try t.expectEqual(@as(usize, 0), res_ovf.taken_lib);
    try t.expectEqualSlices(u8, fresh_ovf.code, res_ovf.code);
    try t.expect(!mem.eql(u8, fresh_no_ovf.code, fresh_ovf.code));
}

test "project.instances multi-bin shelf shares donor graphs across targets and unions disjoint lib subsets" {
    const t = std.testing;
    const check = @import("../rust/check.zig");
    const work = @import("../fast/work_pool.zig");
    const Unit = @import("../rust/package/mod.zig").Unit;

    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var fresh_tmp = t.tmpDir(.{});
    defer fresh_tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const base_src = @import("../rust/tests/programs.zig").items ++
        \\#[lang="copy"] pub trait Copy {}
        \\#[lang="drop"] pub trait Drop { fn drop(&mut self); }
    ;
    const lib_src =
        \\pub fn lib_common(x: i32) -> i32 { x + 1 }
        \\pub fn lib_a_only(x: i32) -> i32 { x + 2 }
        \\pub fn lib_b1(x: i32) -> i32 { x + 3 }
        \\pub fn lib_b2(x: i32) -> i32 { x + 4 }
        \\pub fn lib_b3(x: i32) -> i32 { x + 5 }
    ;
    const bin_a_src =
        \\#![no_main]
        \\pub fn start(x: i32) -> i32 { demo::lib_common(x) + demo::lib_a_only(x) }
    ;
    const bin_b_src =
        \\#![no_main]
        \\pub fn start(x: i32) -> i32 {
        \\    demo::lib_common(x) + demo::lib_b1(x) + demo::lib_b2(x) + demo::lib_b3(x)
        \\}
    ;
    const bin_c_src =
        \\#![no_main]
        \\pub fn start(x: i32) -> i32 { demo::lib_common(x) + demo::lib_a_only(x) + 9 }
    ;
    const State = struct {
        fn read(_: A, file: []const u8) ![]const u8 {
            if (mem.eql(u8, file, "base")) return base_src;
            if (mem.endsWith(u8, file, "src/lib.rs")) return lib_src;
            if (mem.endsWith(u8, file, "src/bin/bin_a.rs")) return bin_a_src;
            if (mem.endsWith(u8, file, "src/bin/bin_b.rs")) return bin_b_src;
            return bin_c_src;
        }
    };

    const TargetStats = struct {
        code: []const u8,
        made_lib: usize,
        donor_lib: usize,
        held_lib: usize,
        shared_made_lib: usize,
        donor_count: usize,
        has_lookup: bool,
        shared_path: []const u8,
    };

    const Multi = struct {
        fn run(
            out_a: A,
            io: Io,
            pool: *work.WorkPool,
            home: []const u8,
            bins: []const []const u8,
            delete_shared_after_first: bool,
        ) ![]TargetStats {
            var m_arena = heap.ArenaAllocator.init(t.allocator);
            defer m_arena.deinit();
            const m = m_arena.allocator();

            var base_s = try session.Session.init(m, &.{});
            const base_c = try base_s.add(.{
                .symbols = base_s.symbols,
                .id = @fromBackingInt(0),
                .name = "base",
                .file = "base",
                .read = State.read,
                .edition = .rust2024,
            });
            var base_db = try base_s.queries(@intCast(pool.threadCount()));
            var base_q = base_db.worker(m, 0);
            try base_q.buildIndex();

            const lib_unit: Unit = .{
                .package = .{ .dir = "/ws", .workspace = "/ws", .name = "demo", .version = "1.0.0" },
                .primary = true,
                .target = .{ .kind = .lib, .name = "demo", .path = "src/lib.rs" },
                .crate_name = "demo",
                .root = "/ws/src/lib.rs",
                .edition = .rust2024,
                .features = &.{},
                .cfgs = &.{},
                .env = &.{},
                .run_env = &.{},
                .dependencies = &.{},
                .build_script = null,
                .host = false,
                .harness = false,
            };
            const units = try m.alloc(Unit, 1 + bins.len);
            units[0] = lib_unit;
            const entry_ids = try m.alloc(usize, bins.len);
            for (bins, 0..) |bin_name, idx| {
                const bin_path = try fmt.allocPrint(m, "src/bin/{s}.rs", .{bin_name});
                var u = lib_unit;
                u.target = .{ .kind = .bin, .name = bin_name, .path = bin_path };
                u.crate_name = bin_name;
                u.root = try fmt.allocPrint(m, "/ws/{s}", .{bin_path});
                u.dependencies = &.{.{ .unit = 0, .extern_name = "demo" }};
                units[1 + idx] = u;
                entry_ids[idx] = 1 + idx;
            }

            var plan = try session.Plan.init(m, units, entry_ids);
            plan.printed = .{ .dir = "/ws", .as = "" };
            var front = try session.Session.init(m, &.{base_c});
            front.base = &base_db;
            var roots: ArrayList(check.Root) = .empty;
            while (try plan.next(&front, State.read)) |c| try roots.append(m, .{ .crate = c });
            var db = try front.queries(@intCast(pool.threadCount()));
            const at: verdicts.At = .{ .home = home, .base = @splat(13) };
            var own: verdicts.Own = .{};
            const report = try verdicts.judge(
                m,
                t.allocator,
                io,
                &db,
                roots.items,
                &plan,
                at,
                &own,
                .{ .pool = pool },
                .graph,
                null,
                null,
            );
            try t.expectEqual(0, report.status());

            var shelf_arena = heap.ArenaAllocator.init(t.allocator);
            defer shelf_arena.deinit();
            var shelf: Shelf = .{
                .a = shelf_arena.allocator(),
                .io = io,
                .home = home,
                .own = &own,
                .share = bins.len > 1,
            };
            defer shelf.deinit();
            const out = try out_a.alloc(TargetStats, bins.len);
            for (bins, 0..) |_, idx| {
                var target_arena = heap.ArenaAllocator.init(t.allocator);
                defer target_arena.deinit();
                const target_a = target_arena.allocator();
                const root = plan.built[1 + idx].?;
                var product: mono.Product = .{
                    .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
                };
                const place = (try shelf.open(
                    target_a,
                    t.allocator,
                    &db,
                    root,
                    &product,
                    .{ .pool = pool },
                    @backingInt(root.options.id),
                )).?;
                product.kept = try place.kept.keeper();
                try mono.fromDatabase(target_a, &db, root, pool, &product, null);
                var made_lib: usize = 0;
                var donor_lib: usize = 0;
                var held_lib: usize = 0;
                var shared_made_lib: usize = 0;
                for (place.kept.used.items) |x| {
                    const d = db.types.get(x.key).fn_def.def;
                    if (d.crate != 1) continue;
                    switch (x.from) {
                        .made => |lane_ref| {
                            if (lane_ref.lane < place.kept.checked.len) shared_made_lib += 1 else made_lib += 1;
                        },
                        .donor => donor_lib += 1,
                        .held, .seed => held_lib += 1,
                    }
                }
                const shared_path = try out_a.dupe(u8, place.shared.?.path);
                const kept_ptr = place.kept;
                try Shelf.close(place, target_a, true);
                try t.expectEqual(@as(?[]align(heap.page_size_min) const u8, null), kept_ptr.mapped);
                if (delete_shared_after_first and idx == 0) {
                    Io.Dir.cwd().deleteFile(io, shared_path) catch |err| switch (err) {
                        error.FileNotFound => {},
                        else => return err,
                    };
                }
                const code = (try @import("../codegen/x86_64.zig").compileModule(
                    target_a,
                    &product.module,
                    .native,
                )).bytes.items;
                out[idx] = .{
                    .code = try out_a.dupe(u8, code),
                    .made_lib = made_lib,
                    .donor_lib = donor_lib,
                    .held_lib = held_lib,
                    .shared_made_lib = shared_made_lib,
                    .donor_count = shelf.shared.donors.items.len,
                    .has_lookup = shelf.lookup != null and shelf.lookup.?.names != null,
                    .shared_path = shared_path,
                };
            }
            try shelf.finish(t.allocator, .{ .pool = pool });
            return out;
        }
    };

    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const fresh_home = try fresh_tmp.dir.realPathFileAlloc(t.io, ".", a);

    // 1. Warm lib-* with bin_a ({lib_common, lib_a_only}), then run bin_b ({lib_common, lib_b1, lib_b2, lib_b3}).
    //    bin_b has more library instances than bin_a and must UNION into lib-* without clobbering lib_a_only!
    const warm_a = try Multi.run(a, t.io, lease.pool, home, &.{"bin_a"}, false);
    try t.expectEqual(@as(usize, 2), warm_a[0].made_lib);
    const warm_b = try Multi.run(a, t.io, lease.pool, home, &.{"bin_b"}, false);
    try t.expectEqual(@as(usize, 1), warm_b[0].held_lib);
    try t.expectEqual(@as(usize, 3), warm_b[0].made_lib);

    // 2. Fresh target bin_c (uses {lib_common, lib_a_only}, no own disk cache) must hit BOTH from unioned lib-*.
    const check_union = try Multi.run(a, t.io, lease.pool, home, &.{"bin_c"}, false);
    try t.expectEqual(@as(usize, 0), check_union[0].made_lib);
    try t.expectEqual(@as(usize, 2), check_union[0].held_lib);

    // 3. Multi-bin Shelf: run bin_a + bin_b in one Shelf, deleting lib-* from disk right after Target 1!
    //    First delete per-target files so both targets rely on lib-* / Shelf sharing.
    var inst_dir = try tmp.dir.openDir(t.io, ".blaze/store/instances-1", .{ .iterate = true });
    defer inst_dir.close(t.io);
    var dir_it = inst_dir.iterate();
    while (try dir_it.next(t.io)) |entry| {
        if (!mem.startsWith(u8, entry.name, "lib-")) {
            try inst_dir.deleteFile(t.io, entry.name);
        }
    }
    const multi = try Multi.run(a, t.io, lease.pool, home, &.{ "bin_a", "bin_b" }, true);
    // Target 1 (bin_a) loads lib-* from disk into Shelf.seed_states and publishes `.donor` zero-copy.
    try t.expectEqual(@as(usize, 0), multi[0].made_lib);
    try t.expectEqual(@as(usize, 2), multi[0].held_lib);
    try t.expectEqual(@as(usize, 1), multi[0].donor_count);
    try t.expect(multi[0].has_lookup);
    // Target 2 (bin_b) runs AFTER lib-* was deleted from disk: 0 library instances re-made!
    // It borrows lib_common via `.donor` from Target 1, hits lib_b1..b3 from Shelf's cached LoadedSeed,
    // and reuses the existing LoadedSeed donor entry without duplicating it (`donor_count == 1`).
    try t.expectEqual(@as(usize, 0), multi[1].made_lib);
    try t.expectEqual(@as(usize, 1), multi[1].donor_lib);
    try t.expectEqual(@as(usize, 3), multi[1].held_lib);
    try t.expectEqual(@as(usize, 1), multi[1].donor_count);
    try t.expect(multi[1].has_lookup);

    // Bit-identical to fresh builds.
    const fresh_a = try Multi.run(a, t.io, lease.pool, fresh_home, &.{"bin_a"}, false);
    const fresh_b = try Multi.run(a, t.io, lease.pool, fresh_home, &.{"bin_b"}, false);
    try t.expectEqualSlices(u8, fresh_a[0].code, multi[0].code);
    try t.expectEqualSlices(u8, fresh_b[0].code, multi[1].code);
}

test "project.instances isolated targets hit own instances-1 across --bin list changes with sound invalidation" {
    const t = std.testing;
    const check = @import("../rust/check.zig");
    const work = @import("../fast/work_pool.zig");
    const Unit = @import("../rust/package/mod.zig").Unit;

    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var fresh_tmp = t.tmpDir(.{});
    defer fresh_tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const base_src = @import("../rust/tests/programs.zig").items ++
        \\#[lang="copy"] pub trait Copy {}
        \\#[lang="drop"] pub trait Drop { fn drop(&mut self); }
    ;
    const lib_src =
        \\pub trait Score { fn score(&self) -> i32; }
        \\pub struct Boxed { pub v: i32 }
        \\impl Score for Boxed { fn score(&self) -> i32 { self.v + 5 } }
        \\pub fn lib_add(x: i32) -> i32 { x + 1 }
        \\pub fn lib_score<T: Score>(v: T) -> i32 { v.score() }
    ;
    const bin_a_v1 =
        \\#![no_main]
        \\fn own_a(x: i32) -> i32 { x + 10 }
        \\pub fn start(x: i32) -> i32 { demo::lib_add(x) + own_a(x) }
    ;
    const bin_a_with_impl =
        \\#![no_main]
        \\struct LocalA(i32);
        \\impl demo::Score for LocalA { fn score(&self) -> i32 { self.0 + 77 } }
        \\fn own_a(x: i32) -> i32 { demo::lib_score(LocalA(x)) }
        \\pub fn start(x: i32) -> i32 { demo::lib_add(x) + own_a(x) }
    ;
    const bin_b_v1 =
        \\#![no_main]
        \\fn own_b1(x: i32) -> i32 { x + 20 }
        \\fn own_b2(x: i32) -> i32 { x + 30 }
        \\pub fn start(x: i32) -> i32 { demo::lib_add(x) + demo::lib_score(demo::Boxed { v: x }) + own_b1(x) + own_b2(x) }
    ;
    const bin_b_v2 =
        \\#![no_main]
        \\fn own_b1(x: i32) -> i32 { x + 200 }
        \\fn own_b2(x: i32) -> i32 { x + 30 }
        \\pub fn start(x: i32) -> i32 { demo::lib_add(x) + demo::lib_score(demo::Boxed { v: x }) + own_b1(x) + own_b2(x) }
    ;
    const bin_c_v1 =
        \\#![no_main]
        \\fn own_c(x: i32) -> i32 { x + 40 }
        \\pub fn start(x: i32) -> i32 { demo::lib_add(x) + own_c(x) }
    ;
    const bin_c_v2 =
        \\#![no_main]
        \\fn own_c(x: i32) -> i32 { x + 400 }
        \\pub fn start(x: i32) -> i32 { demo::lib_add(x) + own_c(x) }
    ;

    const State = struct {
        threadlocal var a_src: []const u8 = "";
        threadlocal var b_src: []const u8 = "";
        threadlocal var c_src: []const u8 = "";

        fn read(_: A, file: []const u8) ![]const u8 {
            if (mem.eql(u8, file, "base")) return base_src;
            if (mem.endsWith(u8, file, "src/lib.rs")) return lib_src;
            if (mem.endsWith(u8, file, "src/bin/bin_a.rs")) return a_src;
            if (mem.endsWith(u8, file, "src/bin/bin_b.rs")) return b_src;
            return c_src;
        }
    };

    const TargetOut = struct {
        code: []const u8,
        from_seed: bool,
        made_own: usize,
        made_lib: usize,
        held_own: usize,
    };

    const Runner = struct {
        fn run(
            out_a: A,
            io: Io,
            pool: *work.WorkPool,
            home: []const u8,
            bins: []const []const u8,
        ) ![]TargetOut {
            var m_arena = heap.ArenaAllocator.init(t.allocator);
            defer m_arena.deinit();
            const m = m_arena.allocator();

            var base_s = try session.Session.init(m, &.{});
            const base_c = try base_s.add(.{
                .symbols = base_s.symbols,
                .id = @fromBackingInt(0),
                .name = "base",
                .file = "base",
                .read = State.read,
                .edition = .rust2024,
            });
            var base_db = try base_s.queries(@intCast(pool.threadCount()));
            var base_q = base_db.worker(m, 0);
            try base_q.buildIndex();

            const lib_unit: Unit = .{
                .package = .{ .dir = "/ws", .workspace = "/ws", .name = "demo", .version = "1.0.0" },
                .primary = true,
                .target = .{ .kind = .lib, .name = "demo", .path = "src/lib.rs" },
                .crate_name = "demo",
                .root = "/ws/src/lib.rs",
                .edition = .rust2024,
                .features = &.{},
                .cfgs = &.{},
                .env = &.{},
                .run_env = &.{},
                .dependencies = &.{},
                .build_script = null,
                .host = false,
                .harness = false,
            };
            const units = try m.alloc(Unit, 1 + bins.len);
            units[0] = lib_unit;
            const entry_ids = try m.alloc(usize, bins.len);
            for (bins, 0..) |bin_name, idx| {
                const bin_path = try fmt.allocPrint(m, "src/bin/{s}.rs", .{bin_name});
                var u = lib_unit;
                u.target = .{ .kind = .bin, .name = bin_name, .path = bin_path };
                u.crate_name = bin_name;
                u.root = try fmt.allocPrint(m, "/ws/{s}", .{bin_path});
                u.dependencies = &.{.{ .unit = 0, .extern_name = "demo" }};
                units[1 + idx] = u;
                entry_ids[idx] = 1 + idx;
            }
            var plan = try session.Plan.init(m, units, entry_ids);
            plan.printed = .{ .dir = "/ws", .as = "" };
            var front = try session.Session.init(m, &.{base_c});
            front.base = &base_db;
            var roots: ArrayList(check.Root) = .empty;
            while (try plan.next(&front, State.read)) |c| try roots.append(m, .{ .crate = c });
            var db = try front.queries(@intCast(pool.threadCount()));
            const at: verdicts.At = .{ .home = home, .base = @splat(19) };
            var own: verdicts.Own = .{};
            const report = try verdicts.judge(
                m,
                t.allocator,
                io,
                &db,
                roots.items,
                &plan,
                at,
                &own,
                .{ .pool = pool },
                .graph,
                null,
                null,
            );
            try t.expectEqual(0, report.status());

            var shelf_arena = heap.ArenaAllocator.init(t.allocator);
            defer shelf_arena.deinit();
            var shelf: Shelf = .{
                .a = shelf_arena.allocator(),
                .io = io,
                .home = home,
                .own = &own,
                .share = bins.len > 1,
            };
            defer shelf.deinit();
            const out = try out_a.alloc(TargetOut, bins.len);
            for (bins, 0..) |_, idx| {
                var target_arena = heap.ArenaAllocator.init(t.allocator);
                defer target_arena.deinit();
                const target_a = target_arena.allocator();
                const root = plan.built[1 + idx].?;
                const root_cid = @backingInt(root.options.id);
                var product: mono.Product = .{
                    .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
                };
                const place = (try shelf.open(
                    target_a,
                    t.allocator,
                    &db,
                    root,
                    &product,
                    .{ .pool = pool },
                    root_cid,
                )).?;
                product.kept = try place.kept.keeper();
                try mono.fromDatabase(target_a, &db, root, pool, &product, null);
                const from_seed = place.kept.reuse.from_seed;
                var made_own: usize = 0;
                var made_lib: usize = 0;
                var held_own: usize = 0;
                for (place.kept.used.items) |x| {
                    const cid = db.types.get(x.key).fn_def.def.crate;
                    if (cid == root_cid) {
                        if (x.from == .held) held_own += 1 else made_own += 1;
                    } else if (cid == 1 and x.from == .made) {
                        made_lib += 1;
                    }
                }
                try Shelf.close(place, target_a, true);
                const code = (try @import("../codegen/x86_64.zig").compileModule(
                    target_a,
                    &product.module,
                    .native,
                )).bytes.items;
                out[idx] = .{
                    .code = try out_a.dupe(u8, code),
                    .from_seed = from_seed,
                    .made_own = made_own,
                    .made_lib = made_lib,
                    .held_own = held_own,
                };
            }
            try shelf.finish(t.allocator, .{ .pool = pool });
            return out;
        }
    };

    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const fresh_home = try fresh_tmp.dir.realPathFileAlloc(t.io, ".", a);
    State.a_src = bin_a_v1;
    State.b_src = bin_b_v1;
    State.c_src = bin_c_v1;

    // 1. Cold build of `--bin bin_a --bin bin_b` populates each target's isolated instances-1 and lib-*.
    const run1 = try Runner.run(a, t.io, lease.pool, home, &.{ "bin_a", "bin_b" });
    try t.expect(run1[0].made_own >= 2);
    try t.expect(run1[1].made_own >= 3);

    // 2. Adding `--bin bin_c` must HIT bin_a and bin_b's own instances-1 files (0 bin-specific re-mono!).
    const run2 = try Runner.run(a, t.io, lease.pool, home, &.{ "bin_a", "bin_b", "bin_c" });
    try t.expectEqual(false, run2[0].from_seed);
    try t.expectEqual(@as(usize, 0), run2[0].made_own);
    try t.expectEqual(@as(usize, 0), run2[0].made_lib);
    try t.expectEqual(false, run2[1].from_seed);
    try t.expectEqual(@as(usize, 0), run2[1].made_own);
    try t.expectEqual(@as(usize, 0), run2[1].made_lib);
    try t.expect(run2[1].held_own >= 3);
    try t.expectEqual(true, run2[2].from_seed);
    try t.expectEqual(@as(usize, 0), run2[2].made_lib);

    // 3. Editing ONLY bin_c keeps bin_a and bin_b at 0 re-made instances.
    State.c_src = bin_c_v2;
    const run3 = try Runner.run(a, t.io, lease.pool, home, &.{ "bin_a", "bin_b", "bin_c" });
    try t.expectEqual(false, run3[0].from_seed);
    try t.expectEqual(@as(usize, 0), run3[0].made_own);
    try t.expectEqual(false, run3[1].from_seed);
    try t.expectEqual(@as(usize, 0), run3[1].made_own);
    try t.expectEqual(false, run3[2].from_seed);
    try t.expectEqual(@as(usize, 1), run3[2].made_own);

    // 4. Soundness: editing a sibling crate (adding a trait impl in bin_a) + editing one function in bin_b
    //    matches a fresh build bit-for-bit while reusing bin_b's untouched functions.
    State.a_src = bin_a_with_impl;
    State.b_src = bin_b_v2;
    const run4 = try Runner.run(a, t.io, lease.pool, home, &.{ "bin_a", "bin_b" });
    const fresh4 = try Runner.run(a, t.io, lease.pool, fresh_home, &.{ "bin_a", "bin_b" });
    try t.expectEqual(false, run4[1].from_seed);
    try t.expectEqual(@as(usize, 1), run4[1].made_own);
    try t.expect(run4[1].held_own >= 2);
    try t.expectEqualSlices(u8, fresh4[0].code, run4[0].code);
    try t.expectEqualSlices(u8, fresh4[1].code, run4[1].code);

    // 5. Shifting crate ID (building bin_b alone at crate 2 after bin_b at crate 3) cleanly falls back to `lib-*`
    //    with 0 library re-mono and matches a fresh build bit-for-bit.
    const run5 = try Runner.run(a, t.io, lease.pool, home, &.{"bin_b"});
    const fresh5 = try Runner.run(a, t.io, lease.pool, fresh_home, &.{"bin_b"});
    try t.expectEqual(true, run5[0].from_seed);
    try t.expectEqual(@as(usize, 0), run5[0].made_lib);
    try t.expectEqualSlices(u8, fresh5[0].code, run5[0].code);
}

test "project.instances shared library prefix isolates target-defined symbol providers" {
    const t = std.testing;
    const check = @import("../rust/check.zig");
    const work = @import("../fast/work_pool.zig");
    const Unit = @import("../rust/package/mod.zig").Unit;

    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var fresh_tmp = t.tmpDir(.{});
    defer fresh_tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();

    const base_src = @import("../rust/tests/programs.zig").items ++
        \\#[lang="copy"] pub trait Copy {}
        \\#[lang="drop"] pub trait Drop { fn drop(&mut self); }
    ;
    const lib_src =
        \\extern "C" { fn target_hook(x: i32) -> i32; }
        \\pub fn call_hook(x: i32) -> i32 { unsafe { target_hook(x) } }
        \\pub fn lib_plain(x: i32) -> i32 { x + 3 }
    ;
    const bin_a_src =
        \\#![no_main]
        \\#[no_mangle]
        \\pub extern "C" fn target_hook(x: i32) -> i32 { x + 10 }
        \\pub fn start(x: i32) -> i32 { demo::call_hook(x) + demo::lib_plain(x) }
    ;
    const bin_b_src =
        \\#![no_main]
        \\#[no_mangle]
        \\pub extern "C" fn target_hook(x: i32) -> i32 { x + 200 }
        \\pub fn start(x: i32) -> i32 { demo::call_hook(x) + demo::lib_plain(x) }
    ;
    const State = struct {
        threadlocal var bin: []const u8 = "";

        fn read(_: A, file: []const u8) ![]const u8 {
            if (mem.eql(u8, file, "base")) return base_src;
            if (mem.endsWith(u8, file, "src/lib.rs")) return lib_src;
            return bin;
        }
    };
    const Run = struct {
        fn build(
            out_a: A,
            io: Io,
            pool: *work.WorkPool,
            home: []const u8,
            bin_name: []const u8,
            bin_src: []const u8,
        ) !struct { code: []const u8, lost: u32, from_seed: bool } {
            var m_arena = heap.ArenaAllocator.init(t.allocator);
            defer m_arena.deinit();
            const m = m_arena.allocator();

            var base_s = try session.Session.init(m, &.{});
            const base_c = try base_s.add(.{
                .symbols = base_s.symbols,
                .id = @fromBackingInt(0),
                .name = "base",
                .file = "base",
                .read = State.read,
                .edition = .rust2024,
            });
            var base_db = try base_s.queries(@intCast(pool.threadCount()));
            var base_q = base_db.worker(m, 0);
            try base_q.buildIndex();

            const bin_path = try fmt.allocPrint(m, "src/bin/{s}.rs", .{bin_name});
            const lib_unit: Unit = .{
                .package = .{ .dir = "/ws", .workspace = "/ws", .name = "demo", .version = "1.0.0" },
                .primary = true,
                .target = .{ .kind = .lib, .name = "demo", .path = "src/lib.rs" },
                .crate_name = "demo",
                .root = "/ws/src/lib.rs",
                .edition = .rust2024,
                .features = &.{},
                .cfgs = &.{},
                .env = &.{},
                .run_env = &.{},
                .dependencies = &.{},
                .build_script = null,
                .host = false,
                .harness = false,
            };
            var bin_unit = lib_unit;
            bin_unit.target = .{ .kind = .bin, .name = bin_name, .path = bin_path };
            bin_unit.crate_name = bin_name;
            bin_unit.root = try fmt.allocPrint(m, "/ws/{s}", .{bin_path});
            bin_unit.dependencies = &.{.{ .unit = 0, .extern_name = "demo" }};
            const units = [_]Unit{ lib_unit, bin_unit };

            var plan = try session.Plan.init(m, &units, &.{1});
            plan.printed = .{ .dir = "/ws", .as = "" };
            State.bin = bin_src;
            var front = try session.Session.init(m, &.{base_c});
            front.base = &base_db;
            var roots: ArrayList(check.Root) = .empty;
            while (try plan.next(&front, State.read)) |c| try roots.append(m, .{ .crate = c });
            var db = try front.queries(@intCast(pool.threadCount()));
            const at: verdicts.At = .{ .home = home, .base = @splat(17) };
            var own: verdicts.Own = .{};
            const report = try verdicts.judge(
                m,
                t.allocator,
                io,
                &db,
                roots.items,
                &plan,
                at,
                &own,
                .{ .pool = pool },
                .graph,
                null,
                null,
            );
            try t.expectEqual(0, report.status());

            var shelf: Shelf = .{ .a = m, .io = io, .home = home, .own = &own, .share = false };
            defer shelf.deinit();
            const root = plan.built[1].?;
            var product: mono.Product = .{
                .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
            };
            const place = (try shelf.open(m, t.allocator, &db, root, &product, .{ .pool = pool }, null)).?;
            product.kept = try place.kept.keeper();
            try mono.fromDatabase(m, &db, root, pool, &product, null);
            const from_seed = place.kept.reuse.from_seed;
            const lost = place.kept.lost;
            try Shelf.close(place, m, true);
            const code = (try @import("../codegen/x86_64.zig").compileModule(m, &product.module, .native)).bytes.items;
            return .{ .code = try out_a.dupe(u8, code), .lost = lost, .from_seed = from_seed };
        }
    };

    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const fresh_home = try fresh_tmp.dir.realPathFileAlloc(t.io, ".", a);

    // 1. Cold build of bin_a saves lib-* (excluding bin_a-specific `call_hook`) and bin_a's own file (lost == 0).
    const a1 = try Run.build(a, t.io, lease.pool, home, "bin_a", bin_a_src);
    const a_fresh = try Run.build(a, t.io, lease.pool, fresh_home, "bin_a", bin_a_src);
    try t.expectEqualSlices(u8, a_fresh.code, a1.code);

    // 2. Warm rebuild of bin_a hits bin_a's own instances-1 with lost == 0.
    const a2 = try Run.build(a, t.io, lease.pool, home, "bin_a", bin_a_src);
    try t.expect(!a2.from_seed);
    try t.expectEqual(@as(u32, 0), a2.lost);
    try t.expectEqualSlices(u8, a_fresh.code, a2.code);

    // 3. Switching to bin_b (which defines a different `target_hook`) seeds `lib_plain` from lib-* and
    //    produces bit-identical code to a fresh bin_b build (not poisoned by bin_a's provider!).
    const b1 = try Run.build(a, t.io, lease.pool, home, "bin_b", bin_b_src);
    const b_fresh = try Run.build(a, t.io, lease.pool, fresh_home, "bin_b", bin_b_src);
    try t.expect(b1.from_seed);
    try t.expectEqualSlices(u8, b_fresh.code, b1.code);
    try t.expect(!mem.eql(u8, a_fresh.code, b_fresh.code));
}

test "project.instances defers shared lib-* write to Shelf.finish and isolates distinct world keys" {
    const t = std.testing;
    const check = @import("../rust/check.zig");
    const work = @import("../fast/work_pool.zig");
    const Unit = @import("../rust/package/mod.zig").Unit;

    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);

    const base_src = @import("../rust/tests/programs.zig").items ++
        \\#[lang="copy"] pub trait Copy {}
        \\#[lang="drop"] pub trait Drop { fn drop(&mut self); }
    ;
    const lib_src =
        \\pub fn lib_common(x: i32) -> i32 { x + 1 }
        \\pub fn lib_a(x: i32) -> i32 { x + 2 }
        \\pub fn lib_b(x: i32) -> i32 { x + 3 }
    ;
    const bin_a_src =
        \\#![no_main]
        \\#[inline(never)]
        \\pub fn start(x: i32) -> i32 { demo::lib_common(x) + demo::lib_a(x) }
    ;
    const bin_b_src =
        \\#![no_main]
        \\#[inline(never)]
        \\pub fn start(x: i32) -> i32 { demo::lib_common(x) + demo::lib_b(x) }
    ;
    const bin_c_src =
        \\#![no_main]
        \\#[inline(never)]
        \\pub fn start(x: i32) -> i32 { demo::lib_a(x) + demo::lib_b(x) }
    ;
    const bin_d_src =
        \\#![no_main]
        \\#[inline(never)]
        \\pub fn start(x: i32) -> i32 { demo::lib_common(x) + demo::lib_a(x) + demo::lib_b(x) }
    ;

    const State = struct {
        fn read(_: A, file: []const u8) ![]const u8 {
            if (mem.eql(u8, file, "base")) return base_src;
            if (mem.endsWith(u8, file, "src/lib.rs")) return lib_src;
            if (mem.endsWith(u8, file, "bin_a.rs")) return bin_a_src;
            if (mem.endsWith(u8, file, "bin_b.rs")) return bin_b_src;
            if (mem.endsWith(u8, file, "bin_c.rs")) return bin_c_src;
            if (mem.endsWith(u8, file, "bin_d.rs")) return bin_d_src;
            return error.FileNotFound;
        }
    };

    const Runner = struct {
        const Res = struct {
            shared_path: []const u8,
            existed_before_finish: bool,
            existed_after_finish: bool,
            from_seed: bool,
            made_lib: usize,
            held_lib: usize,
        };

        fn fileExists(io: Io, path: []const u8) bool {
            const f = Io.Dir.cwd().openFile(io, path, .{}) catch return false;
            f.close(io);
            return true;
        }

        fn run(
            out_a: A,
            io: Io,
            pool: *work.WorkPool,
            home_dir: []const u8,
            base_tag: u8,
            bins: []const []const u8,
        ) !Res {
            var mem_arena = heap.ArenaAllocator.init(t.allocator);
            defer mem_arena.deinit();
            const m = mem_arena.allocator();
            var base_s = try session.Session.init(m, &.{});
            const base_c = try base_s.add(.{
                .symbols = base_s.symbols,
                .id = @fromBackingInt(0),
                .name = "base",
                .file = "base",
                .read = State.read,
                .edition = .rust2024,
            });
            var base_db = try base_s.queries(@intCast(pool.threadCount()));
            var base_q = base_db.worker(m, 0);
            try base_q.buildIndex();
            const lib_unit: Unit = .{
                .package = .{ .dir = "/ws", .workspace = "/ws", .name = "demo", .version = "1.0.0" },
                .primary = true,
                .target = .{ .kind = .lib, .name = "demo", .path = "src/lib.rs" },
                .crate_name = "demo",
                .root = "/ws/src/lib.rs",
                .edition = .rust2024,
                .features = &.{},
                .cfgs = &.{},
                .env = &.{},
                .run_env = &.{},
                .dependencies = &.{},
                .build_script = null,
                .host = false,
                .harness = false,
            };
            const units = try m.alloc(Unit, 1 + bins.len);
            units[0] = lib_unit;
            const asked = try m.alloc(usize, bins.len);
            for (bins, 0..) |name, idx| {
                var bin_unit = lib_unit;
                const bin_path = try fmt.allocPrint(m, "src/bin/{s}.rs", .{name});
                bin_unit.target = .{ .kind = .bin, .name = name, .path = bin_path };
                bin_unit.crate_name = name;
                bin_unit.root = try fmt.allocPrint(m, "/ws/{s}", .{bin_path});
                bin_unit.dependencies = &.{.{ .unit = 0, .extern_name = "demo" }};
                units[1 + idx] = bin_unit;
                asked[idx] = 1 + idx;
            }
            var plan = try session.Plan.init(m, units, asked);
            plan.printed = .{ .dir = "/ws", .as = "" };
            var front = try session.Session.init(m, &.{base_c});
            front.base = &base_db;
            var roots: ArrayList(check.Root) = .empty;
            while (try plan.next(&front, State.read)) |c| try roots.append(m, .{ .crate = c });
            var db = try front.queries(@intCast(pool.threadCount()));
            const at: verdicts.At = .{ .home = home_dir, .base = @splat(base_tag) };
            var own: verdicts.Own = .{};
            const report = try verdicts.judge(
                m,
                t.allocator,
                io,
                &db,
                roots.items,
                &plan,
                at,
                &own,
                .{ .pool = pool },
                .graph,
                null,
                null,
            );
            try t.expectEqual(0, report.status());

            var shelf_arena = heap.ArenaAllocator.init(t.allocator);
            defer shelf_arena.deinit();
            var shelf: Shelf = .{
                .a = shelf_arena.allocator(),
                .io = io,
                .home = home_dir,
                .own = &own,
                .share = bins.len > 1,
            };
            defer shelf.deinit();
            var shared_path: []const u8 = "";
            var from_seed = false;
            var made_lib: usize = 0;
            var held_lib: usize = 0;
            for (bins, 0..) |_, idx| {
                var target_arena = heap.ArenaAllocator.init(t.allocator);
                defer target_arena.deinit();
                const target_a = target_arena.allocator();
                const root = plan.built[1 + idx].?;
                var product: mono.Product = .{
                    .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
                };
                const place = (try shelf.open(
                    target_a,
                    t.allocator,
                    &db,
                    root,
                    &product,
                    .{ .pool = pool },
                    @backingInt(root.options.id),
                )).?;
                product.kept = try place.kept.keeper();
                try mono.fromDatabase(target_a, &db, root, pool, &product, null);
                from_seed = place.kept.reuse.from_seed;
                for (place.kept.used.items) |x| {
                    if (db.types.get(x.key).fn_def.def.crate != 1) continue;
                    switch (x.from) {
                        .made => |lm| if (lm.lane >= place.kept.checked.len) {
                            made_lib += 1;
                        },
                        .held, .seed => held_lib += 1,
                        .donor => {},
                    }
                }
                shared_path = try out_a.dupe(u8, place.shared.?.path);
                try Shelf.close(place, target_a, true);
            }
            const before = fileExists(io, shared_path);
            try shelf.finish(t.allocator, .{ .pool = pool });
            const after = fileExists(io, shared_path);
            return .{
                .shared_path = shared_path,
                .existed_before_finish = before,
                .existed_after_finish = after,
                .from_seed = from_seed,
                .made_lib = made_lib,
                .held_lib = held_lib,
            };
        }
    };

    // 1. Cold multi-bin Shelf defers lib-* write until Shelf.finish(), then unions both targets' lib instances.
    const cold = try Runner.run(a, t.io, lease.pool, home, 11, &.{ "bin_a", "bin_b" });
    try t.expect(!cold.existed_before_finish);
    try t.expect(cold.existed_after_finish);
    try t.expectEqual(@as(usize, 3), cold.made_lib);

    // 2. Fresh single-target bin_c hits BOTH lib_a and lib_b from the single deferred lib-* file (0 re-made).
    const hit_c = try Runner.run(a, t.io, lease.pool, home, 11, &.{"bin_c"});
    try t.expect(hit_c.from_seed);
    try t.expectEqualSlices(u8, cold.shared_path, hit_c.shared_path);
    try t.expectEqual(@as(usize, 0), hit_c.made_lib);
    try t.expectEqual(@as(usize, 2), hit_c.held_lib);

    // 3. A different base/dep world key maps to its own lib-* slot without clobbering the first world's seed.
    //    Verify using unseen bin_d (`from_seed == true`) so the hit must come from the first world's lib-* file.
    const other = try Runner.run(a, t.io, lease.pool, home, 99, &.{ "bin_a", "bin_b" });
    try t.expect(!mem.eql(u8, cold.shared_path, other.shared_path));
    try t.expect(other.existed_after_finish);
    const still_warm = try Runner.run(a, t.io, lease.pool, home, 11, &.{"bin_d"});
    try t.expect(still_warm.from_seed);
    try t.expectEqual(@as(usize, 0), still_warm.made_lib);
    try t.expectEqual(@as(usize, 3), still_warm.held_lib);
}

test "project.instances thin per-target overlays omit shared lib rows and fall back when lib-* is deleted" {
    const t = std.testing;
    const check = @import("../rust/check.zig");
    const work = @import("../fast/work_pool.zig");
    const Unit = @import("../rust/package/mod.zig").Unit;

    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var fresh_tmp = t.tmpDir(.{});
    defer fresh_tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const fresh_home = try fresh_tmp.dir.realPathFileAlloc(t.io, ".", a);

    const base_src = @import("../rust/tests/programs.zig").items ++
        \\#[lang="copy"] pub trait Copy {}
        \\#[lang="drop"] pub trait Drop { fn drop(&mut self); }
    ;
    const lib_src =
        \\extern "C" { fn target_hook(x: i32) -> i32; }
        \\pub fn call_hook(x: i32) -> i32 { unsafe { target_hook(x) } }
        \\pub fn lib_id<T>(v: T) -> T { v }
        \\#[inline(never)] pub fn f0(x: i32) -> i32 { let y = x + 1; (y ^ 3) + (y * 5) }
        \\#[inline(never)] pub fn f1(x: i32) -> i32 { let y = x + 2; (y ^ 5) + (y * 7) }
        \\#[inline(never)] pub fn f2(x: i32) -> i32 { let y = x + 3; (y ^ 7) + (y * 9) }
        \\#[inline(never)] pub fn f3(x: i32) -> i32 { let y = x + 4; (y ^ 9) + (y * 11) }
        \\#[inline(never)] pub fn f4(x: i32) -> i32 { let y = x + 5; (y ^ 11) + (y * 13) }
        \\#[inline(never)] pub fn f5(x: i32) -> i32 { let y = x + 6; (y ^ 13) + (y * 15) }
        \\#[inline(never)] pub fn f6(x: i32) -> i32 { let y = x + 7; (y ^ 15) + (y * 17) }
        \\#[inline(never)] pub fn f7(x: i32) -> i32 { let y = x + 8; (y ^ 17) + (y * 19) }
        \\#[inline(never)] pub fn f8(x: i32) -> i32 { let y = x + 9; (y ^ 19) + (y * 21) }
        \\#[inline(never)] pub fn f9(x: i32) -> i32 { let y = x + 10; (y ^ 21) + (y * 23) }
        \\#[inline(never)] pub fn f10(x: i32) -> i32 { let y = x + 11; (y ^ 23) + (y * 25) }
        \\#[inline(never)] pub fn f11(x: i32) -> i32 { let y = x + 12; (y ^ 25) + (y * 27) }
    ;
    const bin_a_src =
        \\#![no_main]
        \\struct BinAOnly(i32);
        \\#[no_mangle] pub extern "C" fn target_hook(x: i32) -> i32 { x + 50 }
        \\#[inline(never)] fn own_a(x: i32) -> i32 { x + 100 }
        \\pub fn start(x: i32) -> i32 {
        \\    let p = demo::lib_id(BinAOnly(x));
        \\    own_a(p.0) + demo::call_hook(x) +
        \\        demo::f0(x) + demo::f1(x) + demo::f2(x) + demo::f3(x) +
        \\        demo::f4(x) + demo::f5(x) + demo::f6(x) + demo::f7(x) +
        \\        demo::f8(x) + demo::f9(x) + demo::f10(x) + demo::f11(x)
        \\}
    ;
    const bin_b_src =
        \\#![no_main]
        \\#[inline(never)] fn own_b(x: i32) -> i32 { x + 200 }
        \\pub fn start(x: i32) -> i32 {
        \\    own_b(x) +
        \\        demo::f0(x) + demo::f1(x) + demo::f2(x) + demo::f3(x) +
        \\        demo::f4(x) + demo::f5(x) + demo::f6(x) + demo::f7(x) +
        \\        demo::f8(x) + demo::f9(x) + demo::f10(x) + demo::f11(x)
        \\}
    ;
    const State = struct {
        fn read(_: A, file: []const u8) ![]const u8 {
            if (mem.eql(u8, file, "base")) return base_src;
            if (mem.endsWith(u8, file, "src/lib.rs")) return lib_src;
            if (mem.endsWith(u8, file, "bin_a.rs")) return bin_a_src;
            return bin_b_src;
        }
    };
    const Stat = struct {
        code: []const u8,
        path: []const u8,
        shared_path: []const u8,
        from_seed: bool,
        thin: bool,
        has_seed: bool,
        own_rows: usize,
        made_lib: usize,
        made_own: usize,
        lost: u32,
    };
    const Runner = struct {
        fn fileSize(io: Io, path: []const u8) !u64 {
            const f = try Io.Dir.cwd().openFile(io, path, .{});
            defer f.close(io);
            return (try f.stat(io)).size;
        }

        fn run(
            out_a: A,
            io: Io,
            pool: *work.WorkPool,
            home_dir: []const u8,
            bins: []const []const u8,
        ) ![]Stat {
            var mem_arena = heap.ArenaAllocator.init(t.allocator);
            defer mem_arena.deinit();
            const m = mem_arena.allocator();
            var base_s = try session.Session.init(m, &.{});
            const base_c = try base_s.add(.{
                .symbols = base_s.symbols,
                .id = @fromBackingInt(0),
                .name = "base",
                .file = "base",
                .read = State.read,
                .edition = .rust2024,
            });
            var base_db = try base_s.queries(@intCast(pool.threadCount()));
            var base_q = base_db.worker(m, 0);
            try base_q.buildIndex();
            const lib_unit: Unit = .{
                .package = .{ .dir = "/ws", .workspace = "/ws", .name = "demo", .version = "1.0.0" },
                .primary = true,
                .target = .{ .kind = .lib, .name = "demo", .path = "src/lib.rs" },
                .crate_name = "demo",
                .root = "/ws/src/lib.rs",
                .edition = .rust2024,
                .features = &.{},
                .cfgs = &.{},
                .env = &.{},
                .run_env = &.{},
                .dependencies = &.{},
                .build_script = null,
                .host = false,
                .harness = false,
            };
            const units = try m.alloc(Unit, 1 + bins.len);
            units[0] = lib_unit;
            const asked = try m.alloc(usize, bins.len);
            for (bins, 0..) |name, idx| {
                var u = lib_unit;
                const bin_path = try fmt.allocPrint(m, "src/bin/{s}.rs", .{name});
                u.target = .{ .kind = .bin, .name = name, .path = bin_path };
                u.crate_name = name;
                u.root = try fmt.allocPrint(m, "/ws/{s}", .{bin_path});
                u.dependencies = &.{.{ .unit = 0, .extern_name = "demo" }};
                units[1 + idx] = u;
                asked[idx] = 1 + idx;
            }
            var plan = try session.Plan.init(m, units, asked);
            plan.printed = .{ .dir = "/ws", .as = "" };
            var front = try session.Session.init(m, &.{base_c});
            front.base = &base_db;
            var roots: ArrayList(check.Root) = .empty;
            while (try plan.next(&front, State.read)) |c| try roots.append(m, .{ .crate = c });
            var db = try front.queries(@intCast(pool.threadCount()));
            const at: verdicts.At = .{ .home = home_dir, .base = @splat(23) };
            var own: verdicts.Own = .{};
            const report = try verdicts.judge(
                m,
                t.allocator,
                io,
                &db,
                roots.items,
                &plan,
                at,
                &own,
                .{ .pool = pool },
                .graph,
                null,
                null,
            );
            try t.expectEqual(0, report.status());

            var shelf_arena = heap.ArenaAllocator.init(t.allocator);
            defer shelf_arena.deinit();
            var shelf: Shelf = .{
                .a = shelf_arena.allocator(),
                .io = io,
                .home = home_dir,
                .own = &own,
                .share = bins.len > 1,
            };
            defer shelf.deinit();
            const out = try out_a.alloc(Stat, bins.len);
            for (bins, 0..) |_, idx| {
                var target_arena = heap.ArenaAllocator.init(t.allocator);
                defer target_arena.deinit();
                const target_a = target_arena.allocator();
                const root = plan.built[1 + idx].?;
                const root_cid = @backingInt(root.options.id);
                var product: mono.Product = .{
                    .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
                };
                const place = (try shelf.open(
                    target_a,
                    t.allocator,
                    &db,
                    root,
                    &product,
                    .{ .pool = pool },
                    root_cid,
                )).?;
                product.kept = try place.kept.keeper();
                try mono.fromDatabase(target_a, &db, root, pool, &product, null);
                var made_lib: usize = 0;
                var made_own: usize = 0;
                for (place.kept.used.items) |x| {
                    const cid = db.types.get(x.key).fn_def.def.crate;
                    if (cid == 1) {
                        if (x.from == .made and x.from.made.lane >= place.kept.checked.len) made_lib += 1;
                    } else if (cid == root_cid and x.from == .made) {
                        made_own += 1;
                    }
                }
                const kept_ptr = place.kept;
                const stat_item: Stat = .{
                    .code = &.{},
                    .path = try out_a.dupe(u8, place.path),
                    .shared_path = try out_a.dupe(u8, place.shared.?.path),
                    .from_seed = kept_ptr.reuse.from_seed,
                    .thin = kept_ptr.thin,
                    .has_seed = kept_ptr.seed != null,
                    .own_rows = kept_ptr.rows.count(),
                    .made_lib = made_lib,
                    .made_own = made_own,
                    .lost = kept_ptr.lost,
                };
                try Shelf.close(place, target_a, true);
                try t.expectEqual(@as(?[]align(heap.page_size_min) const u8, null), kept_ptr.mapped);
                try t.expectEqual(@as(?[]align(heap.page_size_min) const u8, null), kept_ptr.seed_mapped);
                const code = (try @import("../codegen/x86_64.zig").compileModule(
                    target_a,
                    &product.module,
                    .native,
                )).bytes.items;
                out[idx] = stat_item;
                out[idx].code = try out_a.dupe(u8, code);
            }
            try shelf.finish(t.allocator, .{ .pool = pool });
            return out;
        }
    };

    // 1. Cold multi-bin Shelf writes thin per-target overlays + one shared lib-* file.
    const cold = try Runner.run(a, t.io, lease.pool, home, &.{ "bin_a", "bin_b" });
    const shared_size = try Runner.fileSize(t.io, cold[0].shared_path);
    const bin_a_size = try Runner.fileSize(t.io, cold[0].path);
    const bin_b_size = try Runner.fileSize(t.io, cold[1].path);
    try t.expect(bin_a_size < shared_size);
    try t.expect(bin_b_size < shared_size);
    const bin_a_bytes = (try publication.read(t.io, Io.Dir.cwd(), cold[0].path, a, .@"16")).?;
    const bin_b_bytes = (try publication.read(t.io, Io.Dir.cwd(), cold[1].path, a, .@"16")).?;
    try t.expect(Kept.isThinFile(bin_a_bytes));
    try t.expect(Kept.isThinFile(bin_b_bytes));

    // 2. Warm multi-bin Shelf reloads thin overlays layered on lib-*: 0 lib/own re-made, own_rows << 12 shared fns.
    const warm = try Runner.run(a, t.io, lease.pool, home, &.{ "bin_a", "bin_b" });
    const fresh = try Runner.run(a, t.io, lease.pool, fresh_home, &.{ "bin_a", "bin_b" });
    for (warm, fresh) |w, fr| {
        try t.expect(!w.from_seed);
        try t.expect(w.thin);
        try t.expect(w.has_seed);
        try t.expectEqual(@as(u32, 0), w.lost);
        try t.expectEqual(@as(usize, 0), w.made_lib);
        try t.expectEqual(@as(usize, 0), w.made_own);
        try t.expect(w.own_rows <= 5);
        try t.expectEqualSlices(u8, fr.code, w.code);
    }

    // 3. Warm single-target (`!s.share`) reload of bin_a also layers thin overlay on lib-* with 0 re-made.
    const single = try Runner.run(a, t.io, lease.pool, home, &.{"bin_a"});
    try t.expect(!single[0].from_seed);
    try t.expect(single[0].thin);
    try t.expect(single[0].has_seed);
    try t.expectEqual(@as(usize, 0), single[0].made_lib);
    try t.expectEqual(@as(usize, 0), single[0].made_own);
    try t.expectEqualSlices(u8, fresh[0].code, single[0].code);

    // 4. Deleting lib-* falls back cleanly: bin_a still reuses its own private rows and re-makes missing lib rows.
    try Io.Dir.cwd().deleteFile(t.io, cold[0].shared_path);
    const fallback = try Runner.run(a, t.io, lease.pool, home, &.{"bin_a"});
    try t.expect(!fallback[0].from_seed);
    try t.expect(fallback[0].thin);
    try t.expect(!fallback[0].has_seed);
    try t.expectEqual(@as(usize, 0), fallback[0].made_own);
    try t.expect(fallback[0].made_lib >= 12);
    try t.expectEqualSlices(u8, fresh[0].code, fallback[0].code);
}

test "project.instances thin overlay proof preserves early skip and invalidates on omitted lib edits or missing lib-*" {
    const t = std.testing;
    const check = @import("../rust/check.zig");
    const work = @import("../fast/work_pool.zig");
    const Unit = @import("../rust/package/mod.zig").Unit;

    const lease = try work.acquirePool(t.io, 2);
    defer lease.release();
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var fresh_tmp = t.tmpDir(.{});
    defer fresh_tmp.cleanup();
    var seed_tmp = t.tmpDir(.{});
    defer seed_tmp.cleanup();
    var swap_tmp = t.tmpDir(.{});
    defer swap_tmp.cleanup();
    var arena = heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const home = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    const fresh_home = try fresh_tmp.dir.realPathFileAlloc(t.io, ".", a);
    const seed_home = try seed_tmp.dir.realPathFileAlloc(t.io, ".", a);
    const swap_home = try swap_tmp.dir.realPathFileAlloc(t.io, ".", a);

    const base_src = @import("../rust/tests/programs.zig").items ++
        \\#[lang="copy"] pub trait Copy {}
        \\#[lang="drop"] pub trait Drop { fn drop(&mut self); }
    ;
    const lib_v1 =
        \\#[inline(never)] pub fn lib_common(x: i32) -> i32 { x + 5 }
        \\#[inline(never)] pub fn lib_used_a(x: i32) -> i32 { x + 1 }
        \\#[inline(never)] pub fn lib_used_b(x: i32) -> i32 { x + 2 }
        \\#[inline(never)] pub fn lib_unused(x: i32) -> i32 { x + 3 }
    ;
    const lib_unused_edit =
        \\#[inline(never)] pub fn lib_common(x: i32) -> i32 { x + 5 }
        \\#[inline(never)] pub fn lib_used_a(x: i32) -> i32 { x + 1 }
        \\#[inline(never)] pub fn lib_used_b(x: i32) -> i32 { x + 2 }
        \\#[inline(never)] pub fn lib_unused(x: i32) -> i32 { x + 9 }
    ;
    const lib_a_edit =
        \\#[inline(never)] pub fn lib_common(x: i32) -> i32 { x + 5 }
        \\#[inline(never)] pub fn lib_used_a(x: i32) -> i32 { x + 7 }
        \\#[inline(never)] pub fn lib_used_b(x: i32) -> i32 { x + 2 }
        \\#[inline(never)] pub fn lib_unused(x: i32) -> i32 { x + 9 }
    ;
    const lib_io_edit =
        \\extern "C" { fn ext_io(); }
        \\#[inline(never)] pub fn lib_common(x: i32) -> i32 { x + 5 }
        \\#[inline(never)] pub fn lib_used_a(x: i32) -> i32 { unsafe { ext_io(); } x + 7 }
        \\#[inline(never)] pub fn lib_used_b(x: i32) -> i32 { x + 2 }
        \\#[inline(never)] pub fn lib_unused(x: i32) -> i32 { x + 9 }
    ;
    const bin_a_src =
        \\#![no_main]
        \\#[blaze::limit(io)]
        \\pub fn start(x: i32) -> i32 { demo::lib_common(x) + demo::lib_used_a(x) + 10 }
    ;
    const bin_b_src =
        \\#![no_main]
        \\pub fn start(x: i32) -> i32 { demo::lib_used_b(x) + 20 }
    ;
    const bin_io_src =
        \\#![no_main]
        \\pub fn start(x: i32) -> i32 { demo::lib_common(x) + demo::lib_used_a(x) + 30 }
    ;
    const State = struct {
        threadlocal var lib: []const u8 = "";

        fn read(_: A, file: []const u8) ![]const u8 {
            if (mem.eql(u8, file, "base")) return base_src;
            if (mem.endsWith(u8, file, "src/lib.rs")) return lib;
            if (mem.endsWith(u8, file, "bin_a.rs")) return bin_a_src;
            if (mem.endsWith(u8, file, "bin_io.rs")) return bin_io_src;
            return bin_b_src;
        }
    };
    const ProofStat = struct {
        code: []const u8,
        shared_path: []const u8,
        open_proof: ?reuse.Key,
        saved_proof: ?reuse.Key,
        open_own_rows: usize,
    };
    const Runner = struct {
        fn run(
            out_a: A,
            io: Io,
            pool: *work.WorkPool,
            home_dir: []const u8,
            lib_src: []const u8,
            bins: []const []const u8,
            watch_owners: bool,
        ) ![]ProofStat {
            var mem_arena = heap.ArenaAllocator.init(t.allocator);
            defer mem_arena.deinit();
            const m = mem_arena.allocator();
            State.lib = lib_src;
            var base_s = try session.Session.init(m, &.{});
            const base_c = try base_s.add(.{
                .symbols = base_s.symbols,
                .id = @fromBackingInt(0),
                .name = "base",
                .file = "base",
                .read = State.read,
                .edition = .rust2024,
            });
            var base_db = try base_s.queries(@intCast(pool.threadCount()));
            var base_q = base_db.worker(m, 0);
            try base_q.buildIndex();
            const lib_unit: Unit = .{
                .package = .{ .dir = "/ws", .workspace = "/ws", .name = "demo", .version = "1.0.0" },
                .primary = true,
                .target = .{ .kind = .lib, .name = "demo", .path = "src/lib.rs" },
                .crate_name = "demo",
                .root = "/ws/src/lib.rs",
                .edition = .rust2024,
                .features = &.{},
                .cfgs = &.{},
                .env = &.{},
                .run_env = &.{},
                .dependencies = &.{},
                .build_script = null,
                .host = false,
                .harness = false,
            };
            const units = try m.alloc(Unit, 1 + bins.len);
            units[0] = lib_unit;
            const asked = try m.alloc(usize, bins.len);
            for (bins, 0..) |name, idx| {
                var u = lib_unit;
                const bin_path = try fmt.allocPrint(m, "src/bin/{s}.rs", .{name});
                u.target = .{ .kind = .bin, .name = name, .path = bin_path };
                u.crate_name = name;
                u.root = try fmt.allocPrint(m, "/ws/{s}", .{bin_path});
                u.dependencies = &.{.{ .unit = 0, .extern_name = "demo" }};
                units[1 + idx] = u;
                asked[idx] = 1 + idx;
            }
            var plan = try session.Plan.init(m, units, asked);
            plan.printed = .{ .dir = "/ws", .as = "" };
            var front = try session.Session.init(m, &.{base_c});
            front.base = &base_db;
            var roots: ArrayList(check.Root) = .empty;
            while (try plan.next(&front, State.read)) |c| try roots.append(m, .{ .crate = c });
            var db = try front.queries(@intCast(pool.threadCount()));
            const at: verdicts.At = .{ .home = home_dir, .base = @splat(29) };
            var own: verdicts.Own = .{};
            const report = try verdicts.judge(
                m,
                t.allocator,
                io,
                &db,
                roots.items,
                &plan,
                at,
                &own,
                .{ .pool = pool },
                .graph,
                null,
                null,
            );
            try t.expectEqual(0, report.status());

            var shelf_arena = heap.ArenaAllocator.init(t.allocator);
            defer shelf_arena.deinit();
            var shelf: Shelf = .{
                .a = shelf_arena.allocator(),
                .io = io,
                .home = home_dir,
                .own = &own,
                .share = bins.len > 1,
            };
            defer shelf.deinit();
            const out = try out_a.alloc(ProofStat, bins.len);
            for (bins, 0..) |_, idx| {
                var target_arena = heap.ArenaAllocator.init(t.allocator);
                defer target_arena.deinit();
                const target_a = target_arena.allocator();
                const root = plan.built[1 + idx].?;
                const root_cid = @backingInt(root.options.id);
                var product: mono.Product = .{
                    .roots = &.{.{ .name = "start", .signature = .{ .uniform = .{ .scalar = .i32, .arity = 1 } } }},
                };
                var open_place: ?Shelf.Place = (try shelf.open(
                    target_a,
                    t.allocator,
                    &db,
                    root,
                    &product,
                    .{ .pool = pool },
                    root_cid,
                )).?;
                defer if (open_place) |p| p.kept.close();
                const place = open_place.?;
                const open_proof = place.kept.proof;
                const open_own_rows = place.kept.rows.count();
                product.kept = try place.kept.keeper();
                try mono.fromDatabase(target_a, &db, root, pool, &product, null);
                place.kept.watch(if (watch_owners) product.owners else &.{});
                const shared_path = try out_a.dupe(u8, place.shared.?.path);
                const kept_ptr = place.kept;
                open_place = null;
                try Shelf.close(place, target_a, true);
                const code = (try @import("../codegen/x86_64.zig").compileModule(
                    target_a,
                    &product.module,
                    .native,
                )).bytes.items;
                out[idx] = .{
                    .code = try out_a.dupe(u8, code),
                    .shared_path = shared_path,
                    .open_proof = open_proof,
                    .saved_proof = kept_ptr.proof,
                    .open_own_rows = open_own_rows,
                };
            }
            try shelf.finish(t.allocator, .{ .pool = pool });
            return out;
        }
    };

    // 1. Cold multi-bin build (`.scope` receipt) produces non-null thin proofs for both targets.
    const cold = try Runner.run(a, t.io, lease.pool, home, lib_v1, &.{ "bin_a", "bin_b" }, true);
    try t.expectEqual(@as(?reuse.Key, null), cold[0].open_proof);
    try t.expectEqual(@as(?reuse.Key, null), cold[1].open_proof);
    try t.expect(cold[0].saved_proof != null);
    try t.expect(cold[1].saved_proof != null);

    // 2. Zero-edit reload (both multi-bin and single-target) preserves the exact proof key.
    const warm_multi = try Runner.run(a, t.io, lease.pool, home, lib_v1, &.{ "bin_a", "bin_b" }, true);
    try t.expectEqual(cold[0].saved_proof, warm_multi[0].open_proof);
    try t.expectEqual(cold[1].saved_proof, warm_multi[1].open_proof);
    const warm_single = try Runner.run(a, t.io, lease.pool, home, lib_v1, &.{"bin_a"}, true);
    try t.expectEqual(cold[0].saved_proof, warm_single[0].open_proof);

    // 3. Seed-backed thin overlay (`thin_seed_graph`) preserves proof on zero-edit and unrelated lib edits,
    //    and invalidates ONLY the affected target on omitted lib edits.
    //    First populate `lib-*` with both targets, then save each target's seed-backed thin overlay against that
    //    stable `lib-*` (deleting per-target overlays so both bind to the same `sd.graph_key`).
    _ = try Runner.run(a, t.io, lease.pool, seed_home, lib_v1, &.{ "bin_a", "bin_b" }, true);
    {
        var inst_dir = try seed_tmp.dir.openDir(t.io, ".blaze/store/instances-1", .{ .iterate = true });
        defer inst_dir.close(t.io);
        var it = inst_dir.iterate();
        while (try it.next(t.io)) |entry| {
            if (!mem.startsWith(u8, entry.name, "lib-")) try inst_dir.deleteFile(t.io, entry.name);
        }
    }
    const s_cold = try Runner.run(a, t.io, lease.pool, seed_home, lib_v1, &.{ "bin_a", "bin_b" }, true);
    try t.expect(s_cold[0].saved_proof != null);
    try t.expect(s_cold[1].saved_proof != null);
    const s_unrelated = try Runner.run(a, t.io, lease.pool, seed_home, lib_unused_edit, &.{ "bin_a", "bin_b" }, true);
    try t.expectEqual(s_cold[0].saved_proof, s_unrelated[0].open_proof);
    try t.expectEqual(s_cold[1].saved_proof, s_unrelated[1].open_proof);
    const s_edited = try Runner.run(a, t.io, lease.pool, seed_home, lib_a_edit, &.{ "bin_a", "bin_b" }, true);
    const fresh_edited = try Runner.run(a, t.io, lease.pool, fresh_home, lib_a_edit, &.{ "bin_a", "bin_b" }, true);
    try t.expectEqual(@as(?reuse.Key, null), s_edited[0].open_proof);
    try t.expect(s_edited[0].saved_proof != null);
    try t.expect(!mem.eql(u8, &s_cold[0].saved_proof.?, &s_edited[0].saved_proof.?));
    try t.expectEqual(s_cold[1].saved_proof, s_edited[1].open_proof);
    try t.expectEqualSlices(u8, fresh_edited[0].code, s_edited[0].code);
    try t.expectEqualSlices(u8, fresh_edited[1].code, s_edited[1].code);

    // 4. Replacing `lib-*` with a different build's `lib-*` for `lib_a_edit` must invalidate BOTH `.scope`
    //    (`thin_scope_facts`) and `.written`/`.seed` (`thin_seed_graph`) receipts even when `watch(&.{})` is used.
    const swap_other = try Runner.run(a, t.io, lease.pool, swap_home, lib_a_edit, &.{ "bin_a", "bin_b" }, false);
    const replacement_seed = (try publication.read(t.io, Io.Dir.cwd(), swap_other[0].shared_path, a, .@"16")).?;
    var scope_swap_tmp = t.tmpDir(.{});
    defer scope_swap_tmp.cleanup();
    const scope_swap_home = try scope_swap_tmp.dir.realPathFileAlloc(t.io, ".", a);
    const sc_v1 = try Runner.run(a, t.io, lease.pool, scope_swap_home, lib_v1, &.{ "bin_a", "bin_b" }, false);
    try t.expect(sc_v1[0].saved_proof != null);
    try publication.write(t.io, Io.Dir.cwd(), sc_v1[0].shared_path, &.{replacement_seed}, .{ .kind = .private });
    const sc_swapped = try Runner.run(a, t.io, lease.pool, scope_swap_home, lib_a_edit, &.{ "bin_a", "bin_b" }, false);
    try t.expectEqual(@as(?reuse.Key, null), sc_swapped[0].open_proof);

    var graph_swap_tmp = t.tmpDir(.{});
    defer graph_swap_tmp.cleanup();
    const graph_swap_home = try graph_swap_tmp.dir.realPathFileAlloc(t.io, ".", a);
    const gr_v1 = try Runner.run(a, t.io, lease.pool, graph_swap_home, lib_v1, &.{"bin_a"}, false);
    try t.expect(gr_v1[0].saved_proof != null);
    try publication.write(t.io, Io.Dir.cwd(), gr_v1[0].shared_path, &.{replacement_seed}, .{ .kind = .private });
    const gr_swapped = try Runner.run(a, t.io, lease.pool, graph_swap_home, lib_a_edit, &.{"bin_a"}, false);
    try t.expectEqual(@as(?reuse.Key, null), gr_swapped[0].open_proof);

    // 5. Deleting lib-* clears proof on reopen (thin overlay never claims a proof without its backing seed).
    try Io.Dir.cwd().deleteFile(t.io, cold[0].shared_path);
    const missing_seed = try Runner.run(a, t.io, lease.pool, home, lib_v1, &.{ "bin_a", "bin_b" }, true);
    try t.expectEqual(@as(?reuse.Key, null), missing_seed[0].open_proof);
    try t.expectEqual(@as(?reuse.Key, null), missing_seed[1].open_proof);

    // 6. Replacing `lib-*` with an effectful `lib_used_a` must not reuse the thin overlay's stale pure caller summary.
    var io_src_tmp = t.tmpDir(.{});
    defer io_src_tmp.cleanup();
    const io_src_home = try io_src_tmp.dir.realPathFileAlloc(t.io, ".", a);
    const io_seed_build = try Runner.run(a, t.io, lease.pool, io_src_home, lib_io_edit, &.{"bin_io"}, true);
    const io_seed_bytes = (try publication.read(t.io, Io.Dir.cwd(), io_seed_build[0].shared_path, a, .@"16")).?;
    var io_target_tmp = t.tmpDir(.{});
    defer io_target_tmp.cleanup();
    const io_target_home = try io_target_tmp.dir.realPathFileAlloc(t.io, ".", a);
    const io_pure = try Runner.run(a, t.io, lease.pool, io_target_home, lib_v1, &.{"bin_a"}, true);
    try publication.write(t.io, Io.Dir.cwd(), io_pure[0].shared_path, &.{io_seed_bytes}, .{ .kind = .private });
    try t.expectError(
        error.EffectViolation,
        Runner.run(a, t.io, lease.pool, io_target_home, lib_io_edit, &.{"bin_a"}, true),
    );

    // 7. After a library edit invalidating shared rows, a multi-target rebuild omits all rebuilt library rows from
    //    every sibling thin overlay (instead of duplicating them into each target) and refreshes lib-* at finish.
    var lib_edit_tmp = t.tmpDir(.{});
    defer lib_edit_tmp.cleanup();
    const lib_edit_home = try lib_edit_tmp.dir.realPathFileAlloc(t.io, ".", a);
    _ = try Runner.run(a, t.io, lease.pool, lib_edit_home, lib_v1, &.{ "bin_a", "bin_io" }, true);
    const after_edit = try Runner.run(a, t.io, lease.pool, lib_edit_home, lib_a_edit, &.{ "bin_a", "bin_io" }, true);
    try t.expectEqual(@as(?reuse.Key, null), after_edit[0].open_proof);
    try t.expectEqual(@as(?reuse.Key, null), after_edit[1].open_proof);
    try t.expect(after_edit[0].saved_proof != null);
    try t.expect(after_edit[1].saved_proof != null);
    const after_edit_reload = try Runner.run(
        a,
        t.io,
        lease.pool,
        lib_edit_home,
        lib_a_edit,
        &.{ "bin_a", "bin_io" },
        true,
    );
    try t.expectEqual(after_edit[0].saved_proof, after_edit_reload[0].open_proof);
    try t.expectEqual(after_edit[1].saved_proof, after_edit_reload[1].open_proof);
    try t.expectEqual(@as(usize, 1), after_edit_reload[0].open_own_rows);
    try t.expectEqual(@as(usize, 1), after_edit_reload[1].open_own_rows);
}
