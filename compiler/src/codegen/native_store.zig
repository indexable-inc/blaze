const std = @import("std");
const builtin = @import("builtin");
const ssa = @import("../ir/ssa/mod.zig");
const squeeze = @import("../fast/squeeze.zig");
const add = ssa.digest.add;
const tables = @import("unwind_tables.zig");
const Hash = std.crypto.hash.sha2.Sha256;
const A = std.mem.Allocator;
const S = []const u8;
const Io = std.Io;

const pack = @import("pack.zig");
const opt = @import("../ir/opt.zig");
const work_pool = @import("../fast/work_pool.zig");
pub const Goal = pack.Goal;
pub const Options = pack.Options;
pub const Shelf = pack.Shelf;
pub const TestFiles = pack.Files;
pub const BufBlake3 = pack.BufBlake3;
const assert = std.debug.assert;

/// Bit flags mixed into per-function native cache keys.
pub const KeyFlags = struct {
    pub const split_cold: u8 = 1 << 0;
    pub const allow_nonleaf_r15: u8 = 1 << 1;
    pub const build_local_opt: u8 = 1 << 2;
};

// The rest of Frame.saved is undefined.
pub const Frame = struct {
    base: u8,
    size: u32,
    saved: []const tables.Frame.Saved,

    pub fn of(f: *const ?tables.Frame) ?Frame {
        if (f.*) |*x| {
            return .{ .base = x.base, .size = x.size, .saved = x.saved[0..x.len] };
        }
        return null;
    }

    pub fn unpack(f: Frame) tables.Frame {
        var out: tables.Frame = .{ .base = f.base, .size = f.size };
        for (f.saved) |s| out.keep(s.reg, s.below);
        return out;
    }
};

/// Capture before relocation so moving a callee does not change its callers.
pub const Inventory = struct {
    pub const Function = struct { digest: S, name: S = "", size_bytes: u64 };
    a: A,
    functions: []Function = &.{},

    /// Stream borrowed native rows instead of retaining a size report.
    stream: ?struct { context: *anyopaque, emit: *const fn (*anyopaque, pack.Key, pack.Key, S) void } = null,

    fn collect(inv: *Inventory, p: *const pack.Store, results: anytype) A.Error!void {
        // A local pack can contain unrelated rows. Export from the build.
        if (inv.stream) |sink| {
            var seen: std.AutoHashMapUnmanaged(pack.Key, void) = .empty;
            var w: squeeze.Writer = .{ .by = {}, .a = p.a };
            for (p.keys, results) |maybe, *result| {
                const key = maybe orelse continue;
                if ((try seen.getOrPut(p.a, key)).found_existing) continue;
                w.bytes.clearRetainingCapacity();
                if (try Store.saveCode(&w, {}, 0, result)) sink.emit(sink.context, p.domain, key, w.bytes.items);
            }
            return;
        }
        inv.functions = try inv.a.alloc(Function, results.len);
        for (results, inv.functions) |*result, *row| {
            // Both backends have already checked every frame.
            const code = result.save(result.frame catch unreachable);
            const bytes = if (@hasField(@TypeOf(code), "words")) std.mem.sliceAsBytes(code.words) else code.bytes;
            var hash = Hash.init(.{});
            add(&hash, code);
            row.* = .{
                .digest = try inv.a.dupe(u8, &std.fmt.bytesToHex(hash.finalResult(), .lower)),
                .size_bytes = bytes.len,
            };
        }
    }
};

pub const Store = struct {
    inventory: ?*Inventory = null,
    extern_syms: []const S = &.{},
    extern_libs: []const ?opt.Library = &.{},
    any_miss: std.atomic.Value(bool) = .init(false),
    captured: bool = false,
    opened_rows_len: usize = 0,
    opened_rows_ptr: usize = 0,
    pack: pack.Store,

    pub fn open(
        a: A,
        io: Io,
        home: S,
        options: Options,
        target: @import("executable.zig").Target,
        cpu: @import("../cpu_features.zig").CpuFeatures,
        m: *const ssa.Module,
    ) !Store {
        const lease = if (m.functions.items.len >= 16) work_pool.acquireSharedPool() catch null else null;
        defer if (lease) |owned| owned.release();
        const team = if (lease) |owned| owned.pool else null;
        const extern_libs = try a.alloc(?opt.Library, m.extern_syms.items.len);
        errdefer a.free(extern_libs);
        for (m.extern_syms.items, extern_libs) |sym, *slot| {
            slot.* = std.meta.stringToEnum(opt.Library, sym);
        }
        const loaded: pack.Store = try .openPackWithTeam(
            a,
            io,
            home,
            options,
            @tagName(target),
            cpu,
            m,
            .native,
            team,
        );
        const rows = if (loaded.shelf_entry) |entry| &entry.rows else &loaded.rows;
        return .{
            .extern_syms = m.extern_syms.items,
            .extern_libs = extern_libs,
            .opened_rows_len = rows.entries.len,
            .opened_rows_ptr = @intFromPtr(rows.entries.bytes),
            .pack = loaded,
        };
    }

    /// Once per group of functions with final masks. Install verified
    /// replies before dispatch. The ordinary take path handles all hits.
    pub fn missing(
        s: *const Store,
        a: A,
        m: *const ssa.Module,
        order: []const usize,
        masks: ?[]const u32,
        fp_masks: ?[]const u16,
    ) !pack.Batch {
        return s.missingWithFlags(a, m, order, masks, fp_masks, 0);
    }

    pub fn missingWithFlags(
        s: *const Store,
        a: A,
        m: *const ssa.Module,
        order: []const usize,
        masks: ?[]const u32,
        fp_masks: ?[]const u16,
        flags: u8,
    ) !pack.Batch {
        assert(m.functions.items.len == s.pack.keys.len);
        var batch: pack.Batch = .{ .domain = s.pack.domain };
        for (order) |i| {
            assert(i < m.functions.items.len);
            const key = s.keyOf(&m.functions.items[i], masks, fp_masks, flags) orelse continue;
            if (!s.pack.hasRow(key)) try batch.want(a, key);
        }
        return batch;
    }

    /// Called by disjoint jobs after inlining, vectorization and publication
    /// of the exact callee masks seen by this allocation. Module references
    /// in the SSA are rebound before the merge resolves addresses.
    fn keyOf(
        s: *const Store,
        f: *const ssa.Function,
        masks: ?[]const u32,
        fp_masks: ?[]const u16,
        key_flags: u8,
    ) ?pack.Key {
        if (f.machine != null) return null;
        var h: BufBlake3 = .{};
        if (builtin.is_test and s.pack.options.omit_instructions) {
            var body = f.*;
            body.insts = .{};
            ssa.digest.nativeBody(&h, &body);
        } else {
            ssa.digest.nativeBody(&h, f);
        }
        if (key_flags != 0) add(&h, key_flags);
        const track_extern_lib = (key_flags & KeyFlags.build_local_opt) != 0 and s.extern_syms.len != 0;
        if (masks != null or track_extern_lib) {
            if (masks) |table| if (fp_masks) |fp_table| assert(fp_table.len == table.len);
            const ops = f.insts.items(.op);
            const lhss = f.insts.items(.lhs);
            const auxs = f.insts.items(.aux);
            for (ops, lhss, auxs) |op, lhs, id| {
                if (op == .call) {
                    if (masks) |table| {
                        if (id >= table.len) return null;
                        add(&h, table[id]);
                        if (fp_masks) |fp_table| add(&h, fp_table[id]);
                    }
                } else if (track_extern_lib and op == .extern_addr) {
                    // Deferred stack coloring classifies known C-library calls by extern symbol name.
                    const lib: ?opt.Library = if (lhs < s.extern_libs.len)
                        s.extern_libs[lhs]
                    else if (lhs < s.extern_syms.len)
                        std.meta.stringToEnum(opt.Library, s.extern_syms[lhs])
                    else
                        null;
                    add(&h, lib);
                }
            }
        }
        var out: pack.Key = undefined;
        h.final(&out);
        return out;
    }

    pub fn take(
        s: *Store,
        a: A,
        i: usize,
        f: *const ssa.Function,
        masks: ?[]const u32,
        fp_masks: ?[]const u16,
        result: anytype,
    ) A.Error!bool {
        return s.takeWithFlags(a, i, f, masks, fp_masks, 0, result);
    }

    pub fn takeWithFlags(
        s: *Store,
        a: A,
        i: usize,
        f: *const ssa.Function,
        masks: ?[]const u32,
        fp_masks: ?[]const u16,
        flags: u8,
        result: anytype,
    ) A.Error!bool {
        const key = s.keyOf(f, masks, fp_masks, flags) orelse return false;
        var r = s.pack.lookup(i, key) orelse {
            if (!s.any_miss.load(.monotonic)) s.any_miss.store(true, .monotonic);
            return false;
        };
        const T = std.meta.Child(@TypeOf(result));
        const x = (if (comptime @hasDecl(T.Saved, "decodeRow"))
            T.Saved.decodeRow(&r, a)
        else
            r.one(a, T.Saved)) catch |err| switch (err) {
            error.OutOfMemory => return error.OutOfMemory,
            error.OutOfStep => {
                s.pack.keys[i] = null;
                return false;
            },
        };
        if (!x.rebind(f)) {
            s.pack.keys[i] = null;
            return false;
        }
        result.restore(x);
        return true;
    }

    /// After all checks and before addresses are written into the patches.
    pub fn capture(s: *Store, results: anytype) A.Error!void {
        if (s.inventory) |inv| try inv.collect(&s.pack, results);
        const rows = if (s.pack.shelf_entry) |entry| &entry.rows else &s.pack.rows;
        const unchanged_rows = rows.entries.len == s.opened_rows_len and
            @intFromPtr(rows.entries.bytes) == s.opened_rows_ptr;
        const first_capture = !s.captured;
        s.captured = true;
        if (first_capture and unchanged_rows and !s.any_miss.load(.monotonic)) {
            var hits: usize = 0;
            for (s.pack.keys) |maybe| {
                if (maybe) |key| {
                    if (std.debug.runtime_safety) assert(s.pack.hasRow(key));
                    hits += 1;
                }
            }
            s.pack.hits += hits;
            return;
        }
        return s.pack.publish(results, {}, saveCode);
    }

    fn saveCode(w: *squeeze.Writer, _: void, _: usize, result: anytype) A.Error!bool {
        const code = result.save(result.frame catch return false);
        const Saved = @TypeOf(code);
        if (comptime @hasDecl(Saved, "encodeRow")) {
            try Saved.encodeRow(w, &code);
        } else {
            try w.one(Saved, &code);
        }
        return true;
    }
};
