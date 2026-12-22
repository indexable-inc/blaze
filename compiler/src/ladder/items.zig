//! Share discovery, dependency order, source boundaries and accounting with names.
const std = @import("std");
const A = std.mem.Allocator;
const Io = std.Io;
const Str = []const u8;
const path = std.fs.path;
const now = @import("../accel/platform.zig").now;
const rust = @import("../rust/mod.zig");
const Options = @import("mod.zig").Options;
const ladder = @import("names.zig");

pub fn score(s: *rust.session.Session, keep: A, scratch: A, targets: []const ?*ladder.Result) !void {
    const start = now();
    var db = s.queries(1) catch |err| {
        if (err == error.OutOfMemory) return err;
        for (targets) |target| if (target) |r| try r.count(keep, @errorName(err));
        return;
    };
    var q = db.worker(s.a, 0);
    q.query_scratch = scratch;
    q.buildIndex() catch |err| switch (err) {
        error.OutOfMemory => return err,
        error.Cycle, error.Reported => {
            for (targets) |target| if (target) |r| try r.count(keep, "incomplete impl index");
        },
    };
    for (db.definitions) |d| {
        const r = targets[d.crate] orelse continue;
        q.answer(d) catch |err| switch (err) {
            error.OutOfMemory => return err,
            error.Cycle, error.Reported => continue,
        };
        r.answered += 1;
    }
    if (db.indexed) for (db.definitions) |d| {
        if (targets[d.crate] == null) continue;
        inline for (.{ rust.items.check.orphan, rust.items.check.coherence, rust.items.check.wellFormed }) |pass| {
            pass(&q, d) catch |err| switch (err) {
                error.OutOfMemory => return err,
                error.Cycle, error.Reported => {},
            };
        }
    };
    const elapsed = now() - start;
    var count: usize = 0;
    for (targets) |target| if (target != null) {
        count += 1;
    };
    for (targets) |target| if (target) |r| {
        r.query_ns = elapsed / count;
    };
    for (q.faults.items) |f| {
        var buffer: [512]u8 = undefined;
        const key = std.fmt.bufPrint(&buffer, "{s} ({s}/{s})", .{ f.reason, @tagName(q.kind(f.def)), @tagName(q.node(f.def)) }) catch return error.OversizedDiagnostic;
        if (targets[f.def.crate]) |r| try r.count(keep, key) else {
            for (targets) |target| if (target) |r| try r.count(keep, key);
        }
    }
}

pub fn run(comptime _: type, a: A, io: Io, roots: []const Str, opts: Options, w: *Io.Writer) !u8 {
    var boundary = opts.names_root;
    if (boundary == null and roots.len != 0) {
        const first = try Io.Dir.cwd().realPathFileAlloc(io, roots[0], a);
        if (path.dirname(first)) |parent| {
            if (try ladder.hasFile(io, try path.join(a, &.{ parent, "Cargo.toml" })) and try ladder.isVendored(a, io, parent)) boundary = parent;
        }
    }
    return ladder.runStage(a, io, roots, opts.top, boundary, opts.jobs, opts.unlocked, true, opts.failures, w);
}

fn matches(types: rust.ty.Types, t: rust.ty.Term, s: Str) bool {
    switch (types.get(t)) {
        .prim => |p| return std.mem.eql(u8, s, @tagName(p)),
        .param => |p| return p.index == 0 and std.mem.eql(u8, s, "Self"),
        .tuple => return t == rust.ty.Term.unit and std.mem.eql(u8, s, "()"),
        inline .ref, .ptr => |v, k| {
            const prefix: Str = if (k == .ref) (if (v.mutability == .mut) "&mut " else "&") else (if (v.mutability == .mut) "*mut " else "*const ");
            return std.mem.startsWith(u8, s, prefix) and matches(types, v.ty, s[prefix.len..]);
        },
        else => return false,
    }
}

// items_oracle.py supplies declarations and rustdoc's types in source order.
// Measure the queries alone, excluding parser, names fixture and comparison.
pub fn oracle(a: A, io: Io, dir: Str, w: *Io.Writer) !u8 {
    const fixture = @import("../rust/items/fixture.zig");
    const source = try Io.Dir.cwd().readFileAlloc(io, try path.join(a, &.{ dir, "sample.rs" }), a, .limited(16 << 20));
    const expected = try Io.Dir.cwd().readFileAlloc(io, try path.join(a, &.{ dir, "expected.tsv" }), a, .limited(16 << 20));
    const symbols = try a.create(@import("../rust/symbols.zig").Symbols);
    try symbols.init(a);
    const cr = try fixture.parse(a, symbols, source);
    const global = try a.create(rust.ty.Global);
    try global.init(a);
    const start = now();
    var db = try rust.items.Database(fixture.Crate).init(a, symbols, global, &.{&cr}, &.{cr.count()}, 1);
    var q = db.worker(a, 0);
    for (db.definitions) |d| try q.answer(d);
    try q.buildIndex();
    const elapsed = now() - start;
    var lines = std.mem.tokenizeScalar(u8, expected, '\n');
    var count: usize = 0;
    for (db.definitions) |d| {
        if (q.kind(d) != .assoc_fn) continue;
        const sig = try q.signature(d);
        const s = q.types.get(sig.sig).sig;
        const line = lines.next() orelse return error.MissingSignature;
        var fields = std.mem.splitScalar(u8, line, '\t');
        var ok = std.mem.eql(u8, fields.next().?, if (sig.constness == .const_) "1" else "0");
        ok = std.mem.eql(u8, fields.next() orelse return error.MissingFlags, if (s.flags.is_unsafe) "1" else "0") and ok;
        for (q.types.items(s.tys)) |arg| ok = matches(q.types, arg.term(), fields.next() orelse return error.MissingType) and ok;
        if (!ok or fields.next() != null) {
            std.debug.print("signature {s} expected {s}\n", .{ q.text(q.name(d)), line });
            return error.SignatureMismatch;
        }
        count += 1;
    }
    if (lines.next() != null or count == 0) return error.SignatureCount;
    try w.print("items oracle: {d} signatures matched, {d} definitions, {d} bytes, {d} ns, {d:.2} MB/s per core\n", .{ count, cr.count(), source.len, elapsed, @as(f64, @floatFromInt(source.len)) * 1000 / @as(f64, @floatFromInt(elapsed)) });
    return 0;
}
// The backing allocator must itself support concurrent calls. Charge the
// requested bytes, including outstanding reservations, before touching it.
pub const Budget = struct {
    const Atomic = std.atomic.Value;
    const Allocator = std.mem.Allocator;
    const Alignment = std.mem.Alignment;

    backing: Allocator,
    limit: usize,
    live: Atomic(usize) = .init(0),
    high: Atomic(usize) = .init(0),
    denied: Atomic(bool) = .init(false),

    pub fn init(backing: Allocator, limit: usize) Budget {
        return .{ .backing = backing, .limit = limit };
    }

    pub fn allocator(self: *Budget) Allocator {
        return .{ .ptr = self, .vtable = &.{
            .alloc = alloc,
            .resize = resize,
            .remap = remap,
            .free = free,
        } };
    }

    pub fn used(self: *const Budget) usize {
        return self.live.load(.monotonic);
    }

    pub fn peak(self: *const Budget) usize {
        return self.high.load(.monotonic);
    }

    pub fn exceeded(self: *const Budget) bool {
        return self.denied.load(.monotonic);
    }

    fn reserve(self: *Budget, bytes: usize) bool {
        if (bytes == 0) return true;
        var old = self.used();
        while (bytes <= self.limit - old) {
            const next = old + bytes;
            old = self.live.cmpxchgWeak(old, next, .monotonic, .monotonic) orelse {
                if (next > self.peak()) _ = self.high.fetchMax(next, .monotonic);
                return true;
            };
        }
        self.denied.store(true, .monotonic);
        return false;
    }

    fn release(self: *Budget, bytes: usize) void {
        if (bytes != 0) _ = self.live.fetchSub(bytes, .monotonic);
    }

    fn alloc(ctx: *anyopaque, len: usize, alignment: Alignment, ra: usize) ?[*]u8 {
        const self: *Budget = @ptrCast(@alignCast(ctx));
        if (!self.reserve(len)) return null;
        return self.backing.rawAlloc(len, alignment, ra) orelse {
            self.release(len);
            return null;
        };
    }

    fn resize(ctx: *anyopaque, buf: []u8, alignment: Alignment, len: usize, ra: usize) bool {
        const self: *Budget = @ptrCast(@alignCast(ctx));
        if (!self.reserve(len -| buf.len)) return false;
        const ok = self.backing.rawResize(buf, alignment, len, ra);
        self.release(if (ok) buf.len -| len else len -| buf.len);
        return ok;
    }

    fn remap(ctx: *anyopaque, buf: []u8, alignment: Alignment, len: usize, ra: usize) ?[*]u8 {
        const self: *Budget = @ptrCast(@alignCast(ctx));
        if (!self.reserve(len -| buf.len)) return null;
        const ptr = self.backing.rawRemap(buf, alignment, len, ra);
        self.release(if (ptr != null) buf.len -| len else len -| buf.len);
        return ptr;
    }

    fn free(ctx: *anyopaque, buf: []u8, alignment: Alignment, ra: usize) void {
        const self: *Budget = @ptrCast(@alignCast(ctx));
        self.backing.rawFree(buf, alignment, ra);
        self.release(buf.len);
    }
};

test "rust.session shared allocation budget charges only growth and restores failed reservations" {
    const t = std.testing;
    var storage: [16]u8 = undefined;
    var fixed = std.heap.FixedBufferAllocator.init(&storage);
    var budget = Budget.init(fixed.allocator(), 16);
    const first = budget.allocator();
    const second = budget.allocator();
    var left = try first.alloc(u8, 4);
    const right = try second.alloc(u8, 4);
    try t.expect(!first.resize(left, 8));
    try t.expect(first.remap(left, 8) == null);
    try t.expectEqual(8, budget.used());
    try t.expect(!budget.exceeded());
    second.free(right);
    try t.expect(first.resize(left, 16));
    left = left.ptr[0..16];
    try t.expectError(error.OutOfMemory, second.alloc(u8, 1));
    try t.expect(!first.resize(left, 17));
    try t.expect(first.remap(left, 17) == null);
    try t.expect(budget.exceeded());
    try t.expectEqual(16, budget.used());
    left = first.remap(left, 8).?;
    try t.expectEqual(8, budget.used());
    left = first.remap(left, 12).?;
    try t.expectEqual(12, budget.used());
    try t.expect(first.resize(left, 2));
    first.free(left[0..2]);
    try t.expectEqual(0, budget.used());
    try t.expectEqual(16, budget.peak());

    var roomy = Budget.init(fixed.allocator(), std.math.maxInt(usize));
    const a = roomy.allocator();
    try t.expectError(error.OutOfMemory, a.alloc(u8, 17));
    try t.expectEqual(0, roomy.used());
    try t.expect(!roomy.exceeded());
    const byte = try a.alloc(u8, 1);
    try t.expect(a.rawAlloc(std.math.maxInt(usize), .@"1", 0) == null);
    try t.expect(roomy.exceeded());
    try t.expectEqual(1, roomy.used());
    a.free(byte);
}
