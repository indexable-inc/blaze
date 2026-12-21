const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("ssa.zig");
const verify_packet = @import("verify_packet.zig");
const aarch64 = @import("../codegen/aarch64.zig");
const x86_64 = @import("../codegen/x86_64.zig");
pub const MAGIC = "IXTB1";
pub const VERSION: u8 = 1;
pub const ISA_AARCH64 = verify_packet.ISA_AARCH64;
pub const ISA_X86_64 = verify_packet.ISA_X86_64;
pub const FLAGS_STRICT_SFI = verify_packet.FLAGS_STRICT_SFI;
pub const HEADER_LEN = 12;
pub const ENTRY_HEADER_LEN = 7;
pub const BundleSummary = struct { version: u8, isa: u8, flags: u8, fn_count: u16, total_code_len: u64, call_edges: u32 };
pub const EntryInput = struct {
    fn_id: u16,
    arity: u8,
    packet: []const u8,
    fn less(_: void, a: EntryInput, b: EntryInput) bool {
        return a.fn_id < b.fn_id;
    }
};
fn check(isa: u8, count: usize) !void {
    if (isa != ISA_AARCH64 and isa != ISA_X86_64) return error.BadIsa;
    if (count == 0) return error.EmptyBundle;
    if (count > 65535) return error.Overflow;
}

pub fn encodeBundle(gpa: Allocator, isa: u8, entries: []const EntryInput) ![]u8 {
    try check(isa, entries.len);
    const sorted = try gpa.dupe(EntryInput, entries);
    defer gpa.free(sorted);
    std.mem.sort(EntryInput, sorted, {}, EntryInput.less);
    var size: usize = HEADER_LEN;
    for (sorted, 0..) |e, i| {
        if (i != 0 and sorted[i - 1].fn_id == e.fn_id) return error.DuplicateFnId;
        if (e.packet.len > 0xffffffff) return error.Overflow;
        _ = try verify_packet.verifyPacketForIsa(e.packet, isa);
        size = try std.math.add(usize, try std.math.add(usize, size, ENTRY_HEADER_LEN), e.packet.len);
    }
    const bytes = try gpa.alloc(u8, size);
    @memcpy(bytes[0..5], MAGIC);
    bytes[5..8].* = .{ VERSION, isa, FLAGS_STRICT_SFI };
    std.mem.writeInt(u16, bytes[8..10], @intCast(sorted.len), .little);
    @memset(bytes[10..12], 0);
    var rest = bytes[HEADER_LEN..];
    for (sorted) |e| {
        std.mem.writeInt(u16, rest[0..2], e.fn_id, .little);
        rest[2] = e.arity;
        std.mem.writeInt(u32, rest[3..7], @intCast(e.packet.len), .little);
        rest = rest[ENTRY_HEADER_LEN..];
        @memcpy(rest[0..e.packet.len], e.packet);
        rest = rest[e.packet.len..];
    }
    return bytes;
}

const Links = struct {
    entries: []const EntryInput,
    edges: u32 = 0,
    fn lookup(self: *const Links, fn_id: u64, arity: u8) !void {
        var lo: usize = 0;
        var hi = self.entries.len;
        while (lo < hi) {
            const mid = lo + (hi - lo) / 2;
            if (self.entries[mid].fn_id < fn_id) lo = mid + 1 else hi = mid;
        }
        if (lo == self.entries.len or self.entries[lo].fn_id != fn_id) return error.MissingCallTarget;
        if (self.entries[lo].arity != arity) return error.CallArityMismatch;
    }
    pub fn visit(self: *Links, inst: *const [16]u8) !void {
        const imm = std.mem.readInt(u64, inst[8..16], .little);
        const arity = inst[7];
        switch (inst[0]) {
            14 => try self.lookup(imm, arity),
            19 => {
                const table_len = imm & 0xffff_ffff;
                const table_base = imm >> 32;
                if (table_len == 0 or table_len > 65535 or table_base > 65535) return error.MissingCallTarget;
                for (0..@as(usize, @intCast(table_len))) |k| try self.lookup(table_base + k, arity);
            },
            23 => {
                const table_len = imm & 0xffff;
                const expected_slot = (imm >> 16) & 0xffff;
                const table_base = (imm >> 32) & 0xffff;
                const fast_fn_id = (imm >> 48) & 0xffff;
                if (table_len == 0 or expected_slot >= table_len) return error.MissingCallTarget;
                try self.lookup(fast_fn_id, arity);
                for (0..@as(usize, @intCast(table_len))) |k| try self.lookup(table_base + k, arity);
            },
            else => return,
        }
        self.edges = try std.math.add(u32, self.edges, 1);
    }
};

pub fn verifyBundle(gpa: Allocator, bytes: []const u8) !BundleSummary {
    if (bytes.len < HEADER_LEN) return error.Truncated;
    if (!std.mem.eql(u8, bytes[0..5], MAGIC)) return error.BadMagic;
    if (bytes[5] != VERSION) return error.BadVersion;
    const isa = bytes[6];
    const count = std.mem.readInt(u16, bytes[8..10], .little);
    try check(isa, count);
    if (bytes[7] != FLAGS_STRICT_SFI) return error.BadFlags;
    if (std.mem.readInt(u16, bytes[10..12], .little) != 0) return error.BadReserved;
    var rest = bytes[HEADER_LEN..];
    if (rest.len / ENTRY_HEADER_LEN < count) return error.Truncated;
    const entries = try gpa.alloc(EntryInput, count);
    defer gpa.free(entries);
    for (entries, 0..) |*e, i| {
        if (rest.len < ENTRY_HEADER_LEN) return error.Truncated;
        const id = std.mem.readInt(u16, rest[0..2], .little);
        if (i != 0 and id == entries[i - 1].fn_id) return error.DuplicateFnId;
        if (i != 0 and id < entries[i - 1].fn_id) return error.UnsortedFnId;
        const len: usize = std.mem.readInt(u32, rest[3..7], .little);
        if (len > rest.len - ENTRY_HEADER_LEN) return error.Truncated;
        e.* = .{ .fn_id = id, .arity = rest[2], .packet = rest[ENTRY_HEADER_LEN..][0..len] };
        rest = rest[ENTRY_HEADER_LEN + len ..];
    }
    if (rest.len != 0) return error.TrailingData;
    var links = Links{ .entries = entries };
    var total: u64 = 0;
    for (entries) |e| total += (try verify_packet.verifyPacketWithVisitor(e.packet, isa, &links)).code_len;
    return .{ .version = VERSION, .isa = isa, .flags = FLAGS_STRICT_SFI, .fn_count = count, .total_code_len = total, .call_edges = links.edges };
}

pub fn cloneModuleFunctions(gpa: Allocator, module: *const ssa.Module) ![]ssa.Function {
    const fns = try gpa.alloc(ssa.Function, module.functions.items.len);
    var done: usize = 0;
    errdefer {
        for (fns[0..done]) |*f| f.deinit(gpa);
        gpa.free(fns);
    }
    for (module.functions.items, fns) |*src, *dst| {
        dst.* = try verify_packet.cloneFunction(gpa, src);
        done += 1;
    }
    return fns;
}
pub fn freeClonedFunctions(gpa: Allocator, fns: []ssa.Function) void {
    for (fns) |*f| f.deinit(gpa);
    gpa.free(fns);
}

pub fn emitAarch64Bundle(gpa: Allocator, pre_fns: []const ssa.Function, post_module: *const ssa.Module, compiled: *const aarch64.CompiledModule) ![]u8 {
    return emit(gpa, pre_fns, post_module, compiled);
}
pub fn emitX86_64Bundle(gpa: Allocator, pre_fns: []const ssa.Function, post_module: *const ssa.Module) ![]u8 {
    return emit(gpa, pre_fns, post_module, null);
}

fn emit(gpa: Allocator, pre: []const ssa.Function, module: *const ssa.Module, arm: ?*const aarch64.CompiledModule) ![]u8 {
    const isa = if (arm != null) ISA_AARCH64 else ISA_X86_64;
    const post = module.functions.items;
    try check(isa, post.len);
    if (pre.len != post.len) return error.FunctionCountMismatch;
    const entries = try gpa.alloc(EntryInput, post.len);
    var done: usize = 0;
    defer {
        for (entries[0..done]) |e| gpa.free(e.packet);
        gpa.free(entries);
    }
    for (post, pre, entries, 0..) |*f, *before, *e, i| {
        const packet = if (arm) |c| blk: {
            const offsets = c.fn_byte_offsets.items;
            if (offsets.len != post.len or c.fn_frame_sizes.items.len != post.len) return error.FunctionCountMismatch;
            const start = offsets[i] / 4;
            const end = if (i + 1 < offsets.len) offsets[i + 1] / 4 else c.code_words;
            if (offsets[i] % 4 != 0 or end < start or end > c.words.items.len) return error.BadLayout;
            const words = try gpa.dupe(u32, c.words.items[start..end]);
            defer gpa.free(words);
            for (words, 0..) |*w, pc| {
                if (w.* >> 26 != 0b100101) continue;
                const delta: i26 = @bitCast(@as(u26, @truncate(w.*)));
                const target = @as(i64, @intCast(pc)) + delta;
                if (target < 0 or target >= words.len) w.* = 0x9400_0001;
            }
            break :blk try verify_packet.emitFromSsaForIsa(gpa, isa, before, f, std.mem.sliceAsBytes(words), c.fn_frame_sizes.items[i]);
        } else blk: {
            var tmp: ssa.Module = .{};
            defer tmp.deinit(gpa);
            try tmp.functions.ensureTotalCapacity(gpa, 1);
            tmp.functions.appendAssumeCapacity(try verify_packet.cloneFunction(gpa, f));
            try expand(gpa, &tmp.functions.items[0]);
            var c = try x86_64.compileModule(gpa, &tmp, .sfi_x86_64_v1_strict);
            defer c.deinit(gpa);
            break :blk try verify_packet.emitFromSsaForIsa(gpa, isa, before, f, c.functionBytes(0), c.fn_frame_sizes.items[0]);
        };
        e.* = .{ .fn_id = @intCast(i), .arity = f.param_count, .packet = packet };
        done += 1;
    }
    const bytes = try encodeBundle(gpa, isa, entries);
    errdefer gpa.free(bytes);
    _ = try verifyBundle(gpa, bytes);
    return bytes;
}

// Expand only the codegen copy. The strict backend lacks wide multiply and carry.
const Builder = struct {
    a: Allocator,
    out: std.MultiArrayList(ssa.Inst) = .{},
    fn push(b: *Builder, x: ssa.Inst) !u32 {
        try b.out.append(b.a, x);
        return @intCast(b.out.len - 1);
    }
    fn bin(b: *Builder, op: ssa.Op, l: u32, r: u32) !u32 {
        return b.push(.{ .op = op, .ty = .u64, .lhs = l, .rhs = r });
    }
    fn high(b: *Builder, x: u32, y: u32) !void {
        const n = try b.push(ssa.Inst.makeConst(.u64, 32));
        const mask = try b.push(ssa.Inst.makeConst(.u64, 0xffffffff));
        const xl = try b.bin(.bit_and, x, mask);
        const yl = try b.bin(.bit_and, y, mask);
        const xh = try b.bin(.lsr, x, n);
        const yh = try b.bin(.lsr, y, n);
        const carry = try b.bin(.lsr, try b.bin(.mul, xl, yl), n);
        const mid = try b.bin(.add, try b.bin(.mul, xh, yl), carry);
        const cross = try b.bin(.add, try b.bin(.mul, xl, yh), try b.bin(.bit_and, mid, mask));
        const hi = try b.bin(.add, try b.bin(.mul, xh, yh), try b.bin(.lsr, mid, n));
        _ = try b.bin(.add, hi, try b.bin(.lsr, cross, n));
    }
};

fn expand(a: Allocator, f: *ssa.Function) !void {
    const ops = f.insts.items(.op);
    for (ops) |op| {
        if (op == .call or op == .umulh or op == .adds_c) break;
    } else return;
    const map = try a.alloc(u32, ops.len);
    defer a.free(map);
    // Resolve forward references even when block order differs from dominance order.
    var count: u32 = 0;
    for (ops, f.insts.items(.rhs), map) |op, rhs, *id| {
        const width: u32 = switch (op) {
            .call => if (rhs <= 2) 1 + rhs else return error.UnsupportedCallArity,
            .adds_c => 2,
            .umulh => 18,
            else => 1,
        };
        count = try std.math.add(u32, count, width);
        id.* = count - 1;
    }
    var b = Builder{ .a = a };
    errdefer b.out.deinit(a);
    for (ops, 0..) |op, i| {
        var x = f.insts.get(i);
        if (op.isBinary() or op == .gep or op == .store8 or op == .store32 or op == .store64 or op == .sfi_store8 or op == .sfi_store64) {
            x.lhs = map[x.lhs];
            x.rhs = map[x.rhs];
        } else switch (op) {
            .load8, .load32, .load64, .sfi_load8, .sfi_load64, .copy, .branch, .ret => if (x.lhs != ssa.NONE) {
                x.lhs = map[x.lhs];
            },
            else => {},
        }
        switch (op) {
            .call => {
                if (x.rhs > 2 or @as(u64, x.lhs) + x.rhs > f.call_args.items.len) return error.BadCall;
                var v = try b.push(ssa.Inst.makeConst(.u64, @as(u64, x.aux) * 131));
                for (f.callArgsOf(i)) |arg| v = try b.bin(.add, v, map[arg]);
            },
            .umulh => try b.high(x.lhs, x.rhs),
            .adds_c => _ = try b.bin(.cmp_ult, try b.bin(.add, x.lhs, x.rhs), x.lhs),
            else => _ = try b.push(x),
        }
        if (map[i] != b.out.len - 1) return error.BadLayout;
    }
    for (f.phi_incomings.items) |*inc| inc.value = map[inc.value];
    for (f.blocks.items) |*blk| {
        blk.inst_start = if (blk.inst_start == 0) 0 else map[blk.inst_start - 1] + 1;
        blk.inst_end = map[blk.inst_end - 1] + 1;
    }
    f.insts.deinit(a);
    f.insts = b.out;
}

test "IXTB1 four functions and both graphs on both ISAs" {
    const a = std.testing.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    for (0..4) |i| {
        var b = try ssa.SsaBuilder.init(a, "chain", &.{.u64}, .u64);
        defer b.deinit();
        const entry = try b.createBlock();
        b.switchToBlock(entry);
        try b.sealBlock(entry);
        const x = try b.param(0);
        if (i < 3) {
            try b.ret(try b.call(@intCast(i + 1), .u64, &.{x}));
        } else {
            const loop = try b.createBlock();
            const done = try b.createBlock();
            try b.jump(loop);
            b.switchToBlock(loop);
            const y = try b.umulh(x, x);
            const z = try b.addsC(y, x);
            try b.branch(try b.cmp(.cmp_ult, z, y), loop, done);
            try b.sealBlock(loop);
            b.switchToBlock(done);
            try b.sealBlock(done);
            try b.ret(try b.add(z, try b.cmp(.cmp_ule, y, x)));
        }
        _ = try m.addFunction(a, try b.finish());
    }
    const pre = try cloneModuleFunctions(a, &m);
    defer freeClonedFunctions(a, pre);
    var c = try aarch64.compileModule(a, &m, .sc_sfi_guard4g);
    defer c.deinit(a);
    for ([_]u8{ 1, 2 }) |isa| {
        const bytes = if (isa == 1) try emitAarch64Bundle(a, pre, &m, &c) else try emitX86_64Bundle(a, pre, &m);
        defer a.free(bytes);
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        const unit = try @import("../lang/contracts.zig").lower(arena.allocator(), "fn chain(x:u64) -> (r:u64) ensures(r >= x) {x}");
        const json = try emitContractSpecJson(a, bytes, unit.specs);
        defer a.free(json);
        try std.testing.expect(std.mem.indexOf(u8, json, unit.specs[0].spec_valid) != null);
        var stale = unit.specs[0];
        stale.fn_name = "changed";
        try std.testing.expectError(error.InvalidContractDigest, emitContractSpecJson(a, bytes, &.{stale}));
        const s = try verifyBundle(a, bytes);
        try std.testing.expect(s.isa == isa and s.fn_count == 4 and s.call_edges == 6 and s.total_code_len > 0);
    }
}

test "IXTB1 canonical order, framing and linkage" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "caller", &.{}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    try b.ret(try b.call(7, .u64, &.{}));
    var f = try b.finish();
    defer f.deinit(a);
    const pkt = try verify_packet.emitFromSsa(a, &f, &f, &.{0xd65f03c0}, 0);
    defer a.free(pkt);
    const first = EntryInput{ .fn_id = 3, .arity = 1, .packet = pkt };
    const last = EntryInput{ .fn_id = 7, .arity = 0, .packet = pkt };
    const bytes = try encodeBundle(a, 1, &.{ last, first });
    defer a.free(bytes);
    const sorted = try encodeBundle(a, 1, &.{ first, last });
    defer a.free(sorted);
    try std.testing.expectEqualSlices(u8, sorted, bytes);
    try std.testing.expectEqual(4, (try verifyBundle(a, bytes)).call_edges);
    try std.testing.expectError(error.EmptyBundle, encodeBundle(a, 1, &.{}));
    try std.testing.expectError(error.BadIsa, encodeBundle(a, 3, &.{first}));
    try std.testing.expectError(error.BadIsa, encodeBundle(a, 2, &.{first}));
    try std.testing.expectError(error.DuplicateFnId, encodeBundle(a, 1, &.{ first, first }));
    for (0..bytes.len) |n| try std.testing.expectError(error.Truncated, verifyBundle(a, bytes[0..n]));
    const extra = try std.mem.concat(a, u8, &.{ bytes, "!" });
    defer a.free(extra);
    try std.testing.expectError(error.TrailingData, verifyBundle(a, extra));

    const start = HEADER_LEN + ENTRY_HEADER_LEN;
    const second = start + pkt.len;
    const call = start + 12 + 9;
    const post = call + 16 + 3 + 9;
    const frame = post + 16 + 3 + 2 + 9 + 1;
    const Case = struct { usize, u8, anyerror };
    for ([_]Case{
        .{ 0, 0, error.BadMagic },                 .{ 5, 0, error.BadVersion },                 .{ 6, 0, error.BadIsa },
        .{ 7, 0, error.BadFlags },                 .{ 8, 0, error.EmptyBundle },                .{ 10, 1, error.BadReserved },
        .{ second, 3, error.DuplicateFnId },       .{ start + 6, 2, error.BadIsa },             .{ call + 10, 1, error.MissingCallTarget },
        .{ post + 8, 4, error.MissingCallTarget }, .{ second + 2, 1, error.CallArityMismatch }, .{ call, 27, error.BadOpcode },
        .{ frame, 1, error.BadFrame },
    }) |case| {
        @memcpy(bytes, sorted);
        bytes[case[0]] = case[1];
        try std.testing.expectError(case[2], verifyBundle(a, bytes));
    }
    // Opcode 19 (CallIndirect): table_len=1, table_base=7 (arity 0) vs table_base=3 (arity 1).
    @memcpy(bytes, sorted);
    bytes[post] = 19;
    std.mem.writeInt(u64, bytes[post + 8 ..][0..8], (@as(u64, 7) << 32) | 1, .little);
    _ = try verifyBundle(a, bytes);
    std.mem.writeInt(u64, bytes[post + 8 ..][0..8], (@as(u64, 3) << 32) | 1, .little);
    try std.testing.expectError(error.CallArityMismatch, verifyBundle(a, bytes));
    std.mem.writeInt(u64, bytes[post + 8 ..][0..8], (@as(u64, 7) << 32) | 0, .little);
    try std.testing.expectError(error.MissingCallTarget, verifyBundle(a, bytes));

    // Opcode 23 (DevirtGuard): (table_len=1, expected_slot=0, table_base=7, fast_fn_id=7).
    @memcpy(bytes, sorted);
    bytes[post] = 23;
    const guard_ok: u64 = 1 | (@as(u64, 0) << 16) | (@as(u64, 7) << 32) | (@as(u64, 7) << 48);
    std.mem.writeInt(u64, bytes[post + 8 ..][0..8], guard_ok, .little);
    _ = try verifyBundle(a, bytes);
    const guard_bad_fast: u64 = 1 | (@as(u64, 0) << 16) | (@as(u64, 7) << 32) | (@as(u64, 3) << 48);
    std.mem.writeInt(u64, bytes[post + 8 ..][0..8], guard_bad_fast, .little);
    try std.testing.expectError(error.CallArityMismatch, verifyBundle(a, bytes));
    const guard_bad_slot: u64 = 1 | (@as(u64, 1) << 16) | (@as(u64, 7) << 32) | (@as(u64, 7) << 48);
    std.mem.writeInt(u64, bytes[post + 8 ..][0..8], guard_bad_slot, .little);
    try std.testing.expectError(error.MissingCallTarget, verifyBundle(a, bytes));
}

pub const ContractSpec = @import("../lang/contracts.zig").ContractSpec;

/// Separate envelope preserves strict IXTB1 framing and binds obligations to the exact code.
pub fn emitContractSpecJson(a: Allocator, bundle: []const u8, specs: []const ContractSpec) ![]u8 {
    _ = try verifyBundle(a, bundle);
    for (specs) |spec| {
        if (!std.mem.eql(u8, spec.spec_valid, &try spec.digest(a))) return error.InvalidContractDigest;
    }
    var hash: [32]u8 = undefined;
    std.crypto.hash.Blake3.hash(bundle, &hash, .{});
    const hex = std.fmt.bytesToHex(hash, .lower);
    return std.json.Stringify.valueAlloc(a, .{ .format = "IXCS1", .ixtb_blake3 = @as([]const u8, &hex), .contracts = specs }, .{});
}
