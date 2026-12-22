const std = @import("std");
const Allocator = std.mem.Allocator;
const ssa = @import("ssa/mod.zig");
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

/// IXTB1 has no stack allocation opcode. Omit only compiler temporaries
/// whose addresses never escape and whose contents are never read.
/// Preserve instruction numbering and every other pre-optimization operation.
fn eraseWriteOnlySlots(a: Allocator, f: *ssa.Function) !void {
    const ops = f.insts.items(.op);
    if (std.mem.findScalar(ssa.Op, ops, .stack_alloc) == null) return;
    const Bits = @import("../l1_frontier.zig").DenseBitset;
    var slots = try Bits.init(a, ops.len);
    defer slots.deinit(a);
    var candidates = try Bits.init(a, ops.len);
    defer candidates.deinit(a);
    for (ops, 0..) |op, i| if (op == .stack_alloc) {
        slots.set(i);
    };
    const lhs = f.insts.items(.lhs);
    const scan = @import("opt/store_forward.zig").EscapeScan{ .f = f, .slots = slots, .candidate = candidates, .base = lhs, .canon = null };
    scan.scan(false);
    for (ops, lhs) |op, addr| if (op == .load8 or op == .load16 or op == .load32 or op == .load64) {
        slots.clear(addr);
    };
    for (ops, lhs, 0..) |op, addr, i| {
        if (slots.get(i) or ((op == .store8 or op == .store16 or op == .store32 or op == .store64) and slots.get(addr)))
            f.insts.set(i, .{ .op = .nop, .ty = .void });
    }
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
        try eraseWriteOnlySlots(gpa, dst);
        // Lower non-escaping aggregate fields to packet-representable SSA.
        if (std.mem.findScalar(ssa.Op, dst.insts.items(.op), .stack_alloc) != null) {
            _ = try @import("opt/driver.zig").optimizeFuncDev(gpa, dst);
        }
    }
    return fns;
}
pub fn freeClonedFunctions(gpa: Allocator, fns: []ssa.Function) void {
    for (fns) |*f| f.deinit(gpa);
    gpa.free(fns);
}

pub fn emitAarch64Bundle(gpa: Allocator, pre_fns: []const ssa.Function, post_module: *const ssa.Module, compiled: *const aarch64.CompiledModule) ![]u8 {
    return emit(ISA_AARCH64, gpa, pre_fns, post_module, compiled);
}
pub fn emitX86_64Bundle(gpa: Allocator, pre_fns: []const ssa.Function, post_module: *const ssa.Module) ![]u8 {
    // Strict x86 packets cannot call out of a function. Inline on the
    // codegen copy only, keeping both SSA graphs and their call edges intact.
    const copies = try cloneModuleFunctions(gpa, post_module);
    defer freeClonedFunctions(gpa, copies);
    var confined = ssa.Module{};
    confined.functions.items = copies;
    for (0..8) |_| {
        if (try @import("opt/inliner.zig").inlineSmallFunctions(gpa, &confined, 256) == 0) break;
    }
    for (copies) |*f| {
        if (std.mem.findScalar(ssa.Op, f.insts.items(.op), .call) != null) return error.DirectCallForbiddenInSfi;
        try expand(gpa, f, true);
    }
    var compiled = try x86_64.compileModule(gpa, &confined, .sfi_x86_64_v1_strict);
    defer compiled.deinit(gpa);
    return emit(ISA_X86_64, gpa, pre_fns, post_module, &compiled);
}

/// IXTB1 requires confined machine code. Keep the platform startup shim
/// (global initializers and exit syscall) outside the user SSA graphs.
pub fn emitArmForNative(a: Allocator, pre: []const ssa.Function, post: *const ssa.Module, entry: ?ssa.FnId) ![]u8 {
    var user = post.*;
    if (pre.len != user.functions.items.len) return error.FunctionCountMismatch;
    if (entry) |id| {
        if (id >= user.functions.items.len or id + 1 != user.functions.items.len or !std.mem.eql(u8, user.functions.items[id].name, "_blaze_entry")) return error.BadLayout;
        user.functions.items = user.functions.items[0..id];
    }
    const copies = try cloneModuleFunctions(a, &user);
    defer freeClonedFunctions(a, copies);
    var confined = user;
    confined.functions.items = copies;
    for (copies) |*f| try expand(a, f, false);
    var compiled = try aarch64.compileModule(a, &confined, .sc_sfi_guard4g, .native());
    defer compiled.deinit(a);
    return emitAarch64Bundle(a, pre[0..copies.len], &user, &compiled);
}

fn emit(comptime isa: u8, gpa: Allocator, pre: []const ssa.Function, module: *const ssa.Module, c: *const (if (isa == ISA_AARCH64) aarch64.CompiledModule else x86_64.CompiledModule)) ![]u8 {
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
        const packet = if (isa == ISA_AARCH64) blk: {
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
            break :blk try verify_packet.emitFromSsaForIsa(gpa, isa, before, f, c.functionBytes(@intCast(i)), c.fn_frame_sizes.items[i]);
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

fn expand(a: Allocator, f: *ssa.Function, x86: bool) !void {
    const ops = f.insts.items(.op);
    for (ops) |op| {
        if (x86 and (op == .umulh or op == .adds_c)) break;
        if (op == .load8 or op == .load16 or op == .load32 or op == .load64 or op == .store8 or op == .store16 or op == .store32 or op == .store64) break;
    } else return;
    const map = try a.alloc(u32, ops.len);
    defer a.free(map);
    // Resolve forward references even when block order differs from dominance order.
    var count: u32 = 0;
    for (ops, map) |op, *id| {
        const width: u32 = switch (op) {
            .adds_c => if (x86) 2 else 1,
            .umulh => if (x86) 18 else 1,
            .load8, .store8, .load64, .store64 => 3,
            .load16 => 9,
            .store16 => 8,
            .load32 => 21,
            .store32 => 18,
            else => 1,
        };
        count = try std.math.add(u32, count, width);
        id.* = count - 1;
    }
    @import("opt/remap.zig").values(f, map);
    var b = Builder{ .a = a };
    errdefer b.out.deinit(a);
    for (ops, 0..) |op, i| {
        const x = f.insts.get(i);
        switch (op) {
            .load8, .load16, .load32, .load64, .store8, .store16, .store32, .store64 => {
                const load = op == .load8 or op == .load16 or op == .load32 or op == .load64;
                const wide = op == .load64 or op == .store64;
                const offset = if (load) x.rhs else x.aux;
                // Confined SSA has byte and word operations only. Split narrow words
                // into little-endian accesses, never overread a tail.
                var value: u32 = undefined;
                for (0..@as(usize, if (op == .load32 or op == .store32) 4 else if (op == .load16 or op == .store16) 2 else 1)) |j| {
                    const addr = try b.bin(.add, x.lhs, try b.push(ssa.Inst.makeConst(.u64, @as(u64, offset) + j)));
                    if (load) {
                        const part = try b.push(.{ .op = if (wide) .sfi_load64 else .sfi_load8, .ty = .u64, .lhs = addr });
                        value = if (j == 0) part else try b.bin(.bit_or, value, try b.bin(.shl, part, try b.push(ssa.Inst.makeConst(.u64, j * 8))));
                    } else {
                        const part = if (j == 0) x.rhs else try b.bin(.lsr, x.rhs, try b.push(ssa.Inst.makeConst(.u64, j * 8)));
                        _ = try b.push(.{ .op = if (wide) .sfi_store64 else .sfi_store8, .ty = .void, .lhs = addr, .rhs = part });
                    }
                }
            },
            .umulh => if (x86) try b.high(x.lhs, x.rhs) else {
                _ = try b.push(x);
            },
            .adds_c => if (x86) {
                _ = try b.bin(.cmp_ult, try b.bin(.add, x.lhs, x.rhs), x.lhs);
            } else {
                _ = try b.push(x);
            },
            else => _ = try b.push(x),
        }
        if (map[i] != b.out.len - 1) return error.BadLayout;
    }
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
    var c = try aarch64.compileModule(a, &m, .sc_sfi_guard4g, .native());
    defer c.deinit(a);
    for ([_]u8{ 1, 2 }) |isa| {
        const bytes = if (isa == 1) try emitAarch64Bundle(a, pre, &m, &c) else try emitX86_64Bundle(a, pre, &m);
        defer a.free(bytes);
        var spec: ContractSpec = .{ .fn_name = "chain", .params = "x:u64", .ret_ty = "u64", .binder = "r", .ensures = &.{"r >= x"} };
        const digest = try spec.digest(a);
        spec.spec_valid = &digest;
        const json = try emitContractSpecJson(a, bytes, &.{spec});
        defer a.free(json);
        try std.testing.expect(std.mem.indexOf(u8, json, spec.spec_valid) != null);
        var stale = spec;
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

pub const ContractSpec = struct {
    fn_name: []const u8,
    params: []const u8,
    ret_ty: []const u8 = "()",
    binder: ?[]const u8 = null,
    requires: []const []const u8 = &.{},
    ensures: []const []const u8 = &.{},
    proof_lemmas: []const []const u8 = &.{},
    kind: enum { runtime, proof, ghost } = .runtime,
    spec_valid: []const u8 = "",

    // Hash a canonical JSON record with the digest field cleared.
    pub fn digest(self: ContractSpec, a: Allocator) ![64]u8 {
        var copy = self;
        copy.spec_valid = "";
        const bytes = try std.json.Stringify.valueAlloc(a, copy, .{});
        defer a.free(bytes);
        var hash: [32]u8 = undefined;
        std.crypto.hash.Blake3.hash(bytes, &hash, .{});
        return std.fmt.bytesToHex(hash, .lower);
    }
};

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

test "IXTB1 confines u32 loads and stores on a separate codegen copy" {
    const a = std.testing.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "update", &.{.ptr}, .void);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const ptr = try b.param(0);
    try b.store32(ptr, try b.load32(ptr, 4), 8);
    try b.ret(null);
    _ = try m.addFunction(a, try b.finish());
    const pre = try cloneModuleFunctions(a, &m);
    defer freeClonedFunctions(a, pre);
    for ([_]u8{ ISA_AARCH64, ISA_X86_64 }) |isa| {
        const bytes = if (isa == ISA_AARCH64) try emitArmForNative(a, pre, &m, null) else try emitX86_64Bundle(a, pre, &m);
        defer a.free(bytes);
        const summary = try verifyBundle(a, bytes);
        try std.testing.expectEqual(isa, summary.isa);
        try std.testing.expect(summary.total_code_len > 0);
        try std.testing.expectEqualSlices(ssa.Op, pre[0].insts.items(.op), m.functions.items[0].insts.items(.op));
    }
}

test "IXTB1 removes only unread private stack slots from the packet graph" {
    const a = std.testing.allocator;
    var b = try ssa.SsaBuilder.init(a, "slots", &.{.u64}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const arg = try b.param(0);
    const dead = try b.stackAlloc(8, 8);
    const live = try b.stackAlloc(8, 8);
    try b.store64(dead, arg, 0);
    try b.store64(live, arg, 0);
    try b.ret(try b.load64(live, 0));
    var f = try b.finish();
    defer f.deinit(a);
    try eraseWriteOnlySlots(a, &f);
    const ops = f.insts.items(.op);
    try std.testing.expectEqual(1, std.mem.countScalar(ssa.Op, ops, .stack_alloc));
    const load = std.mem.findScalar(ssa.Op, ops, .load64) orelse return error.MissingLoad;
    try std.testing.expectEqual(ssa.Op.stack_alloc, ops[f.insts.items(.lhs)[load]]);
    try std.testing.expectEqual(1, std.mem.countScalar(ssa.Op, f.insts.items(.op), .store64));
}

test "IXTB1 aggregate projection" {
    const a = std.testing.allocator;
    var m: ssa.Module = .{};
    defer m.deinit(a);
    var b = try ssa.SsaBuilder.init(a, "sum", &.{.ptr}, .u64);
    defer b.deinit();
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const point = try b.param(0);
    try b.ret(try b.add(try b.load64(point, 0), try b.load64(point, 8)));
    _ = try m.addFunction(a, try b.finish());
    const pre = try cloneModuleFunctions(a, &m);
    defer freeClonedFunctions(a, pre);
    for (m.functions.items) |*post| _ = try @import("opt/driver.zig").optimizeFuncDev(a, post);
    const bytes = try emitArmForNative(a, pre, &m, null);
    defer a.free(bytes);
    try std.testing.expectEqual(1, (try verifyBundle(a, bytes)).fn_count);
}
