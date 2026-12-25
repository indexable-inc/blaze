//! Makes a function out of a block of inline assembly. It takes a pointer to the inputs and one to the
//! outputs, each only if there are any, and keeps the calling convention whatever the block does.
//! The moves around the block are text too, so one assembler checks and encodes all of it.
const std = @import("std");
const asmr = @import("assembler.zig");
const arm = @import("aarch64/asm.zig");
const x86 = @import("x86_64/asm.zig");
const convention = @import("../ir/ssa/mod.zig").convention;
const A = std.mem.Allocator;
const fmt = std.fmt;
const mem = std.mem;
const testing = std.testing;

pub const Error = asmr.Error || error{
    /// No register class, or no register, of this name that can hold a value here.
    UnknownRegister,
    /// The class cannot hold a value of this size, or has no such name for its registers.
    RegisterOperand,
    /// Two operands name one register, or a class has fewer registers than operands.
    RegisterConflict,
    UnknownAbi,
};

pub const Slot = struct { offset: u32, size: u8 };
pub const Operand = union(enum) {
    reg: struct {
        /// A class, or with `explicit` a register.
        name: []const u8,
        explicit: bool = false,
        /// The block writes it, even if nobody looks at the result.
        written: bool = false,
        /// Written only after every input is read.
        late: bool = false,
        in: ?Slot = null,
        out: ?Slot = null,
    },
    /// The digits of a constant.
    text: []const u8,
    symbol: u32,
    label: u32,
};
pub const Piece = union(enum) { text: []const u8, operand: struct { index: u32, modifier: ?u8 = null } };

pub const Block = struct {
    template: []const Piece,
    operands: []const Operand,
    abis: []const []const u8 = &.{},
    noreturn_: bool = false,
    /// The template is in AT&T syntax, which only x86-64 has.
    att: bool = false,
    /// Where to store the `u64` that says where the block left. Set if and only if it has labels.
    exit: ?u32 = null,
};

/// A mask is a register `k1` to `k7` of AVX-512. No convention keeps one.
const File = enum { gp, vector, mask };
const Place = struct { file: File, n: u5 };
const Set = struct {
    gp: u32 = 0,
    vector: u32 = 0,
    mask: u32 = 0,

    fn bits(s: *Set, f: File) *u32 {
        return switch (f) {
            .gp => &s.gp,
            .vector => &s.vector,
            .mask => &s.mask,
        };
    }

    fn has(s: Set, p: Place) bool {
        const all = switch (p.file) {
            .gp => s.gp,
            .vector => s.vector,
            .mask => s.mask,
        };
        return all >> p.n & 1 != 0;
    }

    fn add(s: *Set, p: Place) void {
        s.bits(p.file).* |= @as(u32, 1) << p.n;
    }
};

const Maker = struct {
    o: *asmr.Output,
    b: Block,
    arm: bool,
    row: *const convention.Convention,
    comments: asmr.Comments,
    /// One for each operand. Null for what is no register, or one that only a clobber names.
    places: []?Place,
    /// Through which general register a value goes that `passes`: one that holds nothing then.
    passing: u5 = 0,
    /// Taken while the inputs are read, and while the outputs are written.
    early: Set = .{},
    late: Set = .{},

    fn say(m: *Maker, comptime format: []const u8, args: anytype) Error!void {
        const text = try fmt.allocPrint(m.o.a, format, args);
        const plain: asmr.Comments = .{ .line = &.{} };
        if (m.arm) {
            var t: arm.Target = .{};
            try asmr.assemble(m.o, text, plain, &t);
        } else {
            var t: x86.Target = .{};
            try asmr.assemble(m.o, text, plain, &t);
        }
    }

    // Registers.

    fn explicit(m: *const Maker, name: []const u8) Error!?Place {
        if (m.arm) {
            if (mem.eql(u8, name, "lr")) return .{ .file = .gp, .n = 30 };
            if (name.len < 2 or name.len > 3) return if (mem.eql(u8, name, "ffr")) null else error.UnknownRegister;
            const n = fmt.parseInt(u5, name[1..], 10) catch return error.UnknownRegister;
            return switch (name[0]) {
                // The platform keeps x18, LLVM x19, and x29 and sp hold up the frame.
                'x', 'w' => if (n == 18 or n == 19 or n == 29 or n == 31)
                    error.UnknownRegister
                else
                    .{ .file = .gp, .n = n },
                'v', 'b', 'h', 's', 'd', 'q' => .{ .file = .vector, .n = n },
                'p' => null,
                else => error.UnknownRegister,
            };
        }
        // As in rustc, `k0` can only be written: no instruction takes it as a mask.
        if (name.len == 2 and name[0] == 'k' and name[1] > '0' and name[1] < '8') {
            return .{ .file = .mask, .n = @intCast(name[1] - '0') };
        }
        for ([_][]const u8{ "k0", "mm", "st(", "tmm" }) |prefix| if (mem.startsWith(u8, name, prefix)) return null;
        for ([_][]const u8{ "xmm", "ymm", "zmm" }) |prefix| {
            if (mem.startsWith(u8, name, prefix)) {
                const n = fmt.parseInt(u5, name[3..], 10) catch return error.UnknownRegister;
                return .{ .file = .vector, .n = n };
            }
        }
        const r = x86.general(name) orelse return error.UnknownRegister;
        // Rust reserves rbx, rsp and rbp.
        return if (r.n >= 3 and r.n <= 5) error.UnknownRegister else .{ .file = .gp, .n = r.n };
    }

    fn choices(m: *const Maker, class: []const u8) Error!struct { File, []const u5 } {
        const eql = mem.eql;
        if (m.arm) {
            // x19 is the one that LLVM keeps too, so a text may count on it.
            if (eql(u8, class, "reg")) {
                return .{
                    .gp,
                    &.{
                        9,  10, 11, 12, 13, 14, 15, 8, 7, 6, 5, 4, 3, 2, 1, 0, 16, 17, 20, 21, 22, 23, 24, 25,
                        26, 27, 28,
                    },
                };
            }
            if (eql(u8, class, "vreg")) {
                return .{
                    .vector,
                    &.{
                        16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 7, 6, 5, 4, 3, 2, 1, 0,
                        8,  9,  10, 11, 12, 13, 14, 15,
                    },
                };
            }
            if (eql(u8, class, "vreg_low16")) {
                return .{ .vector, &.{ 7, 6, 5, 4, 3, 2, 1, 0, 8, 9, 10, 11, 12, 13, 14, 15 } };
            }
        } else {
            // Texts save rbx around `cpuid` themselves, in a register of this class.
            if (eql(u8, class, "reg") or eql(u8, class, "reg_byte")) {
                return .{ .gp, &.{ 10, 11, 9, 8, 6, 7, 2, 1, 0, 12, 13, 14, 15 } };
            }
            if (eql(u8, class, "reg_abcd")) return .{ .gp, &.{ 2, 1, 0, 3 } };
            if (eql(u8, class, "xmm_reg") or eql(u8, class, "ymm_reg")) {
                return .{ .vector, &.{ 5, 4, 3, 2, 1, 0, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15 } };
            }
            // Who asks for this class has AVX-512, whose moves reach the upper half. No convention keeps that, so it
            // comes first where a convention keeps the rest.
            if (eql(u8, class, "zmm_reg")) {
                return .{
                    .vector,
                    &.{
                        5, 4, 3,  2,  1,  0,  16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 6, 7,
                        8, 9, 10, 11, 12, 13, 14, 15,
                    },
                };
            }
            if (eql(u8, class, "kreg")) return .{ .mask, &.{ 1, 2, 3, 4, 5, 6, 7 } };
        }
        return error.UnknownRegister;
    }

    fn sized(m: *const Maker, op: @FieldType(Operand, "reg"), p: Place) Error!void {
        for ([_]?Slot{ op.in, op.out }) |slot| {
            const n = (slot orelse continue).size;
            const byte = !m.arm and
                p.file == .gp and
                if (op.explicit) x86.general(op.name).?.size == 1 else mem.eql(u8, op.name, "reg_byte");
            // Only the names of ymm and zmm registers say that the processor has 32 and 64 bytes.
            if (!m.arm and p.file == .vector and ((n == 32 and op.name[0] != 'x') or (n == 64 and op.name[0] == 'z'))) {
                continue;
            }
            const whole = n == 1 or n == 2 or n == 4 or n == 8 or n == 16;
            const ok = whole and
                if (p.file == .mask)
                    n <= 8
                else if (p.file == .vector)
                    n <= 16 and n >= 2
                else if (m.arm)
                    n <= 8
                else if (byte)
                    n == 1
                else
                    n >= 2 and n <= 8;
            if (!ok) return error.RegisterOperand;
        }
    }

    fn allocate(m: *Maker) Error!void {
        for (m.b.abis) |name| {
            const row = try m.abi(name);
            // A record of a convention names the bits that a call may change.
            m.late.gp |= row.clobbers.gp & ~(if (m.arm) @as(u32, 1 << 18) else 0);
            if (m.arm) m.late.gp |= 1 << 30;
            // What came after a convention was written is not in it, and no callee keeps it.
            m.late.vector |= if (m.arm) 0xffffffff else row.clobbers.fp | 0xffff0000;
            if (!m.arm) m.late.mask |= 0xfe;
        }
        // A register that the block names may be among those that the convention names.
        var named: Set = .{};
        for (m.b.operands, m.places) |op, *place| {
            if (op != .reg or !op.reg.explicit) continue;
            place.* = try m.explicit(op.reg.name);
            const p = place.* orelse
                if (op.reg.in == null and op.reg.out == null) continue else return error.UnknownRegister;
            try m.sized(op.reg, p);
            const reads = op.reg.in != null or (op.reg.written and !op.reg.late);
            if ((reads and m.early.has(p)) or (op.reg.written and named.has(p))) return error.RegisterConflict;
            if (reads) m.early.add(p);
            if (op.reg.written) {
                m.late.add(p);
                named.add(p);
            }
        }
        // An output that starts early may not share, so it chooses before inputs and late outputs do.
        for ([_]bool{ true, false }) |both| {
            for (m.b.operands, m.places) |op, *place| {
                if (op != .reg or op.reg.explicit) continue;
                const reads = op.reg.in != null or (op.reg.written and !op.reg.late);
                if ((reads and op.reg.written) != both) continue;
                const file, const list = try m.choices(op.reg.name);
                var shared: ?u5 = null;
                const n = for (list) |n| {
                    const p: Place = .{ .file = file, .n = n };
                    if ((reads and m.early.has(p)) or (op.reg.written and m.late.has(p))) continue;
                    if (!m.early.has(p) and !m.late.has(p)) break n;
                    if (shared == null) shared = n;
                } else shared orelse return error.RegisterConflict;
                const p: Place = .{ .file = file, .n = n };
                try m.sized(op.reg, p);
                place.* = p;
                if (reads) m.early.add(p);
                if (op.reg.written) m.late.add(p);
            }
        }
    }

    fn abi(m: *const Maker, name: []const u8) Error!*const convention.Convention {
        const eql = mem.eql;
        if (eql(u8, name, "C") or eql(u8, name, "system") or eql(u8, name, "cdecl")) return m.row;
        if (m.arm) {
            if (eql(u8, name, "efiapi") or eql(u8, name, "aapcs")) return m.row;
        } else {
            if (eql(u8, name, "win64") or eql(u8, name, "efiapi")) return convention.of(.win64);
            if (eql(u8, name, "sysv64")) return convention.of(.sysv);
        }
        return error.UnknownAbi;
    }

    fn registerName(m: *const Maker, p: Place, size: u8) Error![]const u8 {
        const a = m.o.a;
        if (m.arm) {
            if (p.file == .gp) return fmt.allocPrint(a, "{c}{d}", .{ @as(u8, if (size == 8) 'x' else 'w'), p.n });
            const letter: u8 = switch (size) {
                1 => 'b',
                2 => 'h',
                4 => 's',
                8 => 'd',
                16 => 'q',
                else => return error.RegisterOperand,
            };
            return fmt.allocPrint(a, "{c}{d}", .{ letter, p.n });
        }
        if (p.file == .vector) return fmt.allocPrint(a, "xmm{d}", .{p.n});
        if (p.file == .mask) return fmt.allocPrint(a, "k{d}", .{p.n});
        return x86.generalName(a, @intCast(p.n), size);
    }

    fn operandName(m: *const Maker, op: @FieldType(Operand, "reg"), p: Place, modifier: ?u8) Error![]const u8 {
        const a = m.o.a;
        if (m.arm) {
            const c = modifier orelse @as(u8, if (p.file == .gp) 'x' else 'v');
            const ok = if (p.file == .gp) c == 'x' or c == 'w' else mem.findScalar(u8, "vbhsdq", c) != null;
            if (!ok) return error.RegisterOperand;
            return fmt.allocPrint(a, "{c}{d}", .{ c, p.n });
        }
        if (p.file == .vector) {
            const c = modifier orelse op.name[0];
            if (c != 'x' and c != 'y' and c != 'z') return error.RegisterOperand;
            return fmt.allocPrint(a, "{c}mm{d}", .{ c, p.n });
        }
        if (p.file == .mask) return if (modifier == null) m.registerName(p, 8) else error.RegisterOperand;
        const c = modifier orelse @as(u8, if (mem.eql(u8, op.name, "reg_byte")) 'l' else 'r');
        if (c == 'h') {
            if (p.n > 3) return error.RegisterOperand;
            return fmt.allocPrint(a, "{c}h", .{"acdb"[p.n]});
        }
        return m.registerName(p, switch (c) {
            'l' => 1,
            'x' => 2,
            'e' => 4,
            'r' => 8,
            else => return error.RegisterOperand,
        });
    }

    // Code.

    /// Whether it goes through a general register, or may.
    fn passes(m: *const Maker, p: Place, slot: Slot) bool {
        return p.file == .mask or (!m.arm and p.file == .vector and slot.size == 2);
    }

    fn move(m: *Maker, p: Place, slot: Slot, base: u5, load: bool) Error!void {
        const from = try m.registerName(.{ .file = .gp, .n = base }, 8);
        if (m.arm) {
            const narrow = p.file == .gp and slot.size < 4;
            const suffix: []const u8 = if (!narrow) "" else if (slot.size == 1) "b" else "h";
            return m.say("{s}{s} {s}, [{s}, #{d}]", .{
                if (load) "ldr" else "str", suffix,      try m.registerName(p, slot.size),
                from,                       slot.offset,
            });
        }
        if (p.file == .vector) {
            if (slot.size > 16) {
                const c: u8 = if (slot.size == 32) 'y' else 'z';
                return if (load)
                    m.say("vmovups {c}mm{d}, [{s} + {d}]", .{ c, p.n, from, slot.offset })
                else
                    m.say("vmovups [{s} + {d}], {c}mm{d}", .{ from, slot.offset, c, p.n });
            }
            // The upper half has only the names of AVX-512.
            const v = if (p.n > 15) "v" else "";
            if (slot.size == 2) {
                // Only new processors move two bytes between memory and a vector.
                const through: Place = .{ .file = .gp, .n = m.passing };
                if (load) try m.move(through, slot, base, true);
                const word = try m.registerName(through, 4);
                if (load) return m.say("{s}movd xmm{d}, {s}", .{ v, p.n, word });
                try m.say("{s}movd {s}, xmm{d}", .{ v, word, p.n });
                return m.move(through, slot, base, false);
            }
            const op = switch (slot.size) {
                4 => "movss",
                8 => "movsd",
                16 => "movups",
                else => return error.RegisterOperand,
            };
            return if (load)
                m.say("{s}{s} xmm{d}, [{s} + {d}]", .{ v, op, p.n, from, slot.offset })
            else
                m.say("{s}{s} [{s} + {d}], xmm{d}", .{ v, op, from, slot.offset, p.n });
        }
        if (p.file == .mask) {
            const letter: u8 = switch (slot.size) {
                4 => 'd',
                8 => 'q',
                // The processor may have no `kmovb`, and `kmovw` would reach the byte after the slot.
                1, 2 => {
                    const through: Place = .{ .file = .gp, .n = m.passing };
                    if (load) try m.move(through, slot, base, true);
                    const word = try m.registerName(through, 4);
                    if (load) return m.say("kmovw k{d}, {s}", .{ p.n, word });
                    try m.say("kmovw {s}, k{d}", .{ word, p.n });
                    return m.move(through, slot, base, false);
                },
                else => return error.RegisterOperand,
            };
            return if (load)
                m.say("kmov{c} k{d}, [{s} + {d}]", .{ letter, p.n, from, slot.offset })
            else
                m.say("kmov{c} [{s} + {d}], k{d}", .{ letter, from, slot.offset, p.n });
        }
        if (!load) return m.say("mov [{s} + {d}], {s}", .{ from, slot.offset, try m.registerName(p, slot.size) });
        if (slot.size < 4) {
            return m.say("movzx {s}, {s} ptr [{s} + {d}]", .{
                try m.registerName(p, 4), if (slot.size == 1) "byte" else "word",
                from,                     slot.offset,
            });
        }
        return m.say("mov {s}, [{s} + {d}]", .{ try m.registerName(p, slot.size), from, slot.offset });
    }

    /// Registers that hold no output, for the pointer to the outputs and the exit.
    fn scratch(m: *const Maker) Error![2]u5 {
        var used: u32 = 0;
        for (m.b.operands, m.places) |op, place| {
            if (op == .reg and op.reg.out != null and place.?.file == .gp) {
                used |= @as(u32, 1) << place.?.n;
            }
        }
        var found: [2]u5 = undefined;
        var n: usize = 0;
        const list: []const u5 = if (m.arm)
            &.{ 16, 17, 9, 10, 11, 12, 13, 14, 15, 8, 7, 6, 5, 4, 3, 2, 1, 0 }
        else
            &.{ 11, 10, 9, 8, 0, 1, 2 };
        for (list) |r| {
            if (used >> r & 1 == 0 and n < 2) {
                found[n] = r;
                n += 1;
            }
        }
        return if (n == 2) found else error.RegisterConflict;
    }

    fn run(m: *Maker) Error!Made {
        try m.allocate();
        var inputs = false;
        var outputs = m.b.exit != null;
        for (m.b.operands) |op| {
            if (op == .reg) {
                inputs = inputs or op.reg.in != null;
                outputs = outputs or op.reg.out != null;
            }
        }
        const in_base = m.row.gp[0];
        const out_base = m.row.gp[@intFromBool(inputs)];

        // The frame: the pointer to the outputs, then every register that the caller keeps and the block writes.
        var saved: std.ArrayList(struct { Place, u32 }) = .empty;
        const touched: Set = .{ .gp = m.early.gp | m.late.gp, .vector = m.early.vector | m.late.vector };
        var kept_gp = touched.gp & ~m.row.clobbers.gp;
        // A call in the block writes the link register, whatever the block says.
        if (m.arm) kept_gp |= 1 << 30;
        var size: u32 = 8;
        for (0..32) |n| {
            if (kept_gp >> @intCast(n) & 1 != 0) {
                try saved.append(m.o.a, .{ .{ .file = .gp, .n = @intCast(n) }, size });
                size += 8;
            }
        }
        const kept: u32 = if (m.arm) 0xff00 else ~m.row.clobbers.fp & 0xffff;
        const width: u8 = if (m.arm) 8 else 16;
        size = mem.alignForward(u32, size, width);
        for (0..32) |n| {
            if ((touched.vector & kept) >> @intCast(n) & 1 != 0) {
                try saved.append(m.o.a, .{ .{ .file = .vector, .n = @intCast(n) }, size });
                size += width;
            }
        }
        size = mem.alignForward(u32, size, 16);
        // The return address takes the other half of 16 bytes.
        if (!m.arm) size += 8;
        const sp: []const u8 = if (m.arm) "sp" else "rsp";
        if (m.arm) try m.say("sub sp, sp, #{d}", .{size}) else try m.say("sub rsp, {d}", .{size});
        for (saved.items) |row| try m.stack(row[0], row[1], width, sp, false);
        if (outputs) try m.stack(.{ .file = .gp, .n = out_base }, 0, 8, sp, false);
        // These come first, since they go through `rax`, which no convention has for a pointer.
        for (m.b.operands, m.places) |op, place| {
            if (op == .reg) if (op.reg.in) |slot| if (m.passes(place.?, slot)) try m.move(place.?, slot, in_base, true);
        }
        // The register with their address comes last.
        for ([_]bool{ false, true }) |last| {
            for (m.b.operands, m.places) |op, place| {
                if (op != .reg or op.reg.in == null) continue;
                const p = place.?;
                if (m.passes(p, op.reg.in.?)) continue;
                if ((p.file == .gp and p.n == in_base) == last) try m.move(p, op.reg.in.?, in_base, true);
            }
        }

        const from = m.o.here();
        try m.write();
        const text: [2]u32 = .{ from, m.o.here() };

        const trap: []const u8 = if (m.arm) "brk #1" else "ud2";
        if (m.b.noreturn_) try m.say("{s}", .{trap});
        if (!m.b.noreturn_ or m.b.exit != null) {
            const free = try m.scratch();
            if (m.b.exit != null) {
                const word = try m.registerName(.{ .file = .gp, .n = free[1] }, 4);
                const jump: []const u8 = if (m.arm) "b" else "jmp";
                if (!m.b.noreturn_) try m.say("mov {s}, 0\n{s} {c}exit", .{ word, jump, asmr.target_mark });
                for (m.b.operands) |op| {
                    if (op == .label) {
                        try m.o.bind(try fmt.allocPrint(m.o.a, "{c}{d}", .{ asmr.target_mark, op.label }));
                        try m.say("mov {s}, {d}\n{s} {c}exit", .{ word, op.label + 1, jump, asmr.target_mark });
                    }
                }
                try m.o.bind(fmt.comptimePrint("{c}exit", .{asmr.target_mark}));
            }
            if (outputs) try m.stack(.{ .file = .gp, .n = free[0] }, 0, 8, sp, true);
            for (m.b.operands, m.places) |op, place| {
                if (op == .reg) {
                    if (op.reg.out) |slot| if (!m.passes(place.?, slot)) try m.move(place.?, slot, free[0], false);
                }
            }
            // Every general register but these two is stored by now.
            m.passing = for ([_]u5{ 0, 1, 2 }) |n| {
                if (n != free[0] and n != free[1]) break n;
            } else unreachable;
            for (m.b.operands, m.places) |op, place| {
                if (op == .reg) {
                    if (op.reg.out) |slot| if (m.passes(place.?, slot)) try m.move(place.?, slot, free[0], false);
                }
            }
            if (m.b.exit) |at| try m.move(.{ .file = .gp, .n = free[1] }, .{ .offset = at, .size = 8 }, free[0], false);
            // Upper halves that hold something make the SSE code of the caller slow.
            for (m.b.operands) |op| {
                if (op == .reg) {
                    const wide = for ([_]?Slot{ op.reg.in, op.reg.out }) |slot| {
                        if (slot) |x| if (x.size > 16) break true;
                    } else false;
                    if (!wide) continue;
                    try m.say("vzeroupper", .{});
                    break;
                }
            }
            for (saved.items) |row| try m.stack(row[0], row[1], width, sp, true);
            if (m.arm) try m.say("add sp, sp, #{d}\nret", .{size}) else try m.say("add rsp, {d}\nret", .{size});
        }
        try m.o.finish();
        return .{ .frame = size, .text = text };
    }

    /// The text of the block.
    fn write(m: *Maker) Error!void {
        var text: std.ArrayList(u8) = .empty;
        // A text that changes to AT&T's syntax itself says something with `$`.
        const keep = m.arm or m.b.att or for (m.b.template) |piece| {
            if (piece == .text and mem.find(u8, piece.text, ".att_syntax") != null) break true;
        } else false;
        for (m.b.template) |piece| switch (piece) {
            .text => |s| {
                // They mark symbols and labels below.
                if (mem.findAny(u8, s, "\x01\x02") != null) return error.UnknownInstruction;
                // LLVM drops every `$` of a block in Intel's syntax, and std writes `int $$0x29`.
                if (keep) try text.appendSlice(m.o.a, s) else for (s) |c| if (c != '$') try text.append(m.o.a, c);
            },
            .operand => |x| switch (m.b.operands[x.index]) {
                .reg => |r| {
                    if (m.b.att) try text.append(m.o.a, '%');
                    try text.appendSlice(
                        m.o.a,
                        try m.operandName(r, m.places[x.index] orelse return error.UnknownRegister, x.modifier),
                    );
                },
                .text => |s| try text.appendSlice(m.o.a, s),
                .symbol => |n| try text.print(m.o.a, "{c}{d}", .{ asmr.symbol_mark, n }),
                .label => |n| try text.print(m.o.a, "{c}{d}", .{ asmr.target_mark, n }),
            },
        };
        if (m.arm) {
            var t: arm.Target = .{};
            try asmr.assemble(m.o, text.items, m.comments, &t);
            try t.end();
        } else {
            var t: x86.Target = .{ .att = m.b.att };
            try asmr.assemble(m.o, text.items, m.comments, &t);
        }
    }

    fn stack(m: *Maker, p: Place, at: u32, width: u8, sp: []const u8, load: bool) Error!void {
        const name = try m.registerName(p, if (p.file == .gp) 8 else width);
        if (m.arm) return m.say("{s} {s}, [{s}, #{d}]", .{ if (load) "ldr" else "str", name, sp, at });
        const op: []const u8 = if (p.file == .gp) "mov" else "movups";
        return if (load)
            m.say("{s} {s}, [{s} + {d}]", .{ op, name, sp, at })
        else
            m.say("{s} [{s} + {d}], {s}", .{ op, sp, at, name });
    }
};

fn maker(o: *asmr.Output, target: convention.Target, block: Block) Error!Maker {
    const isa_arm = target == .apple_arm64 or target == .aapcs64;
    const m: Maker = .{
        .o = o,
        .b = block,
        .arm = isa_arm,
        .row = convention.of(target),
        .comments = if (target == .apple_arm64)
            arm.Target.darwin_comments
        else if (isa_arm)
            arm.Target.comments
        else
            x86.Target.comments,
        .places = try o.a.alloc(?Place, block.operands.len),
    };
    @memset(m.places, null);
    return m;
}

/// Appends the text alone: the body of a naked function, or with `o.global` the functions of a module.
pub fn assembleText(o: *asmr.Output, target: convention.Target, block: Block) Error!void {
    var m = try maker(o, target, block);
    try m.write();
    // A function has to have a body even if the text is empty.
    if (o.open or o.here() == 0) try m.say("{s}", .{if (m.arm) "brk #1" else "ud2"});
    return o.finish();
}

/// The size of the frame, and where the code of the text is.
pub const Made = struct { frame: u32, text: [2]u32 };

/// Appends the function to `o`, whose `refs` then name symbols.
/// After an error, `o.fault` is the statement that it is about, if any.
pub fn make(o: *asmr.Output, target: convention.Target, block: Block) Error!Made {
    var m = try maker(o, target, block);
    return m.run();
}

test "codegen.inline_asm the registers and the frame of a block" {
    var arena = std.heap.ArenaAllocator.init(testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const Row = struct { target: convention.Target, block: Block, same: []const u8 };
    const Text = struct {
        fn code(b: A, target: convention.Target, text: []const u8) ![]const u8 {
            var o: asmr.Output = .{ .a = b };
            if (target == .aapcs64) {
                var t: arm.Target = .{};
                try asmr.assemble(&o, text, arm.Target.comments, &t);
            } else {
                var t: x86.Target = .{};
                try asmr.assemble(&o, text, x86.Target.comments, &t);
            }
            try o.finish();
            return o.bytes.items;
        }
    };
    const eight: Slot = .{ .offset = 8, .size = 8 };
    for ([_]Row{
        .{ .target = .aapcs64, .block = .{
            .template = &.{
                .{ .text = "add " },             .{ .operand = .{ .index = 0 } }, .{ .text = ", " },
                .{ .operand = .{ .index = 1 } }, .{ .text = ", #" },              .{ .operand = .{ .index = 2 } },
            },
            .operands = &.{
                .{ .reg = .{ .name = "reg", .written = true, .late = true, .out = .{ .offset = 0, .size = 8 } } },
                .{ .reg = .{ .name = "reg", .in = eight } },
                .{ .text = "7" },
            },
        }, .same = "sub sp,sp,#16; str x30,[sp,#8]; str x1,[sp]; ldr x10,[x0,#8]; add x9,x10,#7; ldr x16,[sp]; str x9,[x16]; ldr x30,[sp,#8]; add sp,sp,#16; ret" },
        // The input that takes the place of the pointer to the inputs comes last, and x20 and v8 come back.
        .{ .target = .aapcs64, .block = .{
            .template = &.{.{ .text = "svc #0" }},
            .operands = &.{
                .{ .reg = .{
                    .name = "x0",
                    .explicit = true,
                    .written = true,
                    .late = true,
                    .in = .{ .offset = 0, .size = 4 },
                    .out = null,
                } },
                .{ .reg = .{ .name = "x20", .explicit = true, .in = eight } },
                .{ .reg = .{ .name = "v8", .explicit = true, .written = true } },
            },
        }, .same = "sub sp,sp,#32; str x20,[sp,#8]; str x30,[sp,#16]; str d8,[sp,#24]; ldr x20,[x0,#8]; ldr w0,[x0]; svc #0; ldr x20,[sp,#8]; ldr x30,[sp,#16]; ldr d8,[sp,#24]; add sp,sp,#32; ret" },
        .{ .target = .sysv, .block = .{
            .template = &.{.{ .text = "cpuid" }},
            .operands = &.{
                .{ .reg = .{
                    .name = "eax",
                    .explicit = true,
                    .written = true,
                    .in = .{ .offset = 0, .size = 4 },
                    .out = .{ .offset = 0, .size = 4 },
                } },
                .{ .reg = .{ .name = "ecx", .explicit = true, .written = true, .late = true } },
                .{ .reg = .{ .name = "r12", .explicit = true, .written = true, .late = true } },
            },
        }, .same = "sub rsp,24; mov [rsp+8],r12; mov [rsp],rsi; mov eax,[rdi]; cpuid; mov r11,[rsp]; mov [r11],eax; mov r12,[rsp+8]; add rsp,24; ret" },
        // Windows keeps rdi and xmm6.
        .{
            .target = .win64,
            .block = .{ .template = &.{.{ .text = "nop" }}, .operands = &.{}, .abis = &.{"sysv64"} },
            .same = "sub rsp,200; mov [rsp+8],rsi; mov [rsp+16],rdi; " ++
                "movups [rsp+32],xmm6; movups [rsp+48],xmm7; movups [rsp+64],xmm8; movups [rsp+80],xmm9; movups [rsp+96],xmm10; movups [rsp+112],xmm11; movups [rsp+128],xmm12; movups [rsp+144],xmm13; movups [rsp+160],xmm14; movups [rsp+176],xmm15; nop; " ++
                "mov rsi,[rsp+8]; mov rdi,[rsp+16]; movups xmm6,[rsp+32]; movups xmm7,[rsp+48]; movups xmm8,[rsp+64]; movups xmm9,[rsp+80]; movups xmm10,[rsp+96]; movups xmm11,[rsp+112]; movups xmm12,[rsp+128]; movups xmm13,[rsp+144]; movups xmm14,[rsp+160]; movups xmm15,[rsp+176]; add rsp,200; ret",
        },
        .{
            .target = .sysv,
            .block = .{ .template = &.{.{ .text = "int $$0x29" }}, .operands = &.{}, .noreturn_ = true },
            .same = "sub rsp,24; int 0x29; ud2",
        },
        // Here `$` stays, and a register has its mark.
        .{ .target = .sysv, .block = .{
            .att = true,
            .template = &.{
                .{ .text = "btsq $3, (" },       .{ .operand = .{ .index = 0 } }, .{ .text = ")\nsetc " },
                .{ .operand = .{ .index = 1 } },
            },
            .operands = &.{
                .{ .reg = .{ .name = "reg", .in = eight } },
                .{ .reg = .{ .name = "reg_byte", .written = true, .late = true, .out = .{ .offset = 0, .size = 1 } } },
            },
        }, .same = "sub rsp,24; mov [rsp],rsi; mov r10,[rdi+8]; bts qword ptr [r10],3; setc r11b; mov r10,[rsp]; mov [r10],r11b; add rsp,24; ret" },
        // Masks: a narrow one through a general register, and the registers that only AVX-512 has.
        .{ .target = .sysv, .block = .{
            .template = &.{
                .{ .text = "vpaddd " },
                .{ .operand = .{ .index = 0 } },
                .{ .text = " {" },
                .{ .operand = .{ .index = 1 } },
                .{ .text = "}, zmm20, " },
                .{ .operand = .{ .index = 0, .modifier = 'z' } },
                .{ .text = "\nvmovdqa " },
                .{ .operand = .{ .index = 0, .modifier = 'y' } },
                .{ .text = ", ymm1" },
            },
            .operands = &.{
                .{ .reg = .{
                    .name = "zmm_reg",
                    .written = true,
                    .in = .{ .offset = 64, .size = 64 },
                    .out = .{ .offset = 0, .size = 64 },
                } },
                .{ .reg = .{
                    .name = "kreg",
                    .written = true,
                    .in = .{ .offset = 0, .size = 2 },
                    .out = .{ .offset = 64, .size = 2 },
                } },
                .{ .reg = .{ .name = "k3", .explicit = true, .in = eight } },
                .{ .reg = .{ .name = "zmm20", .explicit = true, .in = .{ .offset = 16, .size = 8 } } },
                .{ .reg = .{ .name = "k0", .explicit = true, .written = true, .late = true } },
            },
        }, .same = "sub rsp,24; mov [rsp],rsi; movzx eax,word ptr [rdi]; kmovw k1,eax; kmovq k3,[rdi+8]; vmovups zmm5,[rdi+64]; vmovsd xmm20,[rdi+16]; vpaddd zmm5 {k1},zmm20,zmm5; vmovdqa ymm5,ymm1; mov r11,[rsp]; vmovups [r11],zmm5; kmovw eax,k1; mov [r11+64],ax; vzeroupper; add rsp,24; ret" },
        .{ .target = .sysv, .block = .{
            .template = &.{.{ .text = "nop" }},
            .operands = &.{
                .{ .reg = .{
                    .name = "xmm_reg",
                    .written = true,
                    .in = .{ .offset = 6, .size = 2 },
                    .out = .{ .offset = 0, .size = 2 },
                } },
                .{ .reg = .{
                    .name = "eax",
                    .explicit = true,
                    .written = true,
                    .in = .{ .offset = 0, .size = 4 },
                    .out = .{ .offset = 4, .size = 4 },
                } },
            },
        }, .same = "sub rsp,24; mov [rsp],rsi; movzx eax,word ptr [rdi+6]; movd xmm5,eax; mov eax,[rdi]; nop; mov r11,[rsp]; mov [r11+4],eax; movd eax,xmm5; mov [r11],ax; add rsp,24; ret" },
        // A label leaves with its number.
        .{
            .target = .aapcs64,
            .block = .{
                .template = &.{ .{ .text = "b " }, .{ .operand = .{ .index = 0 } } },
                .operands = &.{.{ .label = 0 }},
                .exit = 0,
            },
            .same = "sub sp,sp,#16; str x30,[sp,#8]; str x0,[sp]; b 7f; mov w17,0; b 8f; 7: mov w17,1; b 8f; 8: ldr x16,[sp]; str x17,[x16]; ldr x30,[sp,#8]; add sp,sp,#16; ret",
        },
    }) |row| {
        var o: asmr.Output = .{ .a = a };
        errdefer std.debug.print("{s} at {s}\n", .{ row.same, o.fault });
        _ = try make(&o, row.target, row.block);
        const text = try mem.replaceOwned(u8, a, row.same, "; ", "\n");
        try testing.expectEqualSlices(u8, try Text.code(a, row.target, text), o.bytes.items);
    }
    const Wrong = struct { convention.Target, Operand, Error };
    for ([_]Wrong{
        .{ .sysv, .{ .reg = .{ .name = "reg", .in = .{ .offset = 0, .size = 1 } } }, error.RegisterOperand },
        .{ .sysv, .{ .reg = .{ .name = "rsp", .explicit = true, .in = eight } }, error.UnknownRegister },
        .{ .aapcs64, .{ .reg = .{ .name = "x18", .explicit = true, .in = eight } }, error.UnknownRegister },
        .{ .sysv, .{ .reg = .{ .name = "k0", .explicit = true, .in = eight } }, error.UnknownRegister },
        .{ .sysv, .{ .reg = .{ .name = "kreg", .in = .{ .offset = 0, .size = 16 } } }, error.RegisterOperand },
        .{ .sysv, .{ .reg = .{ .name = "xmm_reg", .in = .{ .offset = 0, .size = 32 } } }, error.RegisterOperand },
        .{ .aapcs64, .{ .reg = .{ .name = "xmm_reg", .in = eight } }, error.UnknownRegister },
        .{ .aapcs64, .{ .reg = .{ .name = "p0", .explicit = true, .in = eight } }, error.UnknownRegister },
    }) |row| {
        var o: asmr.Output = .{ .a = a };
        try testing.expectError(
            row[2],
            make(&o, row[0], .{ .template = &.{.{ .text = "nop" }}, .operands = &.{row[1]} }),
        );
    }
    var o: asmr.Output = .{ .a = a };
    const x0: Operand = .{ .reg = .{ .name = "x0", .explicit = true, .in = eight } };
    try testing.expectError(
        error.RegisterConflict,
        make(&o, .aapcs64, .{ .template = &.{.{ .text = "nop" }}, .operands = &.{ x0, x0 } }),
    );
}
