//! What one ARM64 instruction does, from the text of a disassembler: which registers it reads and writes, what it
//! touches in memory, where it goes, and what it costs.
//!
//! The costs are those of the performance core of an Apple M5, which nobody but its owner documents. They are the
//! measured tables of https://github.com/useless-husband/m5-uarch (version 0.3.0, one machine, five runs), rounded.
//! Where a value crosses between integer and vector registers those tables give the way there and back, 10 cycles, and
//! each way counts as half here. A machine is a table, so another one is another `Units` and another `costs`.
const std = @import("std");
const S = []const u8;
const assert = std.debug.assert;
const fmt = std.fmt;
const mem = std.mem;
const testing = std.testing;

/// 0 to 30 are x0 to x30, then the stack pointer, 32 vector registers and the flags. The zero register is none.
pub const Reg = u7;
pub const Regs = std.StaticBitSet(65);
pub const sp: Reg = 31;
pub const first_vector: Reg = 32;
pub const flags: Reg = 64;

pub const Kind = enum {
    plain,
    load,
    store,
    /// Goes on somewhere else in any case.
    jump,
    /// To an address in a register: a table of cases, or a call that does not come back.
    jump_register,
    branch,
    call,
    call_register,
    ret,
    /// Ends the program: brk, udf and what is no instruction.
    trap,
};

/// The parts of the core that work side by side, and how many instructions each takes in a cycle.
pub const Unit = enum {
    width,
    integer,
    flag,
    multiply,
    divide,
    load,
    store,
    vector,
    float_divide,
    to_vector,
    to_integer,
    branch,
    taken,
    single,
};
pub const Units = std.enums.EnumArray(Unit, f32);
pub const units: Units = .init(.{
    .width = 10,
    .integer = 8,
    .flag = 4,
    .multiply = 3,
    .divide = 0.5,
    .load = 3,
    .store = 2,
    .vector = 4,
    .float_divide = 1,
    .to_vector = 3,
    .to_integer = 2,
    .branch = 3,
    .taken = 2,
    // One each for ccmp, for bfi and extr, for crc32 and for popcount. They are counted as if they shared it.
    .single = 1,
});
pub const machine = "an Apple M5 performance core with everything in its first cache";
/// What a wrong guess about a branch costs.
pub const mispredict_cycles = 17;

pub const Cost = struct {
    unit: Unit = .integer,
    /// Of that unit, for one instruction.
    uses: f32 = 1,
    latency: f32 = 1,
    /// Into the decoder as.
    width: f32 = 1,
};

/// How the first operands are used.
const Form = enum {
    /// Writes the first and reads the rest.
    first,
    /// Reads and writes the first.
    both,
    /// Reads all.
    none,
    /// Writes the first two.
    two,
    /// Reads the first and writes the second.
    second,
};

const Row = struct {
    form: Form = .first,
    kind: Kind = .plain,
    sets: bool = false,
    uses: bool = false,
    cost: Cost = .{},
};

const compare: Row = .{ .form = .none, .sets = true, .cost = .{ .unit = .flag } };
const with_flags: Row = .{ .sets = true, .cost = .{ .unit = .flag } };
const select: Row = .{ .uses = true, .cost = .{ .unit = .flag } };
const chained_compare: Row = .{ .form = .none, .sets = true, .uses = true, .cost = .{ .unit = .single } };
const single: Row = .{ .cost = .{ .unit = .single, .latency = 3 } };
const insert: Row = .{ .form = .both, .cost = .{ .unit = .single } };
const multiply: Row = .{ .cost = .{ .unit = .multiply, .latency = 3 } };
const multiply_add: Row = .{ .cost = .{ .unit = .multiply, .latency = 4 } };
const divide: Row = .{ .cost = .{ .unit = .divide, .latency = 7 } };
const min_max: Row = .{ .cost = .{ .uses = 4, .latency = 2 } };
const load: Row = .{ .kind = .load, .cost = .{ .unit = .load, .latency = 3 } };
const load_two: Row = .{ .kind = .load, .form = .two, .cost = .{ .unit = .load, .latency = 3 } };
const load_acquire: Row = .{ .kind = .load, .cost = .{ .unit = .load, .uses = 3, .latency = 3 } };
const store: Row = .{ .kind = .store, .form = .none, .cost = .{ .unit = .store, .latency = 0 } };
const atomic: Row = .{ .kind = .load, .form = .second, .cost = .{ .unit = .load, .uses = 7, .latency = 7 } };
const exclusive: Row = .{ .kind = .store, .cost = .{ .unit = .store, .uses = 10, .latency = 5 } };
const nothing: Row = .{ .form = .none, .cost = .{ .unit = .width, .uses = 0, .latency = 0 } };
const barrier: Row = .{ .form = .none, .cost = .{ .unit = .single, .uses = 2, .latency = 2 } };
const on_condition: Row = .{ .kind = .branch, .form = .none, .cost = .{ .unit = .branch, .latency = 0 } };
const trap: Row = .{ .kind = .trap, .form = .none, .cost = .{ .unit = .width, .uses = 0 } };
const float_compare: Row = .{ .form = .none, .sets = true, .cost = .{ .unit = .flag, .uses = 2, .latency = 2 } };

fn vector(latency: f32) Row {
    return .{ .cost = .{ .unit = .vector, .latency = latency } };
}

fn into(latency: f32) Row {
    return .{ .form = .both, .cost = .{ .unit = .vector, .latency = latency } };
}

/// What is not here costs one integer unit for a cycle, or one vector unit for two, writes its first operand and reads
/// the others.
const rows = std.StaticStringMap(Row).initComptime(.{
    .{ "cmp", compare },
    .{ "cmn", compare },
    .{ "tst", compare },
    .{ "fcmp", float_compare },
    .{ "fcmpe", float_compare },
    .{ "fccmp", float_compare },
    .{ "ccmp", chained_compare },
    .{ "ccmn", chained_compare },
    .{ "adds", with_flags },
    .{ "subs", with_flags },
    .{ "ands", with_flags },
    .{ "bics", with_flags },
    .{ "negs", with_flags },
    .{ "adc", select },
    .{ "sbc", select },
    .{ "ngc", select },
    .{ "csel", select },
    .{ "csinc", select },
    .{ "csinv", select },
    .{ "csneg", select },
    .{ "cset", select },
    .{ "csetm", select },
    .{ "cinc", select },
    .{ "cinv", select },
    .{ "cneg", select },
    .{ "movk", Row{ .form = .both } },
    .{ "bfi", insert },
    .{ "bfxil", insert },
    .{ "bfm", insert },
    .{ "bfc", insert },
    .{ "cnt", single },
    .{ "crc32b", single },
    .{ "crc32h", single },
    .{ "crc32w", single },
    .{ "crc32x", single },
    .{ "crc32cb", single },
    .{ "crc32ch", single },
    .{ "crc32cw", single },
    .{ "crc32cx", single },
    .{ "mul", multiply },
    .{ "mneg", multiply },
    .{ "smull", multiply },
    .{ "umull", multiply },
    .{ "smulh", multiply },
    .{ "umulh", multiply },
    .{ "smnegl", multiply },
    .{ "umnegl", multiply },
    .{ "madd", multiply_add },
    .{ "msub", multiply_add },
    .{ "smaddl", multiply_add },
    .{ "umaddl", multiply_add },
    .{ "smsubl", multiply_add },
    .{ "umsubl", multiply_add },
    .{ "sdiv", divide },
    .{ "udiv", divide },
    .{ "smin", min_max },
    .{ "smax", min_max },
    .{ "umin", min_max },
    .{ "umax", min_max },
    .{ "ldr", load },
    .{ "ldur", load },
    .{ "ldrb", load },
    .{ "ldurb", load },
    .{ "ldrh", load },
    .{ "ldurh", load },
    .{ "ldrsb", load },
    .{ "ldursb", load },
    .{ "ldrsh", load },
    .{ "ldursh", load },
    .{ "ldrsw", load },
    .{ "ldursw", load },
    .{ "ldtr", load },
    .{ "ldp", load_two },
    .{ "ldnp", load_two },
    .{ "ldpsw", load_two },
    .{ "ldar", load_acquire },
    .{ "ldarb", load_acquire },
    .{ "ldarh", load_acquire },
    .{ "ldapr", load_acquire },
    .{ "ldaprb", load_acquire },
    .{ "ldapur", load_acquire },
    .{ "ldaxr", load_acquire },
    .{ "ldxr", load_acquire },
    .{ "ldaxrb", load_acquire },
    .{ "ldxrb", load_acquire },
    .{ "ldaxrh", load_acquire },
    .{ "ldxrh", load_acquire },
    .{ "str", store },
    .{ "stur", store },
    .{ "strb", store },
    .{ "sturb", store },
    .{ "strh", store },
    .{ "sturh", store },
    .{ "stp", store },
    .{ "stnp", store },
    .{ "sttr", store },
    .{ "stlr", store },
    .{ "stlrb", store },
    .{ "stlrh", store },
    .{ "stlur", store },
    .{ "stxr", exclusive },
    .{ "stlxr", exclusive },
    .{ "stxrb", exclusive },
    .{ "stlxrb", exclusive },
    .{ "stxrh", exclusive },
    .{ "stlxrh", exclusive },
    .{ "nop", nothing },
    .{ "bti", nothing },
    .{ "yield", nothing },
    .{ "hint", nothing },
    .{ "prfm", Row{ .form = .none, .cost = .{ .unit = .load } } },
    .{ "prfum", Row{ .form = .none, .cost = .{ .unit = .load } } },
    .{ "dmb", barrier },
    .{ "dsb", barrier },
    .{ "isb", barrier },
    .{ "clrex", barrier },
    .{ "msr", Row{ .form = .none } },
    .{ "b", Row{ .kind = .jump, .form = .none, .cost = .{ .unit = .taken, .latency = 0 } } },
    .{ "br", Row{ .kind = .jump_register, .form = .none, .cost = .{ .unit = .taken, .uses = 4, .latency = 0 } } },
    .{ "bl", Row{ .kind = .call, .form = .none, .cost = .{ .unit = .taken } } },
    .{ "blr", Row{ .kind = .call_register, .form = .none, .cost = .{ .unit = .taken, .uses = 4 } } },
    .{ "svc", Row{ .kind = .call_register, .form = .none, .cost = .{ .unit = .single, .uses = 500 } } },
    .{ "ret", Row{ .kind = .ret, .form = .none, .cost = .{ .unit = .taken } } },
    .{ "retab", Row{ .kind = .ret, .form = .none, .cost = .{ .unit = .taken } } },
    .{ "cbz", on_condition },
    .{ "cbnz", on_condition },
    .{ "tbz", on_condition },
    .{ "tbnz", on_condition },
    .{ "brk", trap },
    .{ "udf", trap },
    .{ "hlt", trap },
    .{ "<unknown>", trap },
    .{ ".long", trap },
    .{ "aese", into(2) },
    .{ "aesd", into(2) },
    .{ "mla", into(3) },
    .{ "mls", into(3) },
    .{ "fmla", into(3) },
    .{ "fmls", into(3) },
    .{ "bsl", into(2) },
    .{ "bit", into(2) },
    .{ "bif", into(2) },
    .{ "sli", into(2) },
    .{ "sri", into(2) },
    .{ "ssra", into(3) },
    .{ "usra", into(3) },
    .{ "srsra", into(3) },
    .{ "ursra", into(3) },
    .{ "saba", into(3) },
    .{ "uaba", into(3) },
    .{ "sabal", into(3) },
    .{ "uabal", into(3) },
    .{ "smlal", into(3) },
    .{ "umlal", into(3) },
    .{ "smlsl", into(3) },
    .{ "umlsl", into(3) },
    .{ "smlal2", into(3) },
    .{ "umlal2", into(3) },
    .{ "sadalp", into(3) },
    .{ "uadalp", into(3) },
    .{ "sdot", into(3) },
    .{ "udot", into(3) },
    .{ "xtn2", into(2) },
    .{ "shrn2", into(3) },
    .{ "uqxtn2", into(3) },
    .{ "sqxtun2", into(3) },
    .{ "tbx", into(2) },
    .{ "ins", into(2) },
    .{ "sha1c", into(4) },
    .{ "sha1m", into(4) },
    .{ "sha1p", into(4) },
    .{ "sha256h", into(4) },
    .{ "sha256h2", into(4) },
    .{ "sha256su0", into(2) },
    .{ "sha256su1", into(3) },
    .{ "sha512h", into(3) },
    .{ "sha512h2", into(3) },
    .{ "sha512su0", into(2) },
    .{ "sha512su1", into(2) },
    .{ "fadd", vector(2) },
    .{ "fsub", vector(2) },
    .{ "fmul", vector(3) },
    .{ "fnmul", vector(3) },
    .{ "fmadd", vector(3) },
    .{ "fmsub", vector(3) },
    .{ "fnmadd", vector(3) },
    .{ "fnmsub", vector(3) },
    .{ "faddp", vector(3) },
    .{ "abs", vector(3) },
    .{ "addv", vector(3) },
    .{ "uaddlv", vector(3) },
    .{ "saddlv", vector(3) },
    .{ "umaxv", vector(3) },
    .{ "uminv", vector(3) },
    .{ "smaxv", vector(3) },
    .{ "sminv", vector(3) },
    .{ "pmul", vector(3) },
    .{ "pmull", vector(3) },
    .{ "pmull2", vector(3) },
    .{ "smull2", vector(3) },
    .{ "umull2", vector(3) },
    .{ "uaddlp", vector(3) },
    .{ "saddlp", vector(3) },
    .{ "shrn", vector(3) },
    .{ "uabd", vector(3) },
    .{ "sabd", vector(3) },
    .{ "fcvt", vector(3) },
    .{ "frintm", vector(3) },
    .{ "frintp", vector(3) },
    .{ "frintz", vector(3) },
    .{ "fdiv", Row{ .cost = .{ .unit = .float_divide, .latency = 9 } } },
    .{ "fsqrt", Row{ .cost = .{ .unit = .float_divide, .uses = 2, .latency = 12 } } },
    .{ "fcsel", Row{ .uses = true, .cost = .{ .unit = .vector, .uses = 2, .latency = 2 } } },
});

/// Read, change and write in one: `ldadd x1, x0, [x2]`.
const atomics = [_]S{
    "ldadd",
    "ldclr",
    "ldeor",
    "ldset",
    "ldsmax",
    "ldsmin",
    "ldumax",
    "ldumin",
    "swp",
    "cas",
    "stadd",
};

pub const Mem = struct {
    base: Reg,
    index: ?Reg = null,
    /// The index counts items of 1 << shift bytes.
    shift: u6 = 0,
    offset: i64 = 0,
    /// Bytes in all, of one register for `each`.
    size: u16,
    each: u8,
    /// The base moves on by so much: `[x0, #16]!` and `[x0], #16`.
    advance: i64 = 0,
};

pub const Insn = struct {
    addr: u64,
    /// Without the shape of its vectors: `add` for `add.4s`.
    op: S,
    args: S,
    kind: Kind,
    cost: Cost,
    reads: Regs,
    writes: Regs,
    /// Of `reads`, those in the address.
    address: Regs,
    mem: ?Mem = null,
    /// Of a branch, a jump or a call, and what `adr` and `adrp` give. 0: none.
    target: u64 = 0,
    /// The last constant among the operands.
    constant: ?i64 = null,
    /// Bytes in one element of its vectors. 0: no vectors, or one scalar in a vector register.
    lane: u8 = 0,
    /// The index of its source line, or 0.
    line: u32 = 0,

    pub fn isVector(insn: Insn) bool {
        return insn.lane != 0;
    }

    pub fn is(insn: Insn, op: S) bool {
        return mem.eql(u8, insn.op, op);
    }

    pub fn operand(insn: Insn, at: usize) S {
        var it: Operands = .{ .text = insn.args };
        for (0..at) |_| _ = it.next() orelse return "";
        return it.next() orelse "";
    }

    /// The condition of `b.lo` or `csel ..., lo`, else empty.
    pub fn condition(insn: Insn) S {
        if (mem.startsWith(u8, insn.op, "b.")) return insn.op[2..];
        if (insn.reads.isSet(flags) and insn.kind == .plain) {
            const at = mem.findScalarLast(u8, insn.args, ',') orelse return "";
            return mem.trim(u8, insn.args[at + 1 ..], " ");
        }
        return "";
    }

    pub fn first(insn: Insn) ?Reg {
        return register(insn.operand(0));
    }
};

/// The operands, split at commas outside brackets.
pub const Operands = struct {
    text: S,

    pub fn next(it: *Operands) ?S {
        const text = mem.trimStart(u8, it.text, " \t");
        if (text.len == 0) return null;
        var depth: usize = 0;
        for (text, 0..) |c, i| switch (c) {
            '[', '{' => depth += 1,
            ']', '}' => depth -|= 1,
            ',' => if (depth == 0) {
                it.text = text[i + 1 ..];
                return mem.trimEnd(u8, text[0..i], " ");
            },
            else => {},
        };
        it.text = "";
        return mem.trimEnd(u8, text, " \t");
    }
};

/// The register that a word names, the zero register and everything else being none.
pub fn register(word: S) ?Reg {
    if (word.len < 2) return null;
    if (mem.eql(u8, word, "sp") or mem.eql(u8, word, "wsp")) return sp;
    if (mem.eql(u8, word, "lr")) return 30;
    const digits = 1 + (mem.findNone(u8, word[1..], "0123456789") orelse word.len - 1);
    const index = fmt.parseUnsigned(u6, word[1..digits], 10) catch return null;
    if (digits < word.len and word[digits] != '.' and word[digits] != '[') return null;
    return switch (word[0]) {
        'x', 'w' => if (index <= 30) index else null,
        'v', 'q', 'd', 's', 'h', 'b' => if (index < 32) first_vector + @as(Reg, index) else null,
        else => null,
    };
}

pub fn number(word: S) ?i64 {
    const digits = mem.trimStart(u8, word, "#");
    const negative = digits.len > 0 and digits[0] == '-';
    const size = fmt.parseUnsigned(u64, if (negative) digits[1..] else digits, 0) catch return null;
    const value: i64 = @bitCast(size);
    return if (negative) -%value else value;
}

fn laneOf(shape: S) u8 {
    if (shape.len == 0) return 0;
    return switch (shape[shape.len - 1]) {
        'b' => 1,
        'h' => 2,
        's' => 4,
        'd' => 8,
        'q' => 16,
        else => 0,
    };
}

pub fn parse(addr: u64, mnemonic: S, args: S) Insn {
    var op = mnemonic;
    var lane: u8 = 0;
    // LLVM writes `add.4s v0, v1, v2` for Apple's systems and `add v0.4s, v1.4s, v2.4s` for others.
    if (mem.findScalar(u8, op, '.')) |dot| {
        if (dot > 0 and !mem.eql(u8, op[0..dot], "b") and !mem.eql(u8, op[0..dot], "bc")) {
            lane = laneOf(op[dot + 1 ..]);
            op = op[0..dot];
        }
    }
    var insn: Insn = .{
        .addr = addr,
        .op = op,
        .args = args,
        .kind = .plain,
        .cost = .{},
        .reads = .empty,
        .writes = .empty,
        .address = .empty,
    };
    const lead = insn.operand(0);
    if (lane == 0 and lead.len > 0) lane = shapeOf(lead);
    insn.lane = lane;
    const row = rowOf(op, args);
    insn.kind = row.kind;
    insn.cost = row.cost;
    if (row.sets) insn.writes.set(flags);
    if (row.uses) insn.reads.set(flags);
    operands(&insn, row.form);
    refine(&insn);
    return insn;
}

/// The lane of `v0.4s`, of `v0.s[1]` and of `{ v0.16b, v1.16b }`.
fn shapeOf(word: S) u8 {
    const plain = mem.trimStart(u8, word, "{ ");
    if (plain.len == 0 or plain[0] != 'v') return 0;
    const dot = mem.findScalar(u8, plain, '.') orelse return 0;
    const end = mem.findAnyPos(u8, plain, dot, ", [}") orelse plain.len;
    return laneOf(plain[dot + 1 .. end]);
}

fn rowOf(op: S, args: S) Row {
    var it: Operands = .{ .text = args };
    const lead = it.next() orelse "";
    const plain = mem.trimStart(u8, lead, "{ ");
    const wide = if (register(plain)) |reg| reg >= first_vector else false;
    if (mem.startsWith(u8, op, "b.") or mem.startsWith(u8, op, "bc.")) {
        var row = on_condition;
        row.uses = true;
        return row;
    }
    if (op.len == 3 or op.len == 4) {
        // ld1 to ld4 and st1 to st4, and ld1r.
        if (mem.startsWith(u8, op, "ld") and op[2] >= '1' and op[2] <= '4') return load;
        if (mem.startsWith(u8, op, "st") and op[2] >= '1' and op[2] <= '4') return store;
    }
    for (atomics) |name| if (mem.startsWith(u8, op, name)) return atomic;
    if (rows.get(op)) |row| {
        // The same word means a sum of integers or of vectors, and the vector unit has its own times.
        const scalar = row.kind == .plain and row.cost.unit != .vector and row.cost.unit != .float_divide;
        if (!wide or !scalar or row.form == .none) return row;
        return vector(if (row.cost.unit == .multiply) 3 else 2);
    }
    return if (wide) vector(2) else .{};
}

fn operands(insn: *Insn, form: Form) void {
    var it: Operands = .{ .text = insn.args };
    var at: usize = 0;
    while (it.next()) |word| : (at += 1) {
        if (word[0] == '[') {
            address(insn, word);
            continue;
        }
        if (word[0] == '{') {
            list(insn, word, insn.kind == .load or insn.kind == .plain and at == 0);
            continue;
        }
        if (register(word)) |reg| {
            const written = switch (form) {
                .first, .both => at == 0,
                .two => at < 2,
                .second => at == 1,
                .none => false,
            };
            if (written) insn.writes.set(reg);
            // One lane of a vector keeps the others.
            const partly = at == 0 and mem.findScalar(u8, word, '[') != null;
            if (!written or form == .both or partly) insn.reads.set(reg);
            continue;
        }
        if (word[0] == '#') {
            insn.constant = number(word);
        } else if (mem.startsWith(u8, word, "0x")) {
            insn.target = fmt.parseUnsigned(u64, word[2 .. mem.findScalar(u8, word, ' ') orelse word.len], 16) catch 0;
        }
    }
}

/// `{ v0.16b, v1.16b }` and `{ v0, v1 }`.
fn list(insn: *Insn, word: S, written: bool) void {
    var it = mem.tokenizeAny(u8, word, "{}, ");
    while (it.next()) |name| {
        const reg = register(name) orelse continue;
        if (written) insn.writes.set(reg) else insn.reads.set(reg);
    }
}

fn address(insn: *Insn, word: S) void {
    const close = mem.findScalar(u8, word, ']') orelse return;
    var it: Operands = .{ .text = word[1..close] };
    const base = register(it.next() orelse "") orelse return;
    var at: Mem = .{ .base = base, .size = 0, .each = 0 };
    insn.reads.set(base);
    insn.address.set(base);
    while (it.next()) |part| {
        if (register(part)) |reg| {
            at.index = reg;
            insn.reads.set(reg);
            insn.address.set(reg);
        } else if (part[0] == '#') {
            at.offset = number(part) orelse 0;
        } else if (mem.findScalar(u8, part, '#')) |mark| {
            at.shift = @intCast(@min(8, number(part[mark..]) orelse 0));
        }
    }
    const before = word.len > close + 1 and word[close + 1] == '!';
    const after = insn.operand(operandCount(insn.args) - 1);
    if (before) {
        at.advance = at.offset;
    } else if (after.len > 0 and after[0] == '#') {
        at.advance = number(after) orelse 0;
    }
    if (at.advance != 0) insn.writes.set(base);
    insn.mem = at;
}

fn operandCount(args: S) usize {
    var it: Operands = .{ .text = args };
    var n: usize = 0;
    while (it.next()) |_| n += 1;
    return n;
}

/// What depends on several operands: the size of an access, and costs that are not those of the plain form.
fn refine(insn: *Insn) void {
    const lead = insn.operand(0);
    if (insn.mem) |*access| {
        var words = mem.tokenizeAny(u8, insn.args[0 .. mem.findScalar(u8, insn.args, '[') orelse 0], "{}, ");
        const name = words.next() orelse "";
        var count: u16 = 1;
        while (words.next()) |word| {
            if (register(word) != null) count += 1;
        }
        const pair = mem.startsWith(u8, insn.op, "ldp") or mem.startsWith(u8, insn.op, "stp") or
            mem.startsWith(
                u8,
                insn.op,
                "ldnp",
            ) or mem.startsWith(u8, insn.op, "stnp") or name.len > 0 and name[0] == 'v';
        access.each = accessSize(insn.op, name, insn.lane, insn.args);
        access.size = access.each * (if (pair) count else 1);
        const wide = name.len > 0 and (register(name) orelse 0) >= first_vector;
        if (wide and insn.kind == .load) insn.cost.latency = 5;
        // Two registers of 16 bytes are two accesses.
        if (access.size > 16) insn.cost.uses = @as(f32, @floatFromInt(access.size)) / 16;
        return;
    }
    const to_general = if (register(lead)) |reg| reg < first_vector else false;
    const from_vector = if (register(insn.operand(1))) |reg| reg >= first_vector else false;
    const from_general = if (register(insn.operand(1))) |reg| reg < first_vector else false;
    if (to_general and from_vector and insn.kind == .plain) {
        insn.lane = 0;
        const converts = mem.startsWith(u8, insn.op, "fcvt");
        insn.cost = .{ .unit = .to_integer, .latency = if (converts) 7 else 5 };
    } else if (insn.cost.unit == .vector and from_general) {
        insn.cost = .{ .unit = .to_vector, .latency = 5 };
    } else if (insn.is("mov") and insn.cost.unit != .to_vector) {
        // Renaming does it for 64 bits, and gives a zero.
        const whole = lead.len > 0 and (lead[0] == 'x' or lead[0] == 'v');
        const copied = whole and insn.constant == null;
        insn.cost = .{
            .unit = if (copied) .width else insn.cost.unit,
            .uses = if (copied) 0 else 1,
            .latency = if (copied) 0 else insn.cost.latency,
        };
        if (insn.constant != null) insn.cost.latency = 0;
    } else if (insn.is("movi")) {
        insn.cost.latency = 0;
    } else if (insn.cost.unit == .integer or insn.cost.unit == .flag) {
        const shifted = mem.find(u8, insn.args, ", lsl #") != null and !insn.is("lsl") and insn.constant == null;
        const other = mem.find(u8, insn.args, ", lsr #") != null or mem.find(u8, insn.args, ", asr #") != null or
            mem.find(u8, insn.args, ", ror #") != null or mem.find(u8, insn.args, ", sxt") != null;
        if (shifted or other) {
            insn.cost.uses = 2;
            insn.cost.latency = 2;
        }
    }
}

fn accessSize(op: S, name: S, lane: u8, args: S) u8 {
    // `ld1.b { v0 }[1], [x0]` moves one lane, and `ld1r` too.
    const one_lane = mem.find(u8, args, "}[") != null or mem.endsWith(u8, op, "r") and op.len == 4 and op[1] == 'd' and
        op[2] >= '1' and op[2] <= '4';
    if (one_lane) return @max(lane, 1);
    const last = op[op.len - 1];
    if (mem.endsWith(u8, op, "sw")) return 4;
    if (last == 'b') return 1;
    if (last == 'h') return 2;
    if (name.len == 0) return 8;
    return switch (name[0]) {
        'w', 's' => 4,
        'b' => 1,
        'h' => 2,
        'q', 'v' => 16,
        else => 8,
    };
}

pub fn isStackBase(reg: Reg) bool {
    return reg == sp or reg == 29;
}

fn expectRegs(expected: []const Reg, got: Regs) !void {
    var want: Regs = .empty;
    for (expected) |reg| want.set(reg);
    try testing.expectEqual(want, got);
}

test "registers that an instruction reads and writes" {
    const v = first_vector;
    const cases = [_]struct { S, S, []const Reg, []const Reg }{
        .{ "add", "w0, w0, w9", &.{0}, &.{ 0, 9 } },
        .{ "cmp", "x11, x12", &.{flags}, &.{ 11, 12 } },
        .{ "b.hs", "0x100002020 <f+0x24>", &.{}, &.{flags} },
        .{ "ldr", "w9, [x13, x11, lsl #2]", &.{9}, &.{ 13, 11 } },
        .{ "ldp", "q7, q16, [x8], #0x40", &.{ v + 7, v + 16, 8 }, &.{8} },
        .{ "stp", "x29, x30, [sp, #-0x10]!", &.{sp}, &.{ 29, 30, sp } },
        .{ "add.4s", "v1, v5, v1", &.{v + 1}, &.{ v + 5, v + 1 } },
        .{ "fmla", "v0.2d, v1.2d, v2.2d", &.{v}, &.{ v, v + 1, v + 2 } },
        .{ "movk", "x0, #0x1234, lsl #16", &.{0}, &.{0} },
        .{ "mov.d", "v0[1], x3", &.{v}, &.{ v, 3 } },
        .{ "csel", "x0, x9, x1, lo", &.{0}, &.{ 9, 1, flags } },
        .{ "ld1.16b", "{ v0, v1 }, [x1]", &.{ v, v + 1 }, &.{1} },
        .{ "tbl.16b", "v0, { v1, v2 }, v3", &.{v}, &.{ v + 1, v + 2, v + 3 } },
        .{ "ldadd", "x1, x0, [x2]", &.{0}, &.{ 1, 2 } },
        .{ "cbz", "x1, 0x100000dcc", &.{}, &.{1} },
        .{ "str", "xzr, [sp, #0x8]", &.{}, &.{sp} },
    };
    for (cases) |case| {
        const insn = parse(0, case[0], case[1]);
        errdefer std.debug.print("{s} {s}\n", .{ case[0], case[1] });
        try expectRegs(case[2], insn.writes);
        try expectRegs(case[3], insn.reads);
    }
}

test "memory, targets and shapes" {
    const pair = parse(0, "ldp", "q7, q16, [x8], #0x40");
    try testing.expectEqual(32, pair.mem.?.size);
    try testing.expectEqual(0x40, pair.mem.?.advance);
    try testing.expectEqual(2, pair.cost.uses);
    const byte = parse(0, "ldrb", "w1, [x0, #-0x3]");
    try testing.expectEqual(1, byte.mem.?.size);
    try testing.expectEqual(-3, byte.mem.?.offset);
    try testing.expectEqual(0, byte.mem.?.advance);
    const indexed = parse(0, "ldr", "w9, [x13, x11, lsl #2]").mem.?;
    try testing.expectEqual(2, indexed.shift);
    try testing.expectEqual(4, indexed.size);
    try testing.expectEqual(16, parse(0, "stp", "x1, x2, [x0]").mem.?.size);
    try testing.expectEqual(1, parse(0, "ld1r.16b", "{ v0 }, [x0]").mem.?.size);
    try testing.expectEqual(32, parse(0, "ld1", "{ v0.16b, v1.16b }, [x0]").mem.?.size);
    try testing.expectEqual(0x100, parse(0, "bl", "0x100 <f>").target);
    try testing.expectEqual(4, parse(0, "add", "v1.4s, v2.4s, v3.4s").lane);
    try testing.expectEqual(0, parse(0, "fadd", "d1, d2, d3").lane);
    try testing.expectEqualStrings("lo", parse(0, "csel", "x0, x9, x1, lo").condition());
    try testing.expectEqual(-8, parse(0, "add", "x0, x0, #-0x8").constant.?);
}

test "costs follow the operands and not only the name" {
    try testing.expectEqual(3, parse(0, "mul", "x0, x1, x2").cost.latency);
    try testing.expectEqual(Unit.vector, parse(0, "mul.4s", "v0, v1, v2").cost.unit);
    try testing.expectEqual(Unit.to_integer, parse(0, "fmov", "w8, s1").cost.unit);
    try testing.expectEqual(Unit.to_vector, parse(0, "dup.4s", "v0, w2").cost.unit);
    try testing.expectEqual(0, parse(0, "mov", "x0, x1").cost.latency);
    try testing.expectEqual(1, parse(0, "mov", "w0, w1").cost.latency);
    try testing.expectEqual(2, parse(0, "add", "x0, x1, x2, lsl #3").cost.latency);
    try testing.expectEqual(1, parse(0, "add", "x0, x1, #1, lsl #12").cost.latency);
    try testing.expectEqual(5, parse(0, "ldr", "q0, [x1]").cost.latency);
    try testing.expectEqual(Unit.divide, parse(0, "udiv", "x0, x1, x2").cost.unit);
    assert(units.get(.width) >= units.get(.integer));
}
