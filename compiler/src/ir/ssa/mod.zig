//! Flat-SoA `std.MultiArrayList(Inst)` Columnar SSA LIR & Braun Single-Pass SSA Builder.
//!
//! Every instruction occupies 14 bytes split across 5 contiguous SoA columns
//! (`op: u8`, `ty: u8`, `lhs: u32`, `rhs: u32`, `aux: u32`), keeping 10,000 SSA
//! instructions under 140 KB (L1d/L2-resident) with zero heap allocations per instruction.

const std = @import("std");
const Allocator = std.mem.Allocator;

pub const convention = @import("convention.zig");
pub const digest = @import("digest.zig");
pub const order = @import("order.zig");
pub const jobs = @import("jobs.zig");
pub const remap = @import("remap.zig");
pub const meaning = @import("meaning.zig");
pub const overflow = @import("overflow.zig");
pub const frequency = @import("frequency.zig");
pub const Interp = @import("interp.zig");

const dom = @import("dom.zig");
pub const DomInfo = dom.DomInfo;
pub const computeDominators = dom.computeDominators;
pub const computeRpo = dom.computeRpo;
pub const loopDepths = dom.loopDepths;
pub const loopForest = dom.loopForest;

const validate = @import("validate.zig");
pub const ValidateError = validate.ValidateError;
pub const validateFunc = validate.validateFunc;
pub const validateFuncWithScratch = validate.validateFuncWithScratch;
pub const validateModule = validate.validateModule;
const ArrayListUnmanaged = std.ArrayListUnmanaged;
const assert = std.debug.assert;
const mem = std.mem;
const sort = std.sort;

/// Random programs, for tests of what changes or runs them.
pub const testing = if (@import("builtin").is_test) struct {
    pub const random = @import("random.zig");
} else struct {};

pub const Area = enum(u32) { incoming, outgoing };
pub const ValueId = u32;
pub const BlockId = u32;
pub const FnId = u32;
pub const VarId = u32;

pub const NONE: u32 = std.math.maxInt(u32);
/// `ret.rhs` after the call whose result it returns: `become`. The backend jumps to the callee instead, which
/// returns to this function's caller, and refuses a `ret` so marked that does not follow its call.
pub const TAIL: u32 = 1;

const opcodes = @import("ops.zig");
pub const IrType = opcodes.IrType;
pub const Op = opcodes.Op;
pub const Neon = opcodes.Neon;
pub const Encoded = opcodes.Encoded;
pub const VectorOp = opcodes.VectorOp;
pub const SMULH = opcodes.SMULH;
pub const Barrier = @import("barrier.zig").Barrier;
pub const SsaBuilder = @import("builder.zig").SsaBuilder;

/// Flat columnar SSA instruction.
///
/// Operand conventions:
/// - `const_u64`: `lhs` = low 32 bits, `rhs` = high 32 bits (inline, zero pool indirection)
/// - `param`: `aux` = parameter index (`0..MAX_PARAMS - 1`)
/// - `extern_addr`: `lhs` = symbol index, `rhs` = SystemHeap origin or NONE
/// - `str_ptr`: `lhs` = rodata byte offset, `rhs` = byte length
/// - `global_addr`: `lhs` = byte offset in the globals. Both name the object that holds that byte or starts there,
///   never one that ends there: `gep` or `add` makes the end of an object from its start. A pass that finds an address
///   and cannot tell which of the two it means leaves it as it is.
/// - binary ops (`add`..`cmp_ule`): `lhs` = ValueId, `rhs` = ValueId
/// - `select`: `lhs` = cond ValueId, `rhs` = true ValueId, `aux` = false ValueId
/// - `argument_area`: lhs bytes at caller SP (after shadow), aux Area, rhs `convention.Choice` of an outgoing one.
/// - `stack_alloc`: `lhs` = byte size, `rhs` = alignment (default 8)
/// - `load8/16/32/64`: `lhs` = ptr ValueId, `rhs` = immediate byte offset
/// - `store8/16/32/64`: `lhs` = ptr ValueId, `rhs` = val ValueId, `aux` = immediate byte offset
/// - `gep`: `lhs` = base ptr ValueId, `rhs` = index ValueId, `aux` = element scale (1,2,4,8...)
/// - `block`: `aux` = BlockId
/// - `jump`: `aux` = target BlockId
/// - `branch`: `lhs` = cond ValueId, `rhs` = true BlockId, `aux` = false BlockId
/// - `unwind`: `rhs` = landing pad BlockId, `aux` = BlockId after a normal return
/// - `phi`: `lhs` = start in `phi_incomings`, `rhs` = incoming count, `aux` = owning BlockId
/// - `fn_ptr`: `aux` = target FnId
/// - `call_indirect`: same argument slice as `call`, `aux` = callee pointer ValueId
/// - `call`: `lhs` = start in `call_args`, `rhs` = arg count (`0..MAX_PARAMS`), `aux` = callee FnId
/// - `ret`: `lhs` = return ValueId (or `NONE` for void), `rhs` = `TAIL` right after the call that it returns
/// - `syscall`: `lhs` = start in `call_args`, `rhs` = arg count (`0..6`), `aux` = Darwin syscall number or reserved
///   SMULH / VectorOp code
/// - Pointer atomics use lhs for the address, rhs for the input (CAS expected),
///   aux for CAS desired and ty for the access width. RMW and CAS return the old value.
/// - `memchr`: `lhs` = ptr ValueId, `rhs` = needle byte ValueId, `aux` = length ValueId
/// - `sfi_load8/64`: `lhs` = 32-bit offset ValueId into 4 GiB `x26` slice
/// - `sfi_store8/64`: `lhs` = 32-bit offset ValueId, `rhs` = value ValueId
/// - `copy`: `lhs` = forwarded ValueId
pub const Inst = struct {
    op: Op,
    ty: IrType,
    lhs: u32 = NONE,
    rhs: u32 = NONE,
    aux: u32 = NONE,

    /// Direct ValueIds only. The return of a void function has no value.
    pub inline fn directOperands(self: Inst) Operands {
        const mask: u3 = switch (self.op.operands()) {
            .none, .arguments => 0,
            .lhs => if (self.op == .ret and self.lhs == NONE) 0 else 1,
            .pair => 3,
            .triple => 7,
            .indirect => 4,
        };
        return .{ .inst = self, .mask = mask };
    }

    pub inline fn constVal(self: Inst) u64 {
        return (@as(u64, self.rhs) << 32) | @as(u64, self.lhs);
    }

    /// The block IDs that a terminator holds, for passes that follow or rewrite edges.
    /// The last one is the edge to lay out next.
    pub fn targets(self: *Inst) [2]?*BlockId {
        return switch (self.op.terminator() orelse return .{ null, null }) {
            .jump => .{ null, &self.aux },
            .branch, .unwind => .{ &self.rhs, &self.aux },
            .ret, .trap => .{ null, null },
        };
    }

    /// The distinct blocks that a terminator can go to, the one to lay out next first.
    pub fn edges(self: Inst) [2]BlockId {
        var copy = self;
        const other, const next = copy.targets();
        const last = (next orelse return .{ NONE, NONE }).*;
        const first = (other orelse return .{ last, NONE }).*;
        return .{ last, if (first == last) NONE else first };
    }

    /// `lhs` of a `.block` that is seldom entered (`Function.isRare`).
    pub const rarely: ValueId = NONE - 1;

    pub inline fn makeConst(ty: IrType, value: u64) Inst {
        return .{
            .op = .const_u64,
            .ty = ty,
            .lhs = @truncate(value),
            .rhs = @truncate(value >> 32),
            .aux = NONE,
        };
    }
};

pub const Operand = struct {
    value: ValueId,
    block: ?BlockId = null,
    kind: enum { lhs, rhs, aux, argument, incoming },
    index: u32 = 0,

    pub inline fn setDirect(self: Operand, inst: *Inst, value: ValueId) void {
        switch (self.kind) {
            .lhs => inst.lhs = value,
            .rhs => inst.rhs = value,
            .aux => inst.aux = value,
            .argument, .incoming => unreachable,
        }
    }

    pub inline fn set(self: Operand, f: *Function, i: usize, value: ValueId) void {
        switch (self.kind) {
            .lhs => f.insts.items(.lhs)[i] = value,
            .rhs => f.insts.items(.rhs)[i] = value,
            .aux => f.insts.items(.aux)[i] = value,
            .argument => f.call_args.items[self.index] = value,
            .incoming => f.phi_incomings.items[self.index].value = value,
        }
    }
};

/// Direct values precede call arguments. A phi uses its values at the
/// incoming predecessors. Side table ranges must already be checked.
pub const Operands = struct {
    inst: Inst,
    mask: u3,
    side: ?*const Function = null,
    cursor: u32 = 0,

    pub inline fn next(self: *Operands) ?Operand {
        const x = self.inst;
        if (self.mask != 0) {
            const field = @ctz(self.mask);
            self.mask &= self.mask - 1;
            return switch (field) {
                0 => .{ .kind = .lhs, .value = x.lhs },
                1 => .{ .kind = .rhs, .value = x.rhs },
                2 => .{ .kind = .aux, .value = x.aux },
                3 => unreachable,
            };
        }
        const f = self.side orelse return null;
        if (self.cursor == x.rhs) return null;
        const index = x.lhs + self.cursor;
        self.cursor += 1;
        if (x.op == .phi) {
            const inc = f.phi_incomings.items[index];
            return .{ .kind = .incoming, .index = index, .value = inc.value, .block = inc.block };
        }
        return .{ .kind = .argument, .index = index, .value = f.call_args.items[index] };
    }
};

pub const PhiIncoming = struct {
    block: BlockId,
    value: ValueId,
};

pub const BlockInfo = struct {
    inst_start: u32 = 0,
    inst_end: u32 = 0,
    preds_start: u32 = 0,
    preds_len: u32 = 0,
};

pub const Attributes = packed struct(u64) {
    cold: bool = false,
    noreturn_: bool = false,
    inlining: enum(u2) { auto, hint, always, never } = .auto,
    pure: bool = false,
    readonly: bool = false,
    nounwind: bool = false,
    removable: bool = false,
    writes_only_arg0: bool = false,
    /// With `writes_only_arg0`, all of it is in these bytes behind that pointer. An end of zero: not known where.
    written_first: u8 = 0,
    written_end: u8 = 0,
    /// So many bytes behind the first argument are `Borrow.made`.
    made: u7 = 0,
    /// Parameters of which no address is left when the function ends: it stores none, returns none, and gives none to a
    /// callee that might. The first is bit 0, and what has no bit is not among them.
    lent: u16 = 0,
    /// Those of `lent` behind which the function writes nothing by way of the parameter.
    unwritten: u16 = 0,

    /// Whether argument `k` of call `i` goes to one of the parameters in a field.
    pub fn takes(
        facts: []const Attributes,
        comptime field: enum { lent, unwritten },
        f: *const Function,
        i: usize,
        k: usize,
    ) bool {
        const x = f.insts.get(i);
        assert(x.op == .call);
        // The first operand of a call with two results is where they go.
        const pair = x.ty.isPair();
        if (pair and k == 0) return field == .lent;
        const parameter = k - @intFromBool(pair);
        if (x.aux >= facts.len or parameter >= 16) return false;
        const mask = switch (field) {
            .lent => facts[x.aux].lent,
            .unwritten => facts[x.aux].unwritten,
        };
        return mask >> @intCast(parameter) & 1 != 0;
    }

    /// Whoever calls it expects not to.
    pub fn rare(a: Attributes) bool {
        return a.cold or a.noreturn_;
    }

    pub const CallOrder = enum { barrier, repeat_only, free };

    /// A dominating equal call proves return for this input only. Moving
    /// before a guard or dropping the first call requires totality.
    pub fn callOrder(facts: []const Attributes, f: *const Function, i: usize) CallOrder {
        assert(f.insts.items(.op)[i] == .call);
        const target = f.insts.items(.aux)[i];
        if (target >= facts.len or f.insts.items(.ty)[i].isPair() or f.unwinds(i)) return .barrier;
        const proof = facts[target];
        if (!proof.pure or !proof.nounwind or proof.noreturn_) return .barrier;
        return if (proof.removable) .free else .repeat_only;
    }

    pub fn movable(facts: []const Attributes, f: *const Function, i: usize) bool {
        return callOrder(facts, f, i) == .free;
    }
};

pub const MAX_PARAMS: usize = 32;

/// In `aux` of a trap: the front end proved that control never gets here. The branch before it says what
/// holds on its other side, for as long as passes look for checks to remove. Then `cfg.trust` drops the branch.
/// A pass that does not know the mark sees a trap and is right too. Development code keeps the test.
pub const proved_away: u32 = 1;

/// A reference is non-null even when empty. Alignment zero means that
/// only separation is known. Neither fact licenses a speculative load.
/// The unused rhs of param and scoped copy travels with the definition
/// through renumbering, hashing and serialization. NONE is unannotated.
pub const Borrow = packed struct(u32) {
    input: u5,
    exclusive: bool = false,
    frozen: bool = false,
    alignment: u7 = 0,
    /// The caller's place for the result: what is there when the function starts, nobody put there and nobody reads.
    made: bool = false,
    bytes: u8 = 0,
    /// A slice: `bytes` is the size of one element, and the next input is how many there are.
    counted: bool = false,
    tag: u8 = marker,

    /// Not the upper bits of the marker of `Known`.
    const marker = 0x85;

    /// So many bytes behind the pointer are there, whatever the length of a slice.
    pub fn whole(b: Borrow) u64 {
        return if (b.counted) 0 else b.bytes;
    }

    pub fn decode(inst: Inst) ?Borrow {
        if (inst.op != .param and inst.op != .copy) return null;
        const proof: Borrow = @bitCast(inst.rhs);
        return if (proof.tag == marker) proof else null;
    }
};

/// The smallest page of any target. Memory is mapped by pages of at least this size, and a larger page consists of
/// whole ones of this size, so what lies in one of these lies in one page everywhere.
pub const smallest_page = 4096;

/// What the front end knows of a word because of its type, in the rhs of a copy like a borrow.
pub const Known = packed struct(u32) {
    /// The word is less than this. Zero: no such bound.
    below: u22 = 0,
    nonzero: bool = false,
    tag: u9 = marker,

    const marker = 0x10c;

    pub fn decode(inst: Inst) ?Known {
        if (inst.op != .copy) return null;
        const known: Known = @bitCast(inst.rhs);
        return if (known.tag == marker) known else null;
    }
};

/// What a copy says holds from where it stands: `if (p != 0) use(know(p))` says nothing of `p` before the test. A pass
/// that moves one to where its branch is not yet taken must take that away first, and is left with the word. It speaks
/// of every bit, so a pass that gives it another input needs the same word and not only the bits that are read.
pub fn unsay(f: *Function, id: ValueId) void {
    if (f.insts.items(.op)[id] == .copy) f.insts.items(.rhs)[id] = NONE;
}

/// Whether a copied block may hold a second one of `inst`, where control gets to one or the other. A copy that says
/// what a word is holds there too, and is no instruction. One that names a borrow does not: two of one scope are apart
/// in one activation, and the copy at the end of a loop belongs to the next, though it stands behind the stores of this
/// one.
pub fn repeats(inst: Inst) bool {
    return inst.op == .phi or inst.op == .const_u64 or (inst.op == .copy and Borrow.decode(inst) == null);
}

pub const Signature = struct {
    params: []const IrType,
    result: IrType,
    variadic: bool = false,
    convention: convention.Choice = .system,
};
pub const Callee = union(enum) { direct: FnId, indirect: ValueId };

/// Code that already is machine code of the host, such as inline assembly with its register moves. It keeps the
/// host's calling convention. No pass looks inside, so whatever it names is in `refs`. A call of one with
/// neither parameters nor a result can pass and expect anything: its text alone knows its signature.
pub const Machine = struct {
    code: []const u8,
    alignment: u32 = 1,
    refs: []Ref,
    /// Object fields whose values depend on the final address of a segment.
    fields: []const Field = &.{},
    /// Call frame instructions from `.cfi_startproc` ... `.cfi_endproc` blocks in `code`.
    cfi: []const Cfi = &.{},
    frame: u32,
    /// Where the code is that a text in the source stands for, without what the compiler put around it.
    text: [2]u32 = @splat(0),
    /// The compiler chose the instruction, for a vendor intrinsic.
    vendor: bool = false,
    /// What the instruction can touch beyond its arguments. Unclassified instructions can even do IO.
    /// `declared_pure`: its author says that it touches nothing else. Whoever asks looks at the code first.
    touches: enum(u8) { unknown, registers, state, storage, declared_pure } = .unknown,
    /// The same as one operation, where there is one: then nobody needs the code. See `encoded`.
    one: ?One = null,

    /// One `.cfi_startproc` ... `.cfi_endproc` range within `code`, with encoded DWARF CFA bytes.
    pub const Cfi = struct {
        start: u32,
        end: u32,
        /// `.cfi_startproc simple`: omit the ABI's default CIE initial rules.
        simple: bool = false,
        /// DWARF CFA bytecode (code alignment factor 1, data alignment factor -8).
        cfa: []const u8,
    };

    /// Operands from the memory of the first parameter, and the result to that of the second one.
    pub const One = struct {
        code: Encoded,
        /// The operands are integers in general registers, not vectors.
        words: bool,
        /// Two-input VEX instruction whose operand order (`vvvv`, `rm`) is reversed from `in[0]`, `in[1]`.
        swapped: bool = false,
        in: [Encoded.most]Part,
        count: u8,
        out: Part,
        pub const Part = struct { offset: u32, size: u8 };
    };

    pub const Field = struct {
        at: u32,
        data: bool,
        kind: Kind,
        target: Target,
        addend: i64,
        origin: Origin = .{},
        pub const Origin = struct { member: []const u8 = "", relocation: []const u8 = "" };
        pub const Target = union(enum) {
            code: u32,
            global: u32,
            absolute: u64,
            /// An import slot or an address supplied by the module.
            symbol: u32,
            thread: struct { number: u32, offset: u32 },
            tls_index,
        };
        pub const Kind = enum { pointer, unsigned32, signed32, pc32, pc64, rva, section, secrel, tpoff32, tpoff64 };

        pub fn width(f: Field) u32 {
            return switch (f.kind) {
                .pointer, .pc64, .tpoff64 => 8,
                .section => 2,
                .unsigned32, .signed32, .pc32, .rva, .secrel, .tpoff32 => 4,
            };
        }
    };
    pub const Ref = struct {
        /// The byte where the instruction (aarch64) or its four-byte field (x86-64) starts.
        at: u32,
        kind: union(enum) {
            call: FnId,
            /// The rest put an address into a register: on aarch64 `register`, in a site of two instructions.
            function: FnId,
            rodata: u32,
            global: u32,
            external: u32,
            /// A thread-local by its number, and how many bytes after its start.
            thread: struct { number: u32, offset: u32 },
        },
        register: u5 = 0,
        part: Part = .site,

        /// What of the address goes to `at` on aarch64. Compiled C has the two halves apart, each in an instruction of
        /// its own: `page` is the `adrp`, and `low` is the addition, load or store that adds the last twelve bits.
        /// Of the distance of a thread-local on Linux: `high` is an addition with bits 12 to 23, `upper` a `movz` with
        /// bits 16 to 31, and `lower` the `movk` with bits 0 to 15.
        pub const Part = enum { site, page, low, high, upper, lower };

        pub fn target(r: *Ref) ?*FnId {
            return switch (r.kind) {
                .call, .function => |*id| id,
                .rodata, .global, .external, .thread => null,
            };
        }
    };
};

/// The two default heap operations. A program that supplies its own has neither fact.
pub const SystemHeap = enum(u32) { allocate, release, unknown = NONE };

pub const Function = struct {
    pub fn physicalArgs(self: *const Function, i: usize) []const ValueId {
        return self.callArgsOf(i)[@intFromBool(self.insts.items(.ty)[i].isPair())..];
    }

    /// Whether `v` is a stack object that holds a result of type `ty`.
    pub fn pairSlot(self: *const Function, v: ValueId, ty: IrType) bool {
        return v < self.insts.len and
            self.insts.items(.op)[v] == .stack_alloc and
            self.insts.items(.lhs)[v] >= ty.byteWidth();
    }

    pub fn signature(self: *const Function) Signature {
        return .{
            .params = self.param_types[0..self.param_count],
            .result = self.ret_type,
            .convention = self.convention,
        };
    }

    /// The convention of call `i`. Only an indirect call can name one that is not the system's.
    pub fn callConvention(self: *const Function, i: usize) convention.Choice {
        if (self.insts.items(.op)[i] != .call_indirect) return .system;
        return self.insts.items(.ty)[self.insts.items(.aux)[i]].convention();
    }

    pub fn borrow(self: *const Function, id: ValueId) ?Borrow {
        const inst = self.insts.get(id);
        if (inst.op != .param) return Borrow.decode(inst);
        if (inst.aux >= MAX_PARAMS) return null;
        var proof = Borrow.decode(inst) orelse Borrow{ .input = @intCast(inst.aux) };
        proof.exclusive = self.param_noalias_mask & (@as(u32, 1) << proof.input) != 0;
        return if (proof.exclusive or proof.alignment != 0) proof else null;
    }

    /// Distinct inputs separate only in the same activation. Two shared
    /// inputs may overlap. A scoped borrow can point into a caller slot.
    pub fn separate(self: *const Function, a: ValueId, b: ValueId) bool {
        const x = self.insts.get(a);
        const y = self.insts.get(b);
        if (x.op != y.op) return false;
        if (x.op == .param) {
            if (x.aux == y.aux or x.aux >= MAX_PARAMS or y.aux >= MAX_PARAMS) return false;
            const pair = (@as(u32, 1) << @intCast(x.aux)) | (@as(u32, 1) << @intCast(y.aux));
            return self.param_noalias_mask & pair != 0;
        }
        if (x.op != .copy or x.aux != y.aux or x.aux == NONE) return false;
        const left = Borrow.decode(x) orelse return false;
        const right = Borrow.decode(y) orelse return false;
        return left.input != right.input and (left.exclusive or right.exclusive);
    }

    /// Whole-body rebuilds with the same ABI must transfer every input.
    pub fn inheritInputs(self: *Function, source: *const Function) void {
        assert(self.param_count == source.param_count);
        self.param_noalias_mask = source.param_noalias_mask;
        var words: [MAX_PARAMS]u32 = @splat(NONE);
        for (source.insts.items(.op), source.insts.items(.aux), source.insts.items(.rhs)) |op, index, rhs| {
            if (op == .param) words[index] = rhs;
        }
        for (self.insts.items(.op), self.insts.items(.aux), self.insts.items(.rhs)) |op, index, *rhs| {
            if (op == .param) rhs.* = words[index];
        }
    }

    // Bit i certifies that pointer parameter i is exclusive for the call.
    param_noalias_mask: u32 = 0,
    /// Applied after restoring the front-end product. Zero means no samples.
    profile_count: u64 = 0,
    /// True when `attrs.cold` was inferred from zero out-of-line profile samples rather than source `#[cold]`.
    profile_cold: bool = false,
    system_heap: SystemHeap = .unknown,
    name: []const u8,
    /// Set instead of instructions and blocks. Never inlined, folded or cached. Borrowed, like the name.
    machine: ?*const Machine = null,
    attrs: Attributes = .{},
    param_types: [MAX_PARAMS]IrType = @splat(.void),
    param_count: u8 = 0,
    ret_type: IrType = .u64,
    /// No direct call reaches a function whose convention is not the system's.
    convention: convention.Choice = .system,

    insts: std.MultiArrayList(Inst) = .{},
    blocks: ArrayListUnmanaged(BlockInfo) = .empty,
    block_preds: ArrayListUnmanaged(BlockId) = .empty,
    phi_incomings: ArrayListUnmanaged(PhiIncoming) = .empty,
    call_args: ArrayListUnmanaged(ValueId) = .empty,

    /// Keep all metadata while rebuilding the owned instruction columns.
    pub fn emptyBody(self: *const Function) Function {
        var out = self.*;
        out.insts = .{};
        out.blocks = .empty;
        out.block_preds = .empty;
        out.phi_incomings = .empty;
        out.call_args = .empty;
        return out;
    }

    /// `deinit` frees the copy's columns and side tables. The name stays the original's.
    pub fn clone(self: *const Function, allocator: Allocator) Allocator.Error!Function {
        var out = self.emptyBody();
        errdefer out.deinit(allocator);
        out.insts = try self.insts.clone(allocator);
        inline for (.{ "blocks", "block_preds", "phi_incomings", "call_args" }) |field| {
            try @field(out, field).appendSlice(allocator, @field(self, field).items);
        }
        return out;
    }

    pub fn deinit(self: *Function, allocator: Allocator) void {
        self.insts.deinit(allocator);
        self.blocks.deinit(allocator);
        self.block_preds.deinit(allocator);
        self.phi_incomings.deinit(allocator);
        self.call_args.deinit(allocator);
    }

    /// Nothing reaches it: it has a number and no code.
    pub fn absent(self: *const Function) bool {
        return self.insts.len == 0 and self.machine == null;
    }

    /// Whether a pass knows that control seldom comes here. Only cost may depend on it: a pass that builds the block
    /// again may forget it.
    pub fn isRare(self: *const Function, blk: BlockId) bool {
        return self.insts.items(.lhs)[self.blocks.items[blk].inst_start] == Inst.rarely;
    }

    pub fn terminator(self: *const Function, blk: BlockId) Inst {
        return self.insts.get(self.blocks.items[blk].inst_end - 1);
    }

    /// The value itself, behind any copies of it. What a copy says about it is lost.
    pub fn original(self: *const Function, value: ValueId) ValueId {
        var v = value;
        while (self.insts.items(.op)[v] == .copy) v = self.insts.items(.lhs)[v];
        return v;
    }

    /// Whether call `i` is a tail call: the `ret` right after it is marked and returns what it gives.
    pub fn tailCall(self: *const Function, i: usize) bool {
        if (i + 1 >= self.insts.len) return false;
        const next = self.insts.get(i + 1);
        if (next.op != .ret or next.rhs != TAIL) return false;
        return next.lhs == i or next.lhs == NONE and self.insts.items(.ty)[i] == .void;
    }

    /// The first instruction of a block that is no part of its entry: behind the phis and what a landing pad takes.
    pub fn bodyOf(self: *const Function, blk: BlockId) ValueId {
        const ops = self.insts.items(.op);
        var at = self.blocks.items[blk].inst_start + 1;
        while (ops[at] == .phi or ops[at] == .caught) at += 1;
        return at;
    }

    /// Where a slot for the whole function goes: behind the parameters. A variable that is read before it has a value
    /// is a constant in front of them.
    pub fn top(self: *const Function) ValueId {
        const ops = self.insts.items(.op);
        var at = self.bodyOf(0);
        while (ops[at] == .param or ops[at] == .const_u64) at += 1;
        return at;
    }

    /// Whether call `i` has a landing pad. The unwinder restores only callee-saved registers, so
    /// nothing else survives such a call, whatever its callee is known to preserve.
    pub fn unwinds(self: *const Function, i: usize) bool {
        const ops = self.insts.items(.op);
        return i + 1 < ops.len and ops[i + 1] == .unwind;
    }

    pub fn isColdBlock(self: *const Function, blk_id: BlockId, callees: CalleeFacts) bool {
        if (self.isRare(blk_id)) return true;
        const blk = self.blocks.items[blk_id];
        const ops = self.insts.items(.op);
        const auxs = self.insts.items(.aux);
        for (blk.inst_start..blk.inst_end) |i| {
            if (ops[i] == .syscall and auxs[i] == 1) return true;
            if (ops[i] == .call and auxs[i] < callees.len and callees[auxs[i]].cold) return true;
        }
        return false;
    }

    pub fn instCount(self: *const Function) usize {
        return self.insts.len;
    }

    pub fn predsOf(self: *const Function, blk: BlockId) []const BlockId {
        const info = self.blocks.items[blk];
        return self.block_preds.items[info.preds_start .. info.preds_start + info.preds_len];
    }

    pub inline fn operands(self: *const Function, i: usize) Operands {
        const inst = self.insts.get(i);
        var inputs = inst.directOperands();
        switch (inst.op.operands()) {
            .arguments, .indirect => inputs.side = self,
            .none => if (inst.op == .phi) {
                inputs.side = self;
            },
            .lhs, .pair, .triple => {},
        }
        return inputs;
    }

    // Both side tables use lhs for the first entry and rhs for the count.
    inline fn argumentSlice(self: *const Function, i: usize, entries: anytype) @TypeOf(entries) {
        const start = self.insts.items(.lhs)[i];
        const count = self.insts.items(.rhs)[i];
        return entries[start .. start + count];
    }

    pub fn phiArgsOf(self: *const Function, i: usize) []const PhiIncoming {
        return self.argumentSlice(i, self.phi_incomings.items);
    }

    pub fn callArgsOf(self: *const Function, i: usize) []const ValueId {
        return self.argumentSlice(i, self.call_args.items);
    }

    pub inline fn constValueAt(self: *const Function, inst_idx: usize) u64 {
        const lhss = self.insts.items(.lhs);
        const rhss = self.insts.items(.rhs);
        return (@as(u64, rhss[inst_idx]) << 32) | @as(u64, lhss[inst_idx]);
    }
};

pub const VtableEntry = struct { rodata_offset: u32, callee: FnId };

/// Whole-program virtual call world built from monomorphization, consumed by `ir/opt/devirt.zig`
/// and cleared once inlining finishes so library records and native packs stay program-independent.
pub const Devirt = struct {
    pub const OpenReason = enum(u8) {
        none,
        library,
        loaded_module,
        open_crate,
        dynamic_loader,
        linked_dylib,
        foreign_edge,
        no_principal,
        method_where_clause,
        unseen_target,
        track_caller,
        specialization,
        too_many_targets,
        absent,
        signature_mismatch,
    };

    pub const Target = struct {
        vtable_offset: u32,
        span_offset: u32,
        span_len: u32,
        callee: FnId,
        type_digest: u64,
        impl_crate: u32,
        crates_start: u32 = 0,
        crates_len: u32 = 0,
        refused: OpenReason = .none,
    };

    pub const Site = struct {
        slot: u32,
        slot_offset: u32,
        open: OpenReason = .none,
        closed: bool = false,
        targets_start: u32 = 0,
        targets_len: u32 = 0,
        concrete_count: u32 = 0,
        principal_digest: u64 = 0,
        digest: u64 = 0,
    };

    pub const Visibility = struct {
        crate_count: u32 = 0,
        crate_words: u32 = 0,
        sees_bits: []const u64 = &.{},
        fn_crate: []const u32 = &.{},
        fn_takes_world: []const bool = &.{},

        pub fn sees(self: Visibility, caller_crate: u32, target_crate: u32) bool {
            if (target_crate == NONE) return true;
            if (caller_crate >= self.crate_count or target_crate >= self.crate_count) return false;
            const row = @as(usize, caller_crate) * self.crate_words;
            return (self.sees_bits[row + (target_crate / 64)] & (@as(u64, 1) << @intCast(target_crate % 64))) != 0;
        }
    };

    world_digest: u64 = 0,
    program_open: OpenReason = .none,
    sites: []const Site = &.{},
    targets: []const Target = &.{},
    target_crates: []const u32 = &.{},
    visibility: Visibility = .{},

    pub fn deinit(self: *Devirt, a: Allocator) void {
        if (self.sites.len != 0) a.free(self.sites);
        if (self.targets.len != 0) a.free(self.targets);
        if (self.target_crates.len != 0) a.free(self.target_crates);
        if (self.visibility.sees_bits.len != 0) a.free(self.visibility.sees_bits);
        if (self.visibility.fn_crate.len != 0) a.free(self.visibility.fn_crate);
        if (self.visibility.fn_takes_world.len != 0) a.free(self.visibility.fn_takes_world);
        self.* = .{};
    }

    pub fn clone(self: Devirt, a: Allocator) Allocator.Error!Devirt {
        var out: Devirt = .{
            .world_digest = self.world_digest,
            .program_open = self.program_open,
            .visibility = .{
                .crate_count = self.visibility.crate_count,
                .crate_words = self.visibility.crate_words,
            },
        };
        errdefer out.deinit(a);
        if (self.sites.len != 0) out.sites = try a.dupe(Site, self.sites);
        if (self.targets.len != 0) out.targets = try a.dupe(Target, self.targets);
        if (self.target_crates.len != 0) out.target_crates = try a.dupe(u32, self.target_crates);
        if (self.visibility.sees_bits.len != 0) {
            out.visibility.sees_bits = try a.dupe(u64, self.visibility.sees_bits);
        }
        if (self.visibility.fn_crate.len != 0) {
            out.visibility.fn_crate = try a.dupe(u32, self.visibility.fn_crate);
        }
        if (self.visibility.fn_takes_world.len != 0) {
            out.visibility.fn_takes_world = try a.dupe(bool, self.visibility.fn_takes_world);
        }
        return out;
    }

    /// Returns whether `caller_crate` can see `target`'s impl crate and all nominal type crates.
    pub fn targetVisible(self: *const Devirt, caller_crate: u32, target: Target) bool {
        if (self.visibility.crate_count == 0 or caller_crate == NONE) return true;
        if (!self.visibility.sees(caller_crate, target.impl_crate)) return false;
        const extra = self.target_crates[target.crates_start..][0..target.crates_len];
        for (extra) |c| {
            if (!self.visibility.sees(caller_crate, c)) return false;
        }
        return true;
    }

    /// Rejects two worlds that claim the same `world_digest` while carrying different site rows.
    pub fn checkConsistent(a: *const Devirt, b: *const Devirt) error{ConflictingDevirtWorld}!void {
        if (a.world_digest == 0 or a.world_digest != b.world_digest) return;
        if (a.sites.len != b.sites.len) return error.ConflictingDevirtWorld;
        for (a.sites, b.sites) |sa, sb| {
            if (sa.digest != sb.digest or sa.principal_digest != sb.principal_digest) {
                return error.ConflictingDevirtWorld;
            }
        }
    }

    /// Removes per-site `load32.aux` tags once devirtualization rounds have finished.
    pub fn clearTags(module: *Module) void {
        if (module.devirt.sites.len == 0) return;
        for (module.functions.items) |*f| {
            if (f.absent()) continue;
            for (f.insts.items(.op), f.insts.items(.aux)) |op, *aux| {
                if (op == .load32 and aux.* != NONE) aux.* = NONE;
            }
        }
    }

    /// Removes per-site `load32.aux` tags without mutating functions whose instruction columns
    /// are still shared with `borrowed_from` (or clones any tagged function when `borrowed_from == null`).
    pub fn clearTagsCow(
        allocator: Allocator,
        module: *Module,
        borrowed_from: ?*const Module,
    ) Allocator.Error!void {
        if (module.devirt.sites.len == 0) return;
        for (module.functions.items, 0..) |*f, idx| {
            if (f.absent()) continue;
            var has_tag = false;
            for (f.insts.items(.op), f.insts.items(.aux)) |op, aux| {
                if (op == .load32 and aux != NONE) {
                    has_tag = true;
                    break;
                }
            }
            if (!has_tag) continue;
            const shared = if (borrowed_from) |src|
                idx < src.functions.items.len and
                    f.insts.items(.aux).ptr == src.functions.items[idx].insts.items(.aux).ptr
            else
                true;
            if (shared) f.* = try f.clone(allocator);
            for (f.insts.items(.op), f.insts.items(.aux)) |op, *aux| {
                if (op == .load32 and aux.* != NONE) aux.* = NONE;
            }
        }
    }
};

/// An external symbol is spelled `library!name`, or `name` for the platform's own libraries.
/// A name that has a `!` itself is spelled `!name`.
/// A leading `\x01` marks a verbatim linker symbol name (suppressing target prefixing such as Mach-O's `_`).
/// `?` at the end marks one that may be absent: its address is then zero.
/// All three are part of the spelling so that interning, cache keys and images cannot lose them.
pub const Import = struct {
    /// Reserved import source. A source library name cannot contain a slash.
    pub const host_path = "/@host";

    pub fn fromHost(i: Import) bool {
        return mem.eql(u8, i.library orelse return false, host_path);
    }

    library: ?[]const u8 = null,
    name: []const u8,
    weak: bool = false,

    /// The verbatim linker symbol name after a leading `\x01` prefix, or null for a normal C name.
    pub fn literal(i: Import) ?[]const u8 {
        return mem.cutPrefix(u8, i.name, "\x01");
    }

    /// The linker symbol name on targets without a leading C underscore prefix (ELF, PE/COFF, Wasm).
    pub fn symbol(i: Import) []const u8 {
        return i.literal() orelse i.name;
    }

    pub fn parse(raw: []const u8) error{InvalidSymbol}!Import {
        const text = mem.cutSuffix(u8, raw, "?") orelse raw;
        if (text.len == 0 or mem.findScalar(u8, text, 0) != null) return error.InvalidSymbol;
        const weak = text.len != raw.len;
        const library: ?[]const u8, const name: []const u8 = if (mem.findScalar(u8, text, '!')) |at| blk: {
            if (at + 1 == text.len) return error.InvalidSymbol;
            break :blk .{ if (at == 0) null else text[0..at], text[at + 1 ..] };
        } else .{ null, text };
        const body = mem.cutPrefix(u8, name, "\x01") orelse name;
        if (body.len == 0) return error.InvalidSymbol;
        for (body) |b| if (b < 0x20 or b == 0x7f) return error.InvalidSymbol;
        return .{ .library = library, .name = name, .weak = weak };
    }

    /// A bare name stands for a library that nobody found. Code can call it, and no image can load it.
    pub fn found(i: Import) bool {
        const path = i.library orelse return true;
        // Windows looks for a file by its name alone.
        if (mem.findScalar(u8, path, '/') != null or
            std.ascii.endsWithIgnoreCase(path, ".dll") or
            std.ascii.endsWithIgnoreCase(path, ".drv"))
        {
            return true;
        }
        // So does Linux, where only these have the same name everywhere.
        return @import("../../fast/system_libraries.zig").ofFile(path) != null;
    }
};

/// An address this many bytes after an import. No loader's record of one holds more than an `i32`.
pub const ImportAddress = struct {
    /// Indexes `Module.extern_syms`.
    sym: u32,
    distance: i32 = 0,
};

/// An eight-byte slot in `globals` that holds the address of module data, of a function or of an import.
/// Only writable memory can hold one: the loader fills it before the entry runs.
pub const DataPointer = struct {
    at: u32,
    target: union(enum) {
        rodata: u32,
        global: u32,
        function: FnId,
        external: ImportAddress,
    },
    /// The vtables that code can read through this address. Pruning keeps their functions.
    tables: struct { offset: u32 = 0, len: u32 = 0 } = .{},
    /// Where what the address belongs to starts. The address can also point behind its end, where the next object
    /// starts. Without this it may mean either.
    object: u32 = NONE,
    /// How many bytes there are from the target on, or 0 if nobody said.
    len: u32 = 0,
};

const Fixed = struct { at: u32, len: u32 };

/// Bytes of the image that the program cannot change, but for the addresses at `pointers`, which count from `at`.
pub const Constant = struct { bytes: []const u8 = "", pointers: []const DataPointer = &.{}, at: u32 = 0 };

/// Where an import lies after all: this program defines it, in the code of a function or in the globals. Code and
/// data name it as an import, and the code generator makes each such reference a direct one.
pub const Definition = struct {
    /// Indexes `Module.extern_syms`.
    sym: u32,
    at: union(enum) { code: struct { function: FnId, offset: u32 }, global: u32 },
};

/// A section of the image that the program names: a range of `globals`, or of `rodata` without `global`.
/// Those of each kind do not overlap and go up. Whoever holds a list owns its names.
pub const Section = struct {
    /// Mach-O alone has segments.
    segment: []const u8 = "",
    name: []const u8,
    kind: Kind = .regular,
    global: bool,
    at: u32,
    len: u32,
    alignment: u32,

    pub fn dupe(list: []const Section, a: Allocator) error{OutOfMemory}![]const Section {
        const out = try a.alloc(Section, list.len);
        var n: usize = 0;
        errdefer {
            for (out[0..n]) |s| s.deinit(a);
            a.free(out);
        }
        for (out, list) |*to, from| {
            to.* = try from.owned(a);
            n += 1;
        }
        return out;
    }

    pub fn owned(s: Section, a: Allocator) error{OutOfMemory}!Section {
        var out = s;
        out.segment = try a.dupe(u8, s.segment);
        errdefer a.free(out.segment);
        out.name = try a.dupe(u8, s.name);
        return out;
    }

    pub fn deinit(s: Section, a: Allocator) void {
        a.free(s.segment);
        a.free(s.name);
    }

    pub fn free(list: []const Section, a: Allocator) void {
        for (list) |s| s.deinit(a);
        a.free(list);
    }

    /// Apple's runtime for Objective-C fills these when it loads a file. Code in memory has no such loader.
    pub fn needLoader(list: []const Section) bool {
        for (list) |s| if (s.len != 0 and mem.startsWith(u8, s.name, "__objc_")) return true;
        return false;
    }

    /// Mach-O's numbers.
    pub const Kind = enum(u8) {
        regular = 0,
        cstring_literals = 2,
        @"4byte_literals" = 3,
        @"8byte_literals" = 4,
        literal_pointers = 5,
        mod_term_funcs = 10,
        @"16byte_literals" = 14,
        coalesced = 11,
    };
};

/// What each thread's copy of a thread-local starts as.
pub const ThreadImage = struct {
    bytes: []const u8,
    alignment: u32,
    /// `addDataPointer` adds addresses later, so the bytes alone do not say that it starts as zeros.
    linked: bool = false,
};

/// Every thread has one block with its copy of each thread-local. It starts as the last bytes of
/// `Module.globals`, from `at`, with zeros after them up to `size`.
pub const Threads = struct {
    /// Where in the block each one lies, by its number in `thread_addr`.
    offsets: []const u32 = &.{},
    shapes: []const Shape = &.{},
    at: u32 = 0,
    size: u32 = 0,
    alignment: u32 = 8,

    pub const Shape = struct { len: u32, alignment: u32 };

    /// What an image needs, which is all but the shapes.
    pub fn dupe(t: Threads, a: Allocator) !Threads {
        var own = t;
        own.offsets = try a.dupe(u32, t.offsets);
        own.shapes = &.{};
        return own;
    }

    /// How many bytes at `at`, the end of the globals, each block starts with. Checks what an image writer relies on.
    pub fn template(t: Threads, globals_len: usize) error{InvalidThreadLocal}!u32 {
        if (t.at > globals_len or globals_len - t.at > t.size) return error.InvalidThreadLocal;
        const len: u32 = @intCast(globals_len - t.at);
        if (len % 8 != 0 or
            t.size % 8 != 0 or
            !Module.validGlobalAlignment(t.alignment) or
            t.alignment < 8 or
            t.at % t.alignment != 0)
        {
            return error.InvalidThreadLocal;
        }
        return len;
    }

    pub fn offset(t: Threads, number: u32) error{InvalidThreadLocal}!u32 {
        return if (number < t.offsets.len) t.offsets[number] else error.InvalidThreadLocal;
    }
};

/// Indexed by direct call target. Missing entries give no guarantees.
pub const CalleeFacts = []const Attributes;

pub const Module = struct {
    traces: ?[]@import("../explain.zig").Trace = null,
    threads: Threads = .{},
    functions: ArrayListUnmanaged(Function) = .empty,
    /// Set if a panic unwinds: the function that the system's unwinder asks what a frame with landing pads
    /// does. Every frame then has an entry in the image's unwind tables.
    personality: ?FnId = null,
    /// Bytes of an address in memory. A register holds a shorter one without a sign.
    word: u8 = 8,
    vtable_entries: ArrayListUnmanaged(VtableEntry) = .empty,
    devirt: Devirt = .{},
    rodata: ArrayListUnmanaged(u8) = .empty,
    rodata_alignment: u32 = 1,
    globals: ArrayListUnmanaged(u8) = .empty,
    globals_alignment: u32 = 1,
    data_pointers: ArrayListUnmanaged(DataPointer) = .empty,
    fixed: ArrayListUnmanaged(Fixed) = .empty,
    sections: ArrayListUnmanaged(Section) = .empty,
    extern_syms: ArrayListUnmanaged([]u8) = .empty,
    extern_sym_map: std.StringHashMapUnmanaged(u32) = .empty,
    /// At most one for an import.
    definitions: ArrayListUnmanaged(Definition) = .empty,
    /// What the outside calls. The optimizer drops what these do not reach. Null where someone asks for functions by
    /// number later.
    entries: ?[]const FnId = null,
    /// The functions that the host of a library calls, for a target where the image has their names.
    exports: []const Export = &.{},
    /// What `rodata` and `globals` consist of, for `ir/opt/reach.zig`. Thread-locals are not here.
    pieces: ArrayListUnmanaged(Piece) = .empty,

    pub const Export = struct {
        name: []const u8,
        function: FnId,
        /// What the host sees. In the function every whole number is a word.
        params: []const IrType,
        result: IrType,
    };

    pub const Piece = struct {
        at: u32,
        len: u32,
        alignment: u32,
        global: bool,
        /// It stays, although nothing may name it: `#[used]`.
        kept: bool = false,
        /// Some code may write to it.
        writable: bool = false,
    };

    pub fn deinit(self: *Module, allocator: Allocator) void {
        for (self.functions.items) |*f| {
            f.deinit(allocator);
        }
        self.functions.deinit(allocator);
        self.rodata.deinit(allocator);
        self.globals.deinit(allocator);
        allocator.free(self.threads.offsets);
        allocator.free(self.threads.shapes);
        self.pieces.deinit(allocator);
        self.data_pointers.deinit(allocator);
        self.fixed.deinit(allocator);
        for (self.sections.items) |s| s.deinit(allocator);
        self.sections.deinit(allocator);
        self.vtable_entries.deinit(allocator);
        self.devirt.deinit(allocator);
        self.extern_sym_map.deinit(allocator);
        for (self.extern_syms.items) |name| allocator.free(name);
        self.extern_syms.deinit(allocator);
        self.definitions.deinit(allocator);
    }

    pub fn internExternSym(self: *Module, allocator: Allocator, name: []const u8) !u32 {
        if (self.extern_sym_map.get(name)) |id| return id;
        const id: u32 = @intCast(self.extern_syms.items.len);
        try self.extern_syms.ensureUnusedCapacity(allocator, 1);
        const owned = try allocator.dupe(u8, name);
        errdefer allocator.free(owned);
        try self.extern_sym_map.put(allocator, owned, id);
        self.extern_syms.appendAssumeCapacity(owned);
        return id;
    }

    // The runtime addresses its own state by fixed offsets, even in functions
    // compiled after the first user static has escaped.
    pub const runtime_globals_size = 1032;
    pub const max_global_alignment = 4096;

    pub fn validGlobalAlignment(alignment: u32) bool {
        return alignment != 0 and alignment <= max_global_alignment and std.math.isPowerOfTwo(alignment);
    }

    pub fn addGlobal(self: *Module, allocator: Allocator, bytes: []const u8, alignment: u32) !u32 {
        if (!validGlobalAlignment(alignment)) return error.InvalidGlobalAlignment;
        const old = self.globals.items.len;
        const start = mem.alignForward(u64, @max(runtime_globals_size, old), alignment);
        if (start >= NONE or bytes.len > NONE - start) return error.GlobalsTooLarge;
        const offset: u32 = @intCast(start);
        try self.globals.resize(allocator, offset + bytes.len);
        @memset(self.globals.items[old..offset], 0);
        @memcpy(self.globals.items[offset..], bytes);
        self.globals_alignment = @max(alignment, self.globals_alignment);
        return offset;
    }

    /// What comes to lie in `globals` next gets pages that nothing else is on, as each of the program's own segments
    /// needs, and __DATA after them.
    pub fn startSegment(self: *Module, allocator: Allocator) !void {
        const page = 16384;
        const to = mem.alignForward(usize, @max(runtime_globals_size, self.globals.items.len), page);
        if (to > NONE) return error.GlobalsTooLarge;
        try self.globals.appendNTimes(allocator, 0, to - self.globals.items.len);
    }

    /// Makes room for a section, all zeros, and returns where. Nothing else comes to lie in it.
    pub fn reserveSection(self: *Module, allocator: Allocator, wanted: Section) !u32 {
        var made = wanted;
        const list = if (wanted.global) &self.globals else &self.rodata;
        made.at = if (wanted.global)
            try self.addGlobal(allocator, &.{}, wanted.alignment)
        else
            try self.addAlignedRodata(allocator, &.{}, wanted.alignment);
        if (wanted.len > NONE - made.at) return error.GlobalsTooLarge;
        try list.appendNTimes(allocator, 0, wanted.len);
        try self.sections.ensureUnusedCapacity(allocator, 1);
        self.sections.appendAssumeCapacity(try made.owned(allocator));
        return made.at;
    }

    /// Lay out all thread-locals, once and after every other global: the block's bytes have to end `globals`.
    /// The ones that start as zeros come last and take no bytes.
    pub fn placeThreads(self: *Module, allocator: Allocator, images: []const ThreadImage) !void {
        if (self.threads.offsets.len != 0) return error.DuplicateThreadLocals;
        if (images.len == 0) return;
        const offsets = try allocator.alloc(u32, images.len);
        errdefer allocator.free(offsets);
        const shapes = try allocator.alloc(Threads.Shape, images.len);
        errdefer allocator.free(shapes);
        for (images, shapes) |image, *to| {
            to.* = .{
                .len = std.math.cast(u32, image.bytes.len) orelse return error.GlobalsTooLarge,
                .alignment = image.alignment,
            };
        }
        var out: Threads = .{ .offsets = offsets, .shapes = shapes };
        var bytes: std.ArrayList(u8) = .empty;
        defer bytes.deinit(allocator);
        var size: u64 = 0;
        for ([_]bool{ false, true }) |zero| {
            for (images, offsets) |image, *offset| {
                if (zero != (!image.linked and mem.allEqual(u8, image.bytes, 0))) continue;
                if (!validGlobalAlignment(image.alignment)) return error.InvalidGlobalAlignment;
                out.alignment = @max(out.alignment, image.alignment);
                const start = mem.alignForward(u64, size, image.alignment);
                size = start + image.bytes.len;
                if (size > NONE - 8) return error.GlobalsTooLarge;
                offset.* = @intCast(start);
                if (zero) continue;
                try bytes.appendNTimes(allocator, 0, @intCast(start - bytes.items.len));
                try bytes.appendSlice(allocator, image.bytes);
            }
            // Whole words, so that a first use can copy the bytes eight at a time.
            size = mem.alignForward(u64, size, 8);
            if (!zero) try bytes.appendNTimes(allocator, 0, @intCast(size - bytes.items.len));
        }
        out.size = @intCast(size);
        out.at = try self.addGlobal(allocator, bytes.items, out.alignment);
        self.threads = out;
    }

    /// Slots of one global are added in ascending order, and a later global lies
    /// higher, so the list stays sorted for the image's chains.
    pub fn addDataPointer(self: *Module, allocator: Allocator, pointer: DataPointer) !void {
        const list = self.data_pointers.items;
        if (pointer.at % self.word != 0 or
            @as(u64, pointer.at) + self.word > self.globals.items.len or
            self.globals_alignment < self.word)
        {
            return error.InvalidDataPointer;
        }
        if (list.len != 0 and list[list.len - 1].at >= pointer.at) return error.InvalidDataPointer;
        switch (pointer.target) {
            .rodata => |offset| if (offset > self.rodata.items.len) return error.InvalidDataPointer,
            .global => |offset| if (offset > self.globals.items.len) return error.InvalidDataPointer,
            // Data comes before the functions it names. `validateModule` checks them.
            .function => |id| if (id == NONE) return error.InvalidDataPointer,
            .external => |to| if (to.sym >= self.extern_syms.items.len) return error.InvalidDataPointer,
        }
        try self.data_pointers.append(allocator, pointer);
    }

    /// `list` goes up too, and shares no slot with those that are there.
    pub fn mergeDataPointers(self: *Module, allocator: Allocator, list: []const DataPointer) !void {
        if (list.len == 0) return;
        const own = self.data_pointers;
        self.data_pointers = try .initCapacity(allocator, own.items.len + list.len);
        defer @constCast(&own).deinit(allocator);
        var i: usize = 0;
        for (list) |pointer| {
            while (i < own.items.len and own.items[i].at < pointer.at) : (i += 1) {
                self.data_pointers.appendAssumeCapacity(own.items[i]);
            }
            try self.addDataPointer(allocator, pointer);
        }
        if (i < own.items.len and own.items[i].at == list[list.len - 1].at) return error.InvalidDataPointer;
        self.data_pointers.appendSliceAssumeCapacity(own.items[i..]);
    }

    pub fn addRodata(self: *Module, allocator: Allocator, bytes: []const u8) !u32 {
        return self.addAlignedRodata(allocator, bytes, if (bytes.len >= 4) 8 else 1);
    }

    pub fn addAlignedRodata(self: *Module, allocator: Allocator, bytes: []const u8, alignment: u32) !u32 {
        self.rodata_alignment = @max(self.rodata_alignment, alignment);
        if (alignment > 1) {
            const aligned = mem.alignForward(usize, self.rodata.items.len, alignment);
            const old_len = self.rodata.items.len;
            if (aligned > old_len) {
                try self.rodata.resize(allocator, aligned);
                @memset(self.rodata.items[old_len..], 0);
            }
        }
        const offset: u32 = @intCast(self.rodata.items.len);
        try self.rodata.appendSlice(allocator, bytes);
        return offset;
    }

    /// Nothing writes to these bytes of `globals` once the loader has filled in the addresses. The offsets go up.
    pub fn fix(self: *Module, allocator: Allocator, offset: u32, len: u32) !void {
        const list = self.fixed.items;
        assert(list.len == 0 or list[list.len - 1].at + list[list.len - 1].len <= offset);
        assert(@as(u64, offset) + len <= self.globals.items.len);
        try self.fixed.append(allocator, .{ .at = offset, .len = len });
    }

    /// What the program finds at the address that `x` makes, as far as that is short and known before it runs.
    pub fn constant(self: *const Module, x: Inst) Constant {
        return switch (x.op) {
            .str_ptr => .{ .bytes = self.readOnly(x.lhs, x.rhs) },
            .global_addr => self.global(x.lhs),
            else => .{},
        };
    }

    const most_constant = 64;

    /// Up to where the linker still fills in the entry of a vtable.
    fn readOnly(self: *const Module, offset: u32, len: u32) []const u8 {
        const all = self.rodata.items;
        if (offset > all.len) return "";
        const bytes = all[offset..][0..@min(len, most_constant, all.len - offset)];
        const entries = self.vtable_entries.items;
        const next = sort.partitionPoint(VtableEntry, entries, offset, struct {
            fn before(at: u32, e: VtableEntry) bool {
                return e.rodata_offset + 4 <= at;
            }
        }.before);
        if (next == entries.len) return bytes;
        return bytes[0..@min(bytes.len, entries[next].rodata_offset -| offset)];
    }

    fn global(self: *const Module, offset: u32) Constant {
        const n = sort.partitionPoint(Fixed, self.fixed.items, offset, struct {
            fn before(at: u32, p: Fixed) bool {
                return p.at + p.len <= at;
            }
        }.before);
        if (n == self.fixed.items.len) return .{};
        const part = self.fixed.items[n];
        if (part.at > offset) return .{};
        const len = @min(part.at + part.len - offset, most_constant);
        const list = self.data_pointers.items;
        const before = struct {
            fn before(at: u32, p: DataPointer) bool {
                return p.at + 8 <= at;
            }
        }.before;
        const first = sort.partitionPoint(DataPointer, list, offset, before);
        const last = sort.partitionPoint(DataPointer, list, offset + len + 7, before);
        return .{ .bytes = self.globals.items[offset..][0..len], .pointers = list[first..last], .at = offset };
    }

    /// The bytes of `header`, then the entries. Returns where they start: on eight bytes with a header.
    pub fn addVtable(self: *Module, allocator: Allocator, header: []const u8, callees: []const FnId) !u32 {
        const alignment: u32 = if (header.len == 0) 4 else 8;
        const at = mem.alignForward(usize, self.rodata.items.len, alignment);
        const start = mem.alignForward(usize, at + header.len, 4);
        if (start > NONE or callees.len > (NONE - start) / 4) return error.RodataTooLarge;
        const end = start + callees.len * 4;
        try self.vtable_entries.ensureUnusedCapacity(allocator, callees.len);
        const old_len = self.rodata.items.len;
        try self.rodata.resize(allocator, end);
        @memset(self.rodata.items[old_len..], 0);
        @memcpy(self.rodata.items[at..][0..header.len], header);
        self.rodata_alignment = @max(self.rodata_alignment, alignment);
        for (callees, 0..) |callee, i| {
            self.vtable_entries.appendAssumeCapacity(.{
                .rodata_offset = @intCast(start + i * 4),
                .callee = callee,
            });
        }
        return @intCast(at);
    }

    pub fn addFunction(self: *Module, allocator: Allocator, func: Function) !FnId {
        const id: FnId = @intCast(self.functions.items.len);
        try self.functions.append(allocator, func);
        return id;
    }
};

/// GPU archive profiles depend on the entire SSA implementation.
pub const source_bytes = @embedFile("mod.zig") ++
    @embedFile("ops.zig") ++
    @embedFile("builder.zig") ++
    @embedFile("graph.zig");

/// A piece of the module's data that belongs together. Whoever has an address in it can read all of it.
pub fn DataSpan(comptime Label: type, comptime empty: Label) type {
    return struct {
        const Span = @This();
        at: u32,
        len: u32,
        global: bool,
        kind: Kind,
        /// The static that it is.
        def: Label = empty,
        alignment: u32 = 1,
        thread_writable: bool = false,

        pub const Kind = enum {
            data,
            /// The program can write to it, so tests can see each other through it: see `footprint.Test`.
            shared,
            /// Each thread has its own, and so each test.
            thread,
            /// What `Location::caller` gives. Every line above moves it.
            location,
        };

        pub fn less(_: void, x: Span, y: Span) bool {
            if (x.global != y.global) return y.global;
            if (x.at != y.at) return x.at < y.at;
            // The one that says the most is the last, which `Graph.span` finds.
            if (x.len != y.len) return x.len < y.len;
            return @backingInt(rank(x.kind)) < @backingInt(rank(y.kind));
        }

        fn rank(k: Kind) enum(u2) { location, data, thread, shared } {
            return switch (k) {
                .location => .location,
                .data => .data,
                .thread => .thread,
                .shared => .shared,
            };
        }
    };
}
