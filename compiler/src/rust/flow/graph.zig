//! Control-flow graph of one body: rustc's MIR in columns. Generic; `mono/`
//! substitutes. Built from `body/`, then read by the borrow checker, drop
//! elaboration, the coroutine transform, constant evaluation and codegen.
const std = @import("std");
const ids = @import("../ids.zig");
const ty = @import("../types/ty.zig");
const Origin = @import("../body/hir.zig").Origin;
const Def = ids.Def;

/// 0 is the return place, then the arguments, then everything else.
pub const Local = enum(u32) { ret = 0, _ };
pub const Block = enum(u32) { entry = 0, _ };
/// A borrow or annotation region of this body. Only the borrow checker reads it.
pub const Region = enum(u32) { erased = 0, _ };

pub const Range = struct { start: u32 = 0, len: u32 = 0 };

pub const Place = struct {
    local: Local,
    /// In `Body.projections`.
    path: Range = .{},

    pub fn of(local: Local) Place {
        return .{ .local = local };
    }
};
pub const Projection = union(enum) {
    deref,
    /// Fields of tuples, closures and the variant chosen by a `downcast` before it.
    field: struct { index: u32, ty: ty.Ty },
    index: Local,
    constant_index: struct { offset: u32, min_len: u32, from_end: bool },
    subslice: struct { from: u32, to: u32, from_end: bool },
    downcast: u32,
};

pub const Operand = union(enum) {
    copy: Place,
    move: Place,
    constant: Constant,

    /// The same operand at the place that `m.place` gives for its own.
    pub fn at(op: Operand, m: anytype) !Operand {
        return switch (op) {
            .copy => |p| .{ .copy = try m.place(p) },
            .move => |p| .{ .move = try m.place(p) },
            .constant => op,
        };
    }
};

pub fn integerTerm(ts: ty.Types, t: ty.Ty, bits: u128) !ty.Const {
    return ts.make(.{ .ct_int = .{
        .ty = t,
        .w0 = @truncate(bits),
        .w1 = @truncate(bits >> 32),
        .w2 = @truncate(bits >> 64),
        .w3 = @truncate(bits >> 96),
    } });
}

pub const Constant = struct {
    ty: ty.Ty,
    value: union(enum) {
        /// Functions, unit structs, `()`.
        zero_sized,
        term: ty.Const,
        /// Address of a static.
        static: Def,
        /// A `const` item, const block or associated const, evaluated on demand.
        item: struct { def: Def, args: ty.List, promoted: ?u32 = null },
        bytes: struct { text: ids.Symbol, kind: enum { str, byte_str, c_str } },
        /// The function that a block of `Body.asms` makes. Only ever called.
        assembly: u32,
    },
    written: WrittenRange = .{},
};
/// Lifetimes that the source gives to the item of a path. Types erase them. Only the borrow check reads this.
pub const Written = struct {
    ty: ty.Term,
    /// `ty` has the first arguments of the item, or is the type before the member of an inherent impl or before a
    /// constructor. Or it has the inputs of a closure and its result.
    is: enum { args, owner, signature },
};
/// The source gives `place` the type `ty`.
pub const Claim = struct { place: Place, ty: ty.Ty, origin: Origin };
pub const WrittenRange = struct { start: u32 = 0, len: u32 = 0 };

pub const BorrowKind = enum { shared, fake, mutable, two_phase, unique_capture };
pub const BinaryOp = enum {
    add,
    sub,
    mul,
    div,
    rem,
    bit_xor,
    bit_and,
    bit_or,
    shl,
    shr,
    eq,
    lt,
    le,
    ne,
    ge,
    gt,
    cmp,
    offset,
};
pub const CastKind = enum {
    int_to_int,
    float_to_int,
    int_to_float,
    float_to_float,
    ptr_to_ptr,
    fn_ptr_to_ptr,
    expose_address,
    with_exposed_provenance,
    reify_fn,
    unsafe_fn,
    closure_fn,
    unsize,
    transmute,
    dyn_star,
    /// From a borrow of a value to a borrow of one of its members, whichever the loop is at. The generic function is
    /// checked with it, and an instance has the field itself.
    member,
};
pub const Aggregate = union(enum) {
    array: ty.Ty,
    tuple,
    adt: struct { def: Def, variant: u32, args: ty.List, active_field: ?u32 = null, written: WrittenRange = .{} },
    closure: struct { def: Def, args: ty.List, written: WrittenRange = .{} },
    coroutine: struct { def: Def, args: ty.List },
    /// Data pointer and metadata.
    raw_ptr: struct { pointee: ty.Ty, mutability: ty.Mutability },
};

pub const Rvalue = union(enum) {
    use: Operand,
    repeat: struct { value: Operand, len: ty.Const },
    ref: struct { region: Region, kind: BorrowKind, place: Place },
    raw_ref: struct { mutability: ty.Mutability, place: Place },
    thread_local: Def,
    /// `coerced`: lifetimes stay, which an `as` from one raw pointer to another lets go.
    cast: struct { kind: CastKind, value: Operand, ty: ty.Ty, coerced: bool = false },
    /// Wraps. Shifts mask. Division and remainder were checked before.
    binary: struct { op: BinaryOp, lhs: Operand, rhs: Operand },
    /// `(result, overflowed)` for add, sub, mul, shl and shr.
    checked: struct { op: BinaryOp, lhs: Operand, rhs: Operand },
    /// Overflow is undefined.
    unchecked: struct { op: BinaryOp, lhs: Operand, rhs: Operand },
    unary: struct { op: enum { not, neg, ptr_metadata }, value: Operand },
    /// The value the program declares for the active variant, not its index.
    discriminant: Place,
    /// Operands are in `Body.operands`.
    aggregate: struct { kind: Aggregate, fields: Range },
    size_of: ty.Ty,
    align_of: ty.Ty,
    /// Whether undefined-behaviour checks, contract checks or overflow checks are on.
    runtime_check: enum { ub, contracts, overflow },
};

pub const Statement = union(enum) {
    assign: struct { place: Place, value: Rvalue },
    set_discriminant: struct { place: Place, variant: u32 },
    storage_live: Local,
    storage_dead: Local,
    assume: Operand,
    copy_nonoverlapping: struct { from: Operand, to: Operand, count: Operand },
    /// The rest exist for the borrow checker and vanish after it.
    /// `measured` stands for the slice whose length the next statement takes from beside its pointer.
    /// A loan of an element leaves the length alone.
    fake_read: struct { cause: enum { match_guard, measured, guard_binding, let, index, destructure }, place: Place },
    /// The place has a type that the source wrote, or the type of another value, which is not read.
    ascribe: struct {
        place: Place,
        to: union(enum) { annotation: u32, value: Operand },
        variance: enum { invariant, covariant, contravariant },
    },
    /// Uses what the place holds, without reading it.
    mention: Place,
};

pub const Unwind = union(enum) { resume_, unreachable_, terminate, cleanup: Block };

/// The binding that ends a linear value where its scope does. Only in `built`.
pub const Teardown = union(enum) {
    ambiguous,
    rejected: u32,
    choices: Range,
    /// `callee(move place, context)`, borrowing `context` when `by` says how.
    call: EndCall,
};
pub const EndCall = struct { callee: ty.Ty, context: Place, by: ?BorrowKind, ty: ty.Ty };

pub const Terminator = union(enum) {
    goto: Block,
    /// Targets are in `Body.targets`; `otherwise` takes every other value.
    /// `variants` targets are variant indices: flow does not evaluate declared values. `value`
    /// is then a discriminant read in this block, and lowering compares with the declared values.
    switch_int: struct {
        value: Operand,
        ty: ty.Ty,
        targets: Range,
        otherwise: ?Block,
        names: enum { values, variants } = .values,
    },
    return_,
    unwind_resume,
    unwind_terminate,
    unreachable_,
    /// The end of the path on which a suspended coroutine is dropped: it returns nothing.
    canceled,
    /// `shell`: a box whose contents are gone.
    drop: struct { place: Place, target: Block, unwind: Unwind, with: ?Teardown = null, shell: bool = false },
    /// Arguments are in `Body.operands`.
    call: struct { callee: Operand, args: Range, dest: Place, target: ?Block, unwind: Unwind },
    tail_call: struct { callee: Operand, args: Range },
    assert: struct { cond: Operand, expected: bool, message: Assert, target: Block, unwind: Unwind },
    yield: struct { value: Operand, resume_at: Block, resume_arg: Place, on_drop: ?Block },
    /// For the borrow checker only.
    false_edge: struct { real: Block, imaginary: Block },
    false_unwind: struct { real: Block, unwind: Unwind },

    pub const Assert = union(enum) {
        bounds: struct {
            len: Operand,
            index: Operand,
            site: enum { subscript, input, obligation } = .subscript,
        },
        overflow: BinaryOp,
        overflow_neg,
        div_by_zero,
        rem_by_zero,
        misaligned: struct { required: Operand, found: Operand },
        null_pointer,
        invalid_enum: Operand,
        /// A coroutine that cannot go on. A `gen` that returned is not one: it answers `None` again.
        resumed: enum { task_returned, task_panicked, gen_panicked },
    };
};

pub const Target = struct { value: u128, block: Block };
/// A block of inline assembly, called through `Constant.value.assembly`.
pub const Asm = struct {
    template: []const written.Part,
    options: written.Options,
    clobber_abis: []const ids.Symbol,
    operands: []const Asm.Operand,

    const written = @import("../names/builtin/asm.zig");

    /// Its author says that the outputs come from the inputs alone, as the row of a C function is its author's word.
    pub fn declaredPure(x: *const Asm) bool {
        return x.options.pure and x.options.nomem and !x.options.may_unwind;
    }

    pub const Operand = union(enum) {
        /// `input` counts the arguments, `output` the fields of the result. An output may be thrown away.
        reg: struct { reg: written.Reg, written: bool, late: bool, input: ?u32, output: ?u32 },
        const_: union(enum) { item: struct { def: Def, args: ty.List }, term: ty.Term },
        /// A function or a static.
        sym: Def,
        /// Counts the labels.
        label: u32,
    };
};
pub const LocalInfo = struct {
    ty: ty.Ty,
    mutable: bool,
    name: ids.Symbol = .empty,
    origin: Origin,
    given: bool = false,
    /// Bound by `with`: from here calls take their `using` arguments. All of one `with` have the same number, from 1.
    with: u32 = 0,
    head: enum { ordinary, ends, required } = .ordinary,
};
pub const BlockInfo = struct {
    statements: Range,
    terminator: Terminator,
    origin: Origin,
    /// Runs while unwinding.
    cleanup: bool = false,
    /// The crate whose source `origin` is in, null for that of the body. Only an instance has blocks of other
    /// functions in it: see `mono/walk.zig`.
    crate: ?u16 = null,
};

pub const Phase = enum {
    /// As built: false edges, fake reads and unconditional drops.
    built,
    /// Borrows are checked and drops elaborated: a drop runs exactly when it is reached.
    checked,
    /// Coroutines are state machines. Codegen reads only this.
    lowered,
};

/// What a coroutine is while nobody runs it. See `drops/coroutine.zig`.
pub const Frame = struct {
    /// The state, what the coroutine captured, then each local that a suspension keeps. Only the
    /// state always holds a value.
    fields: ty.List,
    states: u32,
    /// Which function of the coroutine the body is.
    entry: enum { resume_, drop },
    /// Packed upper-triangular conflict matrix over saved locals (`fields[2..]`, up to
    /// `layout.max_overlap_locals`). Empty means every saved local conflicts with every other.
    conflicts: []const u8 = &.{},
};

/// Bindings (and storage borrowed for their lifetime), then their drop flags.
/// A flag belongs to a place, so a later cell can split a value into fields.
pub const SessionLocal = struct { local: Local, flag_of: ?Place = null };

pub const Body = struct {
    phase: Phase,
    owner: Def,
    args: u32,
    /// The last argument is a tuple that callers pass spread out (`extern "rust-call"`).
    spread: bool = false,
    locals: []const LocalInfo,
    session: []const SessionLocal = &.{},
    blocks: []const BlockInfo,
    /// Only the built graph needs the possible calls and deferred faults.
    end_calls: []const EndCall = &.{},
    end_faults: []const @import("fault.zig").Fault = &.{},
    statements: []const Statement,
    /// Empty in a stored body: only the checks of flow read them.
    statement_origins: []const Origin,
    projections: []const Projection,
    operands: []const Operand,
    targets: []const Target,
    promoted: []const *const Body,
    asms: []const Asm,
    annotations: []const ty.Ty,
    written: []const Written = &.{},
    /// Of a promoted constant, which has no statements that only the borrow check reads.
    claims: []const Claim = &.{},
    /// The locals from here on belong to drops: flags, tags and what a teardown borrows.
    owing: u32 = std.math.maxInt(u32),
    /// Of a closure: the captures held by value whose binding is not `mut`.
    frozen: []const bool = &.{},
    /// Of a coroutine's two functions, which share it.
    frame: ?Frame = null,
    /// Of `const { .. }`: its value has its type with `'static` everywhere, and not for all lifetimes.
    eternal: bool = false,
    /// Of a constant. See `check/constant.zig`.
    keeps: @import("../types/query.zig").Keeps = .{},

    pub fn projection(self: *const Body, p: Place) []const Projection {
        return self.projections[p.path.start..][0..p.path.len];
    }

    pub fn statementsOf(self: *const Body, block: BlockInfo) []const Statement {
        return self.statements[block.statements.start..][0..block.statements.len];
    }

    /// The crate whose source the origin of `block` is in.
    pub fn crateOf(self: *const Body, block: BlockInfo) u32 {
        return block.crate orelse self.owner.crate;
    }
};

/// What others ask a kept body without opening it. A program holds one for each function, so it names its fields alone.
pub const Head = struct {
    phase: Phase,
    owner: Def,
    args: u32,
    spread: bool,
    eternal: bool,
    owing: u32,
    /// Down to the last argument: the signature.
    locals: []const LocalInfo,
    session: []const SessionLocal = &.{},
    asms: []const Asm,
    frame: ?Frame,
    keeps: @import("../types/query.zig").Keeps,

    pub fn of(b: *const Body) Head {
        var out: Head = undefined;
        inline for (comptime std.meta.fieldNames(Head)) |name| @field(out, name) = @field(b, name);
        out.locals = b.locals[0..@min(b.locals.len, b.args + 1)];
        return out;
    }
};

/// Works on the parts of a body, so that a pass can ask while it builds them.
pub fn placeType(ts: ty.Types, locals: []const LocalInfo, projections: []const Projection, p: Place) !ty.Ty {
    var t = locals[@backingInt(p.local)].ty;
    for (projections[p.path.start..][0..p.path.len]) |step| t = try stepType(ts, t, step);
    return t;
}

pub fn stepType(ts: ty.Types, t: ty.Ty, step: Projection) !ty.Ty {
    return switch (step) {
        // The pointer in a box has a pattern that says it is not null.
        .deref => switch (ts.get(ts.bare(t))) {
            inline .ref, .ptr => |x| x.ty,
            // Only a box is dereferenced without its trait, and its contents are its first argument.
            .adt => |x| ts.items(x.args)[0].term(),
            else => error.InvalidDeref,
        },
        .field => |f| f.ty,
        .index, .constant_index => switch (ts.get(t)) {
            inline .array, .slice => |x| x.elem,
            else => error.InvalidIndexType,
        },
        .subslice => |x| @import("paths.zig").part(ts, t, x),
        .downcast => t,
    };
}

pub fn operandType(ts: ty.Types, locals: []const LocalInfo, projections: []const Projection, op: Operand) !ty.Ty {
    return switch (op) {
        .constant => |k| k.ty,
        .copy, .move => |p| placeType(ts, locals, projections, p),
    };
}
