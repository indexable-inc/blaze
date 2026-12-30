//! What it means that the evaluation of a constant ended with an error. Each error that `code/` or `mono/mod.zig`
//! raises is in one of two sets here, or its name starts with `Gap`: `lists.zig` refuses the build otherwise, so that
//! nobody takes a fault of ours for one of the program.
const std = @import("std");
const Def = @import("../ids.zig").Def;
const items = @import("../items/mod.zig");
const Product = @import("mod.zig").Product;
const DB = items.CrateDatabase;
const Reason = state.Reason;
const Kept = state.Kept;
const Refusal = state.Refusal;
const A = std.mem.Allocator;
const state = @import("../state.zig");

/// The program is wrong, and rustc says so too where it has what the program uses.
pub const Program = error{
    AssertionFailed,
    AssumptionViolated,
    BodyFault,
    BodyNeedsItself,
    ConstantAborted,
    ConstantCycle,
    ConstantPanics,
    Cycle,
    DanglingPointer,
    DivisionByZero,
    DivisionOverflow,
    EvalDepthLimit,
    FlowFault,
    ForeignStaticInConstant,
    InvalidBool,
    InvalidChar,
    InvalidDiscriminant,
    InvalidHeapLayout,
    InvalidPointerDistance,
    InvalidValue,
    Misaligned,
    MutableStaticInConstant,
    NonConstCall,
    NotAFunction,
    NotMadeGlobal,
    NotOnTheHeap,
    NotAVtable,
    OutOfBounds,
    OverlappingCopy,
    PartialPointer,
    PointerAsInteger,
    ReadOnly,
    ReflectionIndex,
    ThreadLocalInConstant,
    UncheckedOverflow,
    UninhabitedValue,
    Uninitialized,
    UnknownAllocation,
    UnknownCode,
    UnreachableExecuted,
    UnrelatedPointers,
    VariadicExhausted,
    VariadicTypeMismatch,
    WriteThroughShared,
};

/// We broke a rule of our own, or ran into a limit that rustc does not have. It says nothing about the program.
pub const Ours = error{
    AllocationTooLarge,
    AmbiguousImpl,
    ArgumentAreaTooLarge,
    ArrayOffsetTooLarge,
    BadOracleResult,
    BadOracleType,
    BorrowStatementAfterLowering,
    CallArgumentType,
    CallArity,
    CallResultType,
    CallSignatureMismatch,
    ConstantDepth,
    ConstantTypeMismatch,
    DeadLocal,
    DuplicateConstant,
    DuplicateLiteral,
    DuplicateLocation,
    DuplicateRoot,
    DuplicateStatic,
    DuplicateVtable,
    EvalLimit,
    ExpectedEnum,
    ExpectedRawPointer,
    ExpectedRecord,
    ExpectedScalarRecord,
    ExpectedSlicePointer,
    ExpectedWide,
    FieldOffsetOverflow,
    FloatOperandMismatch,
    FrameTooLarge,
    GenericMain,
    GenericRoot,
    GraphNotLowered,
    InstanceArity,
    InstanceDepth,
    InvalidAlignment,
    InvalidArguments,
    InvalidArrayAggregate,
    InvalidArrayAssignment,
    InvalidArrayElement,
    InvalidArrayLength,
    InvalidAssertCondition,
    InvalidAssertSignature,
    InvalidAssignment,
    InvalidAssumption,
    InvalidAtomicOrder,
    InvalidBlock,
    InvalidBody,
    InvalidCString,
    InvalidCallerLocation,
    InvalidCarrier,
    InvalidCastTarget,
    InvalidCheckType,
    InvalidCheckedOperation,
    InvalidCheckedType,
    InvalidComparisonType,
    InvalidConstantImage,
    InvalidCopy,
    InvalidDataPointer,
    InvalidDeref,
    InvalidDropSignature,
    InvalidEnum,
    InvalidField,
    InvalidFloatOperation,
    InvalidFloatType,
    InvalidFunctionAddress,
    InvalidFunctionItem,
    InvalidGraphRange,
    InvalidIndex,
    InvalidIndexType,
    InvalidInteger,
    InvalidIntegerWidth,
    InvalidIntrinsic,
    InvalidLaneType,
    InvalidLocal,
    InvalidLoweredTerminator,
    InvalidMain,
    InvalidPair,
    InvalidPointerComparison,
    InvalidPointerMetadata,
    InvalidPromotion,
    InvalidRange,
    InvalidRawPointer,
    InvalidRecord,
    InvalidRecordWidth,
    InvalidReference,
    InvalidRepeat,
    InvalidRoot,
    InvalidRootAbi,
    InvalidRootArity,
    InvalidRootType,
    InvalidRotation,
    InvalidScalarWidth,
    InvalidShuffle,
    InvalidSignature,
    InvalidSlice,
    InvalidStackArgument,
    InvalidStart,
    InvalidSubslice,
    InvalidTarget,
    InvalidTransmuteSize,
    InvalidUnsize,
    InvalidUnwindRuntime,
    InvalidUtf8,
    InvalidVariant,
    InvalidVariantSwitch,
    InvalidVector,
    InvalidVectorEvaluation,
    InvalidVtable,
    InvalidVtableReceiver,
    InvalidVtableSignature,
    InvalidVtableSlot,
    InvalidWideComparison,
    InvalidWideOperation,
    InvalidZeroSizedArgument,
    MissingDowncast,
    MissingFrame,
    MissingHome,
    MissingMain,
    MissingRoot,
    MissingStackArguments,
    MissingTable,
    MissingVariadicFrame,
    NoVectorForm,
    NonConcreteInstance,
    NotAllocationBase,
    NotCallable,
    NotLowered,
    OpaqueReturnDepth,
    PointerTypeMismatch,
    RecordDiffers,
    RecordWithoutCode,
    Reported,
    RodataTooLarge,
    ShuffleOutOfBounds,
    SkipZigTest,
    SolverOverflow,
    TooManyAllocations,
    TooManyArguments,
    TooManyConstantImages,
    TooManyInstances,
    TooManyLocals,
    UndefinedLocal,
    UndefinedRustSymbol,
    UnplacedConstant,
    UnpromotedVariadicArgument,
    UnsizedLayoutQuery,
    VtableOverflow,
};

fn program(err: anyerror) ?Program {
    inline for (@typeInfo(Program).error_set.error_names.?) |name| {
        if (err == @field(anyerror, name)) return @field(Program, name);
    }
    return null;
}

pub const Said = struct { code: []const u8, text: []const u8 };

pub fn said(err: Program) Said {
    const text = switch (err) {
        error.BodyNeedsItself, error.ConstantCycle, error.Cycle => return .{
            .code = "E0391",
            .text = "a constant needs its own value",
        },
        error.NonConstCall => return .{ .code = "E0015", .text = "a call of a function that is not const" },
        error.AssertionFailed => "an operation overflows, or an index is out of bounds",
        error.AssumptionViolated => "`assume` of something false",
        error.ConstantAborted => "the evaluation aborts",
        error.ConstantPanics => "the evaluation panics",
        error.DanglingPointer => "a pointer to memory that is gone",
        error.DivisionByZero => "a division by zero",
        error.DivisionOverflow => "a division that overflows",
        error.EvalDepthLimit => "too many calls inside each other",
        error.ForeignStaticInConstant => "a read of an extern static",
        error.InvalidBool => "a bool that is neither 0 nor 1",
        error.InvalidChar => "a char that is no Unicode scalar value",
        error.InvalidDiscriminant => "a tag that no variant has",
        error.InvalidHeapLayout => "memory asked for or given back with a size or alignment that does not fit",
        error.InvalidPointerDistance => "a distance of pointers that is no number of elements",
        error.InvalidValue => "a value that its type does not allow",
        error.Misaligned => "an access that is not aligned",
        error.MutableStaticInConstant => "a read of memory that the program can change",
        error.NotAFunction => "a call of a pointer to no function",
        error.NotAVtable => "a trait object without a vtable",
        // The words that come with it have the code.
        error.BodyFault, error.FlowFault => return .{ .code = "", .text = "a body with an error" },
        // rustc has no code for these two.
        error.UnknownCode => return .{ .code = "", .text = "a digest of code that is not all known" },
        error.NotMadeGlobal => return .{
            .code = "",
            .text = "a constant keeps memory of `const_allocate` that was not made global",
        },
        error.NotOnTheHeap => "a pointer that is not the start of memory of `const_allocate`, or that memory is global already",
        error.OutOfBounds => "a pointer outside its memory",
        error.OverlappingCopy => "a copy onto itself that must not overlap",
        error.PartialPointer => "a read of parts of a pointer",
        error.PointerAsInteger => "a pointer read as a number",
        error.UninhabitedValue => "a read of a value whose type has none",
        error.WriteThroughShared => "a write through a pointer that comes from a shared reference",
        error.ReflectionIndex => "no such variant or field on the reflected type",
        error.ReadOnly => "a write to memory that is read-only",
        error.ThreadLocalInConstant => "a use of a thread local",
        error.UncheckedOverflow => "an unchecked operation that overflows",
        error.Uninitialized => "a read of uninitialized memory",
        error.UnknownAllocation => "an access by an address that is of no memory",
        error.UnreachableExecuted => "unreachable code is reached",
        error.UnrelatedPointers => "a distance between pointers into different memory",
        error.VariadicExhausted => "more variadic arguments are read than passed",
        error.VariadicTypeMismatch => "a variadic argument is read as another type",
    };
    return .{ .code = "E0080", .text = text };
}

/// Why a constant or static has no value.
pub const Failure = struct {
    err: anyerror,
    said: Product.Said,
    query: ?items.Fault,

    /// What to say of `d`, which has no value for this reason. It names what failed if that is another item.
    pub fn told(f: Failure, q: *DB.Worker, a: A, d: Def) A.Error!Kept {
        const at = f.said.constant;
        const why: Reason, const own = if (f.query) |x|
            .{ .{ .state = x.state, .text = q.text(x.reason) }, x.def }
        else
            .{
                .{ .state = if (program(f.err) == null) .gap else .wrong, .text = try words(a, f.err, f.said.fault) },
                at,
            };
        const inner = at != d and at != Def.none;
        const failed = withName(q, if (inner) at else own);
        // A fault of `d` repeats none, unless it is in the body.
        const from = if (inner) at else if (f.said.body != Def.none) f.said.body else if (own != d) own else Def.none;
        const named = failed != Def.none and failed != withName(q, d) and q.name(failed) != .empty;
        return .{
            .state = why.state,
            .reason = try q.symbol(if (named) try Refusal.during(a, why.text, q.text(q.name(failed))) else why.text),
            .from = from,
        };
    }

    /// `d`, or for a constant without a name what it is part of: the variant that it numbers, or else the item.
    fn withName(q: *DB.Worker, d: Def) Def {
        var at = d;
        while (at != Def.none and q.kind(at) == .anon_const) at = q.parent(at) orelse Def.none;
        if (at == Def.none) return at;
        switch (q.kind(at)) {
            .field, .param_const, .param_type => {},
            else => return at,
        }
        // Each is named by the item that has it. A field can stand behind a variant of that.
        const holder = q.parent(at) orelse return Def.none;
        return if (q.kind(holder) == .variant) q.parent(holder) orelse Def.none else holder;
    }
};

/// Why there is no value, with the code of rustc where the program is at fault. `more` names what failed.
fn words(a: A, err: anyerror, more: ?[]const u8) A.Error![]const u8 {
    const found = said(program(err) orelse return more orelse @errorName(err));
    const reason = more orelse found.text;
    // The words are those of a constant that this one uses.
    return if (found.code.len == 0 or std.mem.startsWith(u8, reason, "E0"))
        reason
    else
        std.fmt.allocPrint(a, "{s} {s}", .{ found.code, reason });
}
