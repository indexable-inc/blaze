//! Hash-Consed `u32` Type Interner, Flat `u32` Union-Find Inference, and Exact Layout Calculator.
//!
//! Silicon-floor invariants:
//! - Every canonical type has a unique dense 32-bit `TypeId` stored in `std.MultiArrayList(TypeRow)`
//!   with a flat power-of-2 open-addressed hash-consing table.
//! - Flat `u32` union-find (`uf_parent`, `uf_bound`) with path compression for local inference.
//! - Exact field-offset, size, and alignment layout calculation for structs, tuple structs,
//!   fixed arrays `[T; N]`, fat slices `&[T]`/`&str`, `Option<T>`, `Result<T, E>`, and fn pointers.

const types = @import("typeck/types.zig");
pub const SymId = types.SymId;
pub const ItemId = types.ItemId;
pub const FileId = types.FileId;
pub const NodeIndex = types.NodeIndex;
pub const TypeId = types.TypeId;
pub const dir_entry_size = types.dir_entry_size;
pub const MetadataField = types.MetadataField;
pub const NONE = types.NONE;
pub const TY_VOID = types.TY_VOID;
pub const TY_NEVER = types.TY_NEVER;
pub const TY_BOOL = types.TY_BOOL;
pub const TY_U8 = types.TY_U8;
pub const TY_U16 = types.TY_U16;
pub const TY_U32 = types.TY_U32;
pub const TY_U64 = types.TY_U64;
pub const TY_USIZE = types.TY_USIZE;
pub const TY_I8 = types.TY_I8;
pub const TY_I16 = types.TY_I16;
pub const TY_I32 = types.TY_I32;
pub const TY_I64 = types.TY_I64;
pub const TY_ISIZE = types.TY_ISIZE;
pub const TY_F32 = types.TY_F32;
pub const TY_F64 = types.TY_F64;
pub const TY_STR = types.TY_STR;
pub const TY_SLICE_U8 = types.TY_SLICE_U8;
pub const TY_ERROR = types.TY_ERROR;
pub const TY_U128 = types.TY_U128;
pub const TY_I128 = types.TY_I128;
pub const TY_CHAR = types.TY_CHAR;
pub const TY_INSTANT = types.TY_INSTANT;
pub const TY_DURATION = types.TY_DURATION;
pub const TY_ORDERING = types.TY_ORDERING;
pub const TY_FP_CATEGORY = types.TY_FP_CATEGORY;
pub const TY_ATOMIC_ORDERING = types.TY_ATOMIC_ORDERING;
pub const RangeKind = types.RangeKind;
pub const TypeTag = types.TypeTag;
pub const TypeRow = types.TypeRow;
pub const Layout = types.Layout;
pub const FieldRow = types.FieldRow;
pub const LayoutState = types.LayoutState;
pub const StructId = types.StructId;
pub const StructRow = types.StructRow;
pub const EnumId = types.EnumId;
pub const EnumVariantRow = types.EnumVariantRow;
pub const EnumRow = types.EnumRow;
pub const GenericTypeKey = types.GenericTypeKey;
pub const EnumVariantLoc = types.EnumVariantLoc;
pub const TypeSubst = types.TypeSubst;
pub const FnParamSig = types.FnParamSig;
pub const FnSig = types.FnSig;
pub const FieldLoc = types.FieldLoc;
pub const Diagnostic = types.Diagnostic;
pub const writeJsonDiagnostic = types.writeJsonDiagnostic;

const builtins = @import("typeck/builtins.zig");
pub const primitiveFromName = builtins.primitiveFromName;
pub const atomicScalarType = builtins.atomicScalarType;
pub const isOnceType = builtins.isOnceType;

const context = @import("typeck/context.zig");
pub const TypeContext = context.TypeContext;

const check = @import("typeck/check.zig");
pub const checkWorkspace = check.checkWorkspace;
pub const extractPatNameSym = check.extractPatNameSym;
pub const extractPatNameInAst = check.extractPatNameInAst;

const nodes = @import("typeck/nodes.zig");
pub const resolveTypeNode = nodes.resolveTypeNode;
pub const resolveTypeNodeWithSubst = nodes.resolveTypeNodeWithSubst;
pub const resolveTypeInAst = nodes.resolveTypeInAst;
pub const resolveTypePathTokens = nodes.resolveTypePathTokens;

const generics = @import("typeck/generics.zig");
pub const nextGenericArg = generics.nextGenericArg;
pub const GenericParamList = generics.GenericParamList;
pub const extractFnGenericParams = generics.extractFnGenericParams;
pub const extractItemGenericParams = generics.extractItemGenericParams;
pub const extractImplGenericParams = generics.extractImplGenericParams;
pub const instantiateGenericTypeFromTokens = generics.instantiateGenericTypeFromTokens;
pub const instantiateGenericType = generics.instantiateGenericType;

const constants = @import("typeck/constants.zig");
pub const associatedConstSubst = constants.associatedConstSubst;
pub const evalConstU64 = constants.evalConstU64;
pub const evalConstInAst = constants.evalConstInAst;
pub const IntegerLog = constants.IntegerLog;
pub const parseRustInt = constants.parseRustInt;

const projection = @import("typeck/projection.zig");
pub const iteratorItem = projection.iteratorItem;
pub const blanketSubst = projection.blanketSubst;

comptime {
    if (@import("builtin").is_test) _ = @import("typeck/tests.zig");
}
