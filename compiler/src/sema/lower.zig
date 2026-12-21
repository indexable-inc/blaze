//! Real Rust Flat-SoA AST (`front/parser.zig`) -> Braun Single-Pass SSA (`ir/ssa.zig`) Lowering.
//!
//! Item-granularity demand-driven lowering & monomorphization:
//! - Only functions, methods, trait defaults, blanket impls, closures, and runtime helpers
//!   transitively reachable from entry roots are lowered into SSA!
//! - Zero-cost monomorphized closures (stack environment structs, zero heap allocs).
//! - Data-carrying tagged-union enums, `Option<T>`, `Result<T, E>`, `?` try operator,
//!   combinators (`.map`, `.map_or`, `.and_then`, `.unwrap`, `.expect`, `.unwrap_or`, `.ok`),
//!   recursive patterns (`pat_range`, `pat_or`, `ref` binding, `&b` deref, `Ok(true)`/`Ok(false)`),
//!   derived `PartialEq`/`Clone`, `Index<Match>`, `std::slice::from_ref`, `std::str::from_utf8`,
//!   `str::parse::<u32>`, `usize::checked_add`, `memchr::memchr`, and native `SYS_mmap`-backed `Vec<u8>`.

const lower_traits = @import("lower/traits.zig");
const lower_stdlib = @import("lower/stdlib.zig");

pub const lookupIndexImpl = lower_traits.lookupIndexImpl;
pub const fixedAliasSelf = lower_traits.fixedAliasSelf;
pub const implReceiverSubst = lower_traits.implReceiverSubst;
pub const resolveFnSpec = lower_traits.resolveFnSpec;
pub fn ensureMonoFn(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    out: *LoweredModule,
    item_id: ItemId,
    self_ty_in: TypeId,
    type_args_in: [4]TypeId,
) !FnId {
    return ensureMonoFnWithConsts(gpa, ws, res, tctx, out, item_id, self_ty_in, type_args_in, @splat(0));
}
pub const isRawPointer = lower_traits.isRawPointer;
pub fn ensureMonoFnWithConsts(
    gpa: Allocator,
    ws: *workspace.Workspace,
    res: *const resolve.ResolveResult,
    tctx: *typeck.TypeContext,
    out: *LoweredModule,
    item_id: ItemId,
    self_ty_in: TypeId,
    type_args_in: [4]TypeId,
    const_args_in: [4]u64,
) !FnId {
    for (type_args_in, const_args_in) |ty, c| {
        if (ty != typeck.TY_ERROR or c != 0) return lower_traits.ensureMonoFnWithConsts(gpa, ws, res, tctx, out, item_id, self_ty_in, type_args_in, const_args_in);
    }
    const key = (@as(u64, item_id) << 32) | self_ty_in;
    if (out.fast_mono_cache.get(key)) |id| return id;
    const id = try lower_traits.ensureMonoFnWithConsts(gpa, ws, res, tctx, out, item_id, self_ty_in, type_args_in, const_args_in);
    try out.fast_mono_cache.put(gpa, key, id);
    return id;
}
pub const ensureClosureFn = lower_traits.ensureClosureFn;

pub const ensureVecReserveFn = lower_stdlib.ensureVecReserveFn;
pub const ensureVecPushFn = lower_stdlib.ensureVecPushFn;
pub const ensureVecExtendFn = lower_stdlib.ensureVecExtendFn;
pub const ensureBytesEqFn = lower_stdlib.ensureBytesEqFn;
pub const ensureValidateUtf8Fn = lower_stdlib.ensureValidateUtf8Fn;
pub const appendRuntimeHelper = lower_stdlib.appendRuntimeHelper;

pub const std = @import("std");
pub const Allocator = std.mem.Allocator;
pub const cas = @import("../cas.zig");
pub const lexer = @import("../front/lexer.zig");
pub const parser = @import("../front/parser/mod.zig");
pub const ssa = @import("../ir/ssa/mod.zig");
pub const workspace = @import("workspace/mod.zig");
pub const resolve = @import("resolve/mod.zig");
pub const typeck = @import("typeck.zig");
pub const runtime_helpers = @import("runtime_helpers.zig");
pub const macro = @import("../front/macro/mod.zig");

pub const SymId = cas.SymId;
pub const ItemId = resolve.ItemId;
pub const FileId = workspace.FileId;
pub const NodeIndex = parser.NodeIndex;
pub const TypeId = typeck.TypeId;
pub const ValueId = ssa.ValueId;
pub const BlockId = ssa.BlockId;
pub const FnId = ssa.FnId;
pub const VarId = ssa.VarId;
pub const IrType = ssa.IrType;
pub const Op = ssa.Op;
pub const NONE = ssa.NONE;

const core_types = @import("lower/core/types.zig");
pub const LowerMode = core_types.LowerMode;
pub const Diagnostic = core_types.Diagnostic;
pub const writeJsonDiagnostic = core_types.writeJsonDiagnostic;
pub const LowerOptions = core_types.LowerOptions;
pub const LowerError = core_types.LowerError;
pub const MonoKey = core_types.MonoKey;
pub const ClosureAbi = core_types.ClosureAbi;
pub const ClosureCallKey = core_types.ClosureCallKey;
pub const MonoParamSpec = core_types.MonoParamSpec;
pub const WorkKind = core_types.WorkKind;
pub const MonoFnSpec = core_types.MonoFnSpec;
pub const CaptureField = core_types.CaptureField;
pub const substWithUses = core_types.substWithUses;
pub const ClosureRecord = core_types.ClosureRecord;
pub const max_params = core_types.max_params;
pub const max_ssa_params = core_types.max_ssa_params;
pub const pack_index = core_types.pack_index;
pub const FnAbi = core_types.FnAbi;
pub const LoweredTest = core_types.LoweredTest;
pub const Helper = core_types.Helper;
pub const VtableKey = core_types.VtableKey;
pub const StructuralOp = core_types.StructuralOp;
pub const LoweredModule = core_types.LoweredModule;
pub const ValKind = core_types.ValKind;
pub const PendingStride = core_types.PendingStride;
pub const Val = core_types.Val;
pub const LocalKind = core_types.LocalKind;
pub const isPairKind = core_types.isPairKind;
pub const isPairType = core_types.isPairType;
pub const pairKind = core_types.pairKind;
pub const pairLocal = core_types.pairLocal;
pub const LocalBinding = core_types.LocalBinding;
pub const LoopCtx = core_types.LoopCtx;
pub const isPtrType = core_types.isPtrType;
pub const TestPath = core_types.TestPath;

const core_driver = @import("lower/core/driver/mod.zig");
pub const lowerWorkspace = core_driver.lowerWorkspace;
pub const computeFnAbiFromSpec = core_driver.computeFnAbiFromSpec;
pub const emitTestEntry = core_driver.emitTestEntry;
pub const emitExit = core_driver.emitExit;
pub const emitMachoEntryWrapper = core_driver.emitMachoEntryWrapper;
pub const finishBuilderFromArena = core_driver.finishBuilderFromArena;

const core_body = @import("lower/core/body.zig");
pub const collectSlotLocalsInBody = core_body.collectSlotLocalsInBody;
pub const collectIdentRefsInSubtree = core_body.collectIdentRefsInSubtree;
pub const pushNodeChildren = core_body.pushNodeChildren;
pub const buildParamIrTypes = core_body.buildParamIrTypes;
pub const lowerFunctionBody = core_body.lowerFunctionBody;
pub const lowerClosureBody = core_body.lowerClosureBody;
pub const intLiteralSuffix = core_body.intLiteralSuffix;
pub const inferIntLitType = core_body.inferIntLitType;
pub const primitiveFromName = core_body.primitiveFromName;
pub const parseByteOrCharLit = core_body.parseByteOrCharLit;
pub const resolveLowerType = core_body.resolveLowerType;
pub const resolveLowerTypeInAst = core_body.resolveLowerTypeInAst;

const core_fn_lowerer = @import("lower/core/fn_lowerer.zig");
pub const FnLowerer = core_fn_lowerer.FnLowerer;

test {
    _ = @import("lower/tests.zig");
}

test "repeated nested const slice accesses share one static getter" {
    const testing = std.testing;
    const gpa = testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(gpa, "tables",
        \\#![no_core]
        \\const RANGES: &[(char, char)] = &[('a', 'z'), ('A', 'Z'), ('0', '9'), ('\u{100}', '\u{110}')];
        \\const TABLE: &[(&str, &[(char, char)])] = &[
        \\    ("one", RANGES), ("two", RANGES), ("three", RANGES), ("four", RANGES),
        \\];
        \\pub fn count() -> usize { TABLE.len() + TABLE.len() }
    );
    defer ws.deinit(gpa);
    try testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    try testing.expectEqual(0, res.error_count);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    try testing.expectEqual(0, tctx.error_count);
    var lowered = try lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .sfi, .emit_macho_entry = false });
    defer lowered.deinit(gpa);
    try @import("../ir/opt.zig").validateModule(gpa, &lowered.module);
    var getters: usize = 0;
    for (lowered.module.functions.items) |func| {
        if (std.mem.startsWith(u8, func.name, "__blaze_const_")) getters += 1;
    }
    try testing.expectEqual(1, getters);
}

test "wide calls pack 28 logical parameters into eight physical arguments" {
    const gpa = std.testing.allocator;
    var ws = try workspace.Workspace.loadFromSource(gpa, "wide",
        \\#![no_core]
        \\fn wide(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64,
        \\        h: u64, i: u64, j: u64, k: u64, l: u64, m: u64, n: u64,
        \\        o: u64, p: u64, q: u64, r: u64, s: u64, t: u64, u: u64,
        \\        v: u64, w: u64, x: u64, y: u64, z: u64, aa: u64, ab: u64) -> u64 { ab }
        \\pub fn run() -> u64 {
        \\    wide(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
        \\         15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28)
        \\}
    );
    defer ws.deinit(gpa);
    try std.testing.expectEqual(0, ws.totalParseErrors());
    var res = try resolve.resolveWorkspace(gpa, &ws);
    defer res.deinit(gpa);
    try std.testing.expectEqual(0, res.error_count);
    var tctx = try typeck.checkWorkspace(gpa, &ws, &res);
    defer tctx.deinit(gpa);
    try std.testing.expectEqual(0, tctx.error_count);
    var lowered = try lowerWorkspace(gpa, &ws, &res, &tctx, .{ .mode = .sfi, .emit_macho_entry = false });
    defer lowered.deinit(gpa);
    try @import("../ir/opt.zig").validateModule(gpa, &lowered.module);
    for (lowered.module.functions.items) |func| {
        if (func.param_count != 8) continue;
        try std.testing.expectEqual(.ptr, func.param_types[pack_index]);
        return;
    }
    return error.MissingPackedFunction;
}
