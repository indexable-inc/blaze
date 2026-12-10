//! Lower an in-memory LP64 C translation unit directly to verified Stage B.

#![blaze::sans_io]
#![deny(blaze::sans_io_core, blaze::implicit_allocator, blaze::process_static)]
#![deny(blaze::std_use)]
#![forbid(unsafe_code)]

use core::marker::PhantomData;

use blaze_c::{CAbi, CDialect, CTarget, Endian, RelPath, Scalar};
use blaze_c_front::ast::{DeclFlags, FnDecl};
use blaze_c_front::{
    AroFrontEnd, Ast, BinaryOp as B, BuiltinTyKind as K, ExtraIdx, FrontParseError, Interner,
    Lang, NodeId, NodeKind as N, NodeRow, Sym, UnaryOp as U,
};
use blaze_lir::builder::{MemAttrs, Param, Variadic};
use blaze_lir::func::{Conv, RefId, RefKind, SigId, SlotId, SlotKind};
use blaze_lir::{Block, BlockKind, BuildError, Builder, Flags, IntCond as C, Op, Ty, Value, VerifiedFunc, View};
use blaze_own::{Alloc, BrandedAlloc, DropWith, LinearGuard, String, Vec, with_brand};

use crate::opt::{CalleeInfo, CalleeProvider};

#[path = "c_to_air_expr.rs"]
mod expr;
use expr::{binary_op, compound_op, unary_op};

#[cfg(test)]
#[path = "c_to_air_tests.rs"]
mod tests;

pub use blaze_c::CSafetyMode;
pub use blaze_sfi_verify::{SfiVerifyError, SfiVerifyPolicy, VerifiedAarch64Blob};

pub const C_TRAP_NULL_DEREF: u32 = 0xC001;
pub const C_TRAP_OOB_LOWER: u32 = 0xC002;
pub const C_TRAP_OOB_UPPER: u32 = 0xC003;
pub const C_TRAP_SIGNED_OVERFLOW: u32 = 0xC004;
pub const C_TRAP_DIV_BY_ZERO: u32 = 0xC005;

const SFI_FEATURES: &str = "+lean-sfi,+sfi-x26,+zero-svc";
const FLAGS: Flags = Flags::NONE;
const LP64: CTarget<'static> = CTarget {
    triple: "aarch64-apple-darwin",
    abi: CAbi {
        endian: Endian::Little,
        char_signed: true,
        pointer: Scalar { size: 8, align: 8 },
        bool_: Scalar { size: 1, align: 1 },
        short: Scalar { size: 2, align: 2 },
        int: Scalar { size: 4, align: 4 },
        long: Scalar { size: 8, align: 8 },
        long_long: Scalar { size: 8, align: 8 },
        int128: Some(Scalar { size: 16, align: 16 }),
        float: Scalar { size: 4, align: 4 },
        double: Scalar { size: 8, align: 8 },
        long_double: Scalar { size: 8, align: 8 },
        max_align: 16,
    },
};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CCompilationStats {
    pub functions_compiled: u32,
    pub c_bounds_checks_inserted: u32,
    pub c_null_checks_inserted: u32,
    pub c_overflow_checks_inserted: u32,
    pub sfi_functions_routed: u32,
}

trait CSafetyPolicy {
    const SKIP_UPPER_BOUND_CHECK: bool = false;
}

struct HealthyCSafety;
impl CSafetyPolicy for HealthyCSafety {}

#[cfg(test)]
struct SkipCUpperBoundCheck;
#[cfg(test)]
impl CSafetyPolicy for SkipCUpperBoundCheck {
    const SKIP_UPPER_BOUND_CHECK: bool = true;
}

#[derive(Clone, Copy)]
pub struct LeanSfiContract {
    pub policy: SfiVerifyPolicy,
    pub zero_svc: bool,
    pub x26_base_confined: bool,
    pub feature_tag: &'static str,
}

impl LeanSfiContract {
    pub fn verify_blob<'a>(&self, words: &'a [u32]) -> Result<VerifiedAarch64Blob<'a>, SfiVerifyError> {
        blaze_sfi_verify::verify_aarch64_blob(words, self.policy)
    }
}

#[derive(Clone, Copy)]
pub struct CCompileOptions {
    pub safety: CSafetyMode,
    pub sfi_policy: SfiVerifyPolicy,
    pub dialect: CDialect,
}

impl Default for CCompileOptions {
    fn default() -> Self {
        Self { safety: CSafetyMode::CheckedPointers, sfi_policy: SfiVerifyPolicy::Strict, dialect: CDialect::C11 }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum CCompileError {
    FrontEnd(FrontParseError),
    InvalidAst(NodeId),
    UnknownName(Sym),
    DuplicateFunction(Sym),
    Unsupported { node: NodeId, reason: &'static str },
    MissingProvenance,
    LayoutOverflow,
    ForbiddenInLeanSfi { node: NodeId },
    Build(BuildError),
}

pub struct CompiledCFunc<'a> {
    pub name: String<Alloc<'a>>,
    pub safety: CSafetyMode,
    pub func: VerifiedFunc<Alloc<'a>>,
    pub callee_refs: Vec<(RefId, usize), Alloc<'a>>,
    pub sfi_contract: Option<LeanSfiContract>,
}

pub struct CompiledCUnit<'a> {
    pub funcs: Vec<CompiledCFunc<'a>, Alloc<'a>>,
    pub stats: CCompilationStats,
}

impl<'a> DropWith<Alloc<'a>> for CompiledCUnit<'a> {
    fn drop_with(self, _alloc: Alloc<'a>) {
        // The vectors and verified functions already own their allocators.
        drop(self);
    }
}

impl<'a> DropWith<Alloc<'a>> for CompiledCFunc<'a> {
    fn drop_with(self, _alloc: Alloc<'a>) {
        drop(self);
    }
}

impl<'a> CompiledCUnit<'a> {
    pub fn callees_for(&self, func_idx: usize) -> CompiledCUnitCallees<'_, 'a> {
        CompiledCUnitCallees { unit: self, func_idx }
    }
}

pub struct CompiledCUnitCallees<'u, 'a> {
    unit: &'u CompiledCUnit<'a>,
    func_idx: usize,
}

impl CompiledCUnitCallees<'_, '_> {
    fn callee(&self, index: usize) -> Option<CalleeInfo<'_>> {
        let func = self.unit.funcs.get(index)?;
        Some(CalleeInfo { name: func.name.as_str(), is_cold: false, is_panic: false, view: func.func.view() })
    }
}

impl CalleeProvider for CompiledCUnitCallees<'_, '_> {
    fn lookup_callee(&self, ref_id: RefId) -> Option<CalleeInfo<'_>> {
        let caller = self.unit.funcs.get(self.func_idx)?;
        let &(_, index) = caller.callee_refs.iter().find(|&&(local, _)| local == ref_id)?;
        self.callee(index)
    }

    fn lookup_callee_from(&self, caller: View<'_>, ref_id: RefId) -> Option<CalleeInfo<'_>> {
        let reference = caller.refs.get(ref_id.index())?;
        if reference.kind != RefKind::Func as u32 {
            return None;
        }
        self.callee(reference.place as usize)
    }

    fn models_rust_allocators(&self) -> bool {
        false
    }
}

pub fn compile_c_source<'a>(
    source: &[u8], options: CCompileOptions, alloc: Alloc<'a>,
) -> Result<CompiledCUnit<'a>, CCompileError> {
    compile_c_source_with_policy::<HealthyCSafety>(source, options, alloc)
}

fn compile_c_source_with_policy<'a, P: CSafetyPolicy>(
    source: &[u8], options: CCompileOptions, alloc: Alloc<'a>,
) -> Result<CompiledCUnit<'a>, CCompileError> {
    with_brand(|brand| {
        let branded = BrandedAlloc::new(alloc, brand);
        let mut front = LinearGuard::new(AroFrontEnd::new(), |front: AroFrontEnd<'_>| front.free(&branded));
        let Ok(unit_path) = RelPath::new("unit.c") else {
            return Err(CCompileError::InvalidAst(NodeId::NONE));
        };
        front.preprocess_and_parse(
            &branded, LP64, options.dialect, Lang::C, unit_path, source,
        ).map_err(CCompileError::FrontEnd)?;
        compile_c_ast::<P>(front.ast(), front.preprocessor().interner(), options, alloc)
    })
}

fn compile_c_ast<'a, 'id, P: CSafetyPolicy>(
    ast: &Ast<'id>, interner: &Interner<'id>, options: CCompileOptions, alloc: Alloc<'a>,
) -> Result<CompiledCUnit<'a>, CCompileError> {
    let mut types = Types {
        ast, interner, rows: Vec::new_in(alloc), names: Vec::new_in(alloc), fields: Vec::new_in(alloc),
    };
    let mut functions = Vec::new_in(alloc);
    let mut overrides = Vec::new_in(alloc);
    let mut top_level_asm = None;
    for &id in ast.roots() {
        let row = types.row(id)?;
        if row.kind == N::RecordDecl {
            types.names.push(TypeName::Record(row));
        }
        if let Some(decl) = ast.fn_decl(id)
            && let Some(safety) = decl.safety
        {
            if let Some(&(_, previous)) = overrides.iter().find(|&&(name, _)| name == decl.name) {
                if previous != safety {
                    return Err(unsupported(id, "conflicting blaze_safety declarations"));
                }
            } else {
                overrides.push((decl.name, safety));
            }
        }
    }
    for &id in ast.roots() {
        let row = types.row(id)?;
        match row.kind {
            N::RecordDecl | N::TypedefDecl => types.declare(row)?,
            N::FnDecl => {
                let mut decl = ast.fn_decl(id).ok_or(CCompileError::InvalidAst(id))?;
                if decl.body.is_some() {
                    if functions.iter().any(|f: &Function<'a>| f.decl.name == decl.name) {
                        return Err(CCompileError::DuplicateFunction(decl.name));
                    }
                    decl.safety = overrides.iter().find(|&&(name, _)| name == decl.name).map(|&(_, safety)| safety);
                    functions.push(Function::new(decl, options.safety, &mut types, alloc)?);
                }
            }
            N::AsmDecl => top_level_asm = Some(id),
            N::PragmaPack => return Err(unsupported(id, "packed record layout")),
            _ => {}
        }
    }
    if let Some(id) = top_level_asm {
        if options.safety == CSafetyMode::LeanSfi || functions.iter().any(|f| f.mode == CSafetyMode::LeanSfi) {
            return Err(CCompileError::ForbiddenInLeanSfi { node: id });
        }
        return Err(unsupported(id, "inline assembly has no Stage B representation in the C AST"));
    }

    let mut unit = CompiledCUnit { funcs: Vec::with_capacity_in(functions.len(), alloc), stats: CCompilationStats::default() };
    for function in &functions {
        let sfi_contract = (function.mode == CSafetyMode::LeanSfi).then_some(LeanSfiContract {
            policy: options.sfi_policy, zero_svc: true, x26_base_confined: true, feature_tag: SFI_FEATURES,
        });
        if sfi_contract.is_some() {
            unit.stats.sfi_functions_routed += 1;
        }
        let name = interner.get_str(function.decl.name).ok_or(CCompileError::UnknownName(function.decl.name))?;
        let mut lower = Lower::<P>::new(&mut types, &functions, function, &mut unit.stats, alloc);
        if let Some(contract) = sfi_contract {
            lower.b.set_features(contract.feature_tag);
        }
        lower.function()?;
        let func = lower.b.finish_verified().map_err(CCompileError::Build)?;
        unit.funcs.push(CompiledCFunc {
            name: String::from_str_in(name, alloc),
            safety: function.mode,
            func,
            callee_refs: lower.callee_refs,
            sfi_contract,
        });
        unit.stats.functions_compiled += 1;
    }
    Ok(unit)
}

type Result<T, E = CCompileError> = core::result::Result<T, E>;

fn unsupported(node: NodeId, reason: &'static str) -> CCompileError {
    CCompileError::Unsupported { node, reason }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct TypeId(usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Type {
    Void,
    Bool,
    Int { bits: u32, signed: bool },
    Pointer(TypeId),
    Array(TypeId, u32),
    Record(NodeId),
}

const INT: Type = Type::Int { bits: 32, signed: true };
const LONG: Type = Type::Int { bits: 64, signed: true };
const SIZE: Type = Type::Int { bits: 64, signed: false };

struct Types<'s, 'id, 'a> {
    ast: &'s Ast<'id>,
    interner: &'s Interner<'id>,
    rows: Vec<Type, Alloc<'a>>,
    names: Vec<TypeName, Alloc<'a>>,
    fields: Vec<(NodeId, Result<TypeId>), Alloc<'a>>,
}

enum TypeName {
    Record(NodeRow),
    Alias(Sym, TypeId),
}

#[derive(Clone, Copy)]
struct Layout {
    size: u32,
    align: u32,
}

fn align_up(offset: u32, align: u32) -> Result<u32> {
    Ok(offset.checked_add(align - 1).ok_or(CCompileError::LayoutOverflow)? & !(align - 1))
}

impl<'s, 'id> Types<'s, 'id, '_> {
    fn row(&self, id: NodeId) -> Result<NodeRow> {
        self.ast.get(id).ok_or(CCompileError::InvalidAst(id))
    }

    fn list(&self, id: NodeId) -> Result<&'s [NodeId]> {
        let range = self.ast.node_range(id).ok_or(CCompileError::InvalidAst(id))?;
        Ok(self.ast.list(range))
    }

    fn words<const N: usize>(&self, row: NodeRow) -> Result<[u32; N]> {
        self.ast.extra_words(ExtraIdx(row.rhs)).ok_or(CCompileError::InvalidAst(row.id))
    }

    fn declare(&mut self, row: NodeRow) -> Result<()> {
        let name = match row.kind {
            N::RecordDecl => {
                self.declare_record(row, 0)?;
                return Ok(());
            }
            N::TypedefDecl => TypeName::Alias(Sym(row.lhs), self.resolve(NodeId(row.rhs))?),
            _ => return Err(CCompileError::InvalidAst(row.id)),
        };
        self.names.push(name);
        Ok(())
    }

    fn declare_record(&mut self, row: NodeRow, depth: usize) -> Result<()> {
        if depth >= blaze_c_front::MOST_DEPTH {
            return Err(unsupported(row.id, "record nesting exceeds the C front end limit"));
        }
        if !self.names.iter().any(|name| matches!(name, TypeName::Record(record) if record.id == row.id)) {
            self.names.push(TypeName::Record(row));
        }
        // Resolve types in the declaration's scope. A qualifier, alias, or tag visible at a
        // later member access cannot change the layout of an already declared struct.
        for &field in self.list(row.id)? {
            if self.fields.iter().any(|&(known, _)| known == field) {
                continue;
            }
            let member = self.row(field)?;
            let ty = if member.kind == N::FieldDecl && member.flags == 0 {
                self.resolve_at(NodeId(member.rhs), depth + 1)
            } else {
                Err(unsupported(field, "unsupported struct field"))
            };
            self.fields.push((field, ty));
        }
        Ok(())
    }

    fn intern(&mut self, ty: Type) -> TypeId {
        if let Some(index) = self.rows.iter().position(|&have| have == ty) {
            return TypeId(index);
        }
        let index = self.rows.len();
        self.rows.push(ty);
        TypeId(index)
    }

    fn get(&self, ty: TypeId) -> Type {
        self.rows[ty.0]
    }

    fn resolve(&mut self, id: NodeId) -> Result<TypeId> {
        self.resolve_at(id, 0)
    }

    fn resolve_at(&mut self, id: NodeId, depth: usize) -> Result<TypeId> {
        if depth >= blaze_c_front::MOST_DEPTH {
            return Err(unsupported(id, "type nesting exceeds the C front end limit"));
        }
        let row = self.row(id)?;
        let ty = match row.kind {
            N::TyAttributed if row.flags & DeclFlags::VOLATILE == 0 => {
                return self.resolve_at(NodeId(row.lhs), depth + 1);
            }
            N::TyBuiltin => {
                if (row.flags >> 8) & DeclFlags::VOLATILE != 0 {
                    return Err(unsupported(id, "volatile access"));
                }
                let integer = |bits, signed| Type::Int { bits, signed };
                match row.flags & 0xff {
                    k if k == K::Void as u16 => Type::Void,
                    k if k == K::Bool as u16 => Type::Bool,
                    k if k == K::Char as u16 => integer(8, LP64.abi.char_signed),
                    k if k == K::SChar as u16 => integer(8, true),
                    k if k == K::UChar as u16 => integer(8, false),
                    k if k == K::Short as u16 => integer(16, true),
                    k if k == K::UShort as u16 => integer(16, false),
                    k if k == K::Int as u16 => INT,
                    k if k == K::UInt as u16 => integer(32, false),
                    k if k == K::Long as u16 || k == K::LongLong as u16 => LONG,
                    k if k == K::ULong as u16 || k == K::ULongLong as u16 => SIZE,
                    _ => return Err(unsupported(id, "unsupported C scalar type")),
                }
            }
            N::TyPointer if row.flags & DeclFlags::VOLATILE == 0 => {
                Type::Pointer(self.resolve_at(NodeId(row.lhs), depth + 1)?)
            }
            N::TyArray => {
                let elem = self.resolve_at(NodeId(row.lhs), depth + 1)?;
                let len = if NodeId(row.rhs).is_none() {
                    0
                } else {
                    let len = self.array_len(NodeId(row.rhs), depth + 1)?;
                    if len == 0 {
                        return Err(unsupported(id, "zero-length array"));
                    }
                    len
                };
                Type::Array(elem, len)
            }
            N::TyRecord if row.flags == 0 => {
                let decl = if NodeId(row.rhs).is_some() {
                    let record = self.row(NodeId(row.rhs))?;
                    self.declare_record(record, depth + 1)?;
                    record.id
                } else {
                    self.names.iter().rev().find_map(|name| match name {
                        TypeName::Record(record) if record.lhs == row.lhs && record.flags == 0
                            && self.ast.node_range(record.id).is_some_and(|range| !range.is_empty()) => Some(record.id),
                        _ => None,
                    }).ok_or(CCompileError::UnknownName(Sym(row.lhs)))?
                };
                Type::Record(decl)
            }
            N::TyNamed => {
                if let Some(ty) = self.names.iter().rev().find_map(|name| match *name {
                    TypeName::Alias(name, ty) if name.0 == row.lhs => Some(ty),
                    _ => None,
                }) {
                    return Ok(ty);
                }
                let (bits, signed) = match self.interner.get_bytes(Sym(row.lhs)) {
                    b"int8_t" => (8, true),
                    b"uint8_t" => (8, false),
                    b"int16_t" => (16, true),
                    b"uint16_t" => (16, false),
                    b"int32_t" => (32, true),
                    b"uint32_t" => (32, false),
                    b"int64_t" | b"ssize_t" | b"ptrdiff_t" | b"intptr_t" => (64, true),
                    b"uint64_t" | b"size_t" | b"uintptr_t" => (64, false),
                    _ => return Err(CCompileError::UnknownName(Sym(row.lhs))),
                };
                Type::Int { bits, signed }
            }
            _ => return Err(unsupported(id, "unsupported C type")),
        };
        Ok(self.intern(ty))
    }

    fn array_len(&mut self, id: NodeId, depth: usize) -> Result<u32> {
        if depth >= blaze_c_front::MOST_DEPTH {
            return Err(unsupported(id, "array bound nesting exceeds the C front end limit"));
        }
        let row = self.row(id)?;
        let value = match row.kind {
            N::ExprIntLit => self.ast.int_lit_value(id).ok_or(CCompileError::InvalidAst(id))?.0,
            N::ExprSizeofType => {
                let ty = self.resolve_at(NodeId(row.lhs), depth + 1)?;
                u64::from(self.layout_at(ty, depth + 1)?.size)
            }
            N::ExprBinary => {
                let a = u64::from(self.array_len(NodeId(row.lhs), depth + 1)?);
                let b = u64::from(self.array_len(NodeId(row.rhs), depth + 1)?);
                match binary_op(row)? {
                    B::Add => a.checked_add(b),
                    B::Sub => a.checked_sub(b),
                    B::Mul => a.checked_mul(b),
                    B::Div => a.checked_div(b),
                    B::Rem => a.checked_rem(b),
                    _ => return Err(unsupported(id, "unsupported constant array bound")),
                }.ok_or(CCompileError::LayoutOverflow)?
            }
            _ => return Err(unsupported(id, "array bound must be constant")),
        };
        u32::try_from(value).map_err(|_| CCompileError::LayoutOverflow)
    }

    fn layout(&mut self, ty: TypeId) -> Result<Layout> {
        self.layout_at(ty, 0)
    }

    fn layout_at(&mut self, ty: TypeId, depth: usize) -> Result<Layout> {
        let size = match self.get(ty) {
            Type::Bool => 1,
            Type::Int { bits, .. } => bits / 8,
            Type::Pointer(_) => 8,
            Type::Array(elem, len) if len != 0 && depth < blaze_c_front::MOST_DEPTH => {
                let elem = self.layout_at(elem, depth + 1)?;
                return Ok(Layout {
                    size: elem.size.checked_mul(len).ok_or(CCompileError::LayoutOverflow)?,
                    align: elem.align,
                });
            }
            Type::Record(record) => {
                let mut end = 0;
                let mut align = 1;
                for &field in self.list(record)? {
                    let (_, layout, offset) = self.field_layout(field, end, depth + 1)?;
                    end = offset.checked_add(layout.size).ok_or(CCompileError::LayoutOverflow)?;
                    align = align.max(layout.align);
                }
                if end == 0 {
                    return Err(unsupported(record, "empty or incomplete struct"));
                }
                return Ok(Layout { size: align_up(end, align)?, align });
            }
            _ => return Err(unsupported(NodeId::NONE, "type has no complete object layout")),
        };
        Ok(Layout { size, align: size })
    }

    fn field_layout(&mut self, field: NodeId, end: u32, depth: usize) -> Result<(TypeId, Layout, u32)> {
        let row = self.row(field)?;
        if row.kind != N::FieldDecl || row.flags != 0 || depth >= blaze_c_front::MOST_DEPTH {
            return Err(unsupported(field, "unsupported struct field or recursive struct layout"));
        }
        let &(_, ty) = self.fields.iter().find(|&&(id, _)| id == field)
            .ok_or_else(|| unsupported(field, "incomplete struct field type"))?;
        let ty = ty?;
        let layout = self.layout_at(ty, depth + 1)?;
        Ok((ty, layout, align_up(end, layout.align)?))
    }

    fn member(&mut self, record: TypeId, name: Sym, id: NodeId) -> Result<(TypeId, u32)> {
        let Type::Record(record) = self.get(record) else {
            return Err(unsupported(id, "member access needs a struct"));
        };
        let mut end = 0;
        for &field in self.list(record)? {
            let (ty, layout, offset) = self.field_layout(field, end, 0)?;
            if self.row(field)?.lhs == name.0 {
                return Ok((ty, offset));
            }
            end = offset.checked_add(layout.size).ok_or(CCompileError::LayoutOverflow)?;
        }
        Err(CCompileError::UnknownName(name))
    }

    fn air(&self, ty: TypeId) -> Result<Ty> {
        match self.get(ty) {
            Type::Void => Ok(Ty::NONE),
            Type::Bool => Ok(Ty::I8),
            Type::Int { bits, .. } => Ty::int(bits).ok_or(CCompileError::LayoutOverflow),
            Type::Pointer(_) => Ok(Ty::PTR),
            _ => Err(unsupported(NodeId::NONE, "aggregate value requires an lvalue")),
        }
    }

    fn decay(&mut self, ty: TypeId) -> TypeId {
        match self.get(ty) {
            Type::Array(elem, _) => self.intern(Type::Pointer(elem)),
            _ => ty,
        }
    }
}

#[derive(Clone, Copy)]
struct Parameter {
    node: NodeId,
    name: Sym,
    ty: TypeId,
}

struct Function<'a> {
    decl: FnDecl,
    mode: CSafetyMode,
    params: Vec<Parameter, Alloc<'a>>,
    abi: Vec<Param, Alloc<'a>>,
    return_type: TypeId,
    return_air: Ty,
    returns_bounds: bool,
}

impl<'a> Function<'a> {
    fn new(decl: FnDecl, default: CSafetyMode, types: &mut Types<'_, '_, 'a>, alloc: Alloc<'a>) -> Result<Self> {
        let mode = decl.safety.unwrap_or(default);
        let return_type = types.resolve(decl.ret_ty)?;
        let return_air = types.air(return_type)?;
        let returns_bounds = mode == CSafetyMode::CheckedPointers && return_air == Ty::PTR;
        let param_list = types.ast.list(decl.params);
        let mut abi = Vec::with_capacity_in(param_list.len().saturating_mul(3).saturating_add(2), alloc);
        let mut params = Vec::with_capacity_in(param_list.len(), alloc);
        if returns_bounds {
            // A checked pointer return writes its two bounds through caller-owned slots.
            abi.extend_from_slice(&[Param::of(Ty::PTR); 2]);
        }
        for &node in param_list {
            let row = types.row(node)?;
            if row.flags != 0 {
                return Err(unsupported(node, "variadic functions"));
            }
            let ty = types.resolve(NodeId(row.rhs))?;
            let ty = types.decay(ty);
            let air = types.air(ty)?;
            if air == Ty::NONE && decl.params.len == 1 && Sym(row.lhs).is_none() {
                continue;
            }
            if air == Ty::NONE {
                return Err(unsupported(node, "void parameter"));
            }
            params.push(Parameter { node, name: Sym(row.lhs), ty });
            abi.push(Param::of(air));
            if mode == CSafetyMode::CheckedPointers && air == Ty::PTR {
                abi.extend_from_slice(&[Param::of(Ty::PTR); 2]);
            }
        }
        Ok(Self { decl, mode, params, abi, return_type, return_air, returns_bounds })
    }

    fn signature(&self, b: &mut Builder<Alloc<'a>>) -> SigId {
        let ret = [Param::of(self.return_air)];
        let rets = if self.return_air == Ty::NONE { &ret[..0] } else { &ret[..] };
        b.sig(Conv::C, Variadic::No, &self.abi, rets)
    }
}

#[derive(Clone, Copy)]
struct Bounds {
    base: Value,
    end: Value,
}

#[derive(Clone, Copy)]
struct Expr {
    value: Value,
    ty: TypeId,
    bounds: Option<Bounds>,
    null_constant: bool,
}

impl Expr {
    fn scalar(value: Value, ty: TypeId) -> Self {
        Self { value, ty, bounds: None, null_constant: false }
    }
}

#[derive(Clone, Copy)]
struct Place {
    addr: Expr,
    ty: TypeId,
    companions: Option<[Value; 2]>,
    direct: bool,
}

#[derive(Clone, Copy)]
struct Local {
    ty: TypeId,
    slot: SlotId,
    companions: Option<[SlotId; 2]>,
    size: u32,
}

#[derive(Clone, Copy)]
struct LoopTargets {
    next: Block,
    exit: Block,
    locals: usize,
    continued: bool,
    broken: bool,
}

struct Lower<'l, 's, 'id, 'a, P> {
    types: &'l mut Types<'s, 'id, 'a>,
    functions: &'l [Function<'a>],
    current: &'l Function<'a>,
    b: Builder<Alloc<'a>>,
    stats: &'l mut CCompilationStats,
    slots: Vec<(NodeId, Local), Alloc<'a>>,
    locals: Vec<(Sym, Local), Alloc<'a>>,
    callee_refs: Vec<(RefId, usize), Alloc<'a>>,
    loop_targets: Option<LoopTargets>,
    return_bounds: Option<[Value; 2]>,
    call_bounds: Option<[Value; 2]>,
    expr_depth: usize,
    policy: PhantomData<P>,
}

impl<'l, 's, 'id, 'a, P: CSafetyPolicy> Lower<'l, 's, 'id, 'a, P> {
    fn new(
        types: &'l mut Types<'s, 'id, 'a>,
        functions: &'l [Function<'a>],
        current: &'l Function<'a>,
        stats: &'l mut CCompilationStats,
        alloc: Alloc<'a>,
    ) -> Self {
        Self {
            types, functions, current, stats,
            b: Builder::new_in(64, alloc),
            slots: Vec::new_in(alloc),
            locals: Vec::new_in(alloc),
            callee_refs: Vec::new_in(alloc),
            loop_targets: None,
            return_bounds: None,
            call_bounds: None,
            expr_depth: 0,
            policy: PhantomData,
        }
    }

    fn checked(&self) -> bool {
        self.current.mode == CSafetyMode::CheckedPointers
    }

    fn block(&mut self) -> Block {
        self.b.create_block(BlockKind::Normal)
    }

    fn jump(&mut self, to: Block) {
        self.b.jump((to, &[]));
    }

    fn branch(&mut self, condition: Value, yes: Block, no: Block) {
        self.b.br(FLAGS, condition, (yes, &[]), (no, &[]));
    }

    fn jump_if_open(&mut self, to: Block) -> bool {
        let open = !self.b.is_ended();
        if open {
            self.jump(to);
        }
        open
    }

    fn guard(&mut self, valid: Value, code: u32) {
        let next = self.block();
        let trap = self.b.create_block(BlockKind::Cold);
        self.branch(valid, next, trap);
        self.b.begin(trap);
        self.b.trap(code);
        self.b.begin(next);
    }

    fn plan_local(&mut self, node: NodeId, ty: TypeId) -> Result<()> {
        let size = self.types.layout(ty)?.size;
        let slot = self.b.slot(size, 3, SlotKind::Temp);
        let companions = if self.checked() && matches!(self.types.get(ty), Type::Pointer(_)) {
            Some([self.b.slot(8, 3, SlotKind::Temp), self.b.slot(8, 3, SlotKind::Temp)])
        } else {
            None
        };
        self.slots.push((node, Local { ty, slot, companions, size }));
        Ok(())
    }

    fn start_local(&mut self, local: Local) {
        self.b.slot_live(local.slot);
        if let Some([base, end]) = local.companions {
            self.b.slot_live(base);
            self.b.slot_live(end);
        }
    }

    fn end_locals(&mut self, first: usize) {
        for &(_, local) in self.locals[first..].iter().rev() {
            self.b.slot_dead(local.slot);
            if let Some([base, end]) = local.companions {
                self.b.slot_dead(base);
                self.b.slot_dead(end);
            }
        }
    }

    fn variable_type(&mut self, id: NodeId, ty: NodeId, init: NodeId) -> Result<TypeId> {
        let ty = self.types.resolve(ty)?;
        if let Type::Array(elem, 0) = self.types.get(ty) {
            let init = self.types.row(init)?;
            if init.kind != N::ExprInitList || init.rhs == 0 {
                return Err(unsupported(id, "incomplete local array"));
            }
            return Ok(self.types.intern(Type::Array(elem, init.rhs)));
        }
        Ok(ty)
    }

    fn plan_stmt(&mut self, id: NodeId) -> Result<()> {
        if id.is_none() {
            return Ok(());
        }
        let row = self.types.row(id)?;
        match row.kind {
            N::StmtCompound => {
                let scope = self.types.names.len();
                for &child in self.types.list(id)? {
                    self.plan_stmt(child)?;
                }
                self.types.names.truncate(scope);
            }
            N::RecordDecl | N::TypedefDecl => self.types.declare(row)?,
            N::VarDecl => {
                let decl = self.types.ast.var_decl(id).ok_or(CCompileError::InvalidAst(id))?;
                if decl.flags & (DeclFlags::STATIC | DeclFlags::EXTERN | DeclFlags::VOLATILE) != 0 {
                    return Err(unsupported(id, "local storage class or volatile access"));
                }
                let ty = self.variable_type(id, decl.ty, decl.init)?;
                self.plan_local(id, ty)?;
            }
            N::StmtIf => {
                let [yes, no] = self.types.words(row)?;
                self.plan_stmt(NodeId(yes))?;
                self.plan_stmt(NodeId(no))?;
            }
            N::StmtWhile => self.plan_stmt(NodeId(row.rhs))?,
            N::StmtDoWhile => self.plan_stmt(NodeId(row.lhs))?,
            N::StmtFor => {
                let scope = self.types.names.len();
                let [_, _, body] = self.types.words(row)?;
                self.for_init(NodeId(row.lhs), Self::plan_stmt)?;
                self.plan_stmt(NodeId(body))?;
                self.types.names.truncate(scope);
            }
            N::StmtAsm if self.current.mode == CSafetyMode::LeanSfi => return Err(CCompileError::ForbiddenInLeanSfi { node: id }),
            N::StmtAsm => return Err(unsupported(id, "inline assembly has no Stage B representation in the C AST")),
            _ => {}
        }
        Ok(())
    }

    fn for_init(&mut self, id: NodeId, lower: fn(&mut Self, NodeId) -> Result<()>) -> Result<()> {
        if id.is_none() {
            return Ok(());
        }
        if self.types.row(id)?.kind == N::StmtCompound {
            for &decl in self.types.list(id)? {
                lower(self, decl)?;
            }
        } else {
            lower(self, id)?;
        }
        Ok(())
    }

    fn function(&mut self) -> Result<()> {
        let entry = self.block();
        self.b.begin(entry);
        let sig = self.current.signature(&mut self.b);
        self.b.set_signature(sig);
        let mut arguments = Vec::new_in(*self.slots.allocator());
        for param in &self.current.abi {
            arguments.push(self.b.param(param.ty));
        }

        for &param in &self.current.params {
            self.plan_local(param.node, param.ty)?;
        }
        self.plan_stmt(self.current.decl.body)?;
        if self.functions.iter().any(|f| f.returns_bounds) {
            let base = self.b.slot(8, 3, SlotKind::Temp);
            let end = self.b.slot(8, 3, SlotKind::Temp);
            self.b.slot_live(base);
            self.b.slot_live(end);
            self.call_bounds = Some([self.b.slot_addr(base), self.b.slot_addr(end)]);
        }
        let mut index = 0;
        if self.current.returns_bounds {
            self.return_bounds = Some([arguments[0], arguments[1]]);
            index = 2;
        }
        for &param in &self.current.params {
            let local = self.local_slot(param.node)?;
            self.start_local(local);
            let mut value = Expr::scalar(arguments[index], param.ty);
            index += 1;
            if local.companions.is_some() {
                value.bounds = Some(Bounds { base: arguments[index], end: arguments[index + 1] });
                index += 2;
            }
            let place = self.local_place(local);
            self.store(place, value)?;
            self.locals.push((param.name, local));
        }
        self.stmt(self.current.decl.body)?;
        if !self.b.is_ended() {
            if self.current.return_air == Ty::NONE {
                self.b.ret(&[]);
            } else if self.types.interner.get_bytes(self.current.decl.name) == b"main" && self.current.return_air == Ty::I32 {
                let zero = self.b.iconst(Ty::I32, 0);
                self.b.ret(&[zero]);
            } else {
                self.b.unreachable();
            }
        }
        Ok(())
    }

    fn local_slot(&self, node: NodeId) -> Result<Local> {
        self.slots.iter().find(|&&(id, _)| id == node).map(|&(_, slot)| slot)
            .ok_or(CCompileError::InvalidAst(node))
    }

    fn local(&self, name: Sym) -> Option<Local> {
        self.locals.iter().rev().find(|&&(sym, _)| sym == name).map(|&(_, local)| local)
    }

    fn stmt(&mut self, id: NodeId) -> Result<()> {
        if id.is_none() || self.b.is_ended() {
            return Ok(());
        }
        let row = self.types.row(id)?;
        match row.kind {
            N::StmtCompound => {
                let vars = self.locals.len();
                let names = self.types.names.len();
                for &child in self.types.list(id)? {
                    self.stmt(child)?;
                }
                if !self.b.is_ended() {
                    self.end_locals(vars);
                }
                self.locals.truncate(vars);
                self.types.names.truncate(names);
            }
            N::RecordDecl | N::TypedefDecl => self.types.declare(row)?,
            N::VarDecl => {
                let decl = self.types.ast.var_decl(id).ok_or(CCompileError::InvalidAst(id))?;
                let local = self.local_slot(id)?;
                self.start_local(local);
                self.locals.push((decl.name, local));
                if decl.init.is_some() {
                    let place = self.local_place(local);
                    self.initialize(place, decl.init)?;
                }
            }
            N::StmtExpr => { self.expr(NodeId(row.lhs))?; }
            N::StmtEmpty => {}
            N::StmtReturn => {
                let expr = NodeId(row.lhs);
                if self.current.return_air == Ty::NONE {
                    if expr.is_some() {
                        let value = self.expr(expr)?;
                        if self.types.get(value.ty) != Type::Void {
                            return Err(unsupported(id, "value returned by a void function"));
                        }
                    }
                    self.b.ret(&[]);
                } else {
                    let value = self.expr(expr)?;
                    let value = self.cast(value, self.current.return_type, id)?;
                    if let Some([base, end]) = self.return_bounds {
                        let bounds = value.bounds.ok_or(CCompileError::MissingProvenance)?;
                        self.store_value(base, bounds.base);
                        self.store_value(end, bounds.end);
                    }
                    self.b.ret(&[value.value]);
                }
            }
            N::StmtIf => {
                let [yes, no] = self.types.words(row)?;
                let value = self.expr(NodeId(row.lhs))?;
                let condition = self.truth(value, id)?;
                let then_block = self.block();
                let else_block = self.block();
                let join = self.block();
                self.branch(condition, then_block, else_block);
                self.b.begin(then_block);
                self.stmt(NodeId(yes))?;
                let then_open = self.jump_if_open(join);
                self.b.begin(else_block);
                self.stmt(NodeId(no))?;
                let else_open = self.jump_if_open(join);
                self.b.begin(join);
                if !then_open && !else_open {
                    self.b.unreachable();
                }
            }
            N::StmtWhile => self.loop_stmt(NodeId(row.lhs), NodeId(row.rhs), NodeId::NONE, false)?,
            N::StmtDoWhile => self.loop_stmt(NodeId(row.rhs), NodeId(row.lhs), NodeId::NONE, true)?,
            N::StmtFor => {
                let vars = self.locals.len();
                let names = self.types.names.len();
                let [cond, step, body] = self.types.words(row)?;
                self.for_init(NodeId(row.lhs), Self::stmt)?;
                self.loop_stmt(NodeId(cond), NodeId(body), NodeId(step), false)?;
                if !self.b.is_ended() {
                    self.end_locals(vars);
                }
                self.locals.truncate(vars);
                self.types.names.truncate(names);
            }
            N::StmtBreak | N::StmtContinue => {
                let targets = self.loop_targets.as_mut().ok_or_else(|| unsupported(id, "loop control outside a loop"))?;
                let target = if row.kind == N::StmtBreak {
                    targets.broken = true;
                    targets.exit
                } else {
                    targets.continued = true;
                    targets.next
                };
                let locals = targets.locals;
                self.end_locals(locals);
                self.jump(target);
            }
            _ => return Err(unsupported(id, "unsupported C statement")),
        }
        Ok(())
    }

    fn loop_stmt(&mut self, cond: NodeId, body: NodeId, step: NodeId, post_test: bool) -> Result<()> {
        let test = self.block();
        let work = self.block();
        let increment = if step.is_some() { Some(self.block()) } else { None };
        let exit = self.block();
        let next = increment.unwrap_or(test);
        let outer = self.loop_targets.replace(LoopTargets {
            next, exit, locals: self.locals.len(), continued: false, broken: false,
        });
        if post_test {
            self.jump(work);
        } else {
            self.jump(test);
            self.b.begin(test);
            self.loop_test(cond, work, exit)?;
        }
        self.b.begin(work);
        self.stmt(body)?;
        let body_open = self.jump_if_open(next);
        let targets = core::mem::replace(&mut self.loop_targets, outer)
            .ok_or(CCompileError::InvalidAst(body))?;
        let next_reachable = body_open || targets.continued;
        if let Some(increment) = increment {
            self.b.begin(increment);
            if next_reachable {
                self.expr(step)?;
                self.jump(test);
            } else {
                self.b.unreachable();
            }
        }
        if post_test {
            self.b.begin(test);
            if next_reachable {
                self.loop_test(cond, work, exit)?;
            } else {
                self.b.unreachable();
            }
        }
        self.b.begin(exit);
        if post_test && !next_reachable && !targets.broken {
            self.b.unreachable();
        }
        Ok(())
    }

    fn loop_test(&mut self, cond: NodeId, work: Block, exit: Block) -> Result<()> {
        let test = if cond.is_some() {
            let value = self.expr(cond)?;
            self.truth(value, cond)?
        } else {
            self.b.iconst(Ty::I1, 1)
        };
        self.branch(test, work, exit);
        Ok(())
    }

    fn decompose(&self, ty: TypeId, id: NodeId) -> Result<TypeId> {
        match self.types.get(ty) {
            Type::Pointer(elem) | Type::Array(elem, _) => Ok(elem),
            _ => Err(unsupported(id, "expected a pointer or array")),
        }
    }

    fn value_type(&mut self, id: NodeId) -> Result<TypeId> {
        let ty = self.expr_type(id)?;
        Ok(self.types.decay(ty))
    }

    // Infer sizeof operands without emitting their effects or decaying their outer array.
    fn expr_type(&mut self, id: NodeId) -> Result<TypeId> {
        self.with_expr_depth(id, |this| this.expr_type_inner(id))
    }

    fn expr_type_inner(&mut self, id: NodeId) -> Result<TypeId> {
        let row = self.types.row(id)?;
        let left = NodeId(row.lhs);
        let right = NodeId(row.rhs);
        match row.kind {
            N::ExprIntLit | N::ExprCharLit | N::ExprBoolLit | N::ExprNullptr => self.literal_type(row),
            N::ExprIdent => self.local(Sym(row.lhs)).map(|local| local.ty).ok_or(CCompileError::UnknownName(Sym(row.lhs))),
            N::ExprCast => self.types.resolve(left),
            N::ExprSizeofType | N::ExprSizeofExpr | N::ExprAlignofType => Ok(self.types.intern(SIZE)),
            N::ExprCall => Ok(self.functions[self.find_callee(left)?].return_type),
            N::ExprTernary => self.conditional_type(row),
            N::ExprIndex => {
                let a = self.value_type(left)?;
                let b = self.value_type(right)?;
                if matches!(self.types.get(a), Type::Pointer(_)) {
                    self.integer_promotion(b, id)?;
                    self.decompose(a, id)
                } else {
                    self.integer_promotion(a, id)?;
                    self.decompose(b, id)
                }
            }
            N::ExprMember => {
                let base = self.expr_type(left)?;
                let record = if row.flags == 0 { base } else { self.decompose(base, id)? };
                Ok(self.types.member(record, Sym(row.rhs), id)?.0)
            }
            N::ExprUnary => {
                let op = unary_op(row)?;
                let ty = self.expr_type(left)?;
                match op {
                    U::Deref => self.decompose(ty, id),
                    U::AddrOf => Ok(self.types.intern(Type::Pointer(ty))),
                    U::LogNot => Ok(self.types.intern(INT)),
                    U::Plus | U::Neg | U::BitNot => self.integer_promotion(ty, id),
                    _ => Ok(ty),
                }
            }
            N::ExprBinary => {
                let op = binary_op(row)?;
                let a = self.value_type(left)?;
                let b = self.value_type(right)?;
                if op == B::Assign || compound_op(op).is_some() {
                    return Ok(a);
                }
                match op {
                    B::Comma => Ok(b),
                    B::LogAnd | B::LogOr | B::Eq | B::Ne | B::Lt | B::Le | B::Gt | B::Ge => Ok(self.types.intern(INT)),
                    B::Shl | B::Shr => self.integer_promotion(a, id),
                    B::Add | B::Sub if matches!(self.types.get(a), Type::Pointer(_)) => {
                        self.integer_promotion(b, id)?;
                        Ok(a)
                    }
                    B::Add if matches!(self.types.get(b), Type::Pointer(_)) => {
                        self.integer_promotion(a, id)?;
                        Ok(b)
                    }
                    _ => self.common_integer_type(a, b, id),
                }
            }
            _ => Err(unsupported(id, "unsupported type of C expression")),
        }
    }

    fn with_expr_depth<T>(&mut self, id: NodeId, lower: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        if self.expr_depth >= blaze_c_front::MOST_DEPTH {
            return Err(unsupported(id, "expression nesting exceeds the C front end limit"));
        }
        self.expr_depth += 1;
        let result = lower(self);
        self.expr_depth -= 1;
        result
    }

    fn local_place(&mut self, local: Local) -> Place {
        let value = self.b.slot_addr(local.slot);
        let ty = self.types.intern(Type::Pointer(local.ty));
        let bounds = self.object_bounds(value, local.size);
        let companions = local.companions.map(|[base, end]| [self.b.slot_addr(base), self.b.slot_addr(end)]);
        Place {
            addr: Expr { bounds: Some(bounds), ..Expr::scalar(value, ty) },
            ty: local.ty,
            companions,
            direct: true,
        }
    }

    fn object_bounds(&mut self, base: Value, size: u32) -> Bounds {
        Bounds { base, end: self.offset(base, size) }
    }

    fn offset(&mut self, ptr: Value, offset: u32) -> Value {
        if offset == 0 {
            return ptr;
        }
        let step = self.b.iconst(Ty::I64, u128::from(offset));
        self.b.ptr_add(FLAGS, ptr, step)
    }

    fn address(&mut self, value: Value) -> Value {
        self.b.convert(Op::PtrAddr, FLAGS, Ty::I64, value)
    }

    fn check_nonnull(&mut self, ptr: Expr) {
        if !self.checked() {
            return;
        }
        let zero = self.b.iconst(Ty::I64, 0);
        let addr = self.address(ptr.value);
        let mut valid = self.b.icmp(C::Ne, addr, zero);
        if let Some(bounds) = ptr.bounds {
            let base = self.address(bounds.base);
            let base_present = self.b.icmp(C::Ne, base, zero);
            valid = self.b.binary(Op::And, FLAGS, valid, base_present);
        }
        self.guard(valid, C_TRAP_NULL_DEREF);
        self.stats.c_null_checks_inserted += 1;
    }

    fn check_access(&mut self, place: Place, layout: Layout) -> Result<()> {
        if !self.checked() || place.direct {
            return Ok(());
        }
        let bounds = place.addr.bounds.ok_or(CCompileError::MissingProvenance)?;
        self.check_nonnull(place.addr);
        let addr = self.address(place.addr.value);
        let base = self.address(bounds.base);
        let lower = self.b.icmp(C::Uge, addr, base);
        self.guard(lower, C_TRAP_OOB_LOWER);
        self.stats.c_bounds_checks_inserted += 1;
        if !P::SKIP_UPPER_BOUND_CHECK {
            let end = self.address(bounds.end);
            let before_end = self.b.icmp(C::Ule, addr, end);
            let remaining = self.b.binary(Op::Sub, FLAGS, end, addr);
            let size = self.b.iconst(Ty::I64, u128::from(layout.size));
            let fits = self.b.icmp(C::Uge, remaining, size);
            let upper = self.b.binary(Op::And, FLAGS, before_end, fits);
            self.guard(upper, C_TRAP_OOB_UPPER);
            self.stats.c_bounds_checks_inserted += 1;
        }
        Ok(())
    }

    fn pointer_step(&mut self, ptr: Expr, index: Expr, subtract: bool, id: NodeId) -> Result<Expr> {
        let elem = self.decompose(ptr.ty, id)?;
        let stride = self.types.layout(elem)?.size;
        let index_ty = self.integer_promotion(index.ty, id)?;
        let index = self.cast(index, index_ty, id)?;
        let Type::Int { signed, .. } = self.types.get(index_ty) else {
            return Err(unsupported(id, "pointer offset is not an integer"));
        };
        let extend = if signed { Op::Sext } else { Op::Zext };
        let wide = self.b.convert(extend, FLAGS, Ty::I128, index.value);
        let scale = self.b.iconst(Ty::I128, u128::from(stride));
        let mut delta = self.b.binary(Op::Mul, FLAGS, wide, scale);
        if subtract {
            let zero = self.b.iconst(Ty::I128, 0);
            delta = self.b.binary(Op::Sub, FLAGS, zero, delta);
        }
        if self.checked() {
            self.check_nonnull(ptr);
            let min = self.b.iconst(Ty::I128, i64::MIN as i128 as u128);
            let max = self.b.iconst(Ty::I128, i64::MAX as u128);
            let lower = self.b.icmp(C::Sge, delta, min);
            self.guard(lower, C_TRAP_OOB_LOWER);
            let upper = self.b.icmp(C::Sle, delta, max);
            self.guard(upper, C_TRAP_OOB_UPPER);
            let addr = self.address(ptr.value);
            let addr = self.b.convert(Op::Zext, FLAGS, Ty::I128, addr);
            let next = self.b.binary(Op::Add, FLAGS, addr, delta);
            let zero = self.b.iconst(Ty::I128, 0);
            let max = self.b.iconst(Ty::I128, u128::from(u64::MAX));
            let lower = self.b.icmp(C::Sge, next, zero);
            self.guard(lower, C_TRAP_OOB_LOWER);
            let upper = self.b.icmp(C::Sle, next, max);
            self.guard(upper, C_TRAP_OOB_UPPER);
            self.stats.c_bounds_checks_inserted += 4;
        }
        let delta = self.b.convert(Op::Trunc, FLAGS, Ty::I64, delta);
        let value = self.b.ptr_add(FLAGS, ptr.value, delta);
        Ok(Expr { value, null_constant: false, ..ptr })
    }

    fn indirect(&self, addr: Expr, ty: TypeId) -> Place {
        Place { addr, ty, direct: false, companions: None }
    }

    fn subobject(&mut self, place: Place, ty: TypeId, offset: u32) -> Place {
        let value = self.offset(place.addr.value, offset);
        let addr = Expr { value, ..place.addr };
        Place { addr, ty, direct: place.direct, companions: None }
    }

    fn place(&mut self, id: NodeId) -> Result<Place> {
        self.with_expr_depth(id, |this| this.place_inner(id))
    }

    fn place_inner(&mut self, id: NodeId) -> Result<Place> {
        let row = self.types.row(id)?;
        match row.kind {
            N::ExprIdent => {
                let name = Sym(row.lhs);
                let local = self.local(name).ok_or(CCompileError::UnknownName(name))?;
                Ok(self.local_place(local))
            }
            N::ExprUnary if unary_op(row)? == U::Deref => {
                let addr = self.expr(NodeId(row.lhs))?;
                let ty = self.decompose(addr.ty, id)?;
                Ok(self.indirect(addr, ty))
            }
            N::ExprIndex => {
                let a = self.expr(NodeId(row.lhs))?;
                let b = self.expr(NodeId(row.rhs))?;
                let (ptr, index) = if matches!(self.types.get(a.ty), Type::Pointer(_)) { (a, b) } else { (b, a) };
                let ty = self.decompose(ptr.ty, id)?;
                let addr = self.pointer_step(ptr, index, false, id)?;
                Ok(self.indirect(addr, ty))
            }
            N::ExprMember => {
                let record = if row.flags == 0 {
                    self.place(NodeId(row.lhs))?
                } else {
                    let addr = self.expr(NodeId(row.lhs))?;
                    let ty = self.decompose(addr.ty, id)?;
                    self.indirect(addr, ty)
                };
                let (ty, offset) = self.types.member(record.ty, Sym(row.rhs), id)?;
                let record_layout = self.types.layout(record.ty)?;
                self.check_access(record, record_layout)?;
                let mut field = self.subobject(record, ty, offset);
                let layout = self.types.layout(ty)?;
                field.addr.bounds = Some(self.object_bounds(field.addr.value, layout.size));
                Ok(field)
            }
            _ => Err(unsupported(id, "expected a C lvalue")),
        }
    }

    fn load(&mut self, place: Place) -> Result<Expr> {
        let layout = self.types.layout(place.ty)?;
        self.check_access(place, layout)?;
        let Type::Array(..) = self.types.get(place.ty) else {
            let ty = self.types.air(place.ty)?;
            let bounds = if let Some([base, end]) = place.companions {
                Some(Bounds {
                    base: self.b.load(Ty::PTR, FLAGS, base, 0, MemAttrs::aligned(3)),
                    end: self.b.load(Ty::PTR, FLAGS, end, 0, MemAttrs::aligned(3)),
                })
            } else if self.checked() && ty == Ty::PTR {
                return Err(CCompileError::MissingProvenance);
            } else {
                None
            };
            let value = self.b.load(ty, FLAGS, place.addr.value, 0, MemAttrs::aligned(layout.align.trailing_zeros() as u8));
            return Ok(Expr { bounds, ..Expr::scalar(value, place.ty) });
        };
        let ty = self.types.decay(place.ty);
        let bounds = Some(self.object_bounds(place.addr.value, layout.size));
        Ok(Expr { ty, bounds, ..place.addr })
    }

    fn store_value(&mut self, addr: Value, value: Value) {
        self.b.store(FLAGS, value, addr, 0, MemAttrs::aligned(3));
    }

    fn store(&mut self, place: Place, value: Expr) -> Result<()> {
        let air = self.types.air(place.ty)?;
        let layout = self.types.layout(place.ty)?;
        if air != self.types.air(value.ty)? || air == Ty::NONE {
            return Err(unsupported(NodeId::NONE, "invalid C store type"));
        }
        self.check_access(place, layout)?;
        if let Some([base, end]) = place.companions {
            let bounds = value.bounds.ok_or(CCompileError::MissingProvenance)?;
            self.store_value(base, bounds.base);
            self.store_value(end, bounds.end);
        } else if self.checked() && air == Ty::PTR {
            return Err(CCompileError::MissingProvenance);
        }
        self.b.store(FLAGS, value.value, place.addr.value, 0, MemAttrs::aligned(layout.align.trailing_zeros() as u8));
        Ok(())
    }

    fn initialize(&mut self, place: Place, id: NodeId) -> Result<()> {
        let row = self.types.row(id)?;
        if row.kind != N::ExprInitList {
            let value = self.expr(id)?;
            let value = self.cast(value, place.ty, id)?;
            return self.store(place, value);
        }
        let items = self.types.list(id)?;
        match self.types.get(place.ty) {
            Type::Array(elem, len) => {
                if items.len() > len as usize {
                    return Err(unsupported(id, "excess array initializers"));
                }
                self.clear_aggregate(place)?;
                let stride = self.types.layout(elem)?.size;
                for (index, &init) in items.iter().enumerate() {
                    let elem = self.subobject(place, elem, index as u32 * stride);
                    self.initialize(elem, init)?;
                }
            }
            Type::Record(record) => {
                let fields = self.types.list(record)?;
                if items.len() > fields.len() {
                    return Err(unsupported(id, "excess struct initializers"));
                }
                self.clear_aggregate(place)?;
                let mut end = 0;
                for (&field, &init) in fields.iter().zip(items) {
                    let (ty, layout, offset) = self.types.field_layout(field, end, 0)?;
                    let field = self.subobject(place, ty, offset);
                    self.initialize(field, init)?;
                    end = offset + layout.size;
                }
            }
            _ => match *items {
                [item] => self.initialize(place, item)?,
                _ => return Err(unsupported(id, "expected one scalar initializer")),
            },
        }
        Ok(())
    }

    fn clear_aggregate(&mut self, place: Place) -> Result<()> {
        let layout = self.types.layout(place.ty)?;
        let size = self.b.iconst(Ty::I64, u128::from(layout.size));
        let zero = self.b.iconst(Ty::I8, 0);
        self.b.bulk(Op::Memset, FLAGS, place.addr.value, zero, size, MemAttrs::aligned(layout.align.trailing_zeros() as u8));
        Ok(())
    }

    fn find_callee(&self, id: NodeId) -> Result<usize> {
        let target = self.types.row(id)?;
        if target.kind != N::ExprIdent || self.local(Sym(target.lhs)).is_some() {
            return Err(unsupported(id, "indirect C calls"));
        }
        let name = Sym(target.lhs);
        self.functions.iter().position(|f| f.decl.name == name).ok_or(CCompileError::UnknownName(name))
    }

    fn call(&mut self, row: NodeRow) -> Result<Expr> {
        let index = self.find_callee(NodeId(row.lhs))?;
        let callee = &self.functions[index];
        let args = self.types.list(row.id)?;
        if args.len() != callee.params.len() {
            return Err(unsupported(row.id, "C argument count differs from the declaration"));
        }
        let mut values = Vec::with_capacity_in(
            args.len().saturating_mul(3).saturating_add(2),
            *self.callee_refs.allocator(),
        );
        if callee.returns_bounds {
            let slots = self.call_bounds.ok_or(CCompileError::MissingProvenance)?;
            values.extend_from_slice(&slots);
        }
        for (&arg, param) in args.iter().zip(&callee.params) {
            let value = self.expr(arg)?;
            let value = self.cast(value, param.ty, arg)?;
            values.push(value.value);
            if callee.mode == CSafetyMode::CheckedPointers && matches!(self.types.get(param.ty), Type::Pointer(_)) {
                let bounds = value.bounds.ok_or(CCompileError::MissingProvenance)?;
                values.extend_from_slice(&[bounds.base, bounds.end]);
            }
        }
        let reference = if let Some(&(reference, _)) = self.callee_refs.iter().find(|&&(_, target)| target == index) {
            reference
        } else {
            let reference = self.b.reference(RefKind::Func, u32::try_from(index).map_err(|_| CCompileError::LayoutOverflow)?);
            self.callee_refs.push((reference, index));
            reference
        };
        let sig = callee.signature(&mut self.b);
        let value = self.b.call(FLAGS, reference, sig, &values);
        let bounds = if callee.returns_bounds {
            let [base, end] = self.call_bounds.ok_or(CCompileError::MissingProvenance)?;
            Some(Bounds {
                base: self.b.load(Ty::PTR, FLAGS, base, 0, MemAttrs::aligned(3)),
                end: self.b.load(Ty::PTR, FLAGS, end, 0, MemAttrs::aligned(3)),
            })
        } else {
            None
        };
        Ok(Expr { bounds, ..Expr::scalar(value, callee.return_type) })
    }
}
