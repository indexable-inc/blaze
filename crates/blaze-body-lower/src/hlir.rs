//! Direct structured RVSDG lowering from checked Rust bodies (`BodyView` + `Checked` + `BodyFacts`)
//! to verified [`blaze_hlir::HlirModule`].
//!
//! Preserves structured control flow directly without a flat CFG or Relooper:
//! - `Expr::If` -> [`NodeKind::If`] (threading modified outer locals + linear [`HlirTy::State`])
//! - `Expr::Loop` (`while cond { body }` desugaring & leading-break loops) -> [`NodeKind::While`]
//! - `Expr::Match` on integer discriminants -> [`NodeKind::Switch`]
//! - Slice reads (`a[i]`) / writes (`out[i] = v`) -> [`NodeKind::Load`] / [`NodeKind::Store`]
//! - GPU builtins (`gpu_global_id_x/y/z`, `gpu_local_id_x/y/z`, `gpu_workgroup_id_x/y/z`,
//!   `gpu_num_workgroups_x/y/z`, `workgroup_barrier`) -> [`NodeKind::GpuThreadId`],
//!   [`NodeKind::GpuBuiltin`], [`NodeKind::Barrier`] with exact [`Uniformity`] propagation.
//! - Strictly `#![no_std]`, zero `unsafe`, zero ambient allocation, zero leaks on both `Ok` and
//!   `Err` paths via [`LinearGuard`].

use core::alloc::Allocator;

use blaze_hlir::{
    AddrSpace, BinaryOp, EffectMask, GpuBuiltinKind, HlirModule, HlirTy, HlirVerifyError, NodeId,
    NodeKind, NumericPolicy, RegionId, RegionKind, ScalarTy, SwitchArm, UnaryOp, Uniformity,
    ValId, VerifiedHlir, verify_module,
};
use blaze_own::{BrandedAlloc, LinearGuard, UnmanagedVec};
use blaze_typeck::{
    BinOp, BodyView, Checked, Expr, ExprId, FloatTy, IntTy, List, Lit, Name, PNode, PTy, PTys,
    Pat, PatId, Stmt, StmtId, UintTy, UnOp,
};

use crate::{At, BodyFacts};

/// Maximum expression/region nesting depth during structured HLIR lowering.
const MAX_DEPTH: usize = 64;

// Precomputed stable identifier hashes for GPU & math builtins (`const fn Name::of`).
const NAME_GPU_GLOBAL_ID_X: Name = Name::of("gpu_global_id_x");
const NAME_GPU_GLOBAL_ID_Y: Name = Name::of("gpu_global_id_y");
const NAME_GPU_GLOBAL_ID_Z: Name = Name::of("gpu_global_id_z");
const NAME_GPU_LOCAL_ID_X: Name = Name::of("gpu_local_id_x");
const NAME_GPU_LOCAL_ID_Y: Name = Name::of("gpu_local_id_y");
const NAME_GPU_LOCAL_ID_Z: Name = Name::of("gpu_local_id_z");
const NAME_GPU_WORKGROUP_ID_X: Name = Name::of("gpu_workgroup_id_x");
const NAME_GPU_WORKGROUP_ID_Y: Name = Name::of("gpu_workgroup_id_y");
const NAME_GPU_WORKGROUP_ID_Z: Name = Name::of("gpu_workgroup_id_z");
const NAME_GPU_NUM_WORKGROUPS_X: Name = Name::of("gpu_num_workgroups_x");
const NAME_GPU_NUM_WORKGROUPS_Y: Name = Name::of("gpu_num_workgroups_y");
const NAME_GPU_NUM_WORKGROUPS_Z: Name = Name::of("gpu_num_workgroups_z");
const NAME_WORKGROUP_BARRIER: Name = Name::of("workgroup_barrier");

const NAME_ABS: Name = Name::of("abs");
const NAME_SQRT: Name = Name::of("sqrt");
const NAME_EXP: Name = Name::of("exp");
const NAME_SIN: Name = Name::of("sin");
const NAME_COS: Name = Name::of("cos");
const NAME_FLOOR: Name = Name::of("floor");
const NAME_FRACT: Name = Name::of("fract");
const NAME_RSQRT: Name = Name::of("rsqrt");
const NAME_MIN: Name = Name::of("min");
const NAME_MAX: Name = Name::of("max");
const NAME_POW: Name = Name::of("pow");
const NAME_POWF: Name = Name::of("powf");
const NAME_ATAN2: Name = Name::of("atan2");

/// Typed error returned by [`lower_to_hlir`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum HlirLowerError {
    /// Checked body or type tables are malformed or missing an expected row.
    Malformed { at: At, what: &'static str },
    /// Expression, pattern, or control-flow form is not supported by structured HLIR lowering.
    Unsupported { at: At, what: &'static str },
    /// Nesting depth exceeded [`MAX_DEPTH`].
    NestingTooDeep { limit: usize },
    /// Literal value was not supplied by [`BodyFacts`].
    MissingLiteral { expr: ExprId },
    /// Unsupported scalar, pointer, or parameter type in HLIR.
    UnsupportedType { at: At, what: &'static str },
    /// Referenced local variable has no SSA binding in scope.
    UnboundLocal { expr: ExprId, pat: PatId },
    /// Emitted RVSDG failed [`verify_module`] (including [`HlirVerifyError::NonUniformBarrier`]).
    Verify(HlirVerifyError),
}

impl HlirLowerError {
    /// Static human-readable summary of the lowering failure (zero `core::fmt`).
    pub const fn describe(&self) -> &'static str {
        match *self {
            Self::Malformed { what, .. } => what,
            Self::Unsupported { what, .. } => what,
            Self::NestingTooDeep { .. } => "HLIR lower nesting exceeded limit",
            Self::MissingLiteral { .. } => "HLIR lower missing literal value",
            Self::UnsupportedType { what, .. } => what,
            Self::UnboundLocal { .. } => "HLIR lower unbound local",
            Self::Verify(_) => "HLIR verification failed",
        }
    }
}

/// Directly lowers a checked Rust function body into a verified RVSDG [`HlirModule`].
///
/// Guarantees zero leaked bytes in `alloc` on both `Ok` and `Err` returns (including verification
/// failures such as [`HlirVerifyError::NonUniformBarrier`]).
pub fn lower_to_hlir<'id, A: Allocator, F: BodyFacts>(
    body: &BodyView<'_>,
    ck: &Checked<'_>,
    facts: &F,
    name: &str,
    is_gpu_kernel: bool,
    workgroup_size: [u32; 3],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(HlirModule<'id>, VerifiedHlir), HlirLowerError> {
    let mut env = UnmanagedVec::new();
    env.resize(alloc, body.pats.len(), None);

    let lower = HlirLower {
        body,
        ck,
        tys: ck.types.view(),
        facts,
        alloc,
        is_gpu_kernel,
        module: HlirModule::new(),
        env,
    };
    let mut guard = LinearGuard::new(lower, |l: HlirLower<'_, '_, '_, '_, 'id, A, F>| l.free());
    guard.lower_function(name, workgroup_size)?;

    let lower = LinearGuard::dismiss(guard);
    lower.env.free(alloc);
    let mod_guard = LinearGuard::new(lower.module, |m: HlirModule<'id>| m.free(alloc));

    let verified = verify_module(&mod_guard, alloc).map_err(HlirLowerError::Verify)?;
    Ok((LinearGuard::dismiss(mod_guard), verified))
}

struct HlirLower<'a, 'b, 'v, 'c, 'id, A: Allocator, F: BodyFacts> {
    body: &'b BodyView<'v>,
    ck: &'b Checked<'c>,
    tys: PTys<'b>,
    facts: &'b F,
    alloc: &'a BrandedAlloc<'id, A>,
    is_gpu_kernel: bool,
    module: HlirModule<'id>,
    /// Current SSA value per binding pattern (`PatId::ix()`).
    env: UnmanagedVec<'id, Option<ValId>>,
}

impl<'a, 'b, 'v, 'c, 'id, A: Allocator, F: BodyFacts> HlirLower<'a, 'b, 'v, 'c, 'id, A, F> {
    fn free(self) {
        self.env.free(self.alloc);
        self.module.free(self.alloc);
    }

    fn lower_function(
        &mut self,
        name: &str,
        workgroup_size: [u32; 3],
    ) -> Result<(), HlirLowerError> {
        let alloc = self.alloc;
        let mut param_specs = LinearGuard::new(
            UnmanagedVec::new(),
            |v: UnmanagedVec<'id, (HlirTy, Uniformity, EffectMask)>| v.free(alloc),
        );
        let mut param_pats =
            LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, PatId>| v.free(alloc));

        for &p in self.body.params {
            let pat = self.pat(p)?;
            match pat {
                Pat::Bind { sub: None, .. } | Pat::Wild => {}
                _ => {
                    return Err(HlirLowerError::Unsupported {
                        at: At::Pat(p),
                        what: "destructuring parameter pattern in HLIR",
                    });
                }
            }
            let raw_ty = self.pat_ty(p)?;
            let Some(hlir_ty) = self.lower_ty(raw_ty, At::Pat(p))? else {
                continue;
            };
            param_specs.push(alloc, (hlir_ty, Uniformity::Uniform, EffectMask::PURE));
            param_pats.push(alloc, p);
        }

        // Append the function's explicit linear RVSDG State token.
        let state_param_idx = param_specs.len();
        param_specs.push(alloc, (HlirTy::State, Uniformity::Uniform, EffectMask::PURE));

        let root_region =
            self.module.create_region(alloc, RegionKind::FuncRoot, param_specs.as_slice());

        for (i, &p) in param_pats.as_slice().iter().enumerate() {
            let vid = self.region_param(root_region, i, At::Pat(p))?;
            if matches!(self.pat(p)?, Pat::Bind { .. }) {
                self.bind_pat(p, vid);
            }
        }
        let mut cur_state =
            self.region_param(root_region, state_param_idx, At::Expr(self.body.root))?;

        let mut root_nodes =
            LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, NodeId>| v.free(alloc));
        let mut root_eff = EffectMask::PURE;
        let ret_val = self.lower_expr(
            self.body.root,
            &mut root_nodes,
            &mut cur_state,
            &mut root_eff,
            0,
        )?;

        let mut root_results =
            LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, ValId>| v.free(alloc));
        if let Some(rv) = ret_val {
            root_results.push(alloc, rv);
        }
        root_results.push(alloc, cur_state);

        self.module.seal_region(alloc, root_region, root_nodes.as_slice(), root_results.as_slice());
        self.module.push_func(alloc, name, root_region, self.is_gpu_kernel, workgroup_size);
        Ok(())
    }

    // ---- Body/type accessors ----

    #[inline]
    fn expr(&self, e: ExprId) -> Result<Expr, HlirLowerError> {
        self.body.exprs.get(e.ix()).copied().ok_or(HlirLowerError::Malformed {
            at: At::Expr(e),
            what: "expr id out of bounds",
        })
    }

    #[inline]
    fn pat(&self, p: PatId) -> Result<Pat, HlirLowerError> {
        self.body.pats.get(p.ix()).copied().ok_or(HlirLowerError::Malformed {
            at: At::Pat(p),
            what: "pat id out of bounds",
        })
    }

    #[inline]
    fn stmt(&self, s: StmtId, block: ExprId) -> Result<Stmt, HlirLowerError> {
        self.body.stmts.get(s.ix()).copied().ok_or(HlirLowerError::Malformed {
            at: At::Expr(block),
            what: "stmt id out of bounds",
        })
    }

    #[inline]
    fn expr_ty(&self, e: ExprId) -> Result<PTy, HlirLowerError> {
        self.ck.expr_ty.get(e.ix()).copied().ok_or(HlirLowerError::Malformed {
            at: At::Expr(e),
            what: "expr_ty missing",
        })
    }

    #[inline]
    fn pat_ty(&self, p: PatId) -> Result<PTy, HlirLowerError> {
        self.ck.pat_ty.get(p.ix()).copied().ok_or(HlirLowerError::Malformed {
            at: At::Pat(p),
            what: "pat_ty missing",
        })
    }

    #[inline]
    fn node_of(&self, ty: PTy, at: At) -> Result<PNode, HlirLowerError> {
        self.tys.node(ty).map_err(|_| HlirLowerError::Malformed {
            at,
            what: "type id out of bounds",
        })
    }

    #[inline]
    fn bind_pat(&mut self, p: PatId, val: ValId) {
        if let Some(slot) = self.env.as_mut_slice().get_mut(p.ix()) {
            *slot = Some(val);
        }
    }

    #[inline]
    fn lookup_pat(&self, expr: ExprId, p: PatId) -> Result<ValId, HlirLowerError> {
        self.env
            .as_slice()
            .get(p.ix())
            .copied()
            .flatten()
            .ok_or(HlirLowerError::UnboundLocal { expr, pat: p })
    }

    #[inline]
    fn val_unif(&self, v: ValId) -> Uniformity {
        self.module.val_uniformity(v).unwrap_or(Uniformity::ThreadVarying)
    }

    #[inline]
    fn val_ty(&self, v: ValId, at: At) -> Result<HlirTy, HlirLowerError> {
        self.module.val_ty(v).ok_or(HlirLowerError::Malformed {
            at,
            what: "HLIR value id missing",
        })
    }

    fn ptr_space(&self) -> AddrSpace {
        if self.is_gpu_kernel { AddrSpace::Device } else { AddrSpace::Generic }
    }

    fn usize_scalar(&self) -> ScalarTy {
        // GPU targets (WGSL/SPIR-V/MSL) index storage buffers in 32-bit unsigned indices;
        // CPU LIR widens 32-bit indices cleanly to 64-bit offsets during load/store lowering.
        if self.is_gpu_kernel || self.facts.pointer_bits() == Some(32) {
            ScalarTy::U32
        } else {
            ScalarTy::U64
        }
    }

    fn isize_scalar(&self) -> ScalarTy {
        if self.is_gpu_kernel || self.facts.pointer_bits() == Some(32) {
            ScalarTy::I32
        } else {
            ScalarTy::I64
        }
    }

    #[inline]
    fn region_param(&self, region: RegionId, idx: usize, at: At) -> Result<ValId, HlirLowerError> {
        self.module.region_params(region).get(idx).copied().ok_or(HlirLowerError::Malformed {
            at,
            what: "region parameter index out of bounds",
        })
    }

    fn bind_carried_outputs(
        &mut self,
        nid: NodeId,
        carried_pats: &[PatId],
        val_offset: usize,
        at: At,
    ) -> Result<(Option<ValId>, ValId), HlirLowerError> {
        let outs = self.module.node_outputs(nid);
        let ret_val = if val_offset > 0 {
            Some(outs.first().copied().ok_or(HlirLowerError::Malformed {
                at,
                what: "structured node missing value output",
            })?)
        } else {
            None
        };
        for (i, &p) in carried_pats.iter().enumerate() {
            let ov = outs.get(val_offset + i).copied().ok_or(HlirLowerError::Malformed {
                at,
                what: "structured node missing carried local output",
            })?;
            if let Some(slot) = self.env.as_mut_slice().get_mut(p.ix()) {
                *slot = Some(ov);
            }
        }
        let next_state =
            outs.get(val_offset + carried_pats.len()).copied().ok_or(HlirLowerError::Malformed {
                at,
                what: "structured node missing state output",
            })?;
        Ok((ret_val, next_state))
    }

    fn unwrap_pat_ty(&self, mut ty: PTy, at: At) -> Result<PNode, HlirLowerError> {
        for _ in 0..MAX_DEPTH {
            match self.node_of(ty, at)? {
                PNode::Pat(base, _) => ty = base,
                node => return Ok(node),
            }
        }
        Err(HlirLowerError::NestingTooDeep { limit: MAX_DEPTH })
    }

    fn lower_scalar_ty(&self, ty: PTy, at: At) -> Result<Option<ScalarTy>, HlirLowerError> {
        Ok(match self.unwrap_pat_ty(ty, at)? {
            PNode::Bool => Some(ScalarTy::Bool),
            PNode::Int(IntTy::I32) => Some(ScalarTy::I32),
            PNode::Uint(UintTy::U32) => Some(ScalarTy::U32),
            PNode::Int(IntTy::I64) => Some(ScalarTy::I64),
            PNode::Uint(UintTy::U64) => Some(ScalarTy::U64),
            PNode::Int(IntTy::Isize) => Some(self.isize_scalar()),
            PNode::Uint(UintTy::Usize) => Some(self.usize_scalar()),
            PNode::Float(FloatTy::F32) => Some(ScalarTy::F32),
            PNode::Float(FloatTy::F64) => Some(ScalarTy::F64),
            _ => None,
        })
    }

    /// Lowers a checked `PTy` to `Option<HlirTy>` (`None` for unit `()` or `!`).
    fn lower_ty(&self, ty: PTy, at: At) -> Result<Option<HlirTy>, HlirLowerError> {
        match self.unwrap_pat_ty(ty, at)? {
            PNode::Tuple(l) if l.len == 0 => Ok(None),
            PNode::Never => Ok(None),
            PNode::Bool => Ok(Some(HlirTy::BOOL)),
            PNode::Int(IntTy::I32) => Ok(Some(HlirTy::I32)),
            PNode::Uint(UintTy::U32) => Ok(Some(HlirTy::U32)),
            PNode::Int(IntTy::I64) => Ok(Some(HlirTy::I64)),
            PNode::Uint(UintTy::U64) => Ok(Some(HlirTy::U64)),
            PNode::Int(IntTy::Isize) => Ok(Some(HlirTy::Scalar(self.isize_scalar()))),
            PNode::Uint(UintTy::Usize) => Ok(Some(HlirTy::Scalar(self.usize_scalar()))),
            PNode::Float(FloatTy::F32) => Ok(Some(HlirTy::F32)),
            PNode::Float(FloatTy::F64) => Ok(Some(HlirTy::F64)),
            PNode::Ref(_, inner) | PNode::Ptr(_, inner) | PNode::OutRef(inner) => {
                match self.unwrap_pat_ty(inner, at)? {
                    PNode::Slice(elem) | PNode::Array(elem, _) => {
                        let Some(s) = self.lower_scalar_ty(elem, at)? else {
                            return Err(HlirLowerError::UnsupportedType {
                                at,
                                what: "slice/array element must be scalar in HLIR",
                            });
                        };
                        Ok(Some(HlirTy::Ptr { elem: s, space: self.ptr_space() }))
                    }
                    _ => {
                        let Some(s) = self.lower_scalar_ty(inner, at)? else {
                            return Err(HlirLowerError::UnsupportedType {
                                at,
                                what: "pointer target must be scalar or slice in HLIR",
                            });
                        };
                        Ok(Some(HlirTy::Ptr { elem: s, space: self.ptr_space() }))
                    }
                }
            }
            PNode::Slice(elem) | PNode::Array(elem, _) => {
                let Some(s) = self.lower_scalar_ty(elem, at)? else {
                    return Err(HlirLowerError::UnsupportedType {
                        at,
                        what: "slice/array element must be scalar in HLIR",
                    });
                };
                Ok(Some(HlirTy::Ptr { elem: s, space: self.ptr_space() }))
            }
            _ => Err(HlirLowerError::UnsupportedType {
                at,
                what: "type is not a supported HLIR scalar, unit, or slice/buffer pointer",
            }),
        }
    }

    fn emit_node(
        &mut self,
        nodes: &mut UnmanagedVec<'id, NodeId>,
        kind: NodeKind,
        effects: EffectMask,
        uniformity: Uniformity,
        out_specs: &[(HlirTy, Uniformity, EffectMask)],
    ) -> NodeId {
        let nid = self.module.push_node(
            self.alloc,
            kind,
            effects,
            uniformity,
            NumericPolicy::STRICT,
            out_specs,
        );
        nodes.push(self.alloc, nid);
        nid
    }

    fn emit_const_bool(&mut self, nodes: &mut UnmanagedVec<'id, NodeId>, b: bool) -> ValId {
        let nid = self.emit_node(
            nodes,
            NodeKind::ConstBool(b),
            EffectMask::PURE,
            Uniformity::Uniform,
            &[(HlirTy::BOOL, Uniformity::Uniform, EffectMask::PURE)],
        );
        self.module.node_outputs(nid)[0]
    }

    fn emit_const_int(
        &mut self,
        nodes: &mut UnmanagedVec<'id, NodeId>,
        scalar: ScalarTy,
        bits: u128,
        at: At,
    ) -> Result<ValId, HlirLowerError> {
        let [b0, b1, b2, b3, b4, b5, b6, b7, ..] = bits.to_le_bytes();
        match scalar {
            ScalarTy::I32 => {
                let nid = self.emit_node(
                    nodes,
                    NodeKind::ConstI32(i32::from_le_bytes([b0, b1, b2, b3])),
                    EffectMask::PURE,
                    Uniformity::Uniform,
                    &[(HlirTy::I32, Uniformity::Uniform, EffectMask::PURE)],
                );
                Ok(self.module.node_outputs(nid)[0])
            }
            ScalarTy::U32 => {
                let nid = self.emit_node(
                    nodes,
                    NodeKind::ConstU32(u32::from_le_bytes([b0, b1, b2, b3])),
                    EffectMask::PURE,
                    Uniformity::Uniform,
                    &[(HlirTy::U32, Uniformity::Uniform, EffectMask::PURE)],
                );
                Ok(self.module.node_outputs(nid)[0])
            }
            ScalarTy::I64 => {
                let nid = self.emit_node(
                    nodes,
                    NodeKind::ConstI64(i64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7])),
                    EffectMask::PURE,
                    Uniformity::Uniform,
                    &[(HlirTy::I64, Uniformity::Uniform, EffectMask::PURE)],
                );
                Ok(self.module.node_outputs(nid)[0])
            }
            ScalarTy::U64 => {
                let c64 = self.emit_node(
                    nodes,
                    NodeKind::ConstI64(i64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7])),
                    EffectMask::PURE,
                    Uniformity::Uniform,
                    &[(HlirTy::I64, Uniformity::Uniform, EffectMask::PURE)],
                );
                let arg = self.module.node_outputs(c64)[0];
                let cast = self.emit_node(
                    nodes,
                    NodeKind::Unary { op: UnaryOp::Cast(ScalarTy::U64), arg },
                    EffectMask::PURE,
                    Uniformity::Uniform,
                    &[(HlirTy::U64, Uniformity::Uniform, EffectMask::PURE)],
                );
                Ok(self.module.node_outputs(cast)[0])
            }
            _ => Err(HlirLowerError::UnsupportedType {
                at,
                what: "integer literal must have integer scalar type",
            }),
        }
    }

    // ---- Expression lowering ----

    fn lower_expr(
        &mut self,
        mut e: ExprId,
        nodes: &mut UnmanagedVec<'id, NodeId>,
        cur_state: &mut ValId,
        eff: &mut EffectMask,
        mut depth: usize,
    ) -> Result<Option<ValId>, HlirLowerError> {
        let kind = loop {
            if depth >= MAX_DEPTH {
                return Err(HlirLowerError::NestingTooDeep { limit: MAX_DEPTH });
            }
            match self.expr(e)? {
                Expr::Paren(inner) => {
                    e = inner;
                    depth += 1;
                }
                Expr::Return { value: Some(v) } => {
                    e = v;
                    depth += 1;
                }
                Expr::Return { value: None } => return Ok(None),
                other => break other,
            }
        };
        match kind {
            Expr::Local(pat) => Ok(Some(self.lookup_pat(e, pat)?)),

            Expr::Lit(lit) => self.lower_lit(e, lit, nodes),

            Expr::Tuple { elems } if elems.len == 0 => Ok(None),

            Expr::Block { stmts, tail, .. } => {
                self.lower_block(e, stmts, tail, nodes, cur_state, eff, depth + 1)
            }

            Expr::Unary { op, operand } => {
                self.lower_unary(e, op, operand, nodes, cur_state, eff, depth + 1)
            }

            Expr::Binary { op, lhs, rhs } => {
                self.lower_binary(e, op, lhs, rhs, nodes, cur_state, eff, depth + 1)
            }

            Expr::Cast { operand, .. } => {
                self.lower_cast(e, operand, nodes, cur_state, eff, depth + 1)
            }

            Expr::Index { base, index } => {
                self.lower_index_load(e, base, index, nodes, cur_state, eff, depth + 1)
            }

            Expr::Assign { lhs, rhs } => {
                self.lower_assign(e, lhs, rhs, nodes, cur_state, eff, depth + 1)?;
                Ok(None)
            }

            Expr::AssignOp { op, lhs, rhs } => {
                self.lower_assign_op(e, op, lhs, rhs, nodes, cur_state, eff, depth + 1)?;
                Ok(None)
            }

            Expr::Call { callee, args } => {
                self.lower_call(e, callee, args, nodes, cur_state, eff, depth + 1)
            }

            Expr::MethodCall { receiver, name, args, .. } => {
                self.lower_method_call(e, receiver, name, args, nodes, cur_state, eff, depth + 1)
            }

            Expr::If { cond, then, else_ } => {
                self.lower_if(e, cond, then, else_, nodes, cur_state, eff, depth + 1)
            }

            Expr::Loop { body } => {
                self.lower_loop(e, body, nodes, cur_state, eff, depth + 1)?;
                Ok(None)
            }

            Expr::Match { scrutinee, arms } => {
                self.lower_match(e, scrutinee, arms, nodes, cur_state, eff, depth + 1)
            }

            _ => Err(HlirLowerError::Unsupported {
                at: At::Expr(e),
                what: "expression kind not supported by structured HLIR lowering",
            }),
        }
    }

    fn lower_lit(
        &mut self,
        e: ExprId,
        lit: Lit,
        nodes: &mut UnmanagedVec<'id, NodeId>,
    ) -> Result<Option<ValId>, HlirLowerError> {
        match lit {
            Lit::Bool(b) => Ok(Some(self.emit_const_bool(nodes, b))),
            Lit::Int(_) => {
                let bits = self.facts.int_lit(e).ok_or(HlirLowerError::MissingLiteral { expr: e })?;
                let ty = self.expr_ty(e)?;
                let Some(HlirTy::Scalar(scalar)) = self.lower_ty(ty, At::Expr(e))? else {
                    return Err(HlirLowerError::UnsupportedType {
                        at: At::Expr(e),
                        what: "integer literal resolved to non-scalar type",
                    });
                };
                Ok(Some(self.emit_const_int(nodes, scalar, bits, At::Expr(e))?))
            }
            Lit::Float(_) => {
                let bits =
                    self.facts.float_lit(e).ok_or(HlirLowerError::MissingLiteral { expr: e })?;
                let ty = self.expr_ty(e)?;
                let Some(HlirTy::Scalar(scalar)) = self.lower_ty(ty, At::Expr(e))? else {
                    return Err(HlirLowerError::UnsupportedType {
                        at: At::Expr(e),
                        what: "float literal resolved to non-scalar type",
                    });
                };
                match scalar {
                    ScalarTy::F32 => {
                        let [b0, b1, b2, b3, ..] = bits.to_le_bytes();
                        let nid = self.emit_node(
                            nodes,
                            NodeKind::ConstF32(u32::from_le_bytes([b0, b1, b2, b3])),
                            EffectMask::PURE,
                            Uniformity::Uniform,
                            &[(HlirTy::F32, Uniformity::Uniform, EffectMask::PURE)],
                        );
                        Ok(Some(self.module.node_outputs(nid)[0]))
                    }
                    _ => Err(HlirLowerError::UnsupportedType {
                        at: At::Expr(e),
                        what: "only f32 float literals are supported in HLIR",
                    }),
                }
            }
            _ => Err(HlirLowerError::Unsupported {
                at: At::Expr(e),
                what: "non-numeric literal in HLIR",
            }),
        }
    }

    fn lower_block(
        &mut self,
        block: ExprId,
        stmts: List,
        tail: Option<ExprId>,
        nodes: &mut UnmanagedVec<'id, NodeId>,
        cur_state: &mut ValId,
        eff: &mut EffectMask,
        depth: usize,
    ) -> Result<Option<ValId>, HlirLowerError> {
        let stmt_slice =
            self.body.stmt_lists.get(stmts.range()).ok_or(HlirLowerError::Malformed {
                at: At::Expr(block),
                what: "stmt_lists range out of bounds",
            })?;
        for &sid in stmt_slice {
            match self.stmt(sid, block)? {
                Stmt::Item => {}
                Stmt::Expr { expr, .. } => {
                    let _ = self.lower_expr(expr, nodes, cur_state, eff, depth + 1)?;
                }
                Stmt::Let { pat, init, else_, .. } => {
                    if else_.is_some() {
                        return Err(HlirLowerError::Unsupported {
                            at: At::Pat(pat),
                            what: "let-else statement in HLIR",
                        });
                    }
                    let Some(init_e) = init else {
                        continue;
                    };
                    let val = self.lower_expr(init_e, nodes, cur_state, eff, depth + 1)?;
                    match self.pat(pat)? {
                        Pat::Bind { sub: None, .. } => {
                            if let Some(v) = val {
                                self.bind_pat(pat, v);
                            }
                        }
                        Pat::Wild => {}
                        _ => {
                            return Err(HlirLowerError::Unsupported {
                                at: At::Pat(pat),
                                what: "destructuring let pattern in HLIR",
                            });
                        }
                    }
                }
            }
        }
        match tail {
            Some(t) => self.lower_expr(t, nodes, cur_state, eff, depth + 1),
            None => Ok(None),
        }
    }

    fn lower_unary(
        &mut self,
        e: ExprId,
        op: UnOp,
        operand: ExprId,
        nodes: &mut UnmanagedVec<'id, NodeId>,
        cur_state: &mut ValId,
        eff: &mut EffectMask,
        depth: usize,
    ) -> Result<Option<ValId>, HlirLowerError> {
        let Some(arg) = self.lower_expr(operand, nodes, cur_state, eff, depth + 1)? else {
            return Err(HlirLowerError::Malformed {
                at: At::Expr(e),
                what: "unary operand produced no value",
            });
        };
        let arg_ty = self.val_ty(arg, At::Expr(operand))?;
        let arg_u = self.val_unif(arg);
        match op {
            UnOp::Neg => {
                let nid = self.emit_node(
                    nodes,
                    NodeKind::Unary { op: UnaryOp::Neg, arg },
                    EffectMask::PURE,
                    arg_u,
                    &[(arg_ty, arg_u, EffectMask::PURE)],
                );
                Ok(Some(self.module.node_outputs(nid)[0]))
            }
            UnOp::Not => {
                let nid = self.emit_node(
                    nodes,
                    NodeKind::Unary { op: UnaryOp::Not, arg },
                    EffectMask::PURE,
                    arg_u,
                    &[(arg_ty, arg_u, EffectMask::PURE)],
                );
                Ok(Some(self.module.node_outputs(nid)[0]))
            }
            UnOp::Deref => match arg_ty {
                HlirTy::Ptr { elem, .. } => {
                    let res_ty = self.lower_ty(self.expr_ty(e)?, At::Expr(e))?;
                    if matches!(res_ty, Some(HlirTy::Ptr { .. })) {
                        // Dereferencing `&[T]` to `[T]` keeps the underlying buffer pointer.
                        return Ok(Some(arg));
                    }
                    let zero = self.emit_const_int(nodes, ScalarTy::U32, 0, At::Expr(e))?;
                    let nid = self.emit_node(
                        nodes,
                        NodeKind::Load { buf: arg, idx: zero, state: *cur_state },
                        EffectMask::READ_MEM,
                        arg_u,
                        &[
                            (HlirTy::Scalar(elem), arg_u, EffectMask::PURE),
                            (HlirTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
                        ],
                    );
                    let outs = self.module.node_outputs(nid);
                    *cur_state = outs[1];
                    *eff = *eff | EffectMask::READ_MEM;
                    Ok(Some(outs[0]))
                }
                _ => Err(HlirLowerError::Unsupported {
                    at: At::Expr(e),
                    what: "deref of non-pointer in HLIR",
                }),
            },
        }
    }

    fn lower_binary(
        &mut self,
        e: ExprId,
        op: BinOp,
        lhs: ExprId,
        rhs: ExprId,
        nodes: &mut UnmanagedVec<'id, NodeId>,
        cur_state: &mut ValId,
        eff: &mut EffectMask,
        depth: usize,
    ) -> Result<Option<ValId>, HlirLowerError> {
        // Short-circuit `&&` and `||` lower to structured `NodeKind::If`.
        if matches!(op, BinOp::And | BinOp::Or) {
            return self.lower_short_circuit(e, op, lhs, rhs, nodes, cur_state, eff, depth + 1);
        }

        let Some(lv) = self.lower_expr(lhs, nodes, cur_state, eff, depth + 1)? else {
            return Err(HlirLowerError::Malformed {
                at: At::Expr(e),
                what: "binary lhs produced no value",
            });
        };
        let Some(rv) = self.lower_expr(rhs, nodes, cur_state, eff, depth + 1)? else {
            return Err(HlirLowerError::Malformed {
                at: At::Expr(e),
                what: "binary rhs produced no value",
            });
        };
        let hlir_op = map_binop(op).ok_or(HlirLowerError::Unsupported {
            at: At::Expr(e),
            what: "unsupported binary op",
        })?;
        let lt = self.val_ty(lv, At::Expr(lhs))?;
        let out_ty = if hlir_op.is_comparison() { HlirTy::BOOL } else { lt };
        let unif = self.val_unif(lv).join(self.val_unif(rv));
        let nid = self.emit_node(
            nodes,
            NodeKind::Binary { op: hlir_op, lhs: lv, rhs: rv },
            EffectMask::PURE,
            unif,
            &[(out_ty, unif, EffectMask::PURE)],
        );
        Ok(Some(self.module.node_outputs(nid)[0]))
    }

    fn lower_short_circuit(
        &mut self,
        e: ExprId,
        op: BinOp,
        lhs: ExprId,
        rhs: ExprId,
        nodes: &mut UnmanagedVec<'id, NodeId>,
        cur_state: &mut ValId,
        eff: &mut EffectMask,
        depth: usize,
    ) -> Result<Option<ValId>, HlirLowerError> {
        let alloc = self.alloc;
        let Some(cond_val) = self.lower_expr(lhs, nodes, cur_state, eff, depth + 1)? else {
            return Err(HlirLowerError::Malformed {
                at: At::Expr(e),
                what: "short-circuit lhs produced no value",
            });
        };
        let cond_u = self.val_unif(cond_val);

        let mut carried_pats =
            LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, PatId>| v.free(alloc));
        self.collect_assigned_outer_locals(rhs, &mut carried_pats, 0)?;
        sort_dedup_pats(&mut carried_pats);

        let mut in_vals =
            LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, ValId>| v.free(alloc));
        let mut param_specs = LinearGuard::new(
            UnmanagedVec::new(),
            |v: UnmanagedVec<'id, (HlirTy, Uniformity, EffectMask)>| v.free(alloc),
        );
        for &p in carried_pats.as_slice() {
            let v = self.lookup_pat(e, p)?;
            in_vals.push(alloc, v);
            param_specs.push(alloc, (self.val_ty(v, At::Pat(p))?, self.val_unif(v), EffectMask::PURE));
        }
        let state_slot = in_vals.len();
        in_vals.push(alloc, *cur_state);
        param_specs.push(alloc, (HlirTy::State, Uniformity::Uniform, EffectMask::PURE));

        let then_region =
            self.module.create_region(alloc, RegionKind::IfThen, param_specs.as_slice());
        let else_region =
            self.module.create_region(alloc, RegionKind::IfElse, param_specs.as_slice());

        let mut saved =
            LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, Option<ValId>>| v.free(alloc));
        for &p in carried_pats.as_slice() {
            saved.push(alloc, self.env.as_slice().get(p.ix()).copied().flatten());
        }

        let mut rhs_eff = EffectMask::PURE;
        let (then_res_val, else_res_val);

        let mut then_results =
            LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, ValId>| v.free(alloc));
        let mut else_results =
            LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, ValId>| v.free(alloc));

        if op == BinOp::And {
            // `lhs && rhs` => `if lhs { rhs } else { false }`
            for (i, &p) in carried_pats.as_slice().iter().enumerate() {
                let pv = self.region_param(then_region, i, At::Pat(p))?;
                self.bind_pat(p, pv);
            }
            let mut st = self.region_param(then_region, state_slot, At::Expr(e))?;
            let mut r_nodes =
                LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, NodeId>| v.free(alloc));
            let Some(rv) = self.lower_expr(rhs, &mut r_nodes, &mut st, &mut rhs_eff, depth + 1)?
            else {
                return Err(HlirLowerError::Malformed {
                    at: At::Expr(rhs),
                    what: "&& rhs produced no bool value",
                });
            };
            then_res_val = rv;
            then_results.push(alloc, rv);
            for &p in carried_pats.as_slice() {
                then_results.push(alloc, self.lookup_pat(e, p)?);
            }
            then_results.push(alloc, st);
            self.module.seal_region(alloc, then_region, r_nodes.as_slice(), then_results.as_slice());

            let mut e_nodes =
                LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, NodeId>| v.free(alloc));
            let f_val = self.emit_const_bool(&mut e_nodes, false);
            else_res_val = f_val;
            let else_state_out = self.region_param(else_region, state_slot, At::Expr(e))?;
            else_results.push(alloc, f_val);
            for &pv in self.module.region_params(else_region).iter().take(carried_pats.len()) {
                else_results.push(alloc, pv);
            }
            else_results.push(alloc, else_state_out);
            self.module.seal_region(alloc, else_region, e_nodes.as_slice(), else_results.as_slice());
        } else {
            // `lhs || rhs` => `if lhs { true } else { rhs }`
            let mut t_nodes =
                LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, NodeId>| v.free(alloc));
            let t_val = self.emit_const_bool(&mut t_nodes, true);
            then_res_val = t_val;
            let then_state_out = self.region_param(then_region, state_slot, At::Expr(e))?;
            then_results.push(alloc, t_val);
            for &pv in self.module.region_params(then_region).iter().take(carried_pats.len()) {
                then_results.push(alloc, pv);
            }
            then_results.push(alloc, then_state_out);
            self.module.seal_region(alloc, then_region, t_nodes.as_slice(), then_results.as_slice());

            for (i, &p) in carried_pats.as_slice().iter().enumerate() {
                let pv = self.region_param(else_region, i, At::Pat(p))?;
                self.bind_pat(p, pv);
            }
            let mut st = self.region_param(else_region, state_slot, At::Expr(e))?;
            let mut r_nodes =
                LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, NodeId>| v.free(alloc));
            let Some(rv) = self.lower_expr(rhs, &mut r_nodes, &mut st, &mut rhs_eff, depth + 1)?
            else {
                return Err(HlirLowerError::Malformed {
                    at: At::Expr(rhs),
                    what: "|| rhs produced no bool value",
                });
            };
            else_res_val = rv;
            else_results.push(alloc, rv);
            for &p in carried_pats.as_slice() {
                else_results.push(alloc, self.lookup_pat(e, p)?);
            }
            else_results.push(alloc, st);
            self.module.seal_region(alloc, else_region, r_nodes.as_slice(), else_results.as_slice());
        }

        // Restore saved env slots before updating with `If` node outputs.
        for (&p, &old) in carried_pats.as_slice().iter().zip(saved.as_slice()) {
            if let Some(slot) = self.env.as_mut_slice().get_mut(p.ix()) {
                *slot = old;
            }
        }

        let mut out_specs = LinearGuard::new(
            UnmanagedVec::new(),
            |v: UnmanagedVec<'id, (HlirTy, Uniformity, EffectMask)>| v.free(alloc),
        );
        let bool_u = cond_u.join(self.val_unif(then_res_val)).join(self.val_unif(else_res_val));
        out_specs.push(alloc, (HlirTy::BOOL, bool_u, EffectMask::PURE));
        for (&tv, &ev) in then_results
            .as_slice()
            .iter()
            .skip(1)
            .zip(else_results.as_slice().iter().skip(1))
            .take(carried_pats.len())
        {
            let ty = self.val_ty(tv, At::Expr(e))?;
            let u = cond_u.join(self.val_unif(tv)).join(self.val_unif(ev));
            out_specs.push(alloc, (ty, u, EffectMask::PURE));
        }
        out_specs.push(alloc, (HlirTy::State, Uniformity::Uniform, rhs_eff));

        let inputs_range = self.module.push_val_list(alloc, in_vals.as_slice());
        let if_nid = self.emit_node(
            nodes,
            NodeKind::If { cond: cond_val, inputs: inputs_range, then_region, else_region },
            rhs_eff,
            cond_u,
            out_specs.as_slice(),
        );
        let (out_bool, next_state) =
            self.bind_carried_outputs(if_nid, carried_pats.as_slice(), 1, At::Expr(e))?;
        *cur_state = next_state;
        *eff = *eff | rhs_eff;
        Ok(out_bool)
    }

    fn lower_cast(
        &mut self,
        e: ExprId,
        operand: ExprId,
        nodes: &mut UnmanagedVec<'id, NodeId>,
        cur_state: &mut ValId,
        eff: &mut EffectMask,
        depth: usize,
    ) -> Result<Option<ValId>, HlirLowerError> {
        let Some(arg) = self.lower_expr(operand, nodes, cur_state, eff, depth + 1)? else {
            return Err(HlirLowerError::Malformed {
                at: At::Expr(e),
                what: "cast operand produced no value",
            });
        };
        let src_ty = self.val_ty(arg, At::Expr(operand))?;
        let Some(HlirTy::Scalar(dst_s)) = self.lower_ty(self.expr_ty(e)?, At::Expr(e))? else {
            return Err(HlirLowerError::UnsupportedType {
                at: At::Expr(e),
                what: "cast target must be scalar in HLIR",
            });
        };
        if src_ty == HlirTy::Scalar(dst_s) {
            return Ok(Some(arg));
        }
        let u = self.val_unif(arg);
        let nid = self.emit_node(
            nodes,
            NodeKind::Unary { op: UnaryOp::Cast(dst_s), arg },
            EffectMask::PURE,
            u,
            &[(HlirTy::Scalar(dst_s), u, EffectMask::PURE)],
        );
        Ok(Some(self.module.node_outputs(nid)[0]))
    }

    fn lower_index_load(
        &mut self,
        _e: ExprId,
        base: ExprId,
        index: ExprId,
        nodes: &mut UnmanagedVec<'id, NodeId>,
        cur_state: &mut ValId,
        eff: &mut EffectMask,
        depth: usize,
    ) -> Result<Option<ValId>, HlirLowerError> {
        let Some(buf) = self.lower_expr(base, nodes, cur_state, eff, depth + 1)? else {
            return Err(HlirLowerError::Malformed {
                at: At::Expr(base),
                what: "index base produced no pointer",
            });
        };
        let Some(idx) = self.lower_expr(index, nodes, cur_state, eff, depth + 1)? else {
            return Err(HlirLowerError::Malformed {
                at: At::Expr(index),
                what: "index expr produced no integer",
            });
        };
        let HlirTy::Ptr { elem, .. } = self.val_ty(buf, At::Expr(base))? else {
            return Err(HlirLowerError::UnsupportedType {
                at: At::Expr(base),
                what: "index base must be slice/buffer pointer",
            });
        };
        let u = self.val_unif(buf).join(self.val_unif(idx));
        let nid = self.emit_node(
            nodes,
            NodeKind::Load { buf, idx, state: *cur_state },
            EffectMask::READ_MEM,
            u,
            &[
                (HlirTy::Scalar(elem), u, EffectMask::PURE),
                (HlirTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
            ],
        );
        let outs = self.module.node_outputs(nid);
        *cur_state = outs[1];
        *eff = *eff | EffectMask::READ_MEM;
        Ok(Some(outs[0]))
    }

    fn lower_assign(
        &mut self,
        e: ExprId,
        lhs: ExprId,
        rhs: ExprId,
        nodes: &mut UnmanagedVec<'id, NodeId>,
        cur_state: &mut ValId,
        eff: &mut EffectMask,
        depth: usize,
    ) -> Result<(), HlirLowerError> {
        let lhs_unwrapped = self.unwrap_parens(lhs)?;
        match self.expr(lhs_unwrapped)? {
            Expr::Local(pat) => {
                let Some(val) = self.lower_expr(rhs, nodes, cur_state, eff, depth + 1)? else {
                    return Err(HlirLowerError::Malformed {
                        at: At::Expr(rhs),
                        what: "assignment rhs produced no value",
                    });
                };
                self.bind_pat(pat, val);
                Ok(())
            }
            Expr::Underscore => {
                let _ = self.lower_expr(rhs, nodes, cur_state, eff, depth + 1)?;
                Ok(())
            }
            Expr::Index { base, index } => {
                let Some(val) = self.lower_expr(rhs, nodes, cur_state, eff, depth + 1)? else {
                    return Err(HlirLowerError::Malformed {
                        at: At::Expr(rhs),
                        what: "store rhs produced no value",
                    });
                };
                let Some(buf) = self.lower_expr(base, nodes, cur_state, eff, depth + 1)? else {
                    return Err(HlirLowerError::Malformed {
                        at: At::Expr(base),
                        what: "store base produced no pointer",
                    });
                };
                let Some(idx) = self.lower_expr(index, nodes, cur_state, eff, depth + 1)? else {
                    return Err(HlirLowerError::Malformed {
                        at: At::Expr(index),
                        what: "store index produced no integer",
                    });
                };
                let u = self.val_unif(buf).join(self.val_unif(idx)).join(self.val_unif(val));
                let nid = self.emit_node(
                    nodes,
                    NodeKind::Store { buf, idx, val, state: *cur_state },
                    EffectMask::WRITE_MEM,
                    u,
                    &[(HlirTy::State, Uniformity::Uniform, EffectMask::WRITE_MEM)],
                );
                *cur_state = self.module.node_outputs(nid)[0];
                *eff = *eff | EffectMask::WRITE_MEM;
                Ok(())
            }
            _ => Err(HlirLowerError::Unsupported {
                at: At::Expr(e),
                what: "assignment target must be local or slice index in HLIR",
            }),
        }
    }

    fn lower_assign_op(
        &mut self,
        e: ExprId,
        op: BinOp,
        lhs: ExprId,
        rhs: ExprId,
        nodes: &mut UnmanagedVec<'id, NodeId>,
        cur_state: &mut ValId,
        eff: &mut EffectMask,
        depth: usize,
    ) -> Result<(), HlirLowerError> {
        let hlir_op = map_binop(op).ok_or(HlirLowerError::Unsupported {
            at: At::Expr(e),
            what: "unsupported compound assignment operator",
        })?;
        let lhs_unwrapped = self.unwrap_parens(lhs)?;
        match self.expr(lhs_unwrapped)? {
            Expr::Local(pat) => {
                let Some(rv) = self.lower_expr(rhs, nodes, cur_state, eff, depth + 1)? else {
                    return Err(HlirLowerError::Malformed {
                        at: At::Expr(rhs),
                        what: "assign-op rhs produced no value",
                    });
                };
                let lv = self.lookup_pat(lhs_unwrapped, pat)?;
                let ty = self.val_ty(lv, At::Expr(lhs_unwrapped))?;
                let u = self.val_unif(lv).join(self.val_unif(rv));
                let nid = self.emit_node(
                    nodes,
                    NodeKind::Binary { op: hlir_op, lhs: lv, rhs: rv },
                    EffectMask::PURE,
                    u,
                    &[(ty, u, EffectMask::PURE)],
                );
                self.bind_pat(pat, self.module.node_outputs(nid)[0]);
                Ok(())
            }
            Expr::Index { base, index } => {
                let Some(rv) = self.lower_expr(rhs, nodes, cur_state, eff, depth + 1)? else {
                    return Err(HlirLowerError::Malformed {
                        at: At::Expr(rhs),
                        what: "assign-op rhs produced no value",
                    });
                };
                let Some(buf) = self.lower_expr(base, nodes, cur_state, eff, depth + 1)? else {
                    return Err(HlirLowerError::Malformed {
                        at: At::Expr(base),
                        what: "assign-op base produced no pointer",
                    });
                };
                let Some(idx) = self.lower_expr(index, nodes, cur_state, eff, depth + 1)? else {
                    return Err(HlirLowerError::Malformed {
                        at: At::Expr(index),
                        what: "assign-op index produced no integer",
                    });
                };
                let HlirTy::Ptr { elem, .. } = self.val_ty(buf, At::Expr(base))? else {
                    return Err(HlirLowerError::UnsupportedType {
                        at: At::Expr(base),
                        what: "assign-op base must be slice/buffer pointer",
                    });
                };
                let load_u = self.val_unif(buf).join(self.val_unif(idx));
                let load_nid = self.emit_node(
                    nodes,
                    NodeKind::Load { buf, idx, state: *cur_state },
                    EffectMask::READ_MEM,
                    load_u,
                    &[
                        (HlirTy::Scalar(elem), load_u, EffectMask::PURE),
                        (HlirTy::State, Uniformity::Uniform, EffectMask::READ_MEM),
                    ],
                );
                let old_val = self.module.node_outputs(load_nid)[0];
                let s1 = self.module.node_outputs(load_nid)[1];
                let bin_u = load_u.join(self.val_unif(rv));
                let bin_nid = self.emit_node(
                    nodes,
                    NodeKind::Binary { op: hlir_op, lhs: old_val, rhs: rv },
                    EffectMask::PURE,
                    bin_u,
                    &[(HlirTy::Scalar(elem), bin_u, EffectMask::PURE)],
                );
                let new_val = self.module.node_outputs(bin_nid)[0];
                let store_nid = self.emit_node(
                    nodes,
                    NodeKind::Store { buf, idx, val: new_val, state: s1 },
                    EffectMask::WRITE_MEM,
                    bin_u,
                    &[(HlirTy::State, Uniformity::Uniform, EffectMask::WRITE_MEM)],
                );
                *cur_state = self.module.node_outputs(store_nid)[0];
                *eff = *eff | EffectMask::READ_MEM | EffectMask::WRITE_MEM;
                Ok(())
            }
            _ => Err(HlirLowerError::Unsupported {
                at: At::Expr(e),
                what: "compound assignment target must be local or slice index in HLIR",
            }),
        }
    }

    fn callee_name(&self, callee: ExprId) -> Result<Option<Name>, HlirLowerError> {
        let c = self.unwrap_parens(callee)?;
        let Expr::Path(path_idx) = self.expr(c)? else {
            return Ok(None);
        };
        let Some(path) = self.body.paths.get(path_idx.ix()) else {
            return Err(HlirLowerError::Malformed {
                at: At::Expr(c),
                what: "path index out of bounds",
            });
        };
        let Some(segs) = self.body.segments.get(path.segments.range()) else {
            return Err(HlirLowerError::Malformed {
                at: At::Expr(c),
                what: "segment range out of bounds",
            });
        };
        Ok(segs.last().map(|s| s.name))
    }

    fn lower_call(
        &mut self,
        e: ExprId,
        callee: ExprId,
        args: List,
        nodes: &mut UnmanagedVec<'id, NodeId>,
        cur_state: &mut ValId,
        eff: &mut EffectMask,
        depth: usize,
    ) -> Result<Option<ValId>, HlirLowerError> {
        let Some(name) = self.callee_name(callee)? else {
            return Err(HlirLowerError::Unsupported {
                at: At::Expr(e),
                what: "indirect or non-builtin call in HLIR",
            });
        };
        let arg_slice =
            self.body.expr_lists.get(args.range()).ok_or(HlirLowerError::Malformed {
                at: At::Expr(e),
                what: "call args range out of bounds",
            })?;

        // Zero-arg GPU builtins & barriers.
        if arg_slice.is_empty() {
            if name == NAME_GPU_GLOBAL_ID_X {
                return Ok(Some(self.emit_gpu_thread_id(nodes, 0)));
            }
            if name == NAME_GPU_GLOBAL_ID_Y {
                return Ok(Some(self.emit_gpu_thread_id(nodes, 1)));
            }
            if name == NAME_GPU_GLOBAL_ID_Z {
                return Ok(Some(self.emit_gpu_thread_id(nodes, 2)));
            }
            if name == NAME_GPU_LOCAL_ID_X {
                return Ok(Some(self.emit_gpu_builtin(
                    nodes,
                    GpuBuiltinKind::LocalId,
                    0,
                    Uniformity::ThreadVarying,
                )));
            }
            if name == NAME_GPU_LOCAL_ID_Y {
                return Ok(Some(self.emit_gpu_builtin(
                    nodes,
                    GpuBuiltinKind::LocalId,
                    1,
                    Uniformity::ThreadVarying,
                )));
            }
            if name == NAME_GPU_LOCAL_ID_Z {
                return Ok(Some(self.emit_gpu_builtin(
                    nodes,
                    GpuBuiltinKind::LocalId,
                    2,
                    Uniformity::ThreadVarying,
                )));
            }
            if name == NAME_GPU_WORKGROUP_ID_X {
                return Ok(Some(self.emit_gpu_builtin(
                    nodes,
                    GpuBuiltinKind::WorkgroupId,
                    0,
                    Uniformity::Uniform,
                )));
            }
            if name == NAME_GPU_WORKGROUP_ID_Y {
                return Ok(Some(self.emit_gpu_builtin(
                    nodes,
                    GpuBuiltinKind::WorkgroupId,
                    1,
                    Uniformity::Uniform,
                )));
            }
            if name == NAME_GPU_WORKGROUP_ID_Z {
                return Ok(Some(self.emit_gpu_builtin(
                    nodes,
                    GpuBuiltinKind::WorkgroupId,
                    2,
                    Uniformity::Uniform,
                )));
            }
            if name == NAME_GPU_NUM_WORKGROUPS_X {
                return Ok(Some(self.emit_gpu_builtin(
                    nodes,
                    GpuBuiltinKind::NumWorkgroups,
                    0,
                    Uniformity::Uniform,
                )));
            }
            if name == NAME_GPU_NUM_WORKGROUPS_Y {
                return Ok(Some(self.emit_gpu_builtin(
                    nodes,
                    GpuBuiltinKind::NumWorkgroups,
                    1,
                    Uniformity::Uniform,
                )));
            }
            if name == NAME_GPU_NUM_WORKGROUPS_Z {
                return Ok(Some(self.emit_gpu_builtin(
                    nodes,
                    GpuBuiltinKind::NumWorkgroups,
                    2,
                    Uniformity::Uniform,
                )));
            }
            if name == NAME_WORKGROUP_BARRIER {
                let nid = self.emit_node(
                    nodes,
                    NodeKind::Barrier { state: *cur_state },
                    EffectMask::BARRIER,
                    Uniformity::Uniform,
                    &[(HlirTy::State, Uniformity::Uniform, EffectMask::BARRIER)],
                );
                *cur_state = self.module.node_outputs(nid)[0];
                *eff = *eff | EffectMask::BARRIER;
                return Ok(None);
            }
        }

        // Unary math intrinsics.
        if arg_slice.len() == 1
            && let Some(uop) = match_unary_math(name)
        {
            let Some(arg) = self.lower_expr(arg_slice[0], nodes, cur_state, eff, depth + 1)? else {
                return Err(HlirLowerError::Malformed {
                    at: At::Expr(arg_slice[0]),
                    what: "math intrinsic argument produced no value",
                });
            };
            let ty = self.val_ty(arg, At::Expr(arg_slice[0]))?;
            let u = self.val_unif(arg);
            let nid = self.emit_node(
                nodes,
                NodeKind::Unary { op: uop, arg },
                EffectMask::PURE,
                u,
                &[(ty, u, EffectMask::PURE)],
            );
            return Ok(Some(self.module.node_outputs(nid)[0]));
        }

        // Binary math intrinsics.
        if arg_slice.len() == 2
            && let Some(bop) = match_binary_math(name)
        {
            let Some(lv) = self.lower_expr(arg_slice[0], nodes, cur_state, eff, depth + 1)? else {
                return Err(HlirLowerError::Malformed {
                    at: At::Expr(arg_slice[0]),
                    what: "binary math intrinsic lhs produced no value",
                });
            };
            let Some(rv) = self.lower_expr(arg_slice[1], nodes, cur_state, eff, depth + 1)? else {
                return Err(HlirLowerError::Malformed {
                    at: At::Expr(arg_slice[1]),
                    what: "binary math intrinsic rhs produced no value",
                });
            };
            let ty = self.val_ty(lv, At::Expr(arg_slice[0]))?;
            let u = self.val_unif(lv).join(self.val_unif(rv));
            let nid = self.emit_node(
                nodes,
                NodeKind::Binary { op: bop, lhs: lv, rhs: rv },
                EffectMask::PURE,
                u,
                &[(ty, u, EffectMask::PURE)],
            );
            return Ok(Some(self.module.node_outputs(nid)[0]));
        }

        Err(HlirLowerError::Unsupported {
            at: At::Expr(e),
            what: "unknown function call in HLIR",
        })
    }

    fn lower_method_call(
        &mut self,
        e: ExprId,
        receiver: ExprId,
        name: Name,
        args: List,
        nodes: &mut UnmanagedVec<'id, NodeId>,
        cur_state: &mut ValId,
        eff: &mut EffectMask,
        depth: usize,
    ) -> Result<Option<ValId>, HlirLowerError> {
        let arg_slice =
            self.body.expr_lists.get(args.range()).ok_or(HlirLowerError::Malformed {
                at: At::Expr(e),
                what: "method args range out of bounds",
            })?;
        if arg_slice.is_empty()
            && let Some(uop) = match_unary_math(name)
        {
            let Some(arg) = self.lower_expr(receiver, nodes, cur_state, eff, depth + 1)? else {
                return Err(HlirLowerError::Malformed {
                    at: At::Expr(receiver),
                    what: "math method receiver produced no value",
                });
            };
            let ty = self.val_ty(arg, At::Expr(receiver))?;
            let u = self.val_unif(arg);
            let nid = self.emit_node(
                nodes,
                NodeKind::Unary { op: uop, arg },
                EffectMask::PURE,
                u,
                &[(ty, u, EffectMask::PURE)],
            );
            return Ok(Some(self.module.node_outputs(nid)[0]));
        }
        if arg_slice.len() == 1
            && let Some(bop) = match_binary_math(name)
        {
            let Some(lv) = self.lower_expr(receiver, nodes, cur_state, eff, depth + 1)? else {
                return Err(HlirLowerError::Malformed {
                    at: At::Expr(receiver),
                    what: "binary math method receiver produced no value",
                });
            };
            let Some(rv) = self.lower_expr(arg_slice[0], nodes, cur_state, eff, depth + 1)? else {
                return Err(HlirLowerError::Malformed {
                    at: At::Expr(arg_slice[0]),
                    what: "binary math method argument produced no value",
                });
            };
            let ty = self.val_ty(lv, At::Expr(receiver))?;
            let u = self.val_unif(lv).join(self.val_unif(rv));
            let nid = self.emit_node(
                nodes,
                NodeKind::Binary { op: bop, lhs: lv, rhs: rv },
                EffectMask::PURE,
                u,
                &[(ty, u, EffectMask::PURE)],
            );
            return Ok(Some(self.module.node_outputs(nid)[0]));
        }
        Err(HlirLowerError::Unsupported {
            at: At::Expr(e),
            what: "unsupported method call in HLIR",
        })
    }

    fn emit_gpu_thread_id(&mut self, nodes: &mut UnmanagedVec<'id, NodeId>, axis: u8) -> ValId {
        let nid = self.emit_node(
            nodes,
            NodeKind::GpuThreadId { axis },
            EffectMask::PURE,
            Uniformity::ThreadVarying,
            &[(HlirTy::U32, Uniformity::ThreadVarying, EffectMask::PURE)],
        );
        self.module.node_outputs(nid)[0]
    }

    fn emit_gpu_builtin(
        &mut self,
        nodes: &mut UnmanagedVec<'id, NodeId>,
        kind: GpuBuiltinKind,
        axis: u8,
        unif: Uniformity,
    ) -> ValId {
        let nid = self.emit_node(
            nodes,
            NodeKind::GpuBuiltin { kind, axis },
            EffectMask::PURE,
            unif,
            &[(HlirTy::U32, unif, EffectMask::PURE)],
        );
        self.module.node_outputs(nid)[0]
    }

    // ---- Structured Control Flow: If / While / Switch ----

    fn lower_if(
        &mut self,
        e: ExprId,
        cond: ExprId,
        then_e: ExprId,
        else_e: Option<ExprId>,
        nodes: &mut UnmanagedVec<'id, NodeId>,
        cur_state: &mut ValId,
        eff: &mut EffectMask,
        depth: usize,
    ) -> Result<Option<ValId>, HlirLowerError> {
        let alloc = self.alloc;
        let Some(cond_val) = self.lower_expr(cond, nodes, cur_state, eff, depth + 1)? else {
            return Err(HlirLowerError::Malformed {
                at: At::Expr(cond),
                what: "if condition produced no bool value",
            });
        };
        let cond_u = self.val_unif(cond_val);
        let ret_ty = self.lower_ty(self.expr_ty(e)?, At::Expr(e))?;

        let mut carried_pats =
            LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, PatId>| v.free(alloc));
        self.collect_assigned_outer_locals(then_e, &mut carried_pats, 0)?;
        if let Some(ee) = else_e {
            self.collect_assigned_outer_locals(ee, &mut carried_pats, 0)?;
        }
        sort_dedup_pats(&mut carried_pats);

        let mut in_vals =
            LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, ValId>| v.free(alloc));
        let mut param_specs = LinearGuard::new(
            UnmanagedVec::new(),
            |v: UnmanagedVec<'id, (HlirTy, Uniformity, EffectMask)>| v.free(alloc),
        );
        for &p in carried_pats.as_slice() {
            let v = self.lookup_pat(e, p)?;
            in_vals.push(alloc, v);
            param_specs.push(alloc, (self.val_ty(v, At::Pat(p))?, self.val_unif(v), EffectMask::PURE));
        }
        let state_slot = in_vals.len();
        in_vals.push(alloc, *cur_state);
        param_specs.push(alloc, (HlirTy::State, Uniformity::Uniform, EffectMask::PURE));

        let then_region =
            self.module.create_region(alloc, RegionKind::IfThen, param_specs.as_slice());
        let else_region =
            self.module.create_region(alloc, RegionKind::IfElse, param_specs.as_slice());

        // Snapshot full `env` so inner `let` bindings never leak across sibling branches.
        let mut saved_env = LinearGuard::new(
            UnmanagedVec::new(),
            |v: UnmanagedVec<'id, Option<ValId>>| v.free(alloc),
        );
        for &slot in self.env.as_slice() {
            saved_env.push(alloc, slot);
        }

        // Lower `then_region`.
        for (i, &p) in carried_pats.as_slice().iter().enumerate() {
            let pv = self.region_param(then_region, i, At::Pat(p))?;
            self.bind_pat(p, pv);
        }
        let mut then_state = self.region_param(then_region, state_slot, At::Expr(e))?;
        let mut then_eff = EffectMask::PURE;
        let mut then_nodes =
            LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, NodeId>| v.free(alloc));
        let then_val =
            self.lower_expr(then_e, &mut then_nodes, &mut then_state, &mut then_eff, depth + 1)?;
        let mut then_results =
            LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, ValId>| v.free(alloc));
        if ret_ty.is_some() {
            let Some(tv) = then_val else {
                return Err(HlirLowerError::Malformed {
                    at: At::Expr(then_e),
                    what: "value-producing if-then branch produced no value",
                });
            };
            then_results.push(alloc, tv);
        }
        for &p in carried_pats.as_slice() {
            then_results.push(alloc, self.lookup_pat(e, p)?);
        }
        then_results.push(alloc, then_state);
        self.module.seal_region(alloc, then_region, then_nodes.as_slice(), then_results.as_slice());

        // Restore `env` before lowering `else_region`.
        self.env.as_mut_slice().copy_from_slice(saved_env.as_slice());

        // Lower `else_region`.
        let mut else_eff = EffectMask::PURE;
        let mut else_results =
            LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, ValId>| v.free(alloc));
        if let Some(ee) = else_e {
            for (i, &p) in carried_pats.as_slice().iter().enumerate() {
                let pv = self.region_param(else_region, i, At::Pat(p))?;
                self.bind_pat(p, pv);
            }
            let mut else_state = self.region_param(else_region, state_slot, At::Expr(e))?;
            let mut else_nodes =
                LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, NodeId>| v.free(alloc));
            let else_val =
                self.lower_expr(ee, &mut else_nodes, &mut else_state, &mut else_eff, depth + 1)?;
            if ret_ty.is_some() {
                let Some(ev) = else_val else {
                    return Err(HlirLowerError::Malformed {
                        at: At::Expr(ee),
                        what: "value-producing if-else branch produced no value",
                    });
                };
                else_results.push(alloc, ev);
            }
            for &p in carried_pats.as_slice() {
                else_results.push(alloc, self.lookup_pat(e, p)?);
            }
            else_results.push(alloc, else_state);
            self.module.seal_region(
                alloc,
                else_region,
                else_nodes.as_slice(),
                else_results.as_slice(),
            );
        } else {
            if ret_ty.is_some() {
                return Err(HlirLowerError::Malformed {
                    at: At::Expr(e),
                    what: "value-producing if expression missing else branch",
                });
            }
            for &pv in self.module.region_params(else_region).iter().take(in_vals.len()) {
                else_results.push(alloc, pv);
            }
            self.module.seal_region(alloc, else_region, &[], else_results.as_slice());
        }

        // Restore `env` to parent state before binding merged outputs.
        self.env.as_mut_slice().copy_from_slice(saved_env.as_slice());

        let branch_eff = then_eff | else_eff;
        let val_offset = usize::from(ret_ty.is_some());
        let mut out_specs = LinearGuard::new(
            UnmanagedVec::new(),
            |v: UnmanagedVec<'id, (HlirTy, Uniformity, EffectMask)>| v.free(alloc),
        );
        if let Some(rt) = ret_ty {
            let u = cond_u
                .join(self.val_unif(then_results.as_slice()[0]))
                .join(self.val_unif(else_results.as_slice()[0]));
            out_specs.push(alloc, (rt, u, EffectMask::PURE));
        }
        for (&tv, &ev) in then_results
            .as_slice()
            .iter()
            .skip(val_offset)
            .zip(else_results.as_slice().iter().skip(val_offset))
            .take(carried_pats.len())
        {
            let ty = self.val_ty(tv, At::Expr(e))?;
            let u = cond_u.join(self.val_unif(tv)).join(self.val_unif(ev));
            out_specs.push(alloc, (ty, u, EffectMask::PURE));
        }
        out_specs.push(alloc, (HlirTy::State, Uniformity::Uniform, branch_eff));

        let inputs_range = self.module.push_val_list(alloc, in_vals.as_slice());
        let if_nid = self.emit_node(
            nodes,
            NodeKind::If { cond: cond_val, inputs: inputs_range, then_region, else_region },
            branch_eff,
            cond_u,
            out_specs.as_slice(),
        );
        let (ret_val, next_state) =
            self.bind_carried_outputs(if_nid, carried_pats.as_slice(), val_offset, At::Expr(e))?;
        *cur_state = next_state;
        *eff = *eff | branch_eff;
        Ok(ret_val)
    }

    fn lower_loop(
        &mut self,
        loop_expr: ExprId,
        loop_body: ExprId,
        nodes: &mut UnmanagedVec<'id, NodeId>,
        cur_state: &mut ValId,
        eff: &mut EffectMask,
        depth: usize,
    ) -> Result<(), HlirLowerError> {
        let Some((cond_expr, while_body, negate_cond)) =
            self.match_structured_while(loop_expr, loop_body)?
        else {
            return Err(HlirLowerError::Unsupported {
                at: At::Expr(loop_expr),
                what: "unstructured loop without structured while condition",
            });
        };

        let alloc = self.alloc;
        let mut carried_pats =
            LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, PatId>| v.free(alloc));
        self.collect_assigned_outer_locals(cond_expr, &mut carried_pats, 0)?;
        self.collect_assigned_outer_locals(while_body, &mut carried_pats, 0)?;
        sort_dedup_pats(&mut carried_pats);

        let mut init_vals =
            LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, ValId>| v.free(alloc));
        let mut param_specs = LinearGuard::new(
            UnmanagedVec::new(),
            |v: UnmanagedVec<'id, (HlirTy, Uniformity, EffectMask)>| v.free(alloc),
        );
        for &p in carried_pats.as_slice() {
            let v = self.lookup_pat(loop_expr, p)?;
            init_vals.push(alloc, v);
            param_specs.push(alloc, (self.val_ty(v, At::Pat(p))?, self.val_unif(v), EffectMask::PURE));
        }
        let state_slot = init_vals.len();
        init_vals.push(alloc, *cur_state);
        param_specs.push(alloc, (HlirTy::State, Uniformity::Uniform, EffectMask::PURE));

        let cond_region =
            self.module.create_region(alloc, RegionKind::WhileCond, param_specs.as_slice());
        let body_region =
            self.module.create_region(alloc, RegionKind::WhileBody, param_specs.as_slice());

        let mut saved_env = LinearGuard::new(
            UnmanagedVec::new(),
            |v: UnmanagedVec<'id, Option<ValId>>| v.free(alloc),
        );
        for &slot in self.env.as_slice() {
            saved_env.push(alloc, slot);
        }

        // Lower `cond_region`.
        for (i, &p) in carried_pats.as_slice().iter().enumerate() {
            let pv = self.region_param(cond_region, i, At::Pat(p))?;
            self.bind_pat(p, pv);
        }
        let mut cond_state = self.region_param(cond_region, state_slot, At::Expr(loop_expr))?;
        let mut cond_eff = EffectMask::PURE;
        let mut cond_nodes =
            LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, NodeId>| v.free(alloc));
        let Some(raw_cond) =
            self.lower_expr(cond_expr, &mut cond_nodes, &mut cond_state, &mut cond_eff, depth + 1)?
        else {
            return Err(HlirLowerError::Malformed {
                at: At::Expr(cond_expr),
                what: "while condition produced no bool value",
            });
        };
        let cond_val = if negate_cond {
            let u = self.val_unif(raw_cond);
            let neg = self.emit_node(
                &mut cond_nodes,
                NodeKind::Unary { op: UnaryOp::Not, arg: raw_cond },
                EffectMask::PURE,
                u,
                &[(HlirTy::BOOL, u, EffectMask::PURE)],
            );
            self.module.node_outputs(neg)[0]
        } else {
            raw_cond
        };
        self.module.seal_region(alloc, cond_region, cond_nodes.as_slice(), &[cond_val]);

        // Restore `env` before lowering `body_region`.
        self.env.as_mut_slice().copy_from_slice(saved_env.as_slice());

        // Lower `body_region`.
        for (i, &p) in carried_pats.as_slice().iter().enumerate() {
            let pv = self.region_param(body_region, i, At::Pat(p))?;
            self.bind_pat(p, pv);
        }
        let mut body_state = self.region_param(body_region, state_slot, At::Expr(loop_expr))?;
        let mut body_eff = EffectMask::PURE;
        let mut body_nodes =
            LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, NodeId>| v.free(alloc));
        let _ =
            self.lower_expr(while_body, &mut body_nodes, &mut body_state, &mut body_eff, depth + 1)?;
        let mut body_results =
            LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, ValId>| v.free(alloc));
        for &p in carried_pats.as_slice() {
            body_results.push(alloc, self.lookup_pat(loop_expr, p)?);
        }
        body_results.push(alloc, body_state);
        self.module.seal_region(alloc, body_region, body_nodes.as_slice(), body_results.as_slice());

        // Restore `env` before updating carried variables with `While` outputs.
        self.env.as_mut_slice().copy_from_slice(saved_env.as_slice());

        // Uniformity fixpoint: if a loop-carried variable becomes more varying across iterations,
        // promote the `cond_region` / `body_region` param uniformity and recompute `cond_region`.
        let mut param_promoted = false;
        for (i, &res_v) in body_results.as_slice().iter().take(carried_pats.len()).enumerate() {
            let res_u = self.val_unif(res_v);
            let cp = self.region_param(cond_region, i, At::Expr(loop_expr))?;
            let bp = self.region_param(body_region, i, At::Expr(loop_expr))?;
            if res_u > self.val_unif(cp) {
                if let Some(slot) = self.module.vals.column_mut::<1>().get_mut(cp.index()) {
                    *slot = res_u;
                }
                if let Some(slot) = self.module.vals.column_mut::<1>().get_mut(bp.index()) {
                    *slot = res_u;
                }
                param_promoted = true;
            }
        }
        if param_promoted {
            self.recompute_region_uniformity(cond_region);
        }

        let cond_u = self.val_unif(cond_val);
        let loop_eff = cond_eff | body_eff;
        let mut out_specs = LinearGuard::new(
            UnmanagedVec::new(),
            |v: UnmanagedVec<'id, (HlirTy, Uniformity, EffectMask)>| v.free(alloc),
        );
        for (&iv, &rv) in
            init_vals.as_slice().iter().zip(body_results.as_slice()).take(carried_pats.len())
        {
            let ty = self.val_ty(iv, At::Expr(loop_expr))?;
            let u = cond_u.join(self.val_unif(iv)).join(self.val_unif(rv));
            out_specs.push(alloc, (ty, u, EffectMask::PURE));
        }
        out_specs.push(alloc, (HlirTy::State, Uniformity::Uniform, loop_eff));

        let inits_range = self.module.push_val_list(alloc, init_vals.as_slice());
        let while_nid = self.emit_node(
            nodes,
            NodeKind::While { init_vals: inits_range, cond_region, body_region },
            loop_eff,
            cond_u,
            out_specs.as_slice(),
        );
        let (_, next_state) =
            self.bind_carried_outputs(while_nid, carried_pats.as_slice(), 0, At::Expr(loop_expr))?;
        *cur_state = next_state;
        *eff = *eff | loop_eff;
        Ok(())
    }

    /// Detects `blaze-lower`'s `while cond { body }` desugaring:
    /// `Loop { Block { If { cond, then: body, else_: Some({ break }) } } }`.
    fn match_structured_while(
        &self,
        loop_expr: ExprId,
        loop_body: ExprId,
    ) -> Result<Option<(ExprId, ExprId, bool)>, HlirLowerError> {
        let inner = self.unwrap_single_expr_block(loop_body)?;
        if let Expr::If { cond, then, else_: Some(else_e) } = self.expr(inner)? {
            if self.is_plain_break(else_e, loop_expr)? {
                return Ok(Some((cond, then, false)));
            }
            if self.is_plain_break(then, loop_expr)? {
                return Ok(Some((cond, else_e, true)));
            }
        }
        Ok(None)
    }

    fn is_plain_break(&self, e: ExprId, target_loop: ExprId) -> Result<bool, HlirLowerError> {
        let inner = self.unwrap_single_expr_block(e)?;
        Ok(matches!(
            self.expr(inner)?,
            Expr::Break { value: None, target } if target == target_loop
        ))
    }

    fn unwrap_single_expr_block(&self, mut e: ExprId) -> Result<ExprId, HlirLowerError> {
        for _ in 0..16 {
            match self.expr(e)? {
                Expr::Paren(inner) => e = inner,
                Expr::Block { stmts, tail: Some(t), .. } if stmts.len == 0 => e = t,
                Expr::Block { stmts, tail: None, .. } if stmts.len == 1 => {
                    let Some(&sid) = self.body.stmt_lists.get(stmts.range()).and_then(|s| s.first())
                    else {
                        break;
                    };
                    if let Stmt::Expr { expr, .. } = self.stmt(sid, e)? {
                        e = expr;
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }
        Ok(e)
    }

    fn lower_match(
        &mut self,
        e: ExprId,
        scrutinee: ExprId,
        arms_list: List,
        nodes: &mut UnmanagedVec<'id, NodeId>,
        cur_state: &mut ValId,
        eff: &mut EffectMask,
        depth: usize,
    ) -> Result<Option<ValId>, HlirLowerError> {
        let alloc = self.alloc;
        let Some(sc_val) = self.lower_expr(scrutinee, nodes, cur_state, eff, depth + 1)? else {
            return Err(HlirLowerError::Malformed {
                at: At::Expr(scrutinee),
                what: "match scrutinee produced no value",
            });
        };
        let sc_ty = self.val_ty(sc_val, At::Expr(scrutinee))?;
        if !sc_ty.scalar().is_some_and(ScalarTy::is_int) {
            return Err(HlirLowerError::UnsupportedType {
                at: At::Expr(scrutinee),
                what: "HLIR Switch match requires integer scrutinee",
            });
        }
        let sc_u = self.val_unif(sc_val);
        let ret_ty = self.lower_ty(self.expr_ty(e)?, At::Expr(e))?;

        let arm_slice = self.body.arms.get(arms_list.range()).ok_or(HlirLowerError::Malformed {
            at: At::Expr(e),
            what: "match arms range out of bounds",
        })?;

        let mut carried_pats =
            LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, PatId>| v.free(alloc));
        for arm in arm_slice {
            if arm.guard.is_some() {
                return Err(HlirLowerError::Unsupported {
                    at: At::Expr(arm.body),
                    what: "match arm guards in HLIR",
                });
            }
            self.collect_assigned_outer_locals(arm.body, &mut carried_pats, 0)?;
        }
        sort_dedup_pats(&mut carried_pats);

        let mut in_vals =
            LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, ValId>| v.free(alloc));
        let mut param_specs = LinearGuard::new(
            UnmanagedVec::new(),
            |v: UnmanagedVec<'id, (HlirTy, Uniformity, EffectMask)>| v.free(alloc),
        );
        for &p in carried_pats.as_slice() {
            let v = self.lookup_pat(e, p)?;
            in_vals.push(alloc, v);
            param_specs.push(alloc, (self.val_ty(v, At::Pat(p))?, self.val_unif(v), EffectMask::PURE));
        }
        let state_slot = in_vals.len();
        in_vals.push(alloc, *cur_state);
        param_specs.push(alloc, (HlirTy::State, Uniformity::Uniform, EffectMask::PURE));

        let mut saved_env = LinearGuard::new(
            UnmanagedVec::new(),
            |v: UnmanagedVec<'id, Option<ValId>>| v.free(alloc),
        );
        for &slot in self.env.as_slice() {
            saved_env.push(alloc, slot);
        }

        let mut switch_arms =
            LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, SwitchArm>| v.free(alloc));
        let mut default_region: Option<RegionId> = None;
        let mut all_eff = EffectMask::PURE;
        let mut val_unif = sc_u;
        let mut carried_unifs =
            LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, Uniformity>| v.free(alloc));
        for _ in 0..carried_pats.len() {
            carried_unifs.push(alloc, sc_u);
        }

        for arm in arm_slice {
            let pat_kind = self.pat(arm.pat)?;
            let is_default = matches!(pat_kind, Pat::Wild | Pat::Bind { sub: None, .. });
            let arm_val_tag = if is_default {
                None
            } else if matches!(pat_kind, Pat::Lit(Lit::Int(_)) | Pat::NegLit(Lit::Int(_))) {
                let bits = self.facts.int_pat(arm.pat).ok_or(HlirLowerError::Unsupported {
                    at: At::Pat(arm.pat),
                    what: "missing integer pattern value in BodyFacts",
                })?;
                let [b0, b1, b2, b3, b4, b5, b6, b7, ..] = bits.to_le_bytes();
                Some(u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7]))
            } else {
                return Err(HlirLowerError::Unsupported {
                    at: At::Pat(arm.pat),
                    what: "match pattern must be integer literal, binding, or wildcard in HLIR",
                });
            };

            let rid =
                self.module.create_region(alloc, RegionKind::SwitchArm, param_specs.as_slice());
            self.env.as_mut_slice().copy_from_slice(saved_env.as_slice());
            for (i, &p) in carried_pats.as_slice().iter().enumerate() {
                let pv = self.region_param(rid, i, At::Pat(p))?;
                self.bind_pat(p, pv);
            }
            if matches!(pat_kind, Pat::Bind { sub: None, .. }) {
                self.bind_pat(arm.pat, sc_val);
            }
            let mut arm_state = self.region_param(rid, state_slot, At::Expr(e))?;
            let mut arm_eff = EffectMask::PURE;
            let mut arm_nodes =
                LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, NodeId>| v.free(alloc));
            let arm_val =
                self.lower_expr(arm.body, &mut arm_nodes, &mut arm_state, &mut arm_eff, depth + 1)?;
            let mut arm_results =
                LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, ValId>| v.free(alloc));
            if ret_ty.is_some() {
                let Some(av) = arm_val else {
                    return Err(HlirLowerError::Malformed {
                        at: At::Expr(arm.body),
                        what: "value-producing match arm produced no value",
                    });
                };
                val_unif = val_unif.join(self.val_unif(av));
                arm_results.push(alloc, av);
            }
            for (slot, &p) in carried_unifs.as_mut_slice().iter_mut().zip(carried_pats.as_slice()) {
                let pv = self.lookup_pat(e, p)?;
                *slot = slot.join(self.val_unif(pv));
                arm_results.push(alloc, pv);
            }
            arm_results.push(alloc, arm_state);
            self.module.seal_region(alloc, rid, arm_nodes.as_slice(), arm_results.as_slice());
            all_eff = all_eff | arm_eff;

            if let Some(tag) = arm_val_tag {
                switch_arms.push(alloc, SwitchArm { value: tag, region: rid });
            } else if default_region.is_none() {
                default_region = Some(rid);
            }
        }

        self.env.as_mut_slice().copy_from_slice(saved_env.as_slice());

        let def_rid = match default_region {
            Some(r) => r,
            None => {
                if ret_ty.is_some() {
                    return Err(HlirLowerError::Unsupported {
                        at: At::Expr(e),
                        what: "value-producing match requires wildcard/default arm in HLIR",
                    });
                }
                let r =
                    self.module.create_region(alloc, RegionKind::SwitchArm, param_specs.as_slice());
                let mut passthrough =
                    LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, ValId>| v.free(alloc));
                for &pv in self.module.region_params(r).iter().take(in_vals.len()) {
                    passthrough.push(alloc, pv);
                }
                self.module.seal_region(alloc, r, &[], passthrough.as_slice());
                r
            }
        };

        let val_offset = usize::from(ret_ty.is_some());
        let mut out_specs = LinearGuard::new(
            UnmanagedVec::new(),
            |v: UnmanagedVec<'id, (HlirTy, Uniformity, EffectMask)>| v.free(alloc),
        );
        if let Some(rt) = ret_ty {
            out_specs.push(alloc, (rt, val_unif, EffectMask::PURE));
        }
        for (&iv, &cu) in
            in_vals.as_slice().iter().zip(carried_unifs.as_slice()).take(carried_pats.len())
        {
            let ty = self.val_ty(iv, At::Expr(e))?;
            out_specs.push(alloc, (ty, cu, EffectMask::PURE));
        }
        out_specs.push(alloc, (HlirTy::State, Uniformity::Uniform, all_eff));

        let inputs_range = self.module.push_val_list(alloc, in_vals.as_slice());
        let arms_range = self.module.push_switch_arms(alloc, switch_arms.as_slice());
        let sw_nid = self.emit_node(
            nodes,
            NodeKind::Switch {
                scrutinee: sc_val,
                inputs: inputs_range,
                arms: arms_range,
                default_region: def_rid,
            },
            all_eff,
            sc_u,
            out_specs.as_slice(),
        );
        let (ret_val, next_state) =
            self.bind_carried_outputs(sw_nid, carried_pats.as_slice(), val_offset, At::Expr(e))?;
        *cur_state = next_state;
        *eff = *eff | all_eff;
        Ok(ret_val)
    }

    // ---- Helpers ----

    fn unwrap_parens(&self, mut e: ExprId) -> Result<ExprId, HlirLowerError> {
        for _ in 0..16 {
            if let Expr::Paren(inner) = self.expr(e)? {
                e = inner;
            } else {
                break;
            }
        }
        Ok(e)
    }

    /// Scans `e` for every assignment to a `PatId` already bound in `self.env` using an explicit
    /// heap worklist (bounded depth, zero recursion).
    fn collect_assigned_outer_locals(
        &self,
        root: ExprId,
        out: &mut UnmanagedVec<'id, PatId>,
        initial_depth: usize,
    ) -> Result<(), HlirLowerError> {
        let alloc = self.alloc;
        let mut stack = LinearGuard::new(
            UnmanagedVec::new(),
            |v: UnmanagedVec<'id, (ExprId, usize)>| v.free(alloc),
        );
        stack.push(alloc, (root, initial_depth));
        while let Some((e, depth)) = stack.pop() {
            if depth >= MAX_DEPTH {
                return Err(HlirLowerError::NestingTooDeep { limit: MAX_DEPTH });
            }
            let next = depth + 1;
            match self.expr(e)? {
                Expr::Paren(x)
                | Expr::Unary { operand: x, .. }
                | Expr::Cast { operand: x, .. }
                | Expr::Loop { body: x }
                | Expr::Ref { operand: x, .. }
                | Expr::RawRef { operand: x, .. }
                | Expr::OutRef { operand: x } => {
                    stack.push(alloc, (x, next));
                }
                Expr::Binary { lhs, rhs, .. } | Expr::Index { base: lhs, index: rhs } => {
                    stack.push(alloc, (rhs, next));
                    stack.push(alloc, (lhs, next));
                }
                Expr::Assign { lhs, rhs } | Expr::AssignOp { lhs, rhs, .. } => {
                    stack.push(alloc, (rhs, next));
                    let target = self.unwrap_parens(lhs)?;
                    if let Expr::Local(pat) = self.expr(target)?
                        && self.env.as_slice().get(pat.ix()).copied().flatten().is_some()
                    {
                        out.push(alloc, pat);
                    } else {
                        stack.push(alloc, (lhs, next));
                    }
                }
                Expr::Block { stmts, tail, .. } => {
                    if let Some(t) = tail {
                        stack.push(alloc, (t, next));
                    }
                    if let Some(stmt_slice) = self.body.stmt_lists.get(stmts.range()) {
                        for &sid in stmt_slice.iter().rev() {
                            match self.stmt(sid, e)? {
                                Stmt::Item => {}
                                Stmt::Expr { expr, .. } => stack.push(alloc, (expr, next)),
                                Stmt::Let { init, else_, .. } => {
                                    if let Some(el) = else_ {
                                        stack.push(alloc, (el, next));
                                    }
                                    if let Some(i) = init {
                                        stack.push(alloc, (i, next));
                                    }
                                }
                            }
                        }
                    }
                }
                Expr::If { cond, then, else_ } => {
                    if let Some(el) = else_ {
                        stack.push(alloc, (el, next));
                    }
                    stack.push(alloc, (then, next));
                    stack.push(alloc, (cond, next));
                }
                Expr::Match { scrutinee, arms } => {
                    if let Some(arm_slice) = self.body.arms.get(arms.range()) {
                        for arm in arm_slice.iter().rev() {
                            stack.push(alloc, (arm.body, next));
                            if let Some(g) = arm.guard {
                                stack.push(alloc, (g, next));
                            }
                        }
                    }
                    stack.push(alloc, (scrutinee, next));
                }
                Expr::Call { callee, args } => {
                    if let Some(arg_slice) = self.body.expr_lists.get(args.range()) {
                        for &a in arg_slice.iter().rev() {
                            stack.push(alloc, (a, next));
                        }
                    }
                    stack.push(alloc, (callee, next));
                }
                Expr::MethodCall { receiver, args, .. } => {
                    if let Some(arg_slice) = self.body.expr_lists.get(args.range()) {
                        for &a in arg_slice.iter().rev() {
                            stack.push(alloc, (a, next));
                        }
                    }
                    stack.push(alloc, (receiver, next));
                }
                Expr::Return { value: Some(v) } | Expr::Break { value: Some(v), .. } => {
                    stack.push(alloc, (v, next));
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// Recomputes node/value uniformities in `region` in topological order after a region param's
    /// uniformity was promoted (e.g., loop-carried variable becoming `ThreadVarying`).
    fn recompute_region_uniformity(&mut self, region: RegionId) {
        let Some(&range) = self.module.region_node_ranges().get(region.index()) else {
            return;
        };
        for idx in range.as_range() {
            let Some(&nid) = self.module.node_pool.as_slice().get(idx) else {
                continue;
            };
            let Some(&kind) = self.module.node_kinds().get(nid.index()) else {
                continue;
            };
            let new_u = match kind {
                NodeKind::Unary { arg, .. } => self.val_unif(arg),
                NodeKind::Binary { lhs, rhs, .. } => self.val_unif(lhs).join(self.val_unif(rhs)),
                NodeKind::Select { cond, if_true, if_false } => {
                    self.val_unif(cond).join(self.val_unif(if_true)).join(self.val_unif(if_false))
                }
                NodeKind::Load { buf, idx, .. } => self.val_unif(buf).join(self.val_unif(idx)),
                NodeKind::GpuThreadId { .. } => Uniformity::ThreadVarying,
                NodeKind::GpuBuiltin { kind: GpuBuiltinKind::LocalId, .. } => {
                    Uniformity::ThreadVarying
                }
                _ => self
                    .module
                    .node_uniformities()
                    .get(nid.index())
                    .copied()
                    .unwrap_or(Uniformity::ThreadVarying),
            };
            if let Some(slot) = self.module.nodes.column_mut::<3>().get_mut(nid.index()) {
                *slot = new_u;
            }
            let Some(&out_range) = self.module.node_output_ranges().get(nid.index()) else {
                continue;
            };
            for oi in out_range.as_range() {
                let Some(&ov) = self.module.val_pool.as_slice().get(oi) else {
                    continue;
                };
                if self.module.val_tys().get(ov.index()).is_some_and(|t| !t.is_state())
                    && let Some(slot) = self.module.vals.column_mut::<1>().get_mut(ov.index())
                {
                    *slot = slot.join(new_u);
                }
            }
        }
    }
}

fn sort_dedup_pats(pats: &mut UnmanagedVec<'_, PatId>) {
    let slice = pats.as_mut_slice();
    slice.sort_unstable_by_key(|p| p.0);
    let mut write = 0usize;
    let mut prev: Option<PatId> = None;
    for read in 0..slice.len() {
        let Some(&cur) = slice.get(read) else {
            break;
        };
        if prev != Some(cur) {
            if let Some(dst) = slice.get_mut(write) {
                *dst = cur;
            }
            prev = Some(cur);
            write += 1;
        }
    }
    pats.truncate(write);
}

#[inline]
fn map_binop(op: BinOp) -> Option<BinaryOp> {
    Some(match op {
        BinOp::Add => BinaryOp::Add,
        BinOp::Sub => BinaryOp::Sub,
        BinOp::Mul => BinaryOp::Mul,
        BinOp::Div => BinaryOp::Div,
        BinOp::Rem => BinaryOp::Rem,
        BinOp::BitAnd => BinaryOp::And,
        BinOp::BitOr => BinaryOp::Or,
        BinOp::BitXor => BinaryOp::Xor,
        BinOp::Shl => BinaryOp::Shl,
        BinOp::Shr => BinaryOp::Shr,
        BinOp::Eq => BinaryOp::Eq,
        BinOp::Ne => BinaryOp::Ne,
        BinOp::Lt => BinaryOp::Lt,
        BinOp::Le => BinaryOp::Le,
        BinOp::Gt => BinaryOp::Gt,
        BinOp::Ge => BinaryOp::Ge,
        BinOp::And | BinOp::Or => return None,
    })
}

#[inline]
fn match_unary_math(name: Name) -> Option<UnaryOp> {
    if name == NAME_ABS {
        Some(UnaryOp::Abs)
    } else if name == NAME_SQRT {
        Some(UnaryOp::Sqrt)
    } else if name == NAME_EXP {
        Some(UnaryOp::Exp)
    } else if name == NAME_SIN {
        Some(UnaryOp::Sin)
    } else if name == NAME_COS {
        Some(UnaryOp::Cos)
    } else if name == NAME_FLOOR {
        Some(UnaryOp::Floor)
    } else if name == NAME_FRACT {
        Some(UnaryOp::Fract)
    } else if name == NAME_RSQRT {
        Some(UnaryOp::Rsqrt)
    } else {
        None
    }
}

#[inline]
fn match_binary_math(name: Name) -> Option<BinaryOp> {
    if name == NAME_MIN {
        Some(BinaryOp::Min)
    } else if name == NAME_MAX {
        Some(BinaryOp::Max)
    } else if name == NAME_POW || name == NAME_POWF {
        Some(BinaryOp::Pow)
    } else if name == NAME_ATAN2 {
        Some(BinaryOp::Atan2)
    } else {
        None
    }
}
