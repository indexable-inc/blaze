use super::*;

pub(super) fn binary_op(row: NodeRow) -> Result<B> {
    const OPS: [B; 30] = [
        B::Mul, B::Div, B::Rem, B::Add, B::Sub, B::Shl, B::Shr, B::Lt, B::Le, B::Gt,
        B::Ge, B::Eq, B::Ne, B::BitAnd, B::BitXor, B::BitOr, B::LogAnd, B::LogOr,
        B::Assign, B::MulAssign, B::DivAssign, B::RemAssign, B::AddAssign, B::SubAssign,
        B::ShlAssign, B::ShrAssign, B::AndAssign, B::XorAssign, B::OrAssign, B::Comma,
    ];
    OPS.get(usize::from(row.flags)).copied().ok_or(CCompileError::InvalidAst(row.id))
}

pub(super) fn unary_op(row: NodeRow) -> Result<U> {
    const OPS: [U; 11] = [
        U::Plus, U::Neg, U::BitNot, U::LogNot, U::Deref, U::AddrOf,
        U::PreInc, U::PreDec, U::PostInc, U::PostDec, U::Extension,
    ];
    OPS.get(usize::from(row.flags)).copied().ok_or(CCompileError::InvalidAst(row.id))
}

pub(super) fn compound_op(op: B) -> Option<B> {
    Some(match op {
        B::MulAssign => B::Mul,
        B::DivAssign => B::Div,
        B::RemAssign => B::Rem,
        B::AddAssign => B::Add,
        B::SubAssign => B::Sub,
        B::ShlAssign => B::Shl,
        B::ShrAssign => B::Shr,
        B::AndAssign => B::BitAnd,
        B::XorAssign => B::BitXor,
        B::OrAssign => B::BitOr,
        B::Mul
        | B::Div
        | B::Rem
        | B::Add
        | B::Sub
        | B::Shl
        | B::Shr
        | B::Lt
        | B::Le
        | B::Gt
        | B::Ge
        | B::Eq
        | B::Ne
        | B::BitAnd
        | B::BitXor
        | B::BitOr
        | B::LogAnd
        | B::LogOr
        | B::Assign
        | B::Comma => return None,
    })
}

fn comparison(op: B, signed: bool) -> Option<C> {
    Some(match op {
        B::Eq => C::Eq,
        B::Ne => C::Ne,
        B::Lt => if signed { C::Slt } else { C::Ult },
        B::Le => if signed { C::Sle } else { C::Ule },
        B::Gt => if signed { C::Sgt } else { C::Ugt },
        B::Ge => if signed { C::Sge } else { C::Uge },
        B::Mul
        | B::Div
        | B::Rem
        | B::Add
        | B::Sub
        | B::Shl
        | B::Shr
        | B::BitAnd
        | B::BitXor
        | B::BitOr
        | B::LogAnd
        | B::LogOr
        | B::Assign
        | B::MulAssign
        | B::DivAssign
        | B::RemAssign
        | B::AddAssign
        | B::SubAssign
        | B::ShlAssign
        | B::ShrAssign
        | B::AndAssign
        | B::XorAssign
        | B::OrAssign
        | B::Comma => return None,
    })
}

fn integer(ty: Type) -> Option<(u32, bool)> {
    match ty {
        Type::Bool => Some((8, false)),
        Type::Int { bits, signed } => Some((bits, signed)),
        Type::Void | Type::Pointer(_) | Type::Array(_, _) | Type::Record(_) => None,
    }
}

impl<'l, 's, 'id, 'a, P: CSafetyPolicy> Lower<'l, 's, 'id, 'a, P> {
    pub(super) fn literal_type(&mut self, row: NodeRow) -> Result<TypeId> {
        let ty = match row.kind {
            N::ExprIntLit => {
                let (value, unsigned) = self.types.ast.int_lit_value(row.id)
                    .ok_or(CCompileError::InvalidAst(row.id))?;
                let narrow_max = if unsigned { u64::from(u32::MAX) } else { i32::MAX as u64 };
                let bits = if row.flags & 2 != 0 || value > narrow_max { 64 } else { 32 };
                Type::Int { bits, signed: !unsigned }
            }
            N::ExprCharLit => INT,
            N::ExprBoolLit => Type::Bool,
            N::ExprNullptr => {
                let pointee = self.types.intern(Type::Void);
                Type::Pointer(pointee)
            }
            _ => return Err(CCompileError::InvalidAst(row.id)),
        };
        Ok(self.types.intern(ty))
    }

    pub(super) fn integer_promotion(&mut self, ty: TypeId, id: NodeId) -> Result<TypeId> {
        let (bits, _) = integer(self.types.get(ty))
            .ok_or_else(|| unsupported(id, "integer operand required"))?;
        Ok(if bits < 32 { self.types.intern(INT) } else { ty })
    }

    pub(super) fn common_integer_type(&mut self, a: TypeId, b: TypeId, id: NodeId) -> Result<TypeId> {
        let a = self.integer_promotion(a, id)?;
        let b = self.integer_promotion(b, id)?;
        let (a_bits, a_signed) = integer(self.types.get(a)).ok_or(CCompileError::InvalidAst(id))?;
        let (b_bits, b_signed) = integer(self.types.get(b)).ok_or(CCompileError::InvalidAst(id))?;
        Ok(match a_bits.cmp(&b_bits) {
            core::cmp::Ordering::Less => b,
            core::cmp::Ordering::Greater => a,
            core::cmp::Ordering::Equal if a_signed && !b_signed => b,
            core::cmp::Ordering::Equal => a,
        })
    }

    fn null_pointer(&mut self, ty: TypeId) -> Expr {
        let value = self.b.null();
        Expr {
            value,
            ty,
            bounds: self.checked().then_some(Bounds { base: value, end: value }),
            null_constant: true,
        }
    }

    pub(super) fn cast(&mut self, expr: Expr, ty: TypeId, id: NodeId) -> Result<Expr> {
        if expr.ty == ty {
            return Ok(expr);
        }
        let from = self.types.get(expr.ty);
        let to = self.types.get(ty);
        match (from, to) {
            (_, Type::Void) => Ok(Expr::scalar(Value(u32::MAX), ty)),
            (_, Type::Bool) => {
                let condition = self.truth(expr, id)?;
                let value = self.b.convert(Op::Zext, FLAGS, Ty::I8, condition);
                Ok(Expr { value, ty, bounds: None, null_constant: expr.null_constant })
            }
            (Type::Pointer(_), Type::Pointer(_)) => Ok(Expr { ty, ..expr }),
            (_, Type::Pointer(_)) if expr.null_constant => Ok(self.null_pointer(ty)),
            (Type::Pointer(_), Type::Int { .. }) => {
                let value = self.b.convert(Op::PtrAddr, FLAGS, Ty::I64, expr.value);
                let addr_ty = self.types.intern(SIZE);
                self.cast(Expr::scalar(value, addr_ty), ty, id)
            }
            _ => {
                let (from_bits, signed) = integer(from)
                    .ok_or_else(|| unsupported(id, "unsupported conversion from this C type"))?;
                let (to_bits, _) = integer(to)
                    .ok_or_else(|| unsupported(id, "unsupported conversion to this C type"))?;
                let air = self.types.air(ty)?;
                let value = match from_bits.cmp(&to_bits) {
                    core::cmp::Ordering::Less => {
                        let op = if signed { Op::Sext } else { Op::Zext };
                        self.b.convert(op, FLAGS, air, expr.value)
                    }
                    core::cmp::Ordering::Greater => self.b.convert(Op::Trunc, FLAGS, air, expr.value),
                    core::cmp::Ordering::Equal => expr.value,
                };
                Ok(Expr { value, ty, bounds: None, null_constant: expr.null_constant })
            }
        }
    }

    pub(super) fn truth(&mut self, expr: Expr, id: NodeId) -> Result<Value> {
        let zero = match self.types.get(expr.ty) {
            Type::Pointer(_) => self.b.null(),
            Type::Int { .. } | Type::Bool => self.b.iconst(self.types.air(expr.ty)?, 0),
            Type::Void | Type::Array(_, _) | Type::Record(_) => {
                return Err(unsupported(id, "a C condition requires a scalar"));
            }
        };
        Ok(self.b.icmp(C::Ne, expr.value, zero))
    }

    fn int_truth(&mut self, condition: Value) -> Expr {
        let value = self.b.convert(Op::Zext, FLAGS, Ty::I32, condition);
        Expr::scalar(value, self.types.intern(INT))
    }

    pub(super) fn expr(&mut self, id: NodeId) -> Result<Expr> {
        self.with_expr_depth(id, |this| this.lower_expr(id))
    }

    fn lower_expr(&mut self, id: NodeId) -> Result<Expr> {
        let row = self.types.row(id)?;
        match row.kind {
            N::ExprIntLit | N::ExprCharLit | N::ExprBoolLit => {
                let bits = if row.kind == N::ExprIntLit {
                    u128::from(row.lhs) | (u128::from(row.rhs) << 32)
                } else {
                    u128::from(row.lhs)
                };
                let ty = self.literal_type(row)?;
                let value = self.b.iconst(self.types.air(ty)?, bits);
                Ok(Expr { value, ty, bounds: None, null_constant: bits == 0 })
            }
            N::ExprNullptr => {
                let ty = self.literal_type(row)?;
                Ok(self.null_pointer(ty))
            }
            N::ExprIdent | N::ExprIndex | N::ExprMember => {
                let place = self.place(id)?;
                self.load(place)
            }
            N::ExprUnary => self.lower_unary(row),
            N::ExprBinary => self.lower_binary(row),
            N::ExprCall => self.call(row),
            N::ExprCast => {
                let ty = self.types.resolve(NodeId(row.lhs))?;
                let value = self.expr(NodeId(row.rhs))?;
                self.cast(value, ty, id)
            }
            N::ExprSizeofType | N::ExprSizeofExpr | N::ExprAlignofType => {
                let operand = NodeId(row.lhs);
                let ty = if row.kind == N::ExprSizeofExpr {
                    self.expr_type(operand)?
                } else {
                    self.types.resolve(operand)?
                };
                let layout = self.types.layout(ty)?;
                let bytes = if row.kind == N::ExprAlignofType { layout.align } else { layout.size };
                let value = self.b.iconst(Ty::I64, u128::from(bytes));
                Ok(Expr::scalar(value, self.types.intern(SIZE)))
            }
            N::ExprTernary => self.lower_conditional(row),
            _ => Err(unsupported(id, "unsupported C expression")),
        }
    }

    fn lower_unary(&mut self, row: NodeRow) -> Result<Expr> {
        let id = row.id;
        let operand = NodeId(row.lhs);
        let op = unary_op(row)?;
        match op {
            U::Deref => {
                let place = self.place(id)?;
                self.load(place)
            }
            U::AddrOf => {
                let place = self.place(operand)?;
                if place.companions.is_some() {
                    return Err(unsupported(id, "cannot alias the bounds of a checked pointer local"));
                }
                let ty = self.types.intern(Type::Pointer(place.ty));
                Ok(Expr { ty, ..place.addr })
            }
            U::PreInc | U::PreDec | U::PostInc | U::PostDec => {
                let place = self.place(operand)?;
                let old = self.load(place)?;
                let one = Expr::scalar(self.b.iconst(Ty::I32, 1), self.types.intern(INT));
                let step = if matches!(op, U::PreInc | U::PostInc) { B::Add } else { B::Sub };
                let next = self.binary_values(step, old, one, id)?;
                let next = self.cast(next, place.ty, id)?;
                self.store(place, next)?;
                Ok(if matches!(op, U::PreInc | U::PreDec) { next } else { old })
            }
            U::Extension => self.expr(operand),
            U::LogNot => {
                let value = self.expr(operand)?;
                let test = self.truth(value, id)?;
                let inverted = self.b.unary(Op::Not, FLAGS, test);
                Ok(self.int_truth(inverted))
            }
            U::Plus | U::Neg | U::BitNot => {
                let value = self.expr(operand)?;
                let ty = self.integer_promotion(value.ty, id)?;
                let value = self.cast(value, ty, id)?;
                match op {
                    U::Plus => Ok(value),
                    U::BitNot => Ok(Expr::scalar(self.b.unary(Op::Not, FLAGS, value.value), ty)),
                    _ => {
                        let zero = self.b.iconst(self.types.air(ty)?, 0);
                        let result = self.binary_values(B::Sub, Expr::scalar(zero, ty), value, id)?;
                        Ok(Expr { null_constant: value.null_constant, ..result })
                    }
                }
            }
        }
    }

    fn lower_binary(&mut self, row: NodeRow) -> Result<Expr> {
        let op = binary_op(row)?;
        let left = NodeId(row.lhs);
        let right = NodeId(row.rhs);
        let compound = compound_op(op);
        if op == B::Assign || compound.is_some() {
            let place = self.place(left)?;
            let value = if let Some(arithmetic) = compound {
                let current = self.load(place)?;
                let other = self.expr(right)?;
                self.binary_values(arithmetic, current, other, row.id)?
            } else {
                self.expr(right)?
            };
            let value = self.cast(value, place.ty, row.id)?;
            self.store(place, value)?;
            return Ok(Expr { null_constant: false, ..value });
        }
        let left = self.expr(left)?;
        if op == B::Comma {
            let right = self.expr(right)?;
            return Ok(Expr { null_constant: false, ..right });
        }
        if matches!(op, B::LogAnd | B::LogOr) {
            return self.short_circuit(op, left, right, row.id);
        }
        let right = self.expr(right)?;
        self.binary_values(op, left, right, row.id)
    }

    fn short_circuit(&mut self, op: B, lhs: Expr, rhs: NodeId, id: NodeId) -> Result<Expr> {
        let and = op == B::LogAnd;
        let condition = self.truth(lhs, id)?;
        let shortcut_value = self.b.iconst(Ty::I1, u128::from(!and));
        let evaluate = self.block();
        let join = self.block();
        let shortcut_args = [shortcut_value];
        let short = (join, shortcut_args.as_slice());
        let other = (evaluate, &[][..]);
        if and {
            self.b.br(FLAGS, condition, other, short);
        } else {
            self.b.br(FLAGS, condition, short, other);
        }
        self.b.begin(evaluate);
        let rhs = self.expr(rhs)?;
        let condition = self.truth(rhs, id)?;
        self.b.jump((join, &[condition]));
        self.b.begin(join);
        let condition = self.b.param(Ty::I1);
        Ok(self.int_truth(condition))
    }

    pub(super) fn conditional_type(&mut self, row: NodeRow) -> Result<TypeId> {
        let [yes, no] = self.types.words(row)?;
        let a = self.expr_type(NodeId(yes))?;
        let b = self.expr_type(NodeId(no))?;
        let a = self.types.decay(a);
        let b = self.types.decay(b);
        match (self.types.get(a), self.types.get(b)) {
            (Type::Pointer(_), Type::Pointer(_)) if self.is_pointer_null_constant(NodeId(yes), a)? => Ok(b),
            (Type::Pointer(_), Type::Pointer(_)) if self.is_pointer_null_constant(NodeId(no), b)? => Ok(a),
            (Type::Pointer(ae), Type::Pointer(be)) => {
                if ae == be || self.types.get(ae) == Type::Void {
                    Ok(a)
                } else if self.types.get(be) == Type::Void {
                    Ok(b)
                } else {
                    Err(unsupported(row.id, "incompatible conditional pointer operands"))
                }
            }
            (Type::Pointer(_), _) if self.is_literal_zero(NodeId(no))? => Ok(a),
            (_, Type::Pointer(_)) if self.is_literal_zero(NodeId(yes))? => Ok(b),
            (Type::Void, Type::Void) => Ok(a),
            _ => self.common_integer_type(a, b, row.id),
        }
    }

    fn is_literal_zero(&self, id: NodeId) -> Result<bool> {
        let row = self.types.row(id)?;
        Ok(match row.kind {
            N::ExprIntLit => row.lhs == 0 && row.rhs == 0,
            N::ExprBoolLit | N::ExprCharLit => row.lhs == 0,
            _ => false,
        })
    }

    fn is_pointer_null_constant(&self, id: NodeId, ty: TypeId) -> Result<bool> {
        let row = self.types.row(id)?;
        if row.kind == N::ExprNullptr {
            return Ok(true);
        }
        let Type::Pointer(pointee) = self.types.get(ty) else {
            return Ok(false);
        };
        Ok(row.kind == N::ExprCast
            && self.types.get(pointee) == Type::Void
            && self.is_literal_zero(NodeId(row.rhs))?)
    }

    fn lower_conditional(&mut self, row: NodeRow) -> Result<Expr> {
        let ty = self.conditional_type(row)?;
        let air = self.types.air(ty)?;
        let carry_bounds = self.checked() && air == Ty::PTR;
        let [yes, no] = self.types.words(row)?;
        let condition = self.expr(NodeId(row.lhs))?;
        let condition = self.truth(condition, row.id)?;
        let yes_block = self.block();
        let no_block = self.block();
        let join = self.block();
        self.branch(condition, yes_block, no_block);
        for (block, arm) in [(yes_block, yes), (no_block, no)] {
            self.b.begin(block);
            let value = self.expr(NodeId(arm))?;
            let value = self.cast(value, ty, row.id)?;
            if carry_bounds {
                let bounds = value.bounds.ok_or(CCompileError::MissingProvenance)?;
                self.b.jump((join, &[value.value, bounds.base, bounds.end]));
            } else if air == Ty::NONE {
                self.jump(join);
            } else {
                self.b.jump((join, &[value.value]));
            }
        }
        self.b.begin(join);
        let value = if air == Ty::NONE { Value(u32::MAX) } else { self.b.param(air) };
        let mut result = Expr::scalar(value, ty);
        if carry_bounds {
            result.bounds = Some(Bounds { base: self.b.param(Ty::PTR), end: self.b.param(Ty::PTR) });
        }
        Ok(result)
    }

    fn binary_values(&mut self, op: B, a: Expr, b: Expr, id: NodeId) -> Result<Expr> {
        let a_ptr = matches!(self.types.get(a.ty), Type::Pointer(_));
        let b_ptr = matches!(self.types.get(b.ty), Type::Pointer(_));
        if a_ptr || b_ptr {
            return match op {
                B::Add | B::Sub if a_ptr && !b_ptr => self.pointer_step(a, b, op == B::Sub, id),
                B::Add if !a_ptr && b_ptr => self.pointer_step(b, a, false, id),
                _ if a_ptr && b_ptr => self.compare_pointers(op, a, b, id),
                B::Eq | B::Ne if a_ptr && b.null_constant => {
                    let b = self.cast(b, a.ty, id)?;
                    self.compare_pointers(op, a, b, id)
                }
                B::Eq | B::Ne if b_ptr && a.null_constant => {
                    let a = self.cast(a, b.ty, id)?;
                    self.compare_pointers(op, a, b, id)
                }
                _ => Err(unsupported(id, "unsupported pointer operands")),
            };
        }
        if matches!(op, B::Shl | B::Shr) {
            return self.shift(op, a, b, id);
        }
        let ty = self.common_integer_type(a.ty, b.ty, id)?;
        let (bits, signed) = integer(self.types.get(ty)).ok_or(CCompileError::InvalidAst(id))?;
        let air = self.types.air(ty)?;
        let a = self.cast(a, ty, id)?.value;
        let b = self.cast(b, ty, id)?.value;
        if let Some(cond) = comparison(op, signed) {
            let condition = self.b.icmp(cond, a, b);
            return Ok(self.int_truth(condition));
        }
        let ir = match op {
            B::Add => Op::Add,
            B::Sub => Op::Sub,
            B::Mul => Op::Mul,
            B::Div if signed => Op::Sdiv,
            B::Rem if signed => Op::Srem,
            B::Div => Op::Udiv,
            B::Rem => Op::Urem,
            B::BitAnd => Op::And,
            B::BitXor => Op::Xor,
            B::BitOr => Op::Or,
            B::Shl
            | B::Shr
            | B::Lt
            | B::Le
            | B::Gt
            | B::Ge
            | B::Eq
            | B::Ne
            | B::LogAnd
            | B::LogOr
            | B::Assign
            | B::MulAssign
            | B::DivAssign
            | B::RemAssign
            | B::AddAssign
            | B::SubAssign
            | B::ShlAssign
            | B::ShrAssign
            | B::AndAssign
            | B::XorAssign
            | B::OrAssign
            | B::Comma => return Err(unsupported(id, "unsupported C binary operator")),
        };
        let value = if self.checked() && signed && matches!(op, B::Add | B::Sub | B::Mul) {
            let wide = Self::double_width(bits);
            let lhs = self.b.convert(Op::Sext, FLAGS, wide, a);
            let rhs = self.b.convert(Op::Sext, FLAGS, wide, b);
            let result = self.b.binary(ir, FLAGS, lhs, rhs);
            self.checked_narrow(result, wide, air)
        } else {
            if self.checked() && matches!(op, B::Div | B::Rem) {
                self.check_divisor(a, b, air, bits, signed);
            }
            self.b.binary(ir, FLAGS, a, b)
        };
        Ok(Expr::scalar(value, ty))
    }

    fn compare_pointers(&mut self, op: B, a: Expr, b: Expr, id: NodeId) -> Result<Expr> {
        let cond = comparison(op, false)
            .ok_or_else(|| unsupported(id, "unsupported C pointer operator"))?;
        let condition = self.b.icmp(cond, a.value, b.value);
        Ok(self.int_truth(condition))
    }

    fn double_width(bits: u32) -> Ty {
        if bits == 64 { Ty::I128 } else { Ty::I64 }
    }

    fn overflow_guard(&mut self, valid: Value) {
        self.stats.c_overflow_checks_inserted += 1;
        self.guard(valid, C_TRAP_SIGNED_OVERFLOW);
    }

    fn checked_narrow(&mut self, result: Value, wide: Ty, narrow: Ty) -> Value {
        let truncated = self.b.convert(Op::Trunc, FLAGS, narrow, result);
        let restored = self.b.convert(Op::Sext, FLAGS, wide, truncated);
        let valid = self.b.icmp(C::Eq, result, restored);
        self.overflow_guard(valid);
        truncated
    }

    fn check_divisor(&mut self, a: Value, b: Value, ty: Ty, bits: u32, signed: bool) {
        let zero = self.b.iconst(ty, 0);
        let nonzero = self.b.icmp(C::Ne, b, zero);
        self.guard(nonzero, C_TRAP_DIV_BY_ZERO);
        if signed {
            let min = self.b.iconst(ty, 1u128 << (bits - 1));
            let minus_one = self.b.iconst(ty, u128::MAX);
            let lhs_ok = self.b.icmp(C::Ne, a, min);
            let rhs_ok = self.b.icmp(C::Ne, b, minus_one);
            let valid = self.b.binary(Op::Or, FLAGS, lhs_ok, rhs_ok);
            self.overflow_guard(valid);
        }
    }

    fn shift(&mut self, op: B, a: Expr, b: Expr, id: NodeId) -> Result<Expr> {
        let ty = self.integer_promotion(a.ty, id)?;
        let rhs_ty = self.integer_promotion(b.ty, id)?;
        let a = self.cast(a, ty, id)?;
        let b = self.cast(b, rhs_ty, id)?;
        let (bits, signed) = integer(self.types.get(ty)).ok_or(CCompileError::InvalidAst(id))?;
        let air = self.types.air(ty)?;
        if self.checked() {
            let limit = self.b.iconst(self.types.air(rhs_ty)?, u128::from(bits));
            let valid = self.b.icmp(C::Ult, b.value, limit);
            self.overflow_guard(valid);
        }
        let b = self.cast(b, ty, id)?.value;
        let ir = match op {
            B::Shl => Op::Shl,
            B::Shr if signed => Op::Ashr,
            B::Shr => Op::Lshr,
            B::Mul
            | B::Div
            | B::Rem
            | B::Add
            | B::Sub
            | B::Lt
            | B::Le
            | B::Gt
            | B::Ge
            | B::Eq
            | B::Ne
            | B::BitAnd
            | B::BitXor
            | B::BitOr
            | B::LogAnd
            | B::LogOr
            | B::Assign
            | B::MulAssign
            | B::DivAssign
            | B::RemAssign
            | B::AddAssign
            | B::SubAssign
            | B::ShlAssign
            | B::ShrAssign
            | B::AndAssign
            | B::XorAssign
            | B::OrAssign
            | B::Comma => return Err(unsupported(id, "unsupported C shift operator")),
        };
        let value = if self.checked() && signed && op == B::Shl {
            let zero = self.b.iconst(air, 0);
            let nonnegative = self.b.icmp(C::Sge, a.value, zero);
            self.overflow_guard(nonnegative);
            let wide = Self::double_width(bits);
            let lhs = self.b.convert(Op::Sext, FLAGS, wide, a.value);
            let rhs = self.b.convert(Op::Zext, FLAGS, wide, b);
            let result = self.b.binary(ir, FLAGS, lhs, rhs);
            self.checked_narrow(result, wide, air)
        } else {
            self.b.binary(ir, FLAGS, a.value, b)
        };
        Ok(Expr::scalar(value, ty))
    }
}
