//! Shared sans-IO IR, Alive2-exact evaluator, deterministic PRNG, structural BLAKE3 hasher,
//! and `.blzrules` parser/formatter shared across all `superopt` modules.

use std::fmt::{self, Write as _};

use blaze_own::Int;

/// Instruction promise flags matching `blaze_lir::Flags`.
pub(crate) const FLAG_NSW: u8 = 1 << 0;
pub(crate) const FLAG_NUW: u8 = 1 << 1;
pub(crate) const FLAG_EXACT: u8 = 1 << 2;
pub(crate) const FLAG_NONZERO: u8 = 1 << 3;
pub(crate) const FLAG_IN_RANGE: u8 = 1 << 4;
pub(crate) const FLAG_DISJOINT: u8 = 1 << 5;

pub(crate) const MAX_SLICE_OPS: usize = 16;
pub(crate) const MAX_SLICE_VARS: usize = 8;

/// Target architecture for cost modeling and ISA-guarded rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum TargetIsa {
    Any,
    Aarch64,
    X86_64,
    Riscv64,
}

impl TargetIsa {
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            Self::Any => "any",
            Self::Aarch64 => "aarch64",
            Self::X86_64 => "x86_64",
            Self::Riscv64 => "riscv64",
        }
    }

    pub(crate) fn parse(s: &str) -> Option<Self> {
        match s {
            "any" => Some(Self::Any),
            "aarch64" | "arm64" => Some(Self::Aarch64),
            "x86_64" | "x64" => Some(Self::X86_64),
            "riscv64" => Some(Self::Riscv64),
            _ => None,
        }
    }
}

/// Pure scalar integer/bitwise/select op set matching `blaze_lir::simplify::rules::rule_data::AirOpKind` 1:1.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub(crate) enum SliceOp {
    Add,
    Sub,
    Mul,
    Udiv,
    Sdiv,
    Urem,
    Srem,
    And,
    Or,
    Xor,
    Shl,
    Lshr,
    Ashr,
    Rotl,
    Rotr,
    Umin,
    Umax,
    Smin,
    Smax,
    Neg,
    Not,
    Clz,
    Ctz,
    Popcnt,
    Bswap,
    Bitrev,
    Select,
}

impl SliceOp {
    /// Stable v1 slice hash byte and NNUE feature index, independent of declaration order.
    pub(crate) const fn code(self) -> u8 {
        match self {
            Self::Add => 0,
            Self::Sub => 1,
            Self::Mul => 2,
            Self::Udiv => 3,
            Self::Sdiv => 4,
            Self::Urem => 5,
            Self::Srem => 6,
            Self::And => 7,
            Self::Or => 8,
            Self::Xor => 9,
            Self::Shl => 10,
            Self::Lshr => 11,
            Self::Ashr => 12,
            Self::Rotl => 13,
            Self::Rotr => 14,
            Self::Umin => 15,
            Self::Umax => 16,
            Self::Smin => 17,
            Self::Smax => 18,
            Self::Neg => 19,
            Self::Not => 20,
            Self::Clz => 21,
            Self::Ctz => 22,
            Self::Popcnt => 23,
            Self::Bswap => 24,
            Self::Bitrev => 25,
            Self::Select => 26,
        }
    }

    pub(crate) const fn arity(self) -> usize {
        match self {
            Self::Neg | Self::Not | Self::Clz | Self::Ctz | Self::Popcnt | Self::Bswap | Self::Bitrev => 1,
            Self::Select => 3,
            Self::Add | Self::Sub | Self::Mul | Self::Udiv | Self::Sdiv | Self::Urem | Self::Srem
            | Self::And | Self::Or | Self::Xor | Self::Shl | Self::Lshr | Self::Ashr | Self::Rotl
            | Self::Rotr | Self::Umin | Self::Umax | Self::Smin | Self::Smax => 2,
        }
    }

    pub(crate) const fn is_commutative(self) -> bool {
        matches!(
            self,
            Self::Add
                | Self::Mul
                | Self::And
                | Self::Or
                | Self::Xor
                | Self::Umin
                | Self::Umax
                | Self::Smin
                | Self::Smax
        )
    }

    pub(crate) const fn may_trap(self) -> bool {
        matches!(self, Self::Udiv | Self::Sdiv | Self::Urem | Self::Srem)
    }

    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            Self::Add => "add",
            Self::Sub => "sub",
            Self::Mul => "mul",
            Self::Udiv => "udiv",
            Self::Sdiv => "sdiv",
            Self::Urem => "urem",
            Self::Srem => "srem",
            Self::And => "and",
            Self::Or => "or",
            Self::Xor => "xor",
            Self::Shl => "shl",
            Self::Lshr => "lshr",
            Self::Ashr => "ashr",
            Self::Rotl => "rotl",
            Self::Rotr => "rotr",
            Self::Umin => "umin",
            Self::Umax => "umax",
            Self::Smin => "smin",
            Self::Smax => "smax",
            Self::Neg => "neg",
            Self::Not => "not",
            Self::Clz => "clz",
            Self::Ctz => "ctz",
            Self::Popcnt => "popcnt",
            Self::Bswap => "bswap",
            Self::Bitrev => "bitrev",
            Self::Select => "select",
        }
    }

    pub(crate) fn parse(s: &str) -> Option<Self> {
        match s {
            "add" => Some(Self::Add),
            "sub" => Some(Self::Sub),
            "mul" => Some(Self::Mul),
            "udiv" => Some(Self::Udiv),
            "sdiv" => Some(Self::Sdiv),
            "urem" => Some(Self::Urem),
            "srem" => Some(Self::Srem),
            "and" => Some(Self::And),
            "or" => Some(Self::Or),
            "xor" => Some(Self::Xor),
            "shl" => Some(Self::Shl),
            "lshr" => Some(Self::Lshr),
            "ashr" => Some(Self::Ashr),
            "rotl" => Some(Self::Rotl),
            "rotr" => Some(Self::Rotr),
            "umin" => Some(Self::Umin),
            "umax" => Some(Self::Umax),
            "smin" => Some(Self::Smin),
            "smax" => Some(Self::Smax),
            "neg" => Some(Self::Neg),
            "not" => Some(Self::Not),
            "clz" => Some(Self::Clz),
            "ctz" => Some(Self::Ctz),
            "popcnt" => Some(Self::Popcnt),
            "bswap" => Some(Self::Bswap),
            "bitrev" => Some(Self::Bitrev),
            "select" => Some(Self::Select),
            _ => None,
        }
    }
}

/// One node in a bounded straight-line [`AirSlice`] expression DAG.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum SliceNode {
    Var(u8),
    Const(u128),
    AllOnes,
    Op { op: SliceOp, args: Vec<u8>, flags: u8 },
}

/// Bounded straight-line AIR expression DAG harvested from corpus or synthesized.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct AirSlice {
    pub(crate) nodes: Vec<SliceNode>,
    pub(crate) root: u8,
    pub(crate) width: u8,
    pub(crate) num_vars: u8,
    pub(crate) hash: [u8; 32],
    pub(crate) corpus_hits: u32,
    pub(crate) pgo_weight: u64,
    pub(crate) origin: String,
}

impl AirSlice {
    pub(crate) fn from_nodes(nodes: Vec<SliceNode>, root: u8, width: u8, origin: impl Into<String>) -> Self {
        let mut slice = Self {
            nodes,
            root,
            width,
            num_vars: 0,
            hash: [0u8; 32],
            corpus_hits: 1,
            pgo_weight: 1,
            origin: origin.into(),
        };
        slice.canonicalize_and_hash();
        slice
    }

    /// Builds a slice preserving original input variable indices `?0..?k` (used inside synthesis
    /// and mutation so `?1` is never collapsed to `?0` while building candidate sub-DAGs).
    pub(crate) fn from_nodes_preserving_vars(
        nodes: Vec<SliceNode>,
        root: u8,
        width: u8,
        num_vars: u8,
        origin: impl Into<String>,
    ) -> Self {
        let mut slice = Self {
            nodes,
            root,
            width,
            num_vars,
            hash: [0u8; 32],
            corpus_hits: 1,
            pgo_weight: 1,
            origin: origin.into(),
        };
        slice.remap_and_hash(Some(num_vars));
        slice
    }

    pub(crate) fn op_count(&self) -> usize {
        self.nodes
            .iter()
            .filter(|n| matches!(n, SliceNode::Op { .. }))
            .count()
    }

    /// Alpha-renames input variables in deterministic DFS first-use order and computes structural
    /// BLAKE3 digest via `blaze_blake3::hash`.
    pub(crate) fn canonicalize_and_hash(&mut self) {
        self.remap_and_hash(None);
    }

    fn remap_and_hash(&mut self, preserve_vars: Option<u8>) {
        // A pending entry detects cycles even when a mutation appended a forward reference.
        #[derive(Clone, Copy)]
        enum Visit {
            Unseen,
            Pending,
            Done(u8),
        }

        fn visit(
            idx: usize,
            nodes: &[SliceNode],
            rename: &mut impl FnMut(u8) -> Option<u8>,
            new_nodes: &mut Vec<SliceNode>,
            old_to_new: &mut [Visit],
        ) -> Option<u8> {
            match *old_to_new.get(idx)? {
                Visit::Done(id) => return Some(id),
                Visit::Pending => return None,
                Visit::Unseen => *old_to_new.get_mut(idx)? = Visit::Pending,
            }
            let mapped = match nodes.get(idx)? {
                SliceNode::Var(v) => SliceNode::Var(rename(*v)?),
                SliceNode::Const(c) => SliceNode::Const(*c),
                SliceNode::AllOnes => SliceNode::AllOnes,
                SliceNode::Op { op, args, flags } => {
                    if args.len() != op.arity() {
                        return None;
                    }
                    let mut mapped_args = Vec::with_capacity(op.arity());
                    for &a in args {
                        mapped_args.push(visit(usize::from(a), nodes, rename, new_nodes, old_to_new)?);
                    }
                    if op.is_commutative() {
                        mapped_args.sort_unstable();
                    }
                    SliceNode::Op { op: *op, args: mapped_args, flags: *flags }
                }
            };
            // Visit::Done distinguishes node 255 from an unseen node. put_count encodes 256.
            let id = if let Some(pos) = new_nodes.iter().position(|n| n == &mapped) {
                let Ok(id) = u8::try_from(pos) else { return None };
                id
            } else {
                let Ok(id) = u8::try_from(new_nodes.len()) else { return None };
                new_nodes.push(mapped);
                id
            };
            *old_to_new.get_mut(idx)? = Visit::Done(id);
            Some(id)
        }

        let mut var_map = [None; 256];
        let mut next_var = 0u8;
        let mut rename = |v: u8| {
            if preserve_vars.is_some() {
                return Some(v);
            }
            let slot = var_map.get_mut(usize::from(v))?;
            if slot.is_none() {
                *slot = Some(next_var);
                next_var = next_var.checked_add(1)?;
            }
            *slot
        };
        let len = self.nodes.len().min(256);
        let mut new_nodes = Vec::with_capacity(len);
        let mut visits = vec![Visit::Unseen; len];
        match visit(usize::from(self.root), &self.nodes, &mut rename, &mut new_nodes, &mut visits) {
            Some(root) => {
                self.nodes = new_nodes;
                self.root = root;
                self.num_vars = preserve_vars.unwrap_or(next_var);
            }
            None => {
                // An empty slice traps in eval_slice. Never publish a partially remapped graph.
                self.nodes.clear();
                self.root = 0;
                self.num_vars = 0;
            }
        }
        self.hash = self.compute_blake3_hash();
    }

    pub(crate) fn compute_blake3_hash(&self) -> [u8; 32] {
        // Preserve v1 bytes for canonical graphs. Zero is not a valid operation arity,
        // and a zero-node graph has no payload, so it can prefix an extended count.
        fn put_count(buf: &mut Vec<u8>, len: usize) {
            match u8::try_from(len) {
                Ok(count) => buf.push(count),
                Err(_) => {
                    buf.push(0);
                    buf.extend_from_slice(&len.widen_to::<u128>().to_le_bytes());
                }
            }
        }
        let mut buf = Vec::with_capacity(self.nodes.len().min(256) * 8 + 16);
        buf.extend_from_slice(b"blaze.superopt.slice.v1");
        buf.push(self.width);
        buf.push(self.root);
        put_count(&mut buf, self.nodes.len());
        for node in &self.nodes {
            match node {
                SliceNode::Var(v) => {
                    buf.push(0);
                    buf.push(*v);
                }
                SliceNode::Const(c) => {
                    buf.push(1);
                    buf.extend_from_slice(&c.to_le_bytes());
                }
                SliceNode::AllOnes => {
                    buf.push(2);
                }
                SliceNode::Op { op, args, flags } => {
                    buf.push(3);
                    buf.push(op.code());
                    buf.push(*flags);
                    put_count(&mut buf, args.len());
                    buf.extend_from_slice(args);
                }
            }
        }
        blaze_blake3::hash(&buf)
    }

    pub(crate) fn format_sexpr(&self) -> String {
        fn go(nodes: &[SliceNode], idx: usize, out: &mut String) {
            let Some(node) = nodes.get(idx) else {
                out.push_str("<invalid>");
                return;
            };
            match node {
                SliceNode::Var(v) => {
                    super::check_format(write!(out, "?{v}"));
                }
                SliceNode::Const(c) => {
                    super::check_format(write!(out, "{c}"));
                }
                SliceNode::AllOnes => out.push_str("-1"),
                SliceNode::Op { op, args, .. } => {
                    out.push('(');
                    out.push_str(op.as_str());
                    for &a in args {
                        out.push(' ');
                        if usize::from(a) < idx {
                            go(nodes, usize::from(a), out);
                        } else {
                            out.push_str("<invalid>");
                        }
                    }
                    out.push(')');
                }
            }
        }
        let mut out = String::new();
        if usize::from(self.root) < self.nodes.len() {
            go(&self.nodes, usize::from(self.root), &mut out);
        }
        out
    }

    pub(crate) fn priority_score(&self) -> u128 {
        u128::from(self.corpus_hits.max(1)) * u128::from(self.pgo_weight.max(1))
    }

    pub(crate) fn root_flags(&self) -> u8 {
        match self.nodes.get(usize::from(self.root)) {
            Some(SliceNode::Op { flags, .. }) => *flags,
            None | Some(SliceNode::Var(_) | SliceNode::Const(_) | SliceNode::AllOnes) => 0,
        }
    }
}

// ---------------------------------------------------------------------------
// Alive2-Exact Bitvector Semantics (matching `tools/lean/BlazeLir/Semantics.lean`)
// ---------------------------------------------------------------------------

/// Execution outcome matching `BlazeLir.Outcome`: `Ok(val) | Trap | Ub`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum EvalOutcome {
    Ok(u128),
    Trap,
    Ub,
}

impl EvalOutcome {
    /// Exact Alive2 refinement (`BlazeLir.Refines`): whenever `src != Ub`, `tgt == src`.
    pub(crate) const fn refines(src: Self, tgt: Self) -> bool {
        match src {
            Self::Ub => true,
            Self::Trap => matches!(tgt, Self::Trap),
            Self::Ok(v) => matches!(tgt, Self::Ok(w) if v == w),
        }
    }
}

#[inline]
pub(crate) const fn width_mask(width: u32) -> u128 {
    match width {
        0 => 0,
        1..=127 => (1u128 << width) - 1,
        _ => u128::MAX,
    }
}

#[inline]
pub(crate) const fn sign_extend(bits: u128, width: u32) -> i128 {
    if width == 0 {
        return 0;
    }
    if width >= 128 {
        return bits.cast_signed();
    }
    let shift = 128 - width;
    (bits << shift).cast_signed() >> shift
}

#[inline]
pub(crate) const fn signed_bounds(width: u32) -> (i128, i128) {
    match width {
        0 => (0, 0),
        1..=127 => {
            let half = 1i128 << (width - 1);
            (-half, half - 1)
        }
        _ => (i128::MIN, i128::MAX),
    }
}

/// Evaluates one `SliceOp` with exact `blaze-lir` trap/poison/UB semantics at `width` bits.
pub(crate) fn eval_op(op: SliceOp, args: &[u128], flags: u8, width: u32) -> EvalOutcome {
    if !(1..=128).contains(&width) || args.len() != op.arity() {
        return EvalOutcome::Trap;
    }
    let m = width_mask(width);
    let (smin, smax) = signed_bounds(width);
    let ua = args.first().copied().unwrap_or(0) & m;
    let ub = args.get(1).copied().unwrap_or(0) & m;
    let uc = args.get(2).copied().unwrap_or(0) & m;
    let sa = sign_extend(ua, width);
    let sb = sign_extend(ub, width);

    match op {
        SliceOp::Add => {
            let res = ua.wrapping_add(ub) & m;
            if (flags & FLAG_NUW) != 0 && ua > m - ub {
                return EvalOutcome::Ub;
            }
            if (flags & FLAG_NSW) != 0 {
                let Some(sum) = sa.checked_add(sb) else { return EvalOutcome::Ub };
                if sum < smin || sum > smax {
                    return EvalOutcome::Ub;
                }
            }
            EvalOutcome::Ok(res)
        }
        SliceOp::Sub => {
            let res = ua.wrapping_sub(ub) & m;
            if (flags & FLAG_NUW) != 0 && ua < ub {
                return EvalOutcome::Ub;
            }
            if (flags & FLAG_NSW) != 0 {
                let Some(diff) = sa.checked_sub(sb) else { return EvalOutcome::Ub };
                if diff < smin || diff > smax {
                    return EvalOutcome::Ub;
                }
            }
            EvalOutcome::Ok(res)
        }
        SliceOp::Mul => {
            let res = ua.wrapping_mul(ub) & m;
            if (flags & FLAG_NUW) != 0 {
                match ua.checked_mul(ub) {
                    Some(p) if p <= m => {}
                    Some(_) | None => return EvalOutcome::Ub,
                }
            }
            if (flags & FLAG_NSW) != 0 {
                match sa.checked_mul(sb) {
                    Some(p) if p >= smin && p <= smax => {}
                    Some(_) | None => return EvalOutcome::Ub,
                }
            }
            EvalOutcome::Ok(res)
        }
        SliceOp::Udiv => {
            if ub == 0 {
                return if (flags & FLAG_NONZERO) != 0 { EvalOutcome::Ub } else { EvalOutcome::Trap };
            }
            if (flags & FLAG_EXACT) != 0 && (ua % ub) != 0 {
                return EvalOutcome::Ub;
            }
            EvalOutcome::Ok((ua / ub) & m)
        }
        SliceOp::Sdiv => {
            if sb == 0 {
                return if (flags & FLAG_NONZERO) != 0 { EvalOutcome::Ub } else { EvalOutcome::Trap };
            }
            if sa == smin && sb == -1 {
                return if (flags & FLAG_NSW) != 0 { EvalOutcome::Ub } else { EvalOutcome::Trap };
            }
            if (flags & FLAG_EXACT) != 0 && (sa % sb) != 0 {
                return EvalOutcome::Ub;
            }
            EvalOutcome::Ok((sa / sb).cast_unsigned() & m)
        }
        SliceOp::Urem => {
            if ub == 0 {
                return if (flags & FLAG_NONZERO) != 0 { EvalOutcome::Ub } else { EvalOutcome::Trap };
            }
            EvalOutcome::Ok((ua % ub) & m)
        }
        SliceOp::Srem => {
            if sb == 0 {
                return if (flags & FLAG_NONZERO) != 0 { EvalOutcome::Ub } else { EvalOutcome::Trap };
            }
            if sa == smin && sb == -1 {
                return if (flags & FLAG_NSW) != 0 { EvalOutcome::Ub } else { EvalOutcome::Trap };
            }
            EvalOutcome::Ok((sa % sb).cast_unsigned() & m)
        }
        SliceOp::And => EvalOutcome::Ok((ua & ub) & m),
        SliceOp::Or => {
            if (flags & FLAG_DISJOINT) != 0 && (ua & ub) != 0 {
                return EvalOutcome::Ub;
            }
            EvalOutcome::Ok((ua | ub) & m)
        }
        SliceOp::Xor => EvalOutcome::Ok((ua ^ ub) & m),
        SliceOp::Shl => {
            if (flags & FLAG_IN_RANGE) != 0 && ub >= u128::from(width) {
                return EvalOutcome::Ub;
            }
            let sh = ub % u128::from(width);
            let res = if sh >= 128 { 0 } else { (ua << sh) & m };
            if (flags & FLAG_NUW) != 0 && (res >> sh) != ua {
                return EvalOutcome::Ub;
            }
            EvalOutcome::Ok(res)
        }
        SliceOp::Lshr => {
            if (flags & FLAG_IN_RANGE) != 0 && ub >= u128::from(width) {
                return EvalOutcome::Ub;
            }
            let sh = ub % u128::from(width);
            let res = if sh >= 128 { 0 } else { ua >> sh };
            if (flags & FLAG_EXACT) != 0 && ((res << sh) & m) != ua {
                return EvalOutcome::Ub;
            }
            EvalOutcome::Ok(res & m)
        }
        SliceOp::Ashr => {
            if (flags & FLAG_IN_RANGE) != 0 && ub >= u128::from(width) {
                return EvalOutcome::Ub;
            }
            let sh = ub % u128::from(width);
            let res = (sa >> sh).cast_unsigned() & m;
            if (flags & FLAG_EXACT) != 0 && ((res << sh) & m) != ua {
                return EvalOutcome::Ub;
            }
            EvalOutcome::Ok(res)
        }
        SliceOp::Rotl => {
            let sh = ub % u128::from(width);
            if sh == 0 {
                EvalOutcome::Ok(ua)
            } else {
                EvalOutcome::Ok(((ua << sh) | (ua >> (u128::from(width) - sh))) & m)
            }
        }
        SliceOp::Rotr => {
            let sh = ub % u128::from(width);
            if sh == 0 {
                EvalOutcome::Ok(ua)
            } else {
                EvalOutcome::Ok(((ua >> sh) | (ua << (u128::from(width) - sh))) & m)
            }
        }
        SliceOp::Umin => EvalOutcome::Ok(ua.min(ub)),
        SliceOp::Umax => EvalOutcome::Ok(ua.max(ub)),
        SliceOp::Smin => EvalOutcome::Ok(sa.min(sb).cast_unsigned() & m),
        SliceOp::Smax => EvalOutcome::Ok(sa.max(sb).cast_unsigned() & m),
        SliceOp::Neg => {
            if (flags & FLAG_NSW) != 0 && sa == smin {
                return EvalOutcome::Ub;
            }
            EvalOutcome::Ok(ua.wrapping_neg() & m)
        }
        SliceOp::Not => EvalOutcome::Ok((!ua) & m),
        SliceOp::Clz => {
            if (flags & FLAG_NONZERO) != 0 && ua == 0 {
                return EvalOutcome::Ub;
            }
            let res = if ua == 0 {
                width
            } else {
                ua.leading_zeros().saturating_sub(128 - width)
            };
            EvalOutcome::Ok(u128::from(res))
        }
        SliceOp::Ctz => {
            if (flags & FLAG_NONZERO) != 0 && ua == 0 {
                return EvalOutcome::Ub;
            }
            let res = if ua == 0 { width } else { ua.trailing_zeros().min(width) };
            EvalOutcome::Ok(u128::from(res))
        }
        SliceOp::Popcnt => EvalOutcome::Ok(u128::from(ua.count_ones())),
        SliceOp::Bswap => {
            let bytes = (width / 8).max(1);
            let mut out = 0u128;
            for i in 0..bytes {
                let b = (ua >> (i * 8)) & 0xFF;
                out |= b << ((bytes - 1 - i) * 8);
            }
            EvalOutcome::Ok(out & m)
        }
        SliceOp::Bitrev => {
            let mut out = 0u128;
            for i in 0..width {
                if ((ua >> i) & 1) != 0 {
                    out |= 1u128 << (width - 1 - i);
                }
            }
            EvalOutcome::Ok(out & m)
        }
        SliceOp::Select => EvalOutcome::Ok(if (ua & 1) != 0 { ub } else { uc }),
    }
}

/// Evaluates an [`AirSlice`] at concrete `width` bits on `inputs`.
pub(crate) fn eval_slice(slice: &AirSlice, inputs: &[u128], width: u32) -> EvalOutcome {
    if !(1..=128).contains(&width) {
        return EvalOutcome::Trap;
    }
    let m = width_mask(width);
    let mut vals = Vec::with_capacity(slice.nodes.len().min(256));
    for node in &slice.nodes {
        let value = match node {
            SliceNode::Var(v) => inputs.get(usize::from(*v)).copied().unwrap_or(0) & m,
            SliceNode::Const(c) => *c & m,
            SliceNode::AllOnes => m,
            SliceNode::Op { op, args, flags } => {
                if args.len() != op.arity() {
                    return EvalOutcome::Trap;
                }
                let mut storage = [0u128; 3];
                let Some(evaluated) = storage.get_mut(..args.len()) else {
                    return EvalOutcome::Trap;
                };
                for (slot, &a) in evaluated.iter_mut().zip(args) {
                    let Some(&value) = vals.get(usize::from(a)) else {
                        return EvalOutcome::Trap;
                    };
                    *slot = value;
                }
                match eval_op(*op, evaluated, *flags, width) {
                    EvalOutcome::Ok(v) => v,
                    err @ (EvalOutcome::Trap | EvalOutcome::Ub) => return err,
                }
            }
        };
        vals.push(value);
    }
    match vals.get(usize::from(slice.root)) {
        Some(&value) => EvalOutcome::Ok(value),
        None => EvalOutcome::Trap,
    }
}

// ---------------------------------------------------------------------------
// Declarative Rule Model (1:1 wire/text parity with `crates/blaze-lir/src/simplify/rules/rule_data.rs`)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum ConstPred {
    Any,
    IsPowerOfTwo,
    NonZero,
    Mask,
    BitWidth,
    LessThanWidth,
    AllOnes,
    Exact(u64),
}

impl ConstPred {
    pub(crate) fn check(self, c: u128, width: u32) -> bool {
        let m = width_mask(width);
        let v = c & m;
        match self {
            Self::Any => true,
            Self::IsPowerOfTwo => v != 0 && (v & (v - 1)) == 0,
            Self::NonZero => v != 0,
            Self::Mask => v != 0 && (v & v.wrapping_add(1)) == 0,
            Self::BitWidth => v == u128::from(width),
            Self::LessThanWidth => v < u128::from(width),
            Self::AllOnes => v == m,
            Self::Exact(e) => v == (u128::from(e) & m),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum ConstFoldOp {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Dec,
    Ctz,
    Neg,
    Not,
}

impl ConstFoldOp {
    pub(crate) const fn is_unary(self) -> bool {
        matches!(self, Self::Dec | Self::Ctz | Self::Neg | Self::Not)
    }

    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            Self::Add => "add",
            Self::Sub => "sub",
            Self::Mul => "mul",
            Self::And => "and",
            Self::Or => "or",
            Self::Xor => "xor",
            Self::Dec => "dec",
            Self::Ctz => "ctz",
            Self::Neg => "neg",
            Self::Not => "not",
        }
    }

    pub(crate) fn parse(s: &str) -> Option<Self> {
        match s {
            "add" => Some(Self::Add),
            "sub" => Some(Self::Sub),
            "mul" => Some(Self::Mul),
            "and" => Some(Self::And),
            "or" => Some(Self::Or),
            "xor" => Some(Self::Xor),
            "dec" => Some(Self::Dec),
            "ctz" => Some(Self::Ctz),
            "neg" => Some(Self::Neg),
            "not" => Some(Self::Not),
            _ => None,
        }
    }

    pub(crate) fn eval(self, a: u128, b: u128, width: u32) -> u128 {
        let m = width_mask(width);
        let ua = a & m;
        let ub = b & m;
        let r = match self {
            Self::Add => ua.wrapping_add(ub),
            Self::Sub => ua.wrapping_sub(ub),
            Self::Mul => ua.wrapping_mul(ub),
            Self::And => ua & ub,
            Self::Or => ua | ub,
            Self::Xor => ua ^ ub,
            Self::Dec => ua.wrapping_sub(1),
            Self::Ctz => u128::from(ua.trailing_zeros().min(width)),
            Self::Neg => ua.wrapping_neg(),
            Self::Not => !ua,
        };
        r & m
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum PatExpr {
    Var(u8),
    Const { slot: u8, pred: ConstPred },
    Lit(u64),
    LitAllOnes,
    Op { op: SliceOp, args: Vec<PatExpr> },
    ConstFold { op: ConstFoldOp, lhs_slot: u8, rhs_slot: u8 },
}

impl PatExpr {
    /// Only canonical DAGs with literals representable in the rule format can become patterns.
    pub(crate) fn from_slice(slice: &AirSlice) -> Option<Self> {
        fn build(nodes: &[SliceNode], idx: usize) -> Option<PatExpr> {
            Some(match nodes.get(idx)? {
                SliceNode::Var(v) => PatExpr::Var(*v),
                SliceNode::Const(c) => {
                    let Ok(literal) = u64::try_from(*c) else { return None };
                    PatExpr::Lit(literal)
                }
                SliceNode::AllOnes => PatExpr::LitAllOnes,
                SliceNode::Op { op, args, .. } => {
                    if args.len() != op.arity() {
                        return None;
                    }
                    let earlier = nodes.get(..idx)?;
                    let args = args.iter().map(|&a| build(earlier, usize::from(a))).collect::<Option<_>>()?;
                    PatExpr::Op { op: *op, args }
                }
            })
        }
        build(&slice.nodes, usize::from(slice.root))
    }

    pub(crate) fn format_sexpr(&self) -> String {
        let mut s = String::new();
        self.write_sexpr(&mut s);
        s
    }

    fn write_sexpr(&self, out: &mut String) {
        match self {
            Self::Var(v) => {
                super::check_format(write!(out, "?{v}"));
            }
            Self::Const { slot, pred } => {
                super::check_format(write!(out, "#{slot}"));
                match pred {
                    ConstPred::Any => {}
                    ConstPred::IsPowerOfTwo => out.push_str(":pow2"),
                    ConstPred::NonZero => out.push_str(":nz"),
                    ConstPred::Mask => out.push_str(":mask"),
                    ConstPred::BitWidth => out.push_str(":bitwidth"),
                    ConstPred::LessThanWidth => out.push_str(":ltw"),
                    ConstPred::AllOnes => out.push_str(":allones"),
                    ConstPred::Exact(v) => {
                        super::check_format(write!(out, ":exact={v}"));
                    }
                }
            }
            Self::Lit(v) => {
                super::check_format(write!(out, "{v}"));
            }
            Self::LitAllOnes => out.push_str("-1"),
            Self::Op { op, args } => {
                out.push('(');
                out.push_str(op.as_str());
                for a in args {
                    out.push(' ');
                    a.write_sexpr(out);
                }
                out.push(')');
            }
            Self::ConstFold { op, lhs_slot, rhs_slot } => {
                if op.is_unary() {
                    super::check_format(write!(out, "(@{} #{lhs_slot})", op.as_str()));
                } else {
                    super::check_format(write!(out, "(@{} #{lhs_slot} #{rhs_slot})", op.as_str()));
                }
            }
        }
    }

    pub(crate) fn max_var_slot(&self) -> Option<u8> {
        match self {
            Self::Var(v) => Some(*v),
            Self::Op { args, .. } => args.iter().filter_map(Self::max_var_slot).max(),
            Self::Lit(_) | Self::LitAllOnes | Self::Const { .. } | Self::ConstFold { .. } => None,
        }
    }

    pub(crate) fn max_const_slot(&self) -> Option<u8> {
        match self {
            Self::Const { slot, .. } => Some(*slot),
            Self::ConstFold { op, lhs_slot, rhs_slot } => {
                if op.is_unary() {
                    Some(*lhs_slot)
                } else {
                    Some((*lhs_slot).max(*rhs_slot))
                }
            }
            Self::Op { args, .. } => args.iter().filter_map(Self::max_const_slot).max(),
            Self::Lit(_) | Self::LitAllOnes | Self::Var(_) => None,
        }
    }

    pub(crate) fn const_preds(&self, out: &mut [ConstPred; MAX_SLICE_VARS]) {
        match self {
            Self::Const { slot, pred } => {
                if let Some(entry) = out.get_mut(usize::from(*slot)) {
                    *entry = *pred;
                }
            }
            Self::Op { args, .. } => {
                for a in args {
                    a.const_preds(out);
                }
            }
            Self::Lit(_) | Self::LitAllOnes | Self::Var(_) | Self::ConstFold { .. } => {}
        }
    }

    pub(crate) fn bound_masks(&self) -> (u16, u16) {
        match self {
            Self::Var(v) => (1u16 << (*v).min(15), 0),
            Self::Const { slot, .. } => (0, 1u16 << (*slot).min(15)),
            Self::ConstFold { op, lhs_slot, rhs_slot } => {
                let mut cm = 1u16 << (*lhs_slot).min(15);
                if !op.is_unary() {
                    cm |= 1u16 << (*rhs_slot).min(15);
                }
                (0, cm)
            }
            Self::Op { args, .. } => args.iter().fold((0u16, 0u16), |(vm, cm), a| {
                let (av, ac) = a.bound_masks();
                (vm | av, cm | ac)
            }),
            Self::Lit(_) | Self::LitAllOnes => (0, 0),
        }
    }

    pub(crate) fn has_trapping_op(&self) -> bool {
        match self {
            Self::Op { op, args } => op.may_trap() || args.iter().any(Self::has_trapping_op),
            Self::Lit(_) | Self::LitAllOnes | Self::Var(_) | Self::Const { .. } | Self::ConstFold { .. } => false,
        }
    }

    pub(crate) fn node_count(&self) -> usize {
        match self {
            Self::Op { args, .. } => 1 + args.iter().map(Self::node_count).sum::<usize>(),
            Self::Lit(_) | Self::LitAllOnes | Self::Var(_) | Self::Const { .. } | Self::ConstFold { .. } => 1,
        }
    }

    pub(crate) fn eval(&self, vars: &[u128], consts: &[u128], root_flags: u8, width: u32) -> EvalOutcome {
        if !(1..=128).contains(&width) {
            return EvalOutcome::Trap;
        }
        self.eval_inner(vars, consts, root_flags, true, width)
    }

    fn eval_inner(
        &self,
        vars: &[u128],
        consts: &[u128],
        root_flags: u8,
        is_root: bool,
        width: u32,
    ) -> EvalOutcome {
        let m = width_mask(width);
        match self {
            Self::Var(v) => EvalOutcome::Ok(vars.get(usize::from(*v)).copied().unwrap_or(0) & m),
            Self::Const { slot, .. } => EvalOutcome::Ok(consts.get(usize::from(*slot)).copied().unwrap_or(0) & m),
            Self::Lit(v) => EvalOutcome::Ok(u128::from(*v) & m),
            Self::LitAllOnes => EvalOutcome::Ok(m),
            Self::ConstFold { op, lhs_slot, rhs_slot } => {
                let a = consts.get(usize::from(*lhs_slot)).copied().unwrap_or(0);
                let b = consts.get(usize::from(*rhs_slot)).copied().unwrap_or(0);
                EvalOutcome::Ok(op.eval(a, b, width))
            }
            Self::Op { op, args } => {
                if args.len() != op.arity() {
                    return EvalOutcome::Trap;
                }
                let mut storage = [0u128; 3];
                let Some(evaluated) = storage.get_mut(..args.len()) else {
                    return EvalOutcome::Trap;
                };
                for (slot, a) in evaluated.iter_mut().zip(args) {
                    match a.eval_inner(vars, consts, 0, false, width) {
                        EvalOutcome::Ok(v) => *slot = v,
                        err @ (EvalOutcome::Trap | EvalOutcome::Ub) => return err,
                    }
                }
                let flags = if is_root { root_flags } else { 0 };
                eval_op(*op, evaluated, flags, width)
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum SideCond {
    NoSignedWrap,
    NoUnsignedWrap,
    Exact,
    InRange,
    Disjoint,
    WidthAtMost(u8),
    WidthAtLeast(u8),
    TargetIsa(TargetIsa),
    NonZero(u8),
    NonNegative(u8),
}

impl SideCond {
    pub(crate) fn format(&self) -> String {
        match *self {
            Self::NoSignedWrap => "nsw".to_owned(),
            Self::NoUnsignedWrap => "nuw".to_owned(),
            Self::Exact => "exact".to_owned(),
            Self::InRange => "in_range".to_owned(),
            Self::Disjoint => "disjoint".to_owned(),
            Self::WidthAtMost(w) => format!("width<={w}"),
            Self::WidthAtLeast(w) => format!("width>={w}"),
            Self::TargetIsa(isa) => format!("isa={}", isa.as_str()),
            Self::NonZero(v) => format!("nonzero(?{v})"),
            Self::NonNegative(v) => format!("nonneg(?{v})"),
        }
    }

    pub(crate) fn parse(s: &str) -> Result<Self, String> {
        match s {
            "nsw" => Ok(Self::NoSignedWrap),
            "nuw" => Ok(Self::NoUnsignedWrap),
            "exact" => Ok(Self::Exact),
            "in_range" => Ok(Self::InRange),
            "disjoint" => Ok(Self::Disjoint),
            _ => {
                if let Some(w) = s.strip_prefix("width<=") {
                    w.parse::<u8>()
                        .map(Self::WidthAtMost)
                        .map_err(|e| format!("invalid width<= cond: {s}: {e}"))
                } else if let Some(w) = s.strip_prefix("width>=") {
                    w.parse::<u8>()
                        .map(Self::WidthAtLeast)
                        .map_err(|e| format!("invalid width>= cond: {s}: {e}"))
                } else if let Some(isa) = s.strip_prefix("isa=") {
                    TargetIsa::parse(isa)
                        .map(Self::TargetIsa)
                        .ok_or_else(|| format!("invalid isa cond: {s}"))
                } else if let Some(inner) = s.strip_prefix("nonzero(?").and_then(|x| x.strip_suffix(')')) {
                    inner
                        .parse::<u8>()
                        .map(Self::NonZero)
                        .map_err(|e| format!("invalid nonzero cond: {s}: {e}"))
                } else if let Some(inner) = s.strip_prefix("nonneg(?").and_then(|x| x.strip_suffix(')')) {
                    inner
                        .parse::<u8>()
                        .map(Self::NonNegative)
                        .map_err(|e| format!("invalid nonneg cond: {s}: {e}"))
                } else {
                    Err(format!("unknown side condition: {s}"))
                }
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum ProofTag {
    ExhaustiveWidth(u8),
    SmtVerified { solver_hash: u64 },
    LeanVerified { theorem: String },
    DifferentialFuzz { cases: u32 },
}

impl ProofTag {
    pub(crate) fn is_zero_tcb_certified(&self) -> bool {
        match self {
            Self::LeanVerified { theorem } => !theorem.is_empty(),
            Self::ExhaustiveWidth(w) => *w >= 1 && *w <= 8,
            Self::SmtVerified { .. } | Self::DifferentialFuzz { .. } => false,
        }
    }

    pub(crate) fn format(&self) -> String {
        match self {
            Self::LeanVerified { theorem } => format!("lean:{theorem}"),
            Self::ExhaustiveWidth(w) => format!("exhaustive:{w}"),
            Self::SmtVerified { solver_hash } => format!("smt:{solver_hash:016x}"),
            Self::DifferentialFuzz { cases } => format!("fuzz:{cases}"),
        }
    }

    pub(crate) fn parse(s: &str) -> Result<Self, String> {
        if let Some(thm) = s.strip_prefix("lean:") {
            if thm.is_empty() {
                return Err("empty lean theorem name".to_owned());
            }
            Ok(Self::LeanVerified { theorem: thm.to_owned() })
        } else if let Some(w) = s.strip_prefix("exhaustive:") {
            let bits = w.parse::<u8>().map_err(|e| format!("bad exhaustive width: {s}: {e}"))?;
            Ok(Self::ExhaustiveWidth(bits))
        } else if let Some(h) = s.strip_prefix("smt:") {
            let hash = u64::from_str_radix(h, 16).map_err(|e| format!("bad smt hash: {s}: {e}"))?;
            Ok(Self::SmtVerified { solver_hash: hash })
        } else if let Some(c) = s.strip_prefix("fuzz:") {
            let cases = c.parse::<u32>().map_err(|e| format!("bad fuzz count: {s}: {e}"))?;
            Ok(Self::DifferentialFuzz { cases })
        } else {
            Err(format!("unknown proof tag: {s}"))
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RuleEntry {
    pub(crate) name: String,
    pub(crate) lhs: PatExpr,
    pub(crate) rhs: PatExpr,
    pub(crate) conds: Vec<SideCond>,
    pub(crate) cost_delta_milli: i32,
    pub(crate) corpus_hits: u32,
    pub(crate) proof: ProofTag,
}

impl RuleEntry {
    pub(crate) fn root_flags(&self) -> u8 {
        let mut f = 0u8;
        for c in &self.conds {
            match c {
                SideCond::NoSignedWrap => f |= FLAG_NSW,
                SideCond::NoUnsignedWrap => f |= FLAG_NUW,
                SideCond::Exact => f |= FLAG_EXACT,
                SideCond::InRange => f |= FLAG_IN_RANGE,
                SideCond::Disjoint => f |= FLAG_DISJOINT,
                SideCond::WidthAtMost(_) | SideCond::WidthAtLeast(_) | SideCond::TargetIsa(_)
                | SideCond::NonZero(_) | SideCond::NonNegative(_) => {}
            }
        }
        f
    }

    pub(crate) fn impact_rank(&self) -> i64 {
        i64::from(self.cost_delta_milli) * i64::from(self.corpus_hits.max(1))
    }

    pub(crate) fn format_line(&self) -> String {
        let cond_str = if self.conds.is_empty() {
            "none".to_owned()
        } else {
            self.conds.iter().map(SideCond::format).collect::<Vec<_>>().join(",")
        };
        format!(
            "rule {} | {} => {} | cond={} | delta={} | hits={} | proof={}",
            self.name,
            self.lhs.format_sexpr(),
            self.rhs.format_sexpr(),
            cond_str,
            self.cost_delta_milli,
            self.corpus_hits,
            self.proof.format()
        )
    }
}

pub(crate) fn parse_pat_expr(src: &str) -> Result<PatExpr, String> {
    let bytes = src.as_bytes();
    let (expr, next) = parse_pat_node(bytes, 0, 0)?;
    let rest = skip_ws(bytes, next);
    if rest != bytes.len() {
        return Err(format!("trailing tokens in pattern `{src}`"));
    }
    Ok(expr)
}

fn skip_ws(bytes: &[u8], mut pos: usize) -> usize {
    while matches!(bytes.get(pos), Some(b' ' | b'\t')) {
        pos += 1;
    }
    pos
}

fn read_atom(bytes: &[u8], start: usize) -> Result<(&str, usize), String> {
    let mut end = start;
    while bytes.get(end).is_some_and(|&b| !matches!(b, b' ' | b'\t' | b'(' | b')')) {
        end += 1;
    }
    let atom = bytes.get(start..end).ok_or_else(|| format!("invalid atom offset {start}"))?;
    let s = std::str::from_utf8(atom).map_err(|e| format!("invalid atom at {start}: {e}"))?;
    Ok((s, end))
}

fn parse_const_atom(atom: &str) -> Result<(u8, ConstPred), String> {
    let body = atom
        .strip_prefix('#')
        .ok_or_else(|| format!("expected #const, got `{atom}`"))?;
    let (slot_s, pred) = match body.split_once(':') {
        None => (body, ConstPred::Any),
        Some((sb, pb)) => {
            let p = match pb {
                "any" => ConstPred::Any,
                "pow2" => ConstPred::IsPowerOfTwo,
                "nz" => ConstPred::NonZero,
                "mask" => ConstPred::Mask,
                "bitwidth" => ConstPred::BitWidth,
                "ltw" => ConstPred::LessThanWidth,
                "allones" => ConstPred::AllOnes,
                _ => {
                    if let Some(v) = pb.strip_prefix("exact=") {
                        ConstPred::Exact(v.parse::<u64>().map_err(|e| format!("bad exact pred `{pb}`: {e}"))?)
                    } else {
                        return Err(format!("unknown const pred `{pb}`"));
                    }
                }
            };
            (sb, p)
        }
    };
    let slot = slot_s.parse::<u8>().map_err(|e| format!("bad const slot `{atom}`: {e}"))?;
    if usize::from(slot) >= MAX_SLICE_VARS {
        return Err(format!("const slot out of range `{atom}`"));
    }
    Ok((slot, pred))
}

fn parse_pat_node(bytes: &[u8], pos: usize, depth: usize) -> Result<(PatExpr, usize), String> {
    if depth > MAX_SLICE_OPS {
        return Err(format!("pattern exceeds {MAX_SLICE_OPS} nested operations"));
    }
    let pos = skip_ws(bytes, pos);
    if pos >= bytes.len() {
        return Err("unexpected end of pattern".to_owned());
    }
    if bytes.get(pos) == Some(&b'(') {
        let p = skip_ws(bytes, pos + 1);
        let (tok, mut cur) = read_atom(bytes, p)?;
        if let Some(fold_name) = tok.strip_prefix('@') {
            let fold_op = ConstFoldOp::parse(fold_name)
                .ok_or_else(|| format!("unknown const fold op `@{fold_name}`"))?;
            let (a_tok, c1) = read_atom(bytes, skip_ws(bytes, cur))?;
            let (lhs_slot, _) = parse_const_atom(a_tok)?;
            cur = c1;
            let rhs_slot = if fold_op.is_unary() {
                0
            } else {
                let (b_tok, c2) = read_atom(bytes, skip_ws(bytes, cur))?;
                let (rs, _) = parse_const_atom(b_tok)?;
                cur = c2;
                rs
            };
            cur = skip_ws(bytes, cur);
            if bytes.get(cur) != Some(&b')') {
                return Err("missing closing `)` in const fold".to_owned());
            }
            return Ok((PatExpr::ConstFold { op: fold_op, lhs_slot, rhs_slot }, cur + 1));
        }
        let op = SliceOp::parse(tok).ok_or_else(|| format!("unknown op `{tok}`"))?;
        let mut args = Vec::with_capacity(op.arity());
        for _ in 0..op.arity() {
            let (child, next_cur) = parse_pat_node(bytes, cur, depth + 1)?;
            args.push(child);
            cur = next_cur;
        }
        cur = skip_ws(bytes, cur);
        if bytes.get(cur) != Some(&b')') {
            return Err(format!("missing closing `)` for op `{tok}`"));
        }
        return Ok((PatExpr::Op { op, args }, cur + 1));
    }

    let (atom, next) = read_atom(bytes, pos)?;
    if let Some(vs) = atom.strip_prefix('?') {
        let slot = vs.parse::<u8>().map_err(|e| format!("bad var `{atom}`: {e}"))?;
        if usize::from(slot) >= MAX_SLICE_VARS {
            return Err(format!("var slot out of range `{atom}`"));
        }
        Ok((PatExpr::Var(slot), next))
    } else if atom.starts_with('#') {
        let (slot, pred) = parse_const_atom(atom)?;
        Ok((PatExpr::Const { slot, pred }, next))
    } else if atom == "-1" {
        Ok((PatExpr::LitAllOnes, next))
    } else if let Ok(v) = atom.parse::<u64>() {
        Ok((PatExpr::Lit(v), next))
    } else {
        Err(format!("invalid pattern atom `{atom}`"))
    }
}

pub(crate) fn parse_blzrules(src: &str) -> Result<Vec<RuleEntry>, String> {
    let mut rules = Vec::new();
    let mut seen_version = false;
    for (idx, raw_line) in src.lines().enumerate() {
        let line_no = idx + 1;
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        if !seen_version {
            if line != "version 1" {
                return Err(format!("line {line_no}: expected `version 1`, got `{line}`"));
            }
            seen_version = true;
            continue;
        }
        let parts: Vec<&str> = line.split('|').map(str::trim).collect();
        let [header, rewrite, conditions, delta, hits, proof_field] = parts.as_slice() else {
            return Err(format!("line {line_no}: expected 6 `|` fields, got {}", parts.len()));
        };
        let name = header
            .strip_prefix("rule ")
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .ok_or_else(|| format!("line {line_no}: invalid rule name `{}`", header))?
            .to_owned();
        let (lhs_s, rhs_s) = rewrite
            .split_once("=>")
            .ok_or_else(|| format!("line {line_no}: missing `=>` in `{}`", rewrite))?;
        let lhs = parse_pat_expr(lhs_s.trim()).map_err(|e| format!("line {line_no} lhs: {e}"))?;
        if !matches!(&lhs, PatExpr::Op { .. }) {
            return Err(format!("line {line_no}: LHS must be rooted at an operation"));
        }
        let rhs = parse_pat_expr(rhs_s.trim()).map_err(|e| format!("line {line_no} rhs: {e}"))?;
        let (lv, lc) = lhs.bound_masks();
        let (rv, rc) = rhs.bound_masks();
        if (rv & !lv) != 0 {
            return Err(format!("line {line_no}: RHS references unbound variable"));
        }
        if (rc & !lc) != 0 {
            return Err(format!("line {line_no}: RHS references unbound constant"));
        }
        let cond_raw = conditions
            .strip_prefix("cond=")
            .ok_or_else(|| format!("line {line_no}: missing `cond=`"))?;
        let mut conds = Vec::new();
        if cond_raw != "none" && !cond_raw.is_empty() {
            for c in cond_raw.split(',').map(str::trim) {
                conds.push(SideCond::parse(c).map_err(|e| format!("line {line_no}: {e}"))?);
            }
        }
        let cost_delta_milli = delta
            .strip_prefix("delta=")
            .ok_or_else(|| format!("line {line_no}: missing `delta=`"))?
            .parse::<i32>()
            .map_err(|e| format!("line {line_no}: invalid delta: {e}"))?;
        let corpus_hits = hits
            .strip_prefix("hits=")
            .ok_or_else(|| format!("line {line_no}: missing `hits=`"))?
            .parse::<u32>()
            .map_err(|e| format!("line {line_no}: invalid hits: {e}"))?;
        let proof_raw = proof_field
            .strip_prefix("proof=")
            .ok_or_else(|| format!("line {line_no}: missing `proof=`"))?;
        let proof = ProofTag::parse(proof_raw).map_err(|e| format!("line {line_no}: {e}"))?;
        rules.push(RuleEntry { name, lhs, rhs, conds, cost_delta_milli, corpus_hits, proof });
    }
    if !seen_version {
        return Err("missing `version 1` header".to_owned());
    }
    Ok(rules)
}

pub(crate) fn format_blzrules(rules: &[RuleEntry]) -> String {
    let mut out = String::new();
    out.push_str("# Blaze declarative E-Graph rewrite rules (zero-TCB Lean 4 certified).\n");
    out.push_str("# Auto-maintained by `blaze run -q -p scripts --bin superopt -- run --write-rules`.\n");
    out.push_str("# Paired with `crates/blaze-lir/src/simplify/rules/verified_rules.blzrules` & `verified_rules.rs` (30 rules proved\n");
    out.push_str("# by `BlazeSemantics.RewriteVerify.verifiedRules_all_sound` running live in `simplify::rules`).\n");
    out.push_str("# Every committed rule MUST carry zero-TCB certification (`proof=lean:<theorem>` or\n");
    out.push_str("# `proof=exhaustive:<width<=8>`); `rule_data::SHIPPED_RULES` refuses uncertified rules at compile time.\n");
    out.push_str("# Sorted deterministically by (delta * hits) desc, then name asc.\n");
    out.push_str("version 1\n\n");
    for r in rules {
        out.push_str(&r.format_line());
        out.push('\n');
    }
    out
}

/// Explicit deterministic PRNG (SplitMix64) — zero ambient randomness.
#[derive(Clone, Copy, Debug)]
pub(crate) struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    pub(crate) const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub(crate) fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub(crate) fn next_usize(&mut self, bound: usize) -> usize {
        if bound <= 1 {
            0
        } else {
            // The remainder is below the usize bound even on 32-bit hosts.
            (self.next_u64() % bound.widen_to::<u64>()).truncate_to::<usize>()
        }
    }

    pub(crate) fn next_f64(&mut self) -> f64 {
        // The high 53 random bits fit exactly in the f64 significand.
        let sample = self.next_u64() >> 11;
        let high = (sample >> 32).truncate_to::<u32>();
        let low = sample.truncate_to::<u32>();
        (f64::from(high) * 4_294_967_296.0 + f64::from(low)) / 9_007_199_254_740_992.0
    }
}

/// Formats a 32-byte BLAKE3 digest as lowercase hex using `blaze_hex`.
pub(crate) fn hex_hash(hash: &[u8; 32]) -> String {
    blaze_hex::Hex(hash).to_string()
}

impl fmt::Display for TargetIsa {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}
