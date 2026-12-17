//! Front-end driver bridging lowered `requires(...)` / `ensures(...)` clauses on [`Body`] to
//! `blaze-typeck::contracts` -> `blaze-formal::octagon::Octagon`.
//!
//! Pure sans-IO, zero `core::fmt`, zero `as` casts, zero `unsafe`, bounded loops (Rule 18).

#![blaze::sans_io]

use blaze_own::Alloc;
use blaze_typeck as tc;
use blaze_typeck::contracts::{
    ContractProof, ContractViolation, WireOffsetCheck, verify_body_contracts,
};

use super::body::Body;

/// Parses a Rust/Blaze integer literal token slice (decimal, `0x` hex, `0b` binary, optional `_`
/// separators, optional integer type suffix like `usize`/`i64`/`u32`) into a signed `i64`.
pub fn parse_int_literal(raw: &str) -> Option<i64> {
    let s = raw.trim();
    if s.is_empty() {
        return None;
    }
    let (radix, rest) = if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        (16u128, hex)
    } else if let Some(bin) = s.strip_prefix("0b").or_else(|| s.strip_prefix("0B")) {
        (2u128, bin)
    } else if let Some(oct) = s.strip_prefix("0o").or_else(|| s.strip_prefix("0O")) {
        (8u128, oct)
    } else {
        (10u128, s)
    };

    // Strip optional integer suffix (`u8`, `u16`, `u32`, `u64`, `u128`, `usize`, `i8`, ..., `isize`).
    let bytes = rest.as_bytes();
    let mut end = bytes.len();
    for (idx, &b) in bytes.iter().enumerate() {
        if b == b'u' || b == b'i' {
            end = idx;
            break;
        }
    }
    let digits = bytes.get(..end)?;
    if digits.is_empty() {
        return None;
    }

    let mut acc: u128 = 0;
    let mut saw_digit = false;
    for &b in digits {
        if b == b'_' {
            continue;
        }
        let d = match b {
            b'0'..=b'9' => u128::from(b - b'0'),
            b'a'..=b'f' if radix == 16 => u128::from(b - b'a' + 10),
            b'A'..=b'F' if radix == 16 => u128::from(b - b'A' + 10),
            _ => return None,
        };
        if d >= radix {
            return None;
        }
        saw_digit = true;
        acc = acc.checked_mul(radix)?.checked_add(d)?;
    }
    if !saw_digit {
        return None;
    }
    i64::try_from(acc).ok()
}

/// Checks all `requires(...)` / `ensures(...)` refinement contracts on `body` via `blaze-typeck`
/// -> `blaze-formal`'s Octagon DBM solver.
///
/// Fast-paths unmarked bodies (`requires.is_empty() && ensures.is_empty()`) at zero cost (`Ok(None)`).
#[inline]
pub fn check_body_contracts(
    body: &Body<'_>,
    alloc: Alloc<'_>,
) -> Result<Option<ContractProof>, ContractViolation> {
    check_body_contracts_with_wire_checks(body, &[], alloc)
}

/// Checks `requires(...)` / `ensures(...)` contracts plus explicit wire/slice offset bounds on
/// `body` via `blaze-formal`'s Octagon DBM solver.
pub fn check_body_contracts_with_wire_checks(
    body: &Body<'_>,
    wire_checks: &[WireOffsetCheck],
    alloc: Alloc<'_>,
) -> Result<Option<ContractProof>, ContractViolation> {
    if body.typeck.requires.is_empty() && body.typeck.ensures.is_empty() && wire_checks.is_empty() {
        return Ok(None);
    }
    let bv = body.typeck.view(tc::PTys::EMPTY);
    let item_text = body.lowered.view().item();
    let proof = verify_body_contracts(
        &bv,
        |expr_id| {
            let range = bv.expr_ranges.get(expr_id.ix()).copied()?;
            let start = usize::try_from(range.start).ok()?;
            let end = usize::try_from(range.end).ok()?;
            let slice = item_text.get(start..end)?;
            parse_int_literal(slice)
        },
        wire_checks,
        alloc,
    )?;
    Ok(Some(proof))
}

#[cfg(test)]
mod tests {
    use super::{ContractViolation, parse_int_literal, tc, verify_body_contracts};

    #[test]
    fn parse_int_literal_handles_decimal_hex_binary_and_suffixes() {
        assert_eq!(parse_int_literal("0"), Some(0));
        assert_eq!(parse_int_literal("42_usize"), Some(42));
        assert_eq!(parse_int_literal("1_024u64"), Some(1024));
        assert_eq!(parse_int_literal("0x10u32"), Some(16));
        assert_eq!(parse_int_literal("0b1010_i64"), Some(10));
        assert_eq!(parse_int_literal("not_a_num"), None);
    }

    #[test]
    fn front2_contracts_verify_body_view_end_to_end() {
        let h = blaze_own::testing::heap();
        let alloc = h.alloc();

        // Construct a BodyView representing:
        // fn step(x: i64) -> (r: i64) requires(x >= 0) ensures(r > x) { x + 1 }
        let pat_x = tc::PatId(0);
        let pat_r = tc::PatId(1);
        let ann = tc::BindAnn { by_ref: None, mutable: false };
        let pats = [
            tc::Pat::Bind { ann, name: tc::Name::of("x"), sub: None, ty: None },
            tc::Pat::Bind { ann, name: tc::Name::of("r"), sub: None, ty: None },
        ];
        // Exprs:
        // 0: x, 1: 0, 2: x >= 0 (requires)
        // 3: x, 4: 1, 5: x + 1 (body root)
        // 6: r, 7: x, 8: r > x (ensures)
        // 9: r <= x (bad ensures)
        let exprs = [
            tc::Expr::Local(pat_x),
            tc::Expr::Lit(tc::Lit::Int(None)),
            tc::Expr::Binary { op: tc::BinOp::Ge, lhs: tc::ExprId(0), rhs: tc::ExprId(1) },
            tc::Expr::Local(pat_x),
            tc::Expr::Lit(tc::Lit::Int(None)),
            tc::Expr::Binary { op: tc::BinOp::Add, lhs: tc::ExprId(3), rhs: tc::ExprId(4) },
            tc::Expr::Local(pat_r),
            tc::Expr::Local(pat_x),
            tc::Expr::Binary { op: tc::BinOp::Gt, lhs: tc::ExprId(6), rhs: tc::ExprId(7) },
            tc::Expr::Binary { op: tc::BinOp::Le, lhs: tc::ExprId(6), rhs: tc::ExprId(7) },
        ];
        let params = [pat_x];
        let reqs = [tc::ExprId(2)];
        let good_ens = [tc::ExprId(8)];
        let bad_ens = [tc::ExprId(9)];
        let ranges = [tc::Range { start: 0, end: 0 }; 10];
        let pat_ranges = [tc::Range { start: 0, end: 0 }; 2];

        let bv = tc::BodyView {
            owner: tc::ItemKey(1),
            edition: tc::Edition::E2024,
            blaze_edition: None,
            coroutine: None,
            super_lets: &[],
            fn_mode: blaze_zir::FnMode::Exec,
            source_exprs: &[],
            source_pats: &[],
            ghost_lets: &[],
            ghost_blocks: &[],
            proof_blocks: &[],
            decreases: &[],
            recommends: &[],
            root: tc::ExprId(5),
            params: &params,
            exprs: &exprs,
            pats: &pats,
            stmts: &[],
            expr_lists: &[],
            pat_lists: &[],
            stmt_lists: &[],
            arms: &[],
            field_inits: &[],
            field_pats: &[],
            type_lists: &[],
            opt_types: &[],
            paths: &[],
            segments: &[],
            fmt_uses: &[],
            asm_pieces: &[],
            asm_operands: &[],
            asm_clobbers: &[],
            asm_text: "",
            types: tc::PTys::EMPTY,
            expr_ranges: &ranges,
            pat_ranges: &pat_ranges,
            type_list_ranges: &[],
            segment_ranges: &[],
            method_name_ranges: &[],
            call_arg_ints: &[],
            legacy_args: &[],
            unsafe_blocks: &[],
            synthetic_matches: &[],
            expr_editions: &[],
            pat_editions: &[],
            record_expr_schemas: &[],
            closure_param_regions: &[],
            loop_marks: &[],
            for_indices_loops: &[],
            mut_method_bases: &[],
            requires: &reqs,
            ensures: &good_ens,
            ensures_ret: Some(pat_r),
            region_stmts: &[],
            with_stmts: &[],
            with_blocks: &[],
            pat_regions: &[],
            expr_regions: &[],
        };

        let lit_fn = |id: tc::ExprId| match id {
            tc::ExprId(1) => Some(0),
            tc::ExprId(4) => Some(1),
            _ => None,
        };

        let proof = crate::must_ok(verify_body_contracts(&bv, lit_fn, &[], alloc),
            "requires(x >= 0) + { x + 1 } must prove ensures(r > x)");
        assert_eq!(proof.requires_count(), 1);
        assert_eq!(proof.ensures_count(), 1);

        let mut bad_bv = bv;
        bad_bv.ensures = &bad_ens;
        let err = crate::must_err(verify_body_contracts(&bad_bv, lit_fn, &[], alloc),
            "requires(x >= 0) + { x + 1 } must refuse ensures(r <= x)");
        assert!(matches!(err, ContractViolation::PostconditionViolated { expr: tc::ExprId(9), .. }));
    }
}
