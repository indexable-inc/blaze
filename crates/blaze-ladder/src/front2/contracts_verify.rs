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
    // ZIR validates the entire suffix, including arbitrary-width integers.
    let blaze_zir::body::form::Lit::Int(_) = blaze_zir::body::lit::lit_of(parser::SyntaxKind::INT_NUMBER, s)? else {
        return None;
    };
    let digits = s.split_once(['i', 'u']).map_or(s, |(digits, _)| digits);
    i64::try_from(crate::front_words::int_value(digits)?).ok()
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
        assert_eq!(parse_int_literal("0xffi56"), Some(255));
        assert_eq!(parse_int_literal("1u32junk"), None);
        assert_eq!(parse_int_literal("2i"), None);
        assert_eq!(parse_int_literal("3u129"), None);
        assert_eq!(parse_int_literal("4usize << 2"), None);
        assert_eq!(parse_int_literal("5f64"), None);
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
