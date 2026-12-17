//! Rule-74 `#[blaze::verified_by(verifier_fn)]` Proof-Token Enforcement
//! (`blaze-typeck::rules::verified_by`).
//!
//! Enforces at compile time that any struct annotated with `#[blaze::verified_by(verifier_fn)]`
//! CANNOT be constructed (via struct literal `S { .. }`, tuple constructor `S(..)`, or unit
//! constructor `S`) outside `verifier_fn` — turning skipped BLAKE3 / Merkle / HMAC / Ed25519
//! verification into an unbypassable compile-time error.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero `core::fmt`, zero
//! `as` casts, bounded walks (Rule 18).

#![blaze::sans_io]

use blaze_hash::HashMap;
use blaze_own::{Alloc, Vec};

use crate::body::{BodyView, Expr};
use crate::columns::Checked;
use crate::ids::{ExprId, ItemKey, Name};
use crate::world::{CtorKind, Def};

/// How a `#[blaze::verified_by(fn_name)]` proof struct was constructed illegally.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ConstructionKind {
    /// Braced struct literal `VerifiedHeader { ... }`.
    StructLiteral,
    /// Tuple struct constructor used directly or as a first-class function.
    TupleCtor,
    /// Unit struct path constructor `VerifiedToken`.
    UnitCtor,
}

/// Error returned when a `#[blaze::verified_by(...)]` attribute is malformed (Rule 3: no fallback).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VerifiedByAttrError {
    /// Attribute had no parenthesized argument list (`#[blaze::verified_by]`).
    MissingArgs,
    /// Attribute argument list was empty (`#[blaze::verified_by()]`).
    EmptyVerifier,
    /// Attribute contained multiple comma-separated arguments or invalid path syntax.
    InvalidVerifierPath,
}

/// Parsed declaration of a `#[blaze::verified_by(verifier_fn)]` proof-token struct.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct VerifiedByDecl {
    /// Checker key of the proof-token struct ADT.
    pub adt: ItemKey,
    /// Struct name hash (for diagnostics).
    pub adt_name: Name,
    /// Checker key of the sole authorized verifier function (or `None` if matched by name).
    pub verifier_fn: Option<ItemKey>,
    /// Verifier function leaf name hash (e.g. `Name::of("verify_blake3")`).
    pub verifier_name: Name,
}

/// One compile-time violation: constructing a `#[blaze::verified_by(fn_name)]` struct outside its
/// authorized verifier function.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct VerifiedByViolation {
    /// Proof-token struct that was illegally constructed.
    pub adt: ItemKey,
    pub adt_name: Name,
    /// The sole authorized verifier function required to construct `adt`.
    pub required_verifier: Option<ItemKey>,
    pub required_verifier_name: Name,
    /// Enclosing function where the illegal construction occurred.
    pub caller_fn: ItemKey,
    /// Expression site of the illegal construction.
    pub site: ExprId,
    pub kind: ConstructionKind,
}

/// Rule-74 proof witness minted when a function body constructs zero `#[blaze::verified_by]`
/// structs outside their authorized verifier functions.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VerifiedByProof {
    owner_fn: ItemKey,
    exprs_checked: u32,
    decls_checked: u32,
}

impl VerifiedByProof {
    #[inline]
    pub const fn owner_fn(self) -> ItemKey {
        self.owner_fn
    }

    #[inline]
    pub const fn exprs_checked(self) -> u32 {
        self.exprs_checked
    }

    #[inline]
    pub const fn decls_checked(self) -> u32 {
        self.decls_checked
    }
}

/// Returns `true` if `path` spells `blaze::verified_by` (allowing whitespace around `::`).
#[inline]
pub fn is_verified_by_attr(path: &str) -> bool {
    path.split_once("::")
        .is_some_and(|(tool, rest)| tool.trim() == "blaze" && rest.trim() == "verified_by")
}

/// Validates a Rust identifier segment (`[A-Za-z_][A-Za-z0-9_]*`).
fn is_valid_ident(seg: &str) -> bool {
    let bytes = seg.as_bytes();
    let Some(&first) = bytes.first() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return false;
    }
    bytes.iter().all(|&b| b.is_ascii_alphanumeric() || b == b'_')
}

/// Parses `args` from `#[blaze::verified_by(verifier_fn)]` (supporting single identifiers or
/// module-qualified paths like `crate::wire::verify_blake3`), returning the leaf verifier
/// function [`Name`]. Refuses empty or malformed arguments with zero fallback (Rule 3).
pub fn parse_verified_by_attr(args: &str) -> Result<Name, VerifiedByAttrError> {
    let Some(inner) = args.trim().strip_prefix('(').and_then(|s| s.strip_suffix(')')) else {
        return Err(VerifiedByAttrError::MissingArgs);
    };
    let inner = inner.trim();
    if inner.is_empty() {
        return Err(VerifiedByAttrError::EmptyVerifier);
    }
    let mut last_seg: Option<&str> = None;
    for raw_seg in inner.split("::") {
        let seg = raw_seg.trim();
        if !is_valid_ident(seg) {
            return Err(VerifiedByAttrError::InvalidVerifierPath);
        }
        last_seg = Some(seg);
    }
    match last_seg {
        Some(leaf) => Ok(Name::of(leaf)),
        None => Err(VerifiedByAttrError::EmptyVerifier),
    }
}

/// Looks up the resolved [`Def`] of expression `e` in `checked.expr_defs`.
#[inline]
fn expr_def_of(checked: &Checked<'_>, e: ExprId) -> Option<Def> {
    let idx = checked.expr_defs.column::<0>().binary_search(&e).ok()?;
    checked.expr_defs.column::<1>().get(idx).copied()
}

/// Returns `true` iff `(owner_fn, owner_fn_name)` is authorized to construct `decl.adt`.
#[inline]
fn is_authorized_verifier(
    decl: &VerifiedByDecl,
    owner_fn: ItemKey,
    owner_fn_name: Name,
) -> bool {
    match decl.verifier_fn {
        Some(expected_key) => owner_fn == expected_key,
        None => owner_fn_name == decl.verifier_name,
    }
}

/// Checks a single list of `(site, constructed_adt, kind)` sites against `decls`.
pub fn check_verified_by_sites<'a>(
    owner_fn: ItemKey,
    owner_fn_name: Name,
    sites: &[(ExprId, ItemKey, ConstructionKind)],
    decls: &[VerifiedByDecl],
    alloc: Alloc<'a>,
) -> Result<VerifiedByProof, Vec<VerifiedByViolation, Alloc<'a>>> {
    check_constructors(owner_fn, owner_fn_name, sites.iter().copied(), sites.len(), decls, alloc)
}

fn check_constructors<'a>(
    owner_fn: ItemKey,
    owner_fn_name: Name,
    sites: impl Iterator<Item = (ExprId, ItemKey, ConstructionKind)>,
    expr_count: usize,
    decls: &[VerifiedByDecl],
    alloc: Alloc<'a>,
) -> Result<VerifiedByProof, Vec<VerifiedByViolation, Alloc<'a>>> {
    let (Ok(exprs_checked), Ok(decls_checked)) = (u32::try_from(expr_count), u32::try_from(decls.len())) else {
        return Err(Vec::new_in(alloc));
    };
    // Index only the forbidden constructors. Traversal is bounded by the input and
    // emitted diagnostics, with no prefix that can establish a whole-body proof.
    let mut forbidden: HashMap<ItemKey, Vec<&VerifiedByDecl, Alloc<'a>>, Alloc<'a>> = HashMap::new_in(alloc);
    for decl in decls {
        if !is_authorized_verifier(decl, owner_fn, owner_fn_name) {
            forbidden.entry(decl.adt).or_insert_with(|| Vec::new_in(alloc)).push(decl);
        }
    }
    let mut violations = Vec::new_in(alloc);
    for (site, adt, kind) in sites {
        if let Some(matches) = forbidden.get(&adt) {
            for decl in matches {
                violations.push(VerifiedByViolation {
                    adt: decl.adt,
                    adt_name: decl.adt_name,
                    required_verifier: decl.verifier_fn,
                    required_verifier_name: decl.verifier_name,
                    caller_fn: owner_fn,
                    site,
                    kind,
                });
            }
        }
    }
    if violations.is_empty() {
        Ok(VerifiedByProof {
            owner_fn,
            exprs_checked,
            decls_checked,
        })
    } else {
        Err(violations)
    }
}

/// Checks every struct literal, tuple constructor value, and unit struct constructor in `body` /
/// `checked` against all `#[blaze::verified_by(verifier_fn)]` declarations in `decls`.
///
/// Any construction of a protected proof-token struct outside its designated `verifier_fn` is
/// refused with [`VerifiedByViolation`]. An empty error vector means a count
/// cannot be represented in the proof, so no whole-body proof can be issued.
pub fn check_verified_by_constructions<'a>(
    owner_fn: ItemKey,
    owner_fn_name: Name,
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    decls: &[VerifiedByDecl],
    alloc: Alloc<'a>,
) -> Result<VerifiedByProof, Vec<VerifiedByViolation, Alloc<'a>>> {
    if decls.is_empty() {
        return Ok(VerifiedByProof { owner_fn, exprs_checked: 0, decls_checked: 0 });
    }
    let Ok(count) = u32::try_from(body.exprs.len()) else {
        return Err(Vec::new_in(alloc));
    };
    let sites = (0..count).zip(body.exprs.iter()).filter_map(|(raw_idx, &expr)| {
        let site = ExprId(raw_idx);
        if let Expr::Struct { .. } | Expr::Record { .. } = expr {
            let (Def::Adt(adt) | Def::Ctor { adt, .. }) = expr_def_of(checked, site)? else { return None };
            Some((site, adt, ConstructionKind::StructLiteral))
        } else if let Expr::Path(_) = expr {
            // Check the path itself. A constructor can be stored in a local or
            // passed as a function pointer without a direct call in this body.
            let Def::Ctor { adt, kind, .. } = expr_def_of(checked, site)? else { return None };
            let kind = match kind {
                CtorKind::Tuple => ConstructionKind::TupleCtor,
                CtorKind::Unit => ConstructionKind::UnitCtor,
                CtorKind::Braces => return None,
            };
            Some((site, adt, kind))
        } else {
            None
        }
    });
    check_constructors(owner_fn, owner_fn_name, sites, body.exprs.len(), decls, alloc)
}

#[cfg(test)]
mod tests {
    use super::{
        ConstructionKind, ExprId, ItemKey, Name, VerifiedByAttrError, VerifiedByDecl,
        check_constructors, check_verified_by_sites, is_verified_by_attr, parse_verified_by_attr,
    };

    #[test]
    fn parses_verified_by_attr_and_refuses_malformed() {
        assert!(is_verified_by_attr("blaze::verified_by"));
        assert!(is_verified_by_attr("blaze :: verified_by"));
        assert!(!is_verified_by_attr("blaze::linear"));

        assert_eq!(
            parse_verified_by_attr("(verify_blake3)"),
            Ok(Name::of("verify_blake3"))
        );
        assert_eq!(
            parse_verified_by_attr("(crate::wire::verify_merkle_root)"),
            Ok(Name::of("verify_merkle_root"))
        );
        assert_eq!(parse_verified_by_attr(""), Err(VerifiedByAttrError::MissingArgs));
        assert_eq!(parse_verified_by_attr("()"), Err(VerifiedByAttrError::EmptyVerifier));
        assert_eq!(
            parse_verified_by_attr("(a, b)"),
            Err(VerifiedByAttrError::InvalidVerifierPath)
        );
        assert_eq!(
            parse_verified_by_attr("(123bad)"),
            Err(VerifiedByAttrError::InvalidVerifierPath)
        );
    }

    #[test]
    fn proof_requires_inspecting_sites_beyond_the_old_prefix_limit() {
        let alloc = blaze_own::testing::heap().alloc();
        let protected = ItemKey(1);
        let decl = VerifiedByDecl {
            adt: protected,
            adt_name: Name::of("Token"),
            verifier_fn: Some(ItemKey(2)),
            verifier_name: Name::of("verify"),
        };
        let end = 1 << 20;
        let sites = (0..=end).map(|i| {
            let adt = if i == end { protected } else { ItemKey(0) };
            (ExprId(i), adt, ConstructionKind::UnitCtor)
        });
        let count = crate::u32_to_usize(end) + 1;
        let Err(err) = check_constructors(ItemKey(3), Name::of("other"), sites, count, &[decl], alloc) else {
            panic!("a forbidden final site must invalidate the proof");
        };
        assert_eq!(err.len(), 1);
        assert_eq!(err[0].site, ExprId(end));
    }

    #[test]
    fn enforces_verified_by_struct_construction_exclusivity() {
        let h = blaze_own::testing::heap();
        let alloc = h.alloc();

        let header_adt = ItemKey(100);
        let digest_adt = ItemKey(101);
        let plain_adt = ItemKey(102);
        let verify_hdr_fn = ItemKey(200);
        let verify_dig_fn = ItemKey(201);
        let untrusted_fn = ItemKey(202);

        let decls = [
            VerifiedByDecl {
                adt: header_adt,
                adt_name: Name::of("VerifiedHeader"),
                verifier_fn: Some(verify_hdr_fn),
                verifier_name: Name::of("verify_header"),
            },
            VerifiedByDecl {
                adt: digest_adt,
                adt_name: Name::of("VerifiedDigest"),
                verifier_fn: Some(verify_dig_fn),
                verifier_name: Name::of("verify_digest"),
            },
        ];

        // 1. Construction inside authorized `verify_header` succeeds.
        let Ok(ok) = check_verified_by_sites(
            verify_hdr_fn,
            Name::of("verify_header"),
            &[
                (ExprId(1), header_adt, ConstructionKind::StructLiteral),
                (ExprId(2), plain_adt, ConstructionKind::StructLiteral),
            ],
            &decls,
            alloc,
        ) else {
            panic!("authorized verifier_fn may construct VerifiedHeader");
        };
        assert_eq!(ok.owner_fn(), verify_hdr_fn);
        assert_eq!(ok.exprs_checked(), 2);

        // 2. Construction of `VerifiedHeader` or `VerifiedDigest` inside `untrusted_fn` is REFUSED!
        let Err(err) = check_verified_by_sites(
            untrusted_fn,
            Name::of("parse_untrusted"),
            &[
                (ExprId(7), header_adt, ConstructionKind::StructLiteral),
                (ExprId(8), digest_adt, ConstructionKind::TupleCtor),
                (ExprId(9), plain_adt, ConstructionKind::StructLiteral),
            ],
            &decls,
            alloc,
        ) else {
            panic!("constructing verified_by structs outside verifier_fn must fail");
        };
        assert_eq!(err.len(), 2);
        assert_eq!(err[0].adt, header_adt);
        assert_eq!(err[0].site, ExprId(7));
        assert_eq!(err[0].kind, ConstructionKind::StructLiteral);
        assert_eq!(err[1].adt, digest_adt);
        assert_eq!(err[1].site, ExprId(8));
        assert_eq!(err[1].kind, ConstructionKind::TupleCtor);
    }
}
