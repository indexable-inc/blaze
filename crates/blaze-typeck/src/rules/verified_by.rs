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

use blaze_own::{Alloc, Vec};

use crate::body::{BodyView, Expr};
use crate::columns::Checked;
use crate::ids::{ExprId, ItemKey, Name};
use crate::world::{CtorKind, Def};

/// Maximum number of expressions scanned in one body (Rule 18).
const MAX_VERIFIED_BY_EXPRS: usize = 1 << 20;

/// How a `#[blaze::verified_by(fn_name)]` proof struct was constructed illegally.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ConstructionKind {
    /// Braced struct literal `VerifiedHeader { ... }`.
    StructLiteral,
    /// Tuple struct constructor call `VerifiedDigest(...)`.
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
    let mut violations: Vec<VerifiedByViolation, Alloc<'a>> = Vec::new_in(alloc);
    for &(site, adt, kind) in sites.iter().take(MAX_VERIFIED_BY_EXPRS) {
        for decl in decls {
            if decl.adt == adt && !is_authorized_verifier(decl, owner_fn, owner_fn_name) {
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
            exprs_checked: u32::try_from(sites.len()).unwrap_or(u32::MAX),
            decls_checked: u32::try_from(decls.len()).unwrap_or(u32::MAX),
        })
    } else {
        Err(violations)
    }
}

/// Checks every struct literal, tuple constructor call, and unit struct constructor in `body` /
/// `checked` against all `#[blaze::verified_by(verifier_fn)]` declarations in `decls`.
///
/// Any construction of a protected proof-token struct outside its designated `verifier_fn` is
/// refused with [`VerifiedByViolation`].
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
    let mut violations: Vec<VerifiedByViolation, Alloc<'a>> = Vec::new_in(alloc);

    for (raw_idx, &expr) in body.exprs.iter().take(MAX_VERIFIED_BY_EXPRS).enumerate() {
        let Some(id_u32) = u32::try_from(raw_idx).ok() else {
            break;
        };
        let site = ExprId(id_u32);
        let constructed: Option<(ItemKey, ConstructionKind)> = match expr {
            Expr::Struct { .. } | Expr::Record { .. } => match expr_def_of(checked, site) {
                Some(Def::Adt(adt) | Def::Ctor { adt, .. }) => {
                    Some((adt, ConstructionKind::StructLiteral))
                }
                _ => None,
            },
            Expr::Call { callee, .. } => match expr_def_of(checked, callee) {
                Some(Def::Ctor { adt, kind: CtorKind::Tuple, .. }) => {
                    Some((adt, ConstructionKind::TupleCtor))
                }
                _ => None,
            },
            Expr::Path(_) => match expr_def_of(checked, site) {
                Some(Def::Ctor { adt, kind: CtorKind::Unit, .. }) => {
                    Some((adt, ConstructionKind::UnitCtor))
                }
                _ => None,
            },
            _ => None,
        };

        if let Some((adt, kind)) = constructed {
            for decl in decls {
                if decl.adt == adt && !is_authorized_verifier(decl, owner_fn, owner_fn_name) {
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
    }

    if violations.is_empty() {
        Ok(VerifiedByProof {
            owner_fn,
            exprs_checked: u32::try_from(body.exprs.len()).unwrap_or(u32::MAX),
            decls_checked: u32::try_from(decls.len()).unwrap_or(u32::MAX),
        })
    } else {
        Err(violations)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
        let ok = check_verified_by_sites(
            verify_hdr_fn,
            Name::of("verify_header"),
            &[
                (ExprId(1), header_adt, ConstructionKind::StructLiteral),
                (ExprId(2), plain_adt, ConstructionKind::StructLiteral),
            ],
            &decls,
            alloc,
        )
        .expect("authorized verifier_fn may construct VerifiedHeader");
        assert_eq!(ok.owner_fn(), verify_hdr_fn);
        assert_eq!(ok.exprs_checked(), 2);

        // 2. Construction of `VerifiedHeader` or `VerifiedDigest` inside `untrusted_fn` is REFUSED!
        let err = check_verified_by_sites(
            untrusted_fn,
            Name::of("parse_untrusted"),
            &[
                (ExprId(7), header_adt, ConstructionKind::StructLiteral),
                (ExprId(8), digest_adt, ConstructionKind::TupleCtor),
                (ExprId(9), plain_adt, ConstructionKind::StructLiteral),
            ],
            &decls,
            alloc,
        )
        .expect_err("constructing verified_by structs outside verifier_fn must fail");
        assert_eq!(err.len(), 2);
        assert_eq!(err[0].adt, header_adt);
        assert_eq!(err[0].site, ExprId(7));
        assert_eq!(err[0].kind, ConstructionKind::StructLiteral);
        assert_eq!(err[1].adt, digest_adt);
        assert_eq!(err[1].site, ExprId(8));
        assert_eq!(err[1].kind, ConstructionKind::TupleCtor);
    }
}
