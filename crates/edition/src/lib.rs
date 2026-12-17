//! The edition of the Rust language used in a crate.
//!
//! A sans-IO core: `core` only, and nothing allocates. The deprecated
//! [`BlazeEdition::from_manifest`] and its [`UnknownBlazeEdition`] (which borrows the caller's
//! text) stay while blaze-new and the `parser`/`syntax` re-exports name them; the form to use is
//! [`BlazeEdition::of_manifest`] with [`NoEdition`].
// This should live in a separate crate because we use it in both actual code and codegen.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core, blaze::std_use, blaze::implicit_allocator, blaze::process_static)]
#![forbid(unsafe_code)]

use core::fmt;

/// Whether `ghost` and `proof` introduce blocks in expression position.
/// This is a parse-wide choice, separate from per-token syntax extensions.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum VerificationEnabled {
    #[default]
    Disabled,
    Enabled,
}

impl VerificationEnabled {
    pub const fn from_bool(enabled: bool) -> Self {
        match enabled {
            false => Self::Disabled,
            true => Self::Enabled,
        }
    }

    pub const fn is_enabled(self) -> bool {
        match self {
            Self::Disabled => false,
            Self::Enabled => true,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum Edition {
    // The syntax context stuff needs the discriminants to start from 0 and be consecutive.
    Edition2015 = 0,
    Edition2018,
    Edition2021,
    Edition2024,
}

impl Edition {
    pub const DEFAULT: Edition = Edition::Edition2015;
    pub const LATEST: Edition = Edition::Edition2024;
    pub const CURRENT: Edition = Edition::Edition2024;

    /// Rust syntax alone never opts in to Blaze safety. Use [`PackageEdition`] for
    /// a manifest's policy, since Blaze editions also use Rust 2024 syntax.
    pub const fn is_blaze_safe_by_default(self) -> bool {
        match self {
            Self::Edition2015 | Self::Edition2018 | Self::Edition2021 | Self::Edition2024 => false,
        }
    }

    /// Whether crates default to `#![forbid(unsafe_code)]`.
    pub const fn forbids_unsafe_by_default(self) -> bool {
        self.is_blaze_safe_by_default()
    }

    /// Whether production code denies `unwrap`, `expect`, `todo!`, `unimplemented!`,
    /// `unreachable!`, `panic!`, unchecked indexing and narrowing `as` casts.
    pub const fn denies_prod_panics(self) -> bool {
        self.is_blaze_safe_by_default()
    }

    /// Whether matches on finite enums must name every variant explicitly.
    pub const fn denies_finite_enum_wildcards(self) -> bool {
        self.is_blaze_safe_by_default()
    }

    /// Whether observable or hashed output requires deterministic collection order.
    pub const fn requires_deterministic_collections(self) -> bool {
        self.is_blaze_safe_by_default()
    }

    /// Whether wire parsers must bound allocation counts and recursion depth.
    pub const fn enforces_bounded_wire_alloc(self) -> bool {
        self.is_blaze_safe_by_default()
    }

    /// Whether crates deny `macro_rules!` and procedural macros.
    pub const fn denies_macros(self) -> bool {
        self.is_blaze_safe_by_default()
    }

    /// Whether crates enable `comptime fn(...) -> type` and synthesis of structs
    /// and enums from reflected type information.
    pub const fn enables_comptime_type_fns(self) -> bool {
        self.is_blaze_safe_by_default()
    }

    /// Whether the default prelude imports `Vec`, `String`, `Map`, `Set`, `Box` and `Soa`
    /// with 0-byte allocator storage via `using alloc`, plus macro-free `fmt` and `out::println`.
    pub const fn forces_cap_prelude(self) -> bool {
        match self {
            Self::Edition2015 | Self::Edition2018 | Self::Edition2021 | Self::Edition2024 => false,
        }
    }

    /// Whether the compiler inserts `DropWith<Alloc<'_>>` for `#[blaze::linear]` values
    /// at lexical scope exit, eliminating manual `LinearGuard` and `GuardedVec` wrappers.
    pub const fn forces_auto_drop_with(self) -> bool {
        match self {
            Self::Edition2015 | Self::Edition2018 | Self::Edition2021 | Self::Edition2024 => false,
        }
    }

    /// Whether the compiler lowers `fn main() using ...` and `#[blaze::test]` directly
    /// without entry or test macros.
    pub const fn forces_native_entry_and_test(self) -> bool {
        match self {
            Self::Edition2015 | Self::Edition2018 | Self::Edition2021 | Self::Edition2024 => false,
        }
    }

    /// Whether `comptime fn(...) -> type` runs directly in type position without
    /// generator macros such as `bitflags!`, `soa!`, `row!`, `columns!` or `define_*!`.
    pub const fn forces_comptime_type_position(self) -> bool {
        match self {
            Self::Edition2015 | Self::Edition2018 | Self::Edition2021 | Self::Edition2024 => false,
        }
    }

    /// Whether conversions must be checked or fallible and finite enum matches exhaustive.
    /// This rules out panicking `unwrap` and `expect`, unchecked `as` casts, `macro_rules!`
    /// and procedural macros.
    pub const fn forces_safe_defaults(self) -> bool {
        match self {
            Self::Edition2015 | Self::Edition2018 | Self::Edition2021 | Self::Edition2024 => false,
        }
    }

    /// Whether functions are pure by default and runtime capabilities are disjoint
    /// from intrinsic compile-time effects.
    ///
    /// * `using (...)` carries only runtime capabilities (`alloc`, `fs`, `net`, `clock`,
    ///   `out`, `env`, `rand`, `cx` and trait witnesses). These handles pass in registers
    ///   and can be rebound with `with`. There is no ambient I/O or other global capability.
    /// * `/ { ... }` carries only intrinsic effects (`panic`, `block`, `diverge`, `state`,
    ///   `suspend`, `device`, `convergent`). The `FnHeader` bits cost 0 bytes at runtime
    ///   and form a join-semilattice with subset subtyping (`e1 ⊆ e2`) and row
    ///   polymorphism (`/ e`). `EffectSet` has no `ALLOC`, `FS` or `NET` bits.
    /// * Omitting both `using` and `/` means zero external capabilities and `/ {}`.
    ///   The function is pure, terminates, cannot panic or suspend, and has no shared
    ///   interior mutability.
    pub const fn forces_explicit_effects(self) -> bool {
        match self {
            Self::Edition2015 | Self::Edition2018 | Self::Edition2021 | Self::Edition2024 => false,
        }
    }

    /// Whether the edition requires one canonical syntax per concept.
    ///
    /// Once compiler lowering lands, `blaze-2026.11` and later reject redundant
    /// effect forms `#[blaze::pure]`, `#[blaze::noalloc]`, `#[blaze::nopanic]`,
    /// `#[blaze::nonblocking]`, `#[blaze::expect(..)]` and `! {..}`.
    /// They drop inferred enum variants (`.Variant`), Elvis (`?:`) and string
    /// interpolation (`f"..."`). They retain macro-free `bstd::fmt::format` and
    /// `println`, the `|>` pipe and postfix `.match`.
    ///
    /// `bstd::Vec`, `bstd::Box` and `bstd::Soa` form the single container family
    /// replacing `ABox`, `CapVec`, `blaze_own::Vec<T, A>` and `LinearGuard`.
    pub const fn forces_single_canonical_syntax(self) -> bool {
        match self {
            Self::Edition2015 | Self::Edition2018 | Self::Edition2021 | Self::Edition2024 => false,
        }
    }

    /// Whether this edition requires checked integer arithmetic in both debug and release builds.
    /// Integer `+`, `-` and `*` require a `T is lo..=hi` refinement proof or a runtime
    /// check that traps on overflow. Request wrapping explicitly with `.wrapping_*`
    /// and saturation explicitly with `.saturating_*`.
    pub const fn forces_checked_arith(self) -> bool {
        match self {
            Self::Edition2015 | Self::Edition2018 | Self::Edition2021 | Self::Edition2024 => false,
        }
    }

    /// Whether callers must name arguments when two or more adjacent parameters
    /// share a type.
    pub const fn forces_named_ambiguous_args(self) -> bool {
        match self {
            Self::Edition2015 | Self::Edition2018 | Self::Edition2021 | Self::Edition2024 => false,
        }
    }

    /// Whether the edition bans glob imports (`use foo::*`) outside its prelude.
    pub const fn denies_glob_imports(self) -> bool {
        match self {
            Self::Edition2015 | Self::Edition2018 | Self::Edition2021 | Self::Edition2024 => false,
        }
    }

    /// Whether diagnostics emit typed witnesses and machine-applicable fixes by default.
    pub const fn forces_witness_diagnostics(self) -> bool {
        match self {
            Self::Edition2015 | Self::Edition2018 | Self::Edition2021 | Self::Edition2024 => false,
        }
    }

    /// Whether a directory inventory can supply child modules without explicit `mod` items.
    pub fn allows_dir_modules(self) -> bool {
        match self {
            Self::Edition2015 | Self::Edition2018 | Self::Edition2021 | Self::Edition2024 => false,
        }
    }

    /// Whether `pub fn` infers unambiguous field views, lifetimes and `Result<T, _>` error unions.
    pub const fn allows_pub_signature_inference(self) -> bool {
        match self {
            Self::Edition2015 | Self::Edition2018 | Self::Edition2021 | Self::Edition2024 => false,
        }
    }

    /// Whether `const N: T` and `comptime N: T` share pure compile-time evaluation.
    pub const fn unifies_const_comptime_params(self) -> bool {
        match self {
            Self::Edition2015 | Self::Edition2018 | Self::Edition2021 | Self::Edition2024 => false,
        }
    }

    /// Whether pattern bounds and `TargetLayout` can prove lossless integer widening.
    pub const fn allows_pattern_widening(self) -> bool {
        match self {
            Self::Edition2015 | Self::Edition2018 | Self::Edition2021 | Self::Edition2024 => false,
        }
    }

    /// Whether parameters can declare variance with `out T`, `in T` or `inv T`.
    pub const fn allows_explicit_variance(self) -> bool {
        match self {
            Self::Edition2015 | Self::Edition2018 | Self::Edition2021 | Self::Edition2024 => false,
        }
    }

    /// Whether `expr is Pat` unifies `if let`, `while let` and `matches!`.
    pub const fn allows_is_pattern_expr(self) -> bool {
        match self {
            Self::Edition2015 | Self::Edition2018 | Self::Edition2021 | Self::Edition2024 => false,
        }
    }

    /// Whether functions can declare parameter defaults directly with `fn f(x: T = expr)`.
    pub const fn allows_fn_param_defaults(self) -> bool {
        match self {
            Self::Edition2015 | Self::Edition2018 | Self::Edition2021 | Self::Edition2024 => false,
        }
    }

    /// Whether `unsafe` scopes name their hazards with an [`UnsafeHazardSet`].
    pub const fn allows_scoped_unsafe_hazards(self) -> bool {
        match self {
            Self::Edition2015 | Self::Edition2018 | Self::Edition2021 | Self::Edition2024 => false,
        }
    }

    /// Whether all callables share the effect row syntax `fn(A) -> B / e`.
    pub const fn unifies_callable_effects(self) -> bool {
        match self {
            Self::Edition2015 | Self::Edition2018 | Self::Edition2021 | Self::Edition2024 => false,
        }
    }

    /// Decode a syntax-context discriminant. Unknown values use the default
    /// edition so they cannot enable newer syntax.
    pub fn from_u32(u32: u32) -> Edition {
        match u32 {
            0 => Edition::Edition2015,
            1 => Edition::Edition2018,
            2 => Edition::Edition2021,
            3 => Edition::Edition2024,
            _ => Self::DEFAULT,
        }
    }

    pub fn at_least_2024(self) -> bool {
        self >= Edition::Edition2024
    }

    pub fn at_least_2021(self) -> bool {
        self >= Edition::Edition2021
    }

    pub fn at_least_2018(self) -> bool {
        self >= Edition::Edition2018
    }

    pub fn number(&self) -> usize {
        match self {
            Edition::Edition2015 => 2015,
            Edition::Edition2018 => 2018,
            Edition::Edition2021 => 2021,
            Edition::Edition2024 => 2024,
        }
    }

    pub fn iter() -> impl Iterator<Item = Edition> {
        [Edition::Edition2015, Edition::Edition2018, Edition::Edition2021, Edition::Edition2024]
            .iter()
            .copied()
    }
}

/// A text that is no Rust edition. The text is the caller's, so the error holds none of it
/// (the caller names it beside this).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ParseEditionError(());

impl core::error::Error for ParseEditionError {}
impl fmt::Display for ParseEditionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("invalid edition: none of `2015`, `2018`, `2021` or `2024`")
    }
}

impl core::str::FromStr for Edition {
    type Err = ParseEditionError;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let res = match s {
            "2015" => Edition::Edition2015,
            "2018" => Edition::Edition2018,
            "2021" => Edition::Edition2021,
            "2024" => Edition::Edition2024,
            _ => return Err(ParseEditionError(())),
        };
        Ok(res)
    }
}

impl fmt::Display for Edition {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Edition::Edition2015 => "2015",
            Edition::Edition2018 => "2018",
            Edition::Edition2021 => "2021",
            Edition::Edition2024 => "2024",
        })
    }
}

/// A blaze edition (docs/plan/design/std.md, "The blaze edition: opting in";
/// docs/plan/design/edition.md): a package opts in with `edition = "blaze-2026.11"` in
/// its manifest, which is the Rust edition [`BlazeEdition::rust`] plus the crate attribute
/// [`BlazeEdition::crate_attr`] on each of the package's crates. Both Blaze editions forbid
/// build scripts and proc-macro targets. The crate's `std` is the dependency named
/// [`BlazeEdition::STD`], its prelude is that crate's `prelude::` module
/// [`BlazeEdition::prelude`], and a program's `main` takes its world as parameters. A crate
/// without the attribute is Rust's, unchanged. The one home of every spelling: the manifest's
/// value, the attribute, the prelude's name.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum BlazeEdition {
    /// `blaze-2026.11`: Rust 2024, `std` is bstd, `main` takes `&Cx` and `Io`.
    Blaze2026_11 = 0,
    /// `blaze-2027`: Rust 2024, `std` is bstd, closed effects by default, and
    /// [`Extensions::BLAZE_2027`] on by default.
    Blaze2027 = 1,
}

/// A manifest's `edition` that starts [`BlazeEdition::MANIFEST_PREFIX`] and is no blaze
/// edition's: the value as written.
///
/// Deprecated: use [`BlazeEdition::of_manifest`], whose [`NoEdition::UnknownBlaze`] holds none
/// of it (the caller has the text and names it; [`KnownBlazeEditions`] prints what is known).
/// It borrows the caller's text; it goes once blaze-new and the `parser`/`syntax` re-exports
/// stop naming it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UnknownBlazeEdition<'a> {
    pub written: &'a str,
}

impl core::error::Error for UnknownBlazeEdition<'_> {}
impl fmt::Display for UnknownBlazeEdition<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "`{}` is no blaze edition: this blaze knows {KnownBlazeEditions}", self.written)
    }
}

/// Every blaze edition this blaze knows, as a manifest spells them, comma separated and each in
/// backticks: what a refusal of an unknown `blaze-` value prints after it names the value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KnownBlazeEditions;

impl fmt::Display for KnownBlazeEditions {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (at, it) in BlazeEdition::ALL.iter().enumerate() {
            write!(f, "{}`{}`", if at == 0 { "" } else { ", " }, it.manifest())?;
        }
        Ok(())
    }
}

impl BlazeEdition {
    /// The newest stable blaze edition: what `blaze new` writes, and what `blaze::not_latest_edition` asks for.
    pub const LATEST: BlazeEdition = BlazeEdition::Blaze2026_11;
    /// The next opt-in blaze edition (`blaze-2027`): closed effects and [`Extensions::BLAZE_2027`] by default.
    pub const NEXT: BlazeEdition = BlazeEdition::Blaze2027;
    /// Every blaze edition, oldest first.
    pub const ALL: [BlazeEdition; 2] = [BlazeEdition::Blaze2026_11, BlazeEdition::Blaze2027];
    /// What a manifest's `edition` starts with when it names a blaze edition.
    pub const MANIFEST_PREFIX: &'static str = "blaze-";
    /// The name of the dependency a crate of a blaze edition calls `std`: blaze's standard
    /// library's lib (crates/blaze-std).
    pub const STD: &'static str = "bstd";
    /// The path of the crate attribute that says a crate's blaze edition.
    pub const ATTR: &'static str = "blaze::edition";
    /// The module blaze appends to the root of a program of a blaze edition, whose `main`
    /// is the program's entry (it calls the crate's own `main` with the roots it takes).
    pub const ENTRY_MODULE: &'static str = "__blaze_entry";

    /// Its version, as the crate attribute says it: `2026.11`, `2027`.
    pub const fn version(self) -> &'static str {
        match self {
            BlazeEdition::Blaze2026_11 => "2026.11",
            BlazeEdition::Blaze2027 => "2027",
        }
    }

    /// What a manifest's `edition` says for it: `blaze-2026.11`, `blaze-2027`.
    pub const fn manifest(self) -> &'static str {
        match self {
            BlazeEdition::Blaze2026_11 => "blaze-2026.11",
            BlazeEdition::Blaze2027 => "blaze-2027",
        }
    }

    /// The Rust edition its syntax and name resolution are.
    pub const fn rust(self) -> Edition {
        match self {
            BlazeEdition::Blaze2026_11 => Edition::Edition2024,
            BlazeEdition::Blaze2027 => Edition::Edition2024,
        }
    }

    /// The module of its `std`'s `prelude` a crate of it has in scope: `blaze_2026_11`.
    /// `Blaze2027` shares `bstd::prelude::blaze_2026_11` until `bstd` ships a distinct 2027 prelude.
    pub const fn prelude(self) -> &'static str {
        match self {
            BlazeEdition::Blaze2026_11 => "blaze_2026_11",
            BlazeEdition::Blaze2027 => "blaze_2026_11",
        }
    }

    /// Its crate attribute as a crate is given it beside its root's own (base-db's
    /// `crate_attrs`, each with `#![` and `]` around it): `#![blaze::edition = "2026.11"]`.
    pub const fn crate_attr(self) -> &'static str {
        match self {
            BlazeEdition::Blaze2026_11 => "#![blaze::edition = \"2026.11\"]",
            BlazeEdition::Blaze2027 => "#![blaze::edition = \"2027\"]",
        }
    }

    /// Every Blaze 2040 language feature enabled automatically by default on Blaze editions
    /// (`edition = "blaze-2026.11"` and `edition = "blaze-2027"`) with zero `#![feature(...)]`
    /// boilerplate. Sorted alphabetically for binary search and canonical crate-root storage.
    pub const DEFAULT_LANG_FEATURES: &'static [&'static str] = &[
        "arbitrary_ints",
        "blaze_comptime",
        "comptime_types",
        "default_field_values",
        "enum_literals",
        "error_unions",
        "lawful_traits",
        "pattern_types",
        "records",
        "regex_match",
        "view_types",
    ];

    /// Whether this edition opts in to the safety defaults introduced in `blaze-2026.11`.
    pub const fn is_blaze_safe_by_default(self) -> bool {
        match self {
            Self::Blaze2026_11 | Self::Blaze2027 => true,
        }
    }

    /// Whether crates default to `#![forbid(unsafe_code)]`.
    pub const fn forbids_unsafe_by_default(self) -> bool {
        self.is_blaze_safe_by_default()
    }

    /// Whether production code denies `unwrap`, `expect`, `todo!`, `unimplemented!`,
    /// `unreachable!`, `panic!`, unchecked indexing and narrowing `as` casts.
    pub const fn denies_prod_panics(self) -> bool {
        self.is_blaze_safe_by_default()
    }

    /// Whether matches on finite enums must name every variant explicitly.
    pub const fn denies_finite_enum_wildcards(self) -> bool {
        self.is_blaze_safe_by_default()
    }

    /// Whether observable or hashed output requires deterministic collection order.
    pub const fn requires_deterministic_collections(self) -> bool {
        self.is_blaze_safe_by_default()
    }

    /// Whether wire parsers must bound allocation counts and recursion depth.
    pub const fn enforces_bounded_wire_alloc(self) -> bool {
        self.is_blaze_safe_by_default()
    }

    /// Whether crates deny `macro_rules!` and procedural macros.
    pub const fn denies_macros(self) -> bool {
        self.is_blaze_safe_by_default()
    }

    /// Whether crates enable `comptime fn(...) -> type` and synthesis of structs
    /// and enums from reflected type information.
    pub const fn enables_comptime_type_fns(self) -> bool {
        self.is_blaze_safe_by_default()
    }

    /// Whether the default prelude imports `Vec`, `String`, `Map`, `Set`, `Box` and `Soa`
    /// with 0-byte allocator storage via `using alloc`, plus macro-free `fmt` and `out::println`.
    pub const fn forces_cap_prelude(self) -> bool {
        match self {
            Self::Blaze2026_11 | Self::Blaze2027 => true,
        }
    }

    /// Whether the compiler inserts `DropWith<Alloc<'_>>` for `#[blaze::linear]` values
    /// at lexical scope exit, eliminating manual `LinearGuard` and `GuardedVec` wrappers.
    pub const fn forces_auto_drop_with(self) -> bool {
        match self {
            Self::Blaze2026_11 | Self::Blaze2027 => true,
        }
    }

    /// Whether the compiler lowers `fn main() using ...` and `#[blaze::test]` directly
    /// without entry or test macros.
    pub const fn forces_native_entry_and_test(self) -> bool {
        match self {
            Self::Blaze2026_11 | Self::Blaze2027 => true,
        }
    }

    /// Whether `comptime fn(...) -> type` runs directly in type position without
    /// generator macros such as `bitflags!`, `soa!`, `row!`, `columns!` or `define_*!`.
    pub const fn forces_comptime_type_position(self) -> bool {
        match self {
            Self::Blaze2026_11 | Self::Blaze2027 => true,
        }
    }

    /// Whether conversions must be checked or fallible and finite enum matches exhaustive.
    /// This rules out panicking `unwrap` and `expect`, unchecked `as` casts, `macro_rules!`
    /// and procedural macros.
    pub const fn forces_safe_defaults(self) -> bool {
        match self {
            Self::Blaze2026_11 | Self::Blaze2027 => true,
        }
    }

    /// Whether functions are pure by default and runtime capabilities are disjoint
    /// from intrinsic compile-time effects. See [`Edition::forces_explicit_effects`].
    pub const fn forces_explicit_effects(self) -> bool {
        match self {
            Self::Blaze2026_11 | Self::Blaze2027 => true,
        }
    }

    /// Whether each concept has one canonical syntax.
    /// See [`Edition::forces_single_canonical_syntax`].
    pub const fn forces_single_canonical_syntax(self) -> bool {
        match self {
            Self::Blaze2026_11 | Self::Blaze2027 => true,
        }
    }

    /// Whether this edition requires checked integer arithmetic in both debug and release builds.
    /// Integer `+`, `-` and `*` require a `T is lo..=hi` refinement proof or a runtime
    /// check that traps on overflow. Request wrapping explicitly with `.wrapping_*`
    /// and saturation explicitly with `.saturating_*`.
    /// See [`Edition::forces_checked_arith`].
    pub const fn forces_checked_arith(self) -> bool {
        match self {
            Self::Blaze2026_11 | Self::Blaze2027 => true,
        }
    }

    /// Whether callers must name arguments for adjacent parameters of the same type.
    /// See [`Edition::forces_named_ambiguous_args`].
    pub const fn forces_named_ambiguous_args(self) -> bool {
        match self {
            Self::Blaze2026_11 | Self::Blaze2027 => true,
        }
    }

    /// Whether glob imports are banned outside the edition prelude.
    /// See [`Edition::denies_glob_imports`].
    pub const fn denies_glob_imports(self) -> bool {
        match self {
            Self::Blaze2026_11 | Self::Blaze2027 => true,
        }
    }

    /// Whether diagnostics emit typed witnesses and machine-applicable fixes by default.
    /// See [`Edition::forces_witness_diagnostics`].
    pub const fn forces_witness_diagnostics(self) -> bool {
        match self {
            Self::Blaze2026_11 | Self::Blaze2027 => true,
        }
    }

    /// See [`Edition::allows_dir_modules`].
    pub fn allows_dir_modules(self) -> bool {
        match self {
            Self::Blaze2026_11 | Self::Blaze2027 => true,
        }
    }

    /// See [`Edition::allows_pub_signature_inference`].
    pub const fn allows_pub_signature_inference(self) -> bool {
        match self {
            Self::Blaze2026_11 | Self::Blaze2027 => true,
        }
    }

    /// See [`Edition::unifies_const_comptime_params`].
    pub const fn unifies_const_comptime_params(self) -> bool {
        match self {
            Self::Blaze2026_11 | Self::Blaze2027 => true,
        }
    }

    /// See [`Edition::allows_pattern_widening`].
    pub const fn allows_pattern_widening(self) -> bool {
        match self {
            Self::Blaze2026_11 | Self::Blaze2027 => true,
        }
    }

    /// See [`Edition::allows_explicit_variance`].
    pub const fn allows_explicit_variance(self) -> bool {
        match self {
            Self::Blaze2026_11 | Self::Blaze2027 => true,
        }
    }

    /// See [`Edition::allows_is_pattern_expr`].
    pub const fn allows_is_pattern_expr(self) -> bool {
        match self {
            Self::Blaze2026_11 | Self::Blaze2027 => true,
        }
    }

    /// See [`Edition::allows_fn_param_defaults`].
    pub const fn allows_fn_param_defaults(self) -> bool {
        match self {
            Self::Blaze2026_11 | Self::Blaze2027 => true,
        }
    }

    /// See [`Edition::allows_scoped_unsafe_hazards`].
    pub const fn allows_scoped_unsafe_hazards(self) -> bool {
        match self {
            Self::Blaze2026_11 | Self::Blaze2027 => true,
        }
    }

    /// See [`Edition::unifies_callable_effects`].
    pub const fn unifies_callable_effects(self) -> bool {
        match self {
            Self::Blaze2026_11 | Self::Blaze2027 => true,
        }
    }

    /// Whether functions in this edition have closed (declared) effects by default.
    pub const fn closed_effects_by_default(self) -> bool {
        match self {
            BlazeEdition::Blaze2026_11 => false,
            BlazeEdition::Blaze2027 => true,
        }
    }

    /// Whether packages on this edition omit the Scripts stage entirely.
    pub const fn forbids_scripts_and_proc_macros(self) -> bool {
        match self {
            BlazeEdition::Blaze2026_11 | BlazeEdition::Blaze2027 => true,
        }
    }

    /// The blaze syntax extensions enabled by default for crates on this edition.
    /// Every Blaze edition enables all finished 2040 syntax extensions automatically with zero
    /// `#![blaze::...]` boilerplate; plain Rust editions (`2015`–`2024`) remain `Extensions::NONE`.
    pub const fn default_extensions(self) -> Extensions {
        match self {
            BlazeEdition::Blaze2026_11 | BlazeEdition::Blaze2027 => Extensions::ALL_BLAZE,
        }
    }

    /// Whether arbitrary-width integer and small-float builtin types (`u1`..`u127`, `i1`..`i127`,
    /// `bf16`, `f8e4m3`, `f8e5m2`) are enabled by default without `#![blaze::arbitrary_ints]`.
    pub const fn default_arbitrary_ints(self) -> bool {
        match self {
            BlazeEdition::Blaze2026_11 | BlazeEdition::Blaze2027 => true,
        }
    }

    /// Language features enabled automatically by default on this Blaze edition (zero
    /// `#![feature(...)]` boilerplate).
    pub const fn default_lang_features(self) -> &'static [&'static str] {
        match self {
            BlazeEdition::Blaze2026_11 | BlazeEdition::Blaze2027 => Self::DEFAULT_LANG_FEATURES,
        }
    }

    /// The edition whose version is `version` (`2026.11`), as its crate attribute says it.
    pub fn from_version(version: &str) -> Option<BlazeEdition> {
        BlazeEdition::ALL.into_iter().find(|it| it.version() == version)
    }

    /// The blaze edition a manifest's `edition` names: `Ok(None)` for one that does not
    /// start [`BlazeEdition::MANIFEST_PREFIX`] (a Rust edition, or nothing blaze reads here),
    /// [`NoEdition::UnknownBlaze`] for one that does and is no blaze edition's. The error holds
    /// none of `written`: the caller names it, and [`KnownBlazeEditions`] what is known.
    pub fn of_manifest(written: &str) -> Result<Option<BlazeEdition>, NoEdition> {
        if !written.starts_with(BlazeEdition::MANIFEST_PREFIX) {
            return Ok(None);
        }
        match BlazeEdition::ALL.into_iter().find(|it| it.manifest() == written) {
            Some(it) => Ok(Some(it)),
            None => Err(NoEdition::UnknownBlaze),
        }
    }

    /// [`BlazeEdition::of_manifest`] with the refusal borrowing `written`.
    ///
    /// Deprecated: use [`BlazeEdition::of_manifest`]. Its one caller today: blaze-new (lib.rs,
    /// which drops the error).
    pub fn from_manifest(written: &str) -> Result<Option<BlazeEdition>, UnknownBlazeEdition<'_>> {
        match BlazeEdition::of_manifest(written) {
            Ok(edition) => Ok(edition),
            Err(NoEdition::UnknownBlaze | NoEdition::Unknown) => Err(UnknownBlazeEdition { written }),
        }
    }
}

/// What a package's `edition` means for the code under it: the Rust edition its files are
/// parsed and resolved in, and for a blaze edition that its `std` is bstd. The one reading
/// of a manifest's `edition` value ([`PackageEdition::of_manifest`]); every reader of a
/// manifest (blaze-manifest's workspace reader, the driver) asks it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct PackageEdition {
    /// The Rust edition its syntax and name resolution are.
    pub syntax: Edition,
    /// The blaze edition it is, when it is one.
    pub blaze: Option<BlazeEdition>,
}

/// A source file inherits its package's resolved edition.
pub use PackageEdition as FileEdition;

/// A manifest `edition` value that is no Rust edition and no blaze edition: the value is the
/// caller's text, so the error holds none of it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NoEdition {
    /// `blaze-...` naming no blaze edition this blaze knows.
    UnknownBlaze,
    /// Anything else that is not `2015`, `2018`, `2021` or `2024`.
    Unknown,
}

impl fmt::Display for NoEdition {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NoEdition::UnknownBlaze => f.write_str("no blaze edition this blaze knows"),
            NoEdition::Unknown => f.write_str("none of `2015`, `2018`, `2021`, `2024` or a blaze edition"),
        }
    }
}

impl core::error::Error for NoEdition {}

impl PackageEdition {
    /// A package with no `edition`: 2015, as cargo reads it.
    pub const DEFAULT: PackageEdition = PackageEdition { syntax: Edition::Edition2015, blaze: None };
    /// Default package edition for native Blaze `.bl` packages when `edition` is omitted in `Cargo.toml`.
    pub const BLAZE_DEFAULT: PackageEdition =
        PackageEdition { syntax: BlazeEdition::LATEST.rust(), blaze: Some(BlazeEdition::LATEST) };

    /// Whether this package uses a Blaze edition.
    pub const fn is_blaze(self) -> bool {
        self.blaze.is_some()
    }

    /// Whether the package's resolved edition enables Blaze safety defaults.
    pub const fn is_blaze_safe_by_default(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.is_blaze_safe_by_default(),
            None => self.syntax.is_blaze_safe_by_default(),
        }
    }

    /// Whether crates default to `#![forbid(unsafe_code)]`.
    pub const fn forbids_unsafe_by_default(self) -> bool {
        self.is_blaze_safe_by_default()
    }

    /// Whether production code denies `unwrap`, `expect`, `todo!`, `unimplemented!`,
    /// `unreachable!`, `panic!`, unchecked indexing and narrowing `as` casts.
    pub const fn denies_prod_panics(self) -> bool {
        self.is_blaze_safe_by_default()
    }

    /// Whether matches on finite enums must name every variant explicitly.
    pub const fn denies_finite_enum_wildcards(self) -> bool {
        self.is_blaze_safe_by_default()
    }

    /// Whether observable or hashed output requires deterministic collection order.
    pub const fn requires_deterministic_collections(self) -> bool {
        self.is_blaze_safe_by_default()
    }

    /// Whether wire parsers must bound allocation counts and recursion depth.
    pub const fn enforces_bounded_wire_alloc(self) -> bool {
        self.is_blaze_safe_by_default()
    }

    /// Whether crates deny `macro_rules!` and procedural macros.
    pub const fn denies_macros(self) -> bool {
        self.is_blaze_safe_by_default()
    }

    /// Whether crates enable `comptime fn(...) -> type` and synthesis of structs
    /// and enums from reflected type information.
    pub const fn enables_comptime_type_fns(self) -> bool {
        self.is_blaze_safe_by_default()
    }

    /// Whether the default prelude imports `Vec`, `String`, `Map`, `Set`, `Box` and `Soa`
    /// with 0-byte allocator storage via `using alloc`, plus macro-free `fmt` and `out::println`.
    pub const fn forces_cap_prelude(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.forces_cap_prelude(),
            None => self.syntax.forces_cap_prelude(),
        }
    }

    /// Whether the compiler inserts `DropWith<Alloc<'_>>` for `#[blaze::linear]` values
    /// at lexical scope exit, eliminating manual `LinearGuard` and `GuardedVec` wrappers.
    pub const fn forces_auto_drop_with(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.forces_auto_drop_with(),
            None => self.syntax.forces_auto_drop_with(),
        }
    }

    /// Whether the compiler lowers `fn main() using ...` and `#[blaze::test]` directly
    /// without entry or test macros.
    pub const fn forces_native_entry_and_test(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.forces_native_entry_and_test(),
            None => self.syntax.forces_native_entry_and_test(),
        }
    }

    /// Whether `comptime fn(...) -> type` runs directly in type position without
    /// generator macros such as `bitflags!`, `soa!`, `row!`, `columns!` or `define_*!`.
    pub const fn forces_comptime_type_position(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.forces_comptime_type_position(),
            None => self.syntax.forces_comptime_type_position(),
        }
    }

    /// Whether conversions must be checked or fallible and finite enum matches exhaustive.
    /// This rules out panicking `unwrap` and `expect`, unchecked `as` casts, `macro_rules!`
    /// and procedural macros.
    pub const fn forces_safe_defaults(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.forces_safe_defaults(),
            None => self.syntax.forces_safe_defaults(),
        }
    }

    /// Whether functions are pure by default and runtime capabilities are disjoint
    /// from intrinsic compile-time effects. See [`Edition::forces_explicit_effects`].
    pub const fn forces_explicit_effects(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.forces_explicit_effects(),
            None => self.syntax.forces_explicit_effects(),
        }
    }

    /// Whether each concept has one canonical syntax.
    /// See [`Edition::forces_single_canonical_syntax`].
    pub const fn forces_single_canonical_syntax(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.forces_single_canonical_syntax(),
            None => self.syntax.forces_single_canonical_syntax(),
        }
    }

    /// Whether this edition requires checked integer arithmetic in both debug and release builds.
    /// Integer `+`, `-` and `*` require a `T is lo..=hi` refinement proof or a runtime
    /// check that traps on overflow. Request wrapping explicitly with `.wrapping_*`
    /// and saturation explicitly with `.saturating_*`.
    /// See [`Edition::forces_checked_arith`].
    pub const fn forces_checked_arith(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.forces_checked_arith(),
            None => self.syntax.forces_checked_arith(),
        }
    }

    /// Whether callers must name arguments for adjacent parameters of the same type.
    /// See [`Edition::forces_named_ambiguous_args`].
    pub const fn forces_named_ambiguous_args(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.forces_named_ambiguous_args(),
            None => self.syntax.forces_named_ambiguous_args(),
        }
    }

    /// Whether glob imports are banned outside the edition prelude.
    /// See [`Edition::denies_glob_imports`].
    pub const fn denies_glob_imports(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.denies_glob_imports(),
            None => self.syntax.denies_glob_imports(),
        }
    }

    /// Whether diagnostics emit typed witnesses and machine-applicable fixes by default.
    /// See [`Edition::forces_witness_diagnostics`].
    pub const fn forces_witness_diagnostics(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.forces_witness_diagnostics(),
            None => self.syntax.forces_witness_diagnostics(),
        }
    }

    /// See [`Edition::allows_dir_modules`].
    pub fn allows_dir_modules(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.allows_dir_modules(),
            None => self.syntax.allows_dir_modules(),
        }
    }

    /// See [`Edition::allows_pub_signature_inference`].
    pub const fn allows_pub_signature_inference(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.allows_pub_signature_inference(),
            None => self.syntax.allows_pub_signature_inference(),
        }
    }

    /// See [`Edition::unifies_const_comptime_params`].
    pub const fn unifies_const_comptime_params(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.unifies_const_comptime_params(),
            None => self.syntax.unifies_const_comptime_params(),
        }
    }

    /// See [`Edition::allows_pattern_widening`].
    pub const fn allows_pattern_widening(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.allows_pattern_widening(),
            None => self.syntax.allows_pattern_widening(),
        }
    }

    /// See [`Edition::allows_explicit_variance`].
    pub const fn allows_explicit_variance(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.allows_explicit_variance(),
            None => self.syntax.allows_explicit_variance(),
        }
    }

    /// See [`Edition::allows_is_pattern_expr`].
    pub const fn allows_is_pattern_expr(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.allows_is_pattern_expr(),
            None => self.syntax.allows_is_pattern_expr(),
        }
    }

    /// See [`Edition::allows_fn_param_defaults`].
    pub const fn allows_fn_param_defaults(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.allows_fn_param_defaults(),
            None => self.syntax.allows_fn_param_defaults(),
        }
    }

    /// See [`Edition::allows_scoped_unsafe_hazards`].
    pub const fn allows_scoped_unsafe_hazards(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.allows_scoped_unsafe_hazards(),
            None => self.syntax.allows_scoped_unsafe_hazards(),
        }
    }

    /// See [`Edition::unifies_callable_effects`].
    pub const fn unifies_callable_effects(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.unifies_callable_effects(),
            None => self.syntax.unifies_callable_effects(),
        }
    }

    /// Whether the manifest must reject build scripts and proc-macro targets.
    pub const fn forbids_scripts_and_proc_macros(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.forbids_scripts_and_proc_macros(),
            None => match self.syntax {
                Edition::Edition2015 | Edition::Edition2018 | Edition::Edition2021 | Edition::Edition2024 => false,
            },
        }
    }

    /// The syntax extensions enabled by default for this package's edition (`Extensions::ALL_BLAZE`
    /// on any Blaze edition, `Extensions::NONE` on Rust `2015`–`2024`).
    pub const fn default_extensions(self) -> Extensions {
        match self.blaze {
            Some(blaze) => blaze.default_extensions(),
            None => Extensions::NONE,
        }
    }

    /// Whether arbitrary-width integer builtins (`u1`..`u127`, `i1`..`i127`) are enabled by
    /// default for this package's edition (`true` on Blaze editions, `false` on Rust `2015`–`2024`).
    pub const fn default_arbitrary_ints(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.default_arbitrary_ints(),
            None => false,
        }
    }

    /// Language features enabled automatically by default for this package's edition (`&[]` on
    /// Rust `2015`–`2024`).
    pub const fn default_lang_features(self) -> &'static [&'static str] {
        match self.blaze {
            Some(blaze) => blaze.default_lang_features(),
            None => &[],
        }
    }

    /// The edition a manifest's `edition = "..."` names: a Rust edition's year, or a blaze
    /// edition's spelling ([`BlazeEdition::manifest`], `blaze-2026.11`), whose syntax is its
    /// [`BlazeEdition::rust`].
    pub fn of_manifest(written: &str) -> Result<PackageEdition, NoEdition> {
        let syntax = match written {
            "2015" => Edition::Edition2015,
            "2018" => Edition::Edition2018,
            "2021" => Edition::Edition2021,
            "2024" => Edition::Edition2024,
            _ => {
                return match BlazeEdition::of_manifest(written)? {
                    Some(blaze) => Ok(PackageEdition { syntax: blaze.rust(), blaze: Some(blaze) }),
                    None => Err(NoEdition::Unknown),
                };
            }
        };
        Ok(PackageEdition { syntax, blaze: None })
    }

    /// The name its code calls `std` by: [`BlazeEdition::STD`] (`bstd`) for a blaze edition,
    /// `std` for a Rust one.
    pub const fn std_crate(self) -> &'static str {
        match self.blaze {
            Some(_) => BlazeEdition::STD,
            None => "std",
        }
    }
}

impl fmt::Display for BlazeEdition {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.manifest())
    }
}

/// One hazard named in a scoped `unsafe(bounds | ptr)` block.
/// Its bit follows the canonical `edition::UnsafeHazardSet` layout. Translate
/// to and from legacy `blaze_ty::unsafe_cap::UnsafeCapSet` by variant, never by raw bits.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum UnsafeHazard {
    Bounds,
    Ptr,
    Ffi,
    Transmute,
    Uninit,
    UnionField,
    InlineAsm,
    Sync,
}

impl UnsafeHazard {
    /// Every hazard in bit order.
    pub const ALL: [Self; 8] = [
        Self::Bounds,
        Self::Ptr,
        Self::Ffi,
        Self::Transmute,
        Self::Uninit,
        Self::UnionField,
        Self::InlineAsm,
        Self::Sync,
    ];

    /// Accept only the exact source spelling of a single hazard.
    pub const fn from_name(name: &str) -> Option<Self> {
        match name.as_bytes() {
            b"bounds" => Some(Self::Bounds),
            b"ptr" => Some(Self::Ptr),
            b"ffi" => Some(Self::Ffi),
            b"transmute" => Some(Self::Transmute),
            b"uninit" => Some(Self::Uninit),
            b"union_field" => Some(Self::UnionField),
            b"inline_asm" => Some(Self::InlineAsm),
            b"sync" => Some(Self::Sync),
            [..] => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::Bounds => "bounds",
            Self::Ptr => "ptr",
            Self::Ffi => "ffi",
            Self::Transmute => "transmute",
            Self::Uninit => "uninit",
            Self::UnionField => "union_field",
            Self::InlineAsm => "inline_asm",
            Self::Sync => "sync",
        }
    }

    pub const fn bit(self) -> u8 {
        match self {
            Self::Bounds => 1 << 0,
            Self::Ptr => 1 << 1,
            Self::Ffi => 1 << 2,
            Self::Transmute => 1 << 3,
            Self::Uninit => 1 << 4,
            Self::UnionField => 1 << 5,
            Self::InlineAsm => 1 << 6,
            Self::Sync => 1 << 7,
        }
    }

    pub const fn is_dischargeable_by_requires(self) -> bool {
        UnsafeHazardSet::REQUIRES_DISCHARGEABLE.contains(self)
    }
}

/// The hazards of an unsafe scope. Each bit represents one [`UnsafeHazard`].
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
#[repr(transparent)]
#[must_use]
pub struct UnsafeHazardSet(u8);

impl UnsafeHazardSet {
    pub const EMPTY: Self = Self(0);
    pub const ALL: Self = Self(u8::MAX);
    /// Hazard kinds eligible for verification using `requires(...)` facts.
    pub const REQUIRES_DISCHARGEABLE: Self = Self::singleton(UnsafeHazard::Bounds);

    pub const fn empty() -> Self {
        Self::EMPTY
    }

    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    pub const fn singleton(hazard: UnsafeHazard) -> Self {
        Self(hazard.bit())
    }

    /// Decode the canonical edition layout. All eight bits name hazards.
    /// Translate legacy `UnsafeCapSet` variants before constructing this set.
    pub const fn from_bits_exact(bits: u8) -> Self {
        Self(bits)
    }

    /// Return canonical edition bits. Never reuse this byte as a legacy `UnsafeCapSet` mask.
    pub const fn bits(self) -> u8 {
        self.0
    }

    pub const fn contains(self, hazard: UnsafeHazard) -> bool {
        self.0 & hazard.bit() != 0
    }

    pub const fn insert(self, hazard: UnsafeHazard) -> Self {
        self.union(Self::singleton(hazard))
    }

    pub const fn remove(self, hazard: UnsafeHazard) -> Self {
        self.difference(Self::singleton(hazard))
    }

    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub const fn intersection(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    pub const fn difference(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }

    pub const fn is_subset_of(self, other: Self) -> bool {
        self.difference(other).is_empty()
    }

    pub const fn len(self) -> u32 {
        self.0.count_ones()
    }

    /// Hazard kinds that `requires(...)` can never discharge.
    pub const fn non_dischargeable_by_requires(self) -> Self {
        self.difference(Self::REQUIRES_DISCHARGEABLE)
    }

    /// True for the empty set and bounds alone. This says nothing about proof success.
    pub const fn is_subset_of_requires_dischargeable(self) -> bool {
        self.is_subset_of(Self::REQUIRES_DISCHARGEABLE)
    }
}

/// blaze's syntax extensions a crate turns on with a crate attribute, which change what the
/// parser accepts (docs/plan/design/edition.md): with none on, the parser is Rust's, error
/// for error. A file's tree is a function of its text, its [`Edition`] and this set, and every
/// key of a parse holds all three (the `span` crate's `EditionedFileId` carries the set beside
/// the edition). Each bit is one extension; the set is closed, and an unknown bit is refused
/// when read back ([`Extensions::from_bits`]).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Extensions {
    bits: u8,
}

impl Extensions {
    /// No extension: Rust's syntax.
    pub const NONE: Extensions = Extensions { bits: 0 };
    /// `#![blaze::uniq]`: `&uniq T`, `&'a uniq T`, `&uniq expr`, `&uniq self`, `ref uniq x`
    /// and the pattern `&uniq pat` are the unique reference, spelled for what it guarantees; each is exactly
    /// its `mut` spelling from the syntax tree on (docs/plan/design/edition.md, change 10).
    pub const UNIQ: Extensions = Extensions { bits: 1 << 0 };
    /// `#![blaze::error_unions]`: `A | B` in type position (docs/plan/design/edition.md,
    /// change 2).
    pub const ERROR_UNIONS: Extensions = Extensions { bits: 1 << 1 };
    /// `#![blaze::records]`: the record type `{ a: T, b: U }`, the record value
    /// `{ a: x, b: y }`, the record pattern `{ a, b: p, .. }` and a record parameter's field
    /// defaults (docs/plan/design/records.md; docs/plan/design/edition.md, change 4).
    pub const RECORDS: Extensions = Extensions { bits: 1 << 2 };
    /// `#![blaze::compute]`: pure parallel comprehensions `for [i: N]` and algebraic
    /// reductions `sum[k: K]`.
    pub const COMPUTE: Extensions = Extensions { bits: 1 << 3 };
    /// `#![blaze::numeric]`: lexical `with numeric(...)` contracts.
    pub const NUMERIC: Extensions = Extensions { bits: 1 << 4 };
    /// `#![blaze::schedule]`: verified `#[blaze::schedule(...)]` lowering blocks.
    pub const SCHEDULE: Extensions = Extensions { bits: 1 << 5 };
    /// `#![blaze::enum_literals]`: inferred enum variant literals and patterns (`.Variant`,
    /// `.Variant(args...)`, `.Variant { fields... }`), enabled by default on `blaze-2026.11`.
    pub const ENUM_LITERALS: Extensions = Extensions { bits: 1 << 6 };
    /// Every finished Blaze 2040 syntax extension enabled by default under all Blaze editions
    /// (`blaze-2026.11` and `blaze-2027`).
    pub const ALL_BLAZE: Extensions = Extensions {
        bits: Self::UNIQ.bits
            | Self::ERROR_UNIONS.bits
            | Self::RECORDS.bits
            | Self::COMPUTE.bits
            | Self::NUMERIC.bits
            | Self::SCHEDULE.bits
            | Self::ENUM_LITERALS.bits,
    };
    /// Every syntax extension enabled by default under [`BlazeEdition::Blaze2027`].
    pub const BLAZE_2027: Extensions = Self::ALL_BLAZE;
    /// Every extension, in bit order: what a test walks to cover each set.
    pub const ALL: [Extensions; 7] = [
        Extensions::UNIQ,
        Extensions::ERROR_UNIONS,
        Extensions::RECORDS,
        Extensions::COMPUTE,
        Extensions::NUMERIC,
        Extensions::SCHEDULE,
        Extensions::ENUM_LITERALS,
    ];
    /// How many low bits the set takes: one per extension.
    pub const BITS: u32 = Self::KNOWN.count_ones();
    /// Every bit some extension has.
    const KNOWN: u8 = Self::ALL_BLAZE.bits;

    /// The set as one byte, for a key or an encoding, as [`Extensions::from_bits`] reads it
    /// back.
    pub const fn bits(self) -> u8 {
        self.bits
    }

    /// The set of `bits`, or `None` when a bit is no extension's.
    pub const fn from_bits(bits: u8) -> Option<Extensions> {
        match bits & !Self::KNOWN {
            0 => Some(Extensions { bits }),
            _ => None,
        }
    }

    /// Both sets' extensions.
    #[must_use]
    pub const fn with(self, other: Extensions) -> Extensions {
        Extensions { bits: self.bits | other.bits }
    }

    /// Whether no extension is on.
    pub const fn is_none(self) -> bool {
        self.bits == 0
    }

    /// Whether `#![blaze::uniq]` is on.
    pub const fn uniq(self) -> bool {
        self.bits & Self::UNIQ.bits != 0
    }

    /// Whether `#![blaze::error_unions]` is on.
    pub const fn error_unions(self) -> bool {
        self.bits & Self::ERROR_UNIONS.bits != 0
    }

    /// Whether `#![blaze::records]` is on.
    pub const fn records(self) -> bool {
        self.bits & Self::RECORDS.bits != 0
    }

    /// Whether `#![blaze::compute]` is on.
    pub const fn compute(self) -> bool {
        self.bits & Self::COMPUTE.bits != 0
    }

    /// Whether `#![blaze::numeric]` is on.
    pub const fn numeric(self) -> bool {
        self.bits & Self::NUMERIC.bits != 0
    }

    /// Whether `#![blaze::schedule]` is on.
    pub const fn schedule(self) -> bool {
        self.bits & Self::SCHEDULE.bits != 0
    }

    /// Whether `#![blaze::enum_literals]` is on (enabled by default on Blaze editions).
    pub const fn enum_literals(self) -> bool {
        self.bits & Self::ENUM_LITERALS.bits != 0
    }
}

/// Source file extensions recognized by Blaze: `.bl` (native Blaze) and `.rs` (Rust).
pub const SOURCE_EXTENSIONS: [&str; 2] = [".bl", ".rs"];

/// Whether a bare file extension (without leading dot, e.g. from `Path::extension()`) is a
/// recognized Blaze/Rust source extension (`"bl"` or `"rs"`).
pub const fn is_blaze_source_ext(ext: &str) -> bool {
    matches!(ext.as_bytes(), b"rs" | b"bl")
}

/// Whether `path` ends with a recognized Blaze/Rust source extension (`.bl` or `.rs`).
pub fn is_source_path(path: &str) -> bool {
    path.ends_with(".bl") || path.ends_with(".rs")
}

/// Whether `path` is a native Blaze `.bl` source file.
pub fn is_bl_file(path: &str) -> bool {
    path.ends_with(".bl")
}

/// Strip a `.bl` or `.rs` extension from `path`, returning `(stem, ext_with_dot)`.
pub fn strip_source_ext(path: &str) -> Option<(&str, &'static str)> {
    if let Some(stem) = path.strip_suffix(".bl") {
        Some((stem, ".bl"))
    } else if let Some(stem) = path.strip_suffix(".rs") {
        Some((stem, ".rs"))
    } else {
        None
    }
}

/// Strip a `/mod.bl` or `/mod.rs` suffix from `path`, returning `(dir_stem, ext_with_dot)`.
pub fn strip_mod_file_suffix(path: &str) -> Option<(&str, &'static str)> {
    if let Some(stem) = path.strip_suffix("/mod.bl") {
        Some((stem, ".bl"))
    } else if let Some(stem) = path.strip_suffix("/mod.rs") {
        Some((stem, ".rs"))
    } else {
        None
    }
}

/// Whether a bare file name is a directory-module index (`"mod.bl"` or `"mod.rs"`).
pub fn is_mod_file_name(name: &str) -> bool {
    matches!(name, "mod.bl" | "mod.rs")
}

/// Whether a bare file name is a crate root (`"lib.bl"`, `"lib.rs"`, `"main.bl"`, or `"main.rs"`).
pub fn is_root_file_name(name: &str) -> bool {
    matches!(name, "lib.bl" | "lib.rs" | "main.bl" | "main.rs")
}

/// Effective default syntax extensions for a file at `path`: `.bl` files automatically enable
/// [`Extensions::ALL_BLAZE`], while `.rs` and other files keep `base` unchanged.
pub fn default_extensions_for_path(path: &str, base: Extensions) -> Extensions {
    if is_bl_file(path) {
        base.with(Extensions::ALL_BLAZE)
    } else {
        base
    }
}

#[cfg(test)]
mod blaze_edition_tests {
    use core::fmt::{self, Write};

    use blaze_own::FixedString;

    use super::{
        BlazeEdition, Edition, Extensions, FileEdition, KnownBlazeEditions, NoEdition, PackageEdition,
        ParseEditionError, UnsafeHazard, UnsafeHazardSet, VerificationEnabled,
    };

    #[test]
    fn hazard_names_and_bits_are_exact() {
        const BOUNDS: Option<UnsafeHazard> = UnsafeHazard::from_name("bounds");
        assert_eq!(BOUNDS, Some(UnsafeHazard::Bounds));
        let names = ["bounds", "ptr", "ffi", "transmute", "uninit", "union_field", "inline_asm", "sync"];
        let bits = [1, 2, 4, 8, 16, 32, 64, 128];
        for ((hazard, name), bit) in UnsafeHazard::ALL.into_iter().zip(names).zip(bits) {
            assert_eq!(hazard.name(), name);
            assert_eq!(UnsafeHazard::from_name(hazard.name()), Some(hazard));
            assert_eq!(hazard.bit(), bit);
            assert_eq!(hazard.is_dischargeable_by_requires(), hazard == UnsafeHazard::Bounds);
        }
        for unknown in ["", "Bounds", "ptr ", "bounds|ptr", "asm", "unknown"] {
            assert_eq!(UnsafeHazard::from_name(unknown), None);
        }
    }

    #[test]
    fn every_hazard_mask_preserves_all_non_bounds_bits() {
        assert_eq!(core::mem::size_of::<UnsafeHazardSet>(), 1);
        assert_eq!(UnsafeHazardSet::default(), UnsafeHazardSet::empty());
        assert_eq!(UnsafeHazardSet::empty(), UnsafeHazardSet::EMPTY);
        assert_eq!(UnsafeHazardSet::ALL.bits(), u8::MAX);
        for bits in 0..=u8::MAX {
            let set = UnsafeHazardSet::from_bits_exact(bits);
            assert_eq!(set.bits(), bits);
            assert_eq!(set.len(), bits.count_ones());
            assert_eq!(set.is_empty(), bits == 0);
            assert_eq!(set.non_dischargeable_by_requires().bits(), bits & 0xfe);
            assert_eq!(set.is_subset_of_requires_dischargeable(), bits <= 1);
            for hazard in UnsafeHazard::ALL {
                let singleton = UnsafeHazardSet::singleton(hazard);
                assert_eq!(singleton.bits(), hazard.bit());
                assert_eq!(set.contains(hazard), bits & hazard.bit() != 0);
                assert_eq!(singleton.is_subset_of(set), set.contains(hazard));
                assert_eq!(set.insert(hazard).bits(), bits | hazard.bit());
                assert_eq!(set.remove(hazard).bits(), bits & !hazard.bit());
            }
            for other_bits in 0..=u8::MAX {
                let other = UnsafeHazardSet::from_bits_exact(other_bits);
                assert_eq!(set.union(other).bits(), bits | other_bits);
                assert_eq!(set.intersection(other).bits(), bits & other_bits);
                assert_eq!(set.difference(other).bits(), bits & !other_bits);
                assert_eq!(set.is_subset_of(other), bits & other_bits == bits);
            }
        }
    }

    #[test]
    fn edition_discriminants() {
        for (raw, edition) in (0u32..).zip(Edition::iter()) {
            assert_eq!(Edition::from_u32(raw), edition);
        }
        assert_eq!(Edition::from_u32(4), Edition::DEFAULT);
        assert_eq!(Edition::from_u32(u32::MAX), Edition::DEFAULT);
    }

    #[test]
    fn verification_is_separate_from_token_extensions() {
        assert_eq!(Extensions::BITS, 7);
        assert_eq!(VerificationEnabled::default(), VerificationEnabled::Disabled);
        assert_eq!(VerificationEnabled::from_bool(false), VerificationEnabled::Disabled);
        assert_eq!(VerificationEnabled::from_bool(true), VerificationEnabled::Enabled);
        assert!(!VerificationEnabled::Disabled.is_enabled());
        assert!(VerificationEnabled::Enabled.is_enabled());
    }

    /// What `args` prints, inline: no test here prints past 128 bytes, and one that did is
    /// refused by name rather than cut.
    fn said(args: fmt::Arguments<'_>) -> FixedString<128> {
        let mut out = FixedString::new();
        assert_eq!(out.write_fmt(args), Ok(()), "a test's text fits 128 bytes");
        out
    }

    /// Each blaze edition is read back from each of its spellings, and every spelling is
    /// derived from the version: the manifest's value and the crate attribute.
    #[test]
    fn every_spelling_of_a_blaze_edition_reads_back() -> Result<(), NoEdition> {
        for it in BlazeEdition::ALL {
            assert_eq!(BlazeEdition::from_version(it.version()), Some(it));
            assert_eq!(BlazeEdition::of_manifest(it.manifest()), Ok(Some(it)));
            assert_eq!(BlazeEdition::from_manifest(it.manifest()), Ok(Some(it)));
            let package = PackageEdition::of_manifest(it.manifest())?;
            assert!(package.is_blaze());
            assert_eq!(package, PackageEdition { syntax: it.rust(), blaze: Some(it) });
            assert_eq!(it.manifest(), &*said(format_args!("{}{}", BlazeEdition::MANIFEST_PREFIX, it.version())));
            assert_eq!(it.crate_attr(), &*said(format_args!("#![{} = \"{}\"]", BlazeEdition::ATTR, it.version())));
            assert_eq!(&*said(format_args!("{it}")), it.manifest());
        }
        assert_eq!(BlazeEdition::Blaze2026_11.prelude(), "blaze_2026_11");
        assert_eq!(BlazeEdition::Blaze2027.prelude(), "blaze_2026_11");
        assert_eq!(BlazeEdition::LATEST, BlazeEdition::Blaze2026_11);
        assert_eq!(BlazeEdition::NEXT, BlazeEdition::Blaze2027);
        assert_eq!(BlazeEdition::ALL.last(), Some(&BlazeEdition::NEXT));
        assert_eq!(BlazeEdition::Blaze2026_11.rust(), Edition::Edition2024);
        assert_eq!(BlazeEdition::Blaze2027.rust(), Edition::Edition2024);
        Ok(())
    }

    #[test]
    fn only_blaze_editions_enable_safety_defaults() -> Result<(), NoEdition> {
        const fn syntax_policy(edition: Edition) -> [bool; 8] {
            [
                edition.is_blaze_safe_by_default(),
                edition.forbids_unsafe_by_default(),
                edition.denies_prod_panics(),
                edition.denies_finite_enum_wildcards(),
                edition.requires_deterministic_collections(),
                edition.enforces_bounded_wire_alloc(),
                edition.denies_macros(),
                edition.enables_comptime_type_fns(),
            ]
        }

        const fn blaze_policy(edition: BlazeEdition) -> [bool; 8] {
            [
                edition.is_blaze_safe_by_default(),
                edition.forbids_unsafe_by_default(),
                edition.denies_prod_panics(),
                edition.denies_finite_enum_wildcards(),
                edition.requires_deterministic_collections(),
                edition.enforces_bounded_wire_alloc(),
                edition.denies_macros(),
                edition.enables_comptime_type_fns(),
            ]
        }

        const fn package_policy(edition: PackageEdition) -> [bool; 8] {
            [
                edition.is_blaze_safe_by_default(),
                edition.forbids_unsafe_by_default(),
                edition.denies_prod_panics(),
                edition.denies_finite_enum_wildcards(),
                edition.requires_deterministic_collections(),
                edition.enforces_bounded_wire_alloc(),
                edition.denies_macros(),
                edition.enables_comptime_type_fns(),
            ]
        }

        const RUST_2024: [bool; 8] = syntax_policy(Edition::Edition2024);
        const BLAZE_2026_11: [bool; 8] = blaze_policy(BlazeEdition::Blaze2026_11);
        const RUST_DEFAULT: [bool; 8] = package_policy(PackageEdition::DEFAULT);
        const BLAZE_DEFAULT: [bool; 8] = package_policy(PackageEdition::BLAZE_DEFAULT);
        assert_eq!(RUST_2024, [false; 8]);
        assert_eq!(BLAZE_2026_11, [true; 8]);
        assert_eq!(RUST_DEFAULT, [false; 8]);
        assert_eq!(BLAZE_DEFAULT, [true; 8]);

        for syntax in Edition::iter() {
            let package = PackageEdition { syntax, blaze: None };
            assert_eq!(syntax_policy(syntax), [false; 8], "{syntax:?}");
            assert_eq!(package_policy(package), [false; 8], "{package:?}");
        }
        for blaze in BlazeEdition::ALL {
            let package = PackageEdition::of_manifest(blaze.manifest())?;
            assert_eq!(blaze_policy(blaze), [true; 8], "{blaze:?}");
            assert_eq!(package_policy(package), [true; 8], "{package:?}");
        }
        Ok(())
    }

    #[test]
    fn only_blaze_editions_enable_language_capabilities() -> Result<(), NoEdition> {
        for syntax in Edition::iter() {
            assert!(!syntax.allows_dir_modules(), "{syntax:?}");
            assert!(!syntax.allows_pub_signature_inference(), "{syntax:?}");
            assert!(!syntax.unifies_const_comptime_params(), "{syntax:?}");
            assert!(!syntax.allows_pattern_widening(), "{syntax:?}");
            assert!(!syntax.allows_explicit_variance(), "{syntax:?}");
            assert!(!syntax.allows_is_pattern_expr(), "{syntax:?}");
            assert!(!syntax.allows_fn_param_defaults(), "{syntax:?}");
            assert!(!syntax.allows_scoped_unsafe_hazards(), "{syntax:?}");
            assert!(!syntax.unifies_callable_effects(), "{syntax:?}");
        }
        for blaze in BlazeEdition::ALL {
            assert!(blaze.allows_dir_modules(), "{blaze:?}");
            assert!(blaze.allows_pub_signature_inference(), "{blaze:?}");
            assert!(blaze.unifies_const_comptime_params(), "{blaze:?}");
            assert!(blaze.allows_pattern_widening(), "{blaze:?}");
            assert!(blaze.allows_explicit_variance(), "{blaze:?}");
            assert!(blaze.allows_is_pattern_expr(), "{blaze:?}");
            assert!(blaze.allows_fn_param_defaults(), "{blaze:?}");
            assert!(blaze.allows_scoped_unsafe_hazards(), "{blaze:?}");
            assert!(blaze.unifies_callable_effects(), "{blaze:?}");
        }
        for manifest in ["2015", "2018", "2021", "2024", "blaze-2026.11", "blaze-2027"] {
            let package = PackageEdition::of_manifest(manifest)?;
            let enabled = package.is_blaze();
            assert_eq!(package.allows_dir_modules(), enabled, "{package:?}");
            assert_eq!(package.allows_pub_signature_inference(), enabled, "{package:?}");
            assert_eq!(package.unifies_const_comptime_params(), enabled, "{package:?}");
            assert_eq!(package.allows_pattern_widening(), enabled, "{package:?}");
            assert_eq!(package.allows_explicit_variance(), enabled, "{package:?}");
            assert_eq!(package.allows_is_pattern_expr(), enabled, "{package:?}");
            assert_eq!(package.allows_fn_param_defaults(), enabled, "{package:?}");
            assert_eq!(package.allows_scoped_unsafe_hazards(), enabled, "{package:?}");
            assert_eq!(package.unifies_callable_effects(), enabled, "{package:?}");
        }
        Ok(())
    }

    #[test]
    fn only_blaze_editions_force_the_good_way() -> Result<(), NoEdition> {
        const fn syntax_capabilities(edition: Edition) -> [bool; 11] {
            [
                edition.forces_cap_prelude(),
                edition.forces_auto_drop_with(),
                edition.forces_native_entry_and_test(),
                edition.forces_comptime_type_position(),
                edition.forces_safe_defaults(),
                edition.forces_explicit_effects(),
                edition.forces_single_canonical_syntax(),
                edition.forces_checked_arith(),
                edition.forces_named_ambiguous_args(),
                edition.denies_glob_imports(),
                edition.forces_witness_diagnostics(),
            ]
        }

        const fn blaze_capabilities(edition: BlazeEdition) -> [bool; 11] {
            [
                edition.forces_cap_prelude(),
                edition.forces_auto_drop_with(),
                edition.forces_native_entry_and_test(),
                edition.forces_comptime_type_position(),
                edition.forces_safe_defaults(),
                edition.forces_explicit_effects(),
                edition.forces_single_canonical_syntax(),
                edition.forces_checked_arith(),
                edition.forces_named_ambiguous_args(),
                edition.denies_glob_imports(),
                edition.forces_witness_diagnostics(),
            ]
        }

        const fn package_capabilities(edition: PackageEdition) -> [bool; 11] {
            [
                edition.forces_cap_prelude(),
                edition.forces_auto_drop_with(),
                edition.forces_native_entry_and_test(),
                edition.forces_comptime_type_position(),
                edition.forces_safe_defaults(),
                edition.forces_explicit_effects(),
                edition.forces_single_canonical_syntax(),
                edition.forces_checked_arith(),
                edition.forces_named_ambiguous_args(),
                edition.denies_glob_imports(),
                edition.forces_witness_diagnostics(),
            ]
        }

        const RUST: [[bool; 11]; 4] = [
            syntax_capabilities(Edition::Edition2015),
            syntax_capabilities(Edition::Edition2018),
            syntax_capabilities(Edition::Edition2021),
            syntax_capabilities(Edition::Edition2024),
        ];
        const BLAZE: [[bool; 11]; 2] = [
            blaze_capabilities(BlazeEdition::Blaze2026_11),
            blaze_capabilities(BlazeEdition::Blaze2027),
        ];
        const RUST_DEFAULT: [bool; 11] = package_capabilities(PackageEdition::DEFAULT);
        const BLAZE_DEFAULT: [bool; 11] = package_capabilities(PackageEdition::BLAZE_DEFAULT);
        assert_eq!(RUST, [[false; 11]; 4]);
        assert_eq!(BLAZE, [[true; 11]; 2]);
        assert_eq!(RUST_DEFAULT, [false; 11]);
        assert_eq!(BLAZE_DEFAULT, [true; 11]);

        for syntax in Edition::iter() {
            assert_eq!(syntax_capabilities(syntax), [false; 11], "{syntax:?}");
        }
        for year in ["2015", "2018", "2021", "2024"] {
            let package = PackageEdition::of_manifest(year)?;
            assert_eq!(package_capabilities(package), [false; 11], "{year}");
        }
        for blaze in BlazeEdition::ALL {
            assert_eq!(blaze_capabilities(blaze), [true; 11], "{blaze:?}");
            let package = PackageEdition::of_manifest(blaze.manifest())?;
            assert_eq!(package_capabilities(package), [true; 11], "{package:?}");
        }
        Ok(())
    }

    #[test]
    fn only_blaze_editions_forbid_scripts_and_proc_macros() -> Result<(), NoEdition> {
        for edition in BlazeEdition::ALL {
            assert!(edition.forbids_scripts_and_proc_macros(), "{edition}");
            let file = FileEdition::of_manifest(edition.manifest())?;
            assert!(file.forbids_scripts_and_proc_macros(), "{edition}");
        }
        for syntax in Edition::iter() {
            let file = FileEdition { syntax, blaze: None };
            assert!(!file.forbids_scripts_and_proc_macros(), "Rust {syntax}");
        }
        Ok(())
    }

    /// Both `Blaze2026_11` and `Blaze2027` enable all 7 syntax extensions, arbitrary-width
    /// integer builtins, and all Blaze 2040 language features by default with zero boilerplate,
    /// while `Blaze2026_11` keeps open effects and `Blaze2027` defaults to closed effects.
    /// Standard Rust editions (`2015`–`2024`) stay 100% untouched.
    #[test]
    fn blaze_2027_closed_effects_and_default_extensions() -> Result<(), NoEdition> {
        assert!(!BlazeEdition::Blaze2026_11.closed_effects_by_default());
        assert!(BlazeEdition::Blaze2027.closed_effects_by_default());

        let all = Extensions::ALL.into_iter().fold(Extensions::NONE, Extensions::with);
        assert_eq!(Extensions::ALL_BLAZE, all);
        assert_eq!(Extensions::BLAZE_2027, all);

        for ed in BlazeEdition::ALL {
            let pkg = PackageEdition::of_manifest(ed.manifest())?;
            assert!(pkg.is_blaze());
            assert_eq!(ed.default_extensions(), Extensions::ALL_BLAZE);
            assert_eq!(pkg.default_extensions(), Extensions::ALL_BLAZE);
            assert!(ed.default_arbitrary_ints());
            assert!(pkg.default_arbitrary_ints());
            let feats = pkg.default_lang_features();
            assert!(feats.windows(2).all(|w| w[0] < w[1]), "DEFAULT_LANG_FEATURES must be sorted and unique");
            for required in [
                "arbitrary_ints",
                "blaze_comptime",
                "comptime_types",
                "default_field_values",
                "enum_literals",
                "error_unions",
                "lawful_traits",
                "pattern_types",
                "records",
                "regex_match",
                "view_types",
            ] {
                assert!(
                    feats.binary_search(&required).is_ok(),
                    "missing default Blaze feature `{required}` on {ed}"
                );
            }
        }

        // Plain Rust editions (`2015`–`2024`) stay 100% untouched.
        for rust in ["2015", "2018", "2021", "2024"] {
            let pkg = PackageEdition::of_manifest(rust)?;
            assert!(!pkg.is_blaze(), "Rust {rust} must not be a Blaze edition");
            assert_eq!(pkg.default_extensions(), Extensions::NONE, "Rust {rust} extensions");
            assert!(!pkg.default_arbitrary_ints(), "Rust {rust} arbitrary_ints");
            assert!(pkg.default_lang_features().is_empty(), "Rust {rust} lang features");
        }

        assert!(Extensions::ALL_BLAZE.uniq());
        assert!(Extensions::ALL_BLAZE.error_unions());
        assert!(Extensions::ALL_BLAZE.records());
        assert!(Extensions::ALL_BLAZE.compute());
        assert!(Extensions::ALL_BLAZE.numeric());
        assert!(Extensions::ALL_BLAZE.schedule());
        assert!(Extensions::ALL_BLAZE.enum_literals());
        assert!(!Extensions::ALL_BLAZE.is_none());
        Ok(())
    }

    /// All 7 extension bits round-trip through `bits()`/`from_bits()`, unknown upper bits are
    /// refused, and every predicate checks its own bit exclusively.
    #[test]
    fn extensions_all_seven_bits_round_trip() -> Result<(), &'static str> {
        assert_eq!(Extensions::ALL.len(), 7);
        assert_eq!(Extensions::BITS, 7);
        assert!(Extensions::NONE.is_none());
        assert!(!Extensions::NONE.uniq());
        assert!(!Extensions::NONE.error_unions());
        assert!(!Extensions::NONE.records());
        assert!(!Extensions::NONE.compute());
        assert!(!Extensions::NONE.numeric());
        assert!(!Extensions::NONE.schedule());
        assert!(!Extensions::NONE.enum_literals());

        for raw in 0u8..=u8::MAX {
            if raw < (1u8 << Extensions::BITS) {
                let ext = Extensions::from_bits(raw).ok_or("valid 7-bit mask rejected")?;
                assert_eq!(ext.bits(), raw);
                assert_eq!(ext.is_none(), raw == 0);
                assert_eq!(ext.uniq(), raw & (1 << 0) != 0);
                assert_eq!(ext.error_unions(), raw & (1 << 1) != 0);
                assert_eq!(ext.records(), raw & (1 << 2) != 0);
                assert_eq!(ext.compute(), raw & (1 << 3) != 0);
                assert_eq!(ext.numeric(), raw & (1 << 4) != 0);
                assert_eq!(ext.schedule(), raw & (1 << 5) != 0);
                assert_eq!(ext.enum_literals(), raw & (1 << 6) != 0);
            } else {
                assert_eq!(Extensions::from_bits(raw), None, "upper bit {raw:#x} must be refused");
            }
        }

        for (i, single) in Extensions::ALL.into_iter().enumerate() {
            assert_eq!(single.bits(), 1u8 << i);
            assert!(!single.is_none());
            assert_eq!(single.with(Extensions::NONE), single);
            assert_eq!(single.with(single), single);
        }
        Ok(())
    }

    /// A Rust edition is no blaze edition and no error; a `blaze-` value blaze does not know
    /// is an error that names it and what is known.
    #[test]
    fn a_manifest_value_is_a_blaze_edition_a_rust_one_or_an_error() {
        for rust in ["2015", "2018", "2021", "2024", "future", ""] {
            assert_eq!(BlazeEdition::of_manifest(rust), Ok(None), "{rust}");
            assert_eq!(BlazeEdition::from_manifest(rust), Ok(None), "{rust}");
        }
        assert_eq!(&*said(format_args!("{KnownBlazeEditions}")), "`blaze-2026.11`, `blaze-2027`");
        for unknown in ["blaze-", "blaze-2024", "blaze-2026.12", "blaze-2026.11 ", "blaze-2028"] {
            assert_eq!(BlazeEdition::of_manifest(unknown), Err(NoEdition::UnknownBlaze), "{unknown}");
            assert_eq!(PackageEdition::of_manifest(unknown), Err(NoEdition::UnknownBlaze), "{unknown}");
            // The deprecated form, while blaze-new calls it.
            let refused = BlazeEdition::from_manifest(unknown).unwrap_err();
            assert_eq!(refused.written, unknown);
            let text = said(format_args!("{refused}"));
            assert!(
                text.contains(unknown) && text.contains("`blaze-2026.11`") && text.contains("`blaze-2027`"),
                "{text}"
            );
        }
        assert_eq!(PackageEdition::of_manifest("2019"), Err(NoEdition::Unknown));
        assert_eq!("2019".parse::<Edition>(), Err(ParseEditionError(())));
        assert_eq!("2021".parse::<Edition>(), Ok(Edition::Edition2021));
        assert_eq!(BlazeEdition::from_version("blaze-2026.11"), None, "the attribute says the version alone");
        assert_eq!(BlazeEdition::from_version("blaze-2027"), None, "the attribute says the version alone");
    }

    #[test]
    fn bl_and_rs_source_extension_helpers() {
        use super::{
            SOURCE_EXTENSIONS, default_extensions_for_path, is_bl_file, is_blaze_source_ext,
            is_mod_file_name, is_root_file_name, is_source_path, strip_mod_file_suffix,
            strip_source_ext,
        };

        assert_eq!(SOURCE_EXTENSIONS, [".bl", ".rs"]);
        assert!(is_blaze_source_ext("bl"));
        assert!(is_blaze_source_ext("rs"));
        assert!(!is_blaze_source_ext("toml"));
        assert!(!is_blaze_source_ext(""));

        assert!(is_source_path("src/lib.bl"));
        assert!(is_source_path("src/lib.rs"));
        assert!(!is_source_path("Cargo.toml"));

        assert!(is_bl_file("src/main.bl"));
        assert!(!is_bl_file("src/main.rs"));

        assert_eq!(strip_source_ext("src/foo.bl"), Some(("src/foo", ".bl")));
        assert_eq!(strip_source_ext("src/foo.rs"), Some(("src/foo", ".rs")));
        assert_eq!(strip_source_ext("src/foo.txt"), None);

        assert_eq!(strip_mod_file_suffix("src/foo/mod.bl"), Some(("src/foo", ".bl")));
        assert_eq!(strip_mod_file_suffix("src/foo/mod.rs"), Some(("src/foo", ".rs")));
        assert_eq!(strip_mod_file_suffix("mod.bl"), None);

        assert!(is_mod_file_name("mod.bl"));
        assert!(is_mod_file_name("mod.rs"));
        assert!(!is_mod_file_name("lib.bl"));

        assert!(is_root_file_name("lib.bl"));
        assert!(is_root_file_name("lib.rs"));
        assert!(is_root_file_name("main.bl"));
        assert!(is_root_file_name("main.rs"));
        assert!(!is_root_file_name("mod.bl"));

        assert_eq!(default_extensions_for_path("src/main.bl", Extensions::NONE), Extensions::ALL_BLAZE);
        assert_eq!(default_extensions_for_path("src/main.rs", Extensions::NONE), Extensions::NONE);
        assert_eq!(default_extensions_for_path("src/main.rs", Extensions::UNIQ), Extensions::UNIQ);
        assert_eq!(
            PackageEdition::BLAZE_DEFAULT,
            PackageEdition { syntax: BlazeEdition::LATEST.rust(), blaze: Some(BlazeEdition::LATEST) }
        );
    }
}
