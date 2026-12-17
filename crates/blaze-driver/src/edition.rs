//! Unit policy and the independent encodings of file and native records.

use blaze_effects::EffectEdition;
use blaze_surface::Edition;
use ::edition::BlazeEdition;
pub use ::edition::{UnsafeHazard, UnsafeHazardSet};

pub const fn effect_edition(blaze: Option<BlazeEdition>) -> EffectEdition {
    match blaze {
        Some(ed) if ed.forces_explicit_effects() => EffectEdition::Blaze2026_11,
        Some(_) | None => EffectEdition::LegacyRust,
    }
}

#[derive(Clone, Copy, Debug)]
pub struct UnitDriverConfig {
    blaze: Option<BlazeEdition>,
}

/// Selects the policy at the call site.
#[repr(transparent)]
#[derive(Clone, Copy, Debug)]
pub struct CallerEdition(UnitDriverConfig);

impl CallerEdition {
    pub const fn new(config: UnitDriverConfig) -> Self {
        Self(config)
    }

    pub const fn config(self) -> UnitDriverConfig {
        self.0
    }
}

/// Resolves guarantees in the defining unit.
#[repr(transparent)]
#[derive(Clone, Copy, Debug)]
pub struct CalleeEdition(UnitDriverConfig);

impl CalleeEdition {
    pub const fn new(config: UnitDriverConfig) -> Self {
        Self(config)
    }

    pub const fn config(self) -> UnitDriverConfig {
        self.0
    }
}

impl UnitDriverConfig {
    pub const fn new(blaze: Option<BlazeEdition>) -> Self {
        Self { blaze }
    }

    pub fn from_unit(unit: &blaze_world::Crate<'_>) -> Self {
        Self::new(unit.input.implicit.std.blaze_edition())
    }

    pub const fn effect_edition(self) -> EffectEdition {
        effect_edition(self.blaze)
    }

    pub const fn pure_is_ctfe(self) -> bool {
        matches!(self.effect_edition(), EffectEdition::Blaze2026_11)
    }

    pub const fn denies_async(self) -> bool {
        matches!(self.effect_edition(), EffectEdition::Blaze2026_11)
    }

    pub fn allows_dir_modules(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.allows_dir_modules(),
            None => false,
        }
    }

    pub const fn allows_pub_signature_inference(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.allows_pub_signature_inference(),
            None => false,
        }
    }

    pub const fn unifies_const_comptime_params(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.unifies_const_comptime_params(),
            None => false,
        }
    }

    pub const fn allows_pattern_widening(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.allows_pattern_widening(),
            None => false,
        }
    }

    pub const fn allows_explicit_variance(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.allows_explicit_variance(),
            None => false,
        }
    }

    pub const fn allows_is_pattern_expr(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.allows_is_pattern_expr(),
            None => false,
        }
    }

    pub const fn allows_fn_param_defaults(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.allows_fn_param_defaults(),
            None => false,
        }
    }

    pub const fn allows_scoped_unsafe_hazards(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.allows_scoped_unsafe_hazards(),
            None => false,
        }
    }

    pub const fn unifies_callable_effects(self) -> bool {
        match self.blaze {
            Some(blaze) => blaze.unifies_callable_effects(),
            None => false,
        }
    }

    pub fn using_caps(self) -> bool {
        self.blaze.is_some_and(BlazeEdition::forces_cap_prelude)
    }

    pub fn configure(self, body: &mut blaze_typeck::BodyView<'_>) {
        body.blaze_edition = self.blaze;
    }
}

pub const fn blaze_byte(blaze: Option<BlazeEdition>) -> u8 {
    match blaze {
        None => 0,
        Some(BlazeEdition::Blaze2026_11) => 1,
        Some(BlazeEdition::Blaze2027) => 2,
    }
}

pub fn syntax_of(edition: edition::Edition) -> Edition {
    match edition {
        edition::Edition::Edition2015 => Edition::E2015,
        edition::Edition::Edition2018 => Edition::E2018,
        edition::Edition::Edition2021 => Edition::E2021,
        edition::Edition::Edition2024 => Edition::E2024,
    }
}

/// The edition carried by a file part. Rust edition bytes keep their existing encoding.
#[derive(Clone, Copy)]
pub struct FileEdition {
    pub syntax: Edition,
    pub blaze: Option<edition::BlazeEdition>,
}

impl From<Edition> for FileEdition {
    fn from(syntax: Edition) -> Self {
        Self { syntax, blaze: None }
    }
}

impl FileEdition {
    pub const fn native_bytes(self) -> [u8; 2] {
        [self.syntax.byte(), blaze_byte(self.blaze)]
    }

    const BLAZE_2026_11: u8 = 0x10;
    const BLAZE_2027: u8 = 0x11;

    pub fn of_package(package: edition::PackageEdition) -> Self {
        Self { syntax: syntax_of(package.syntax), blaze: package.blaze }
    }

    pub fn from_byte(byte: u8) -> Option<Self> {
        let blaze = match byte {
            Self::BLAZE_2026_11 => edition::BlazeEdition::Blaze2026_11,
            Self::BLAZE_2027 => edition::BlazeEdition::Blaze2027,
            other => return Edition::from_byte(other).map(|syntax| Self { syntax, blaze: None }),
        };
        Some(Self { syntax: syntax_of(blaze.rust()), blaze: Some(blaze) })
    }

    pub const fn byte(self) -> u8 {
        match self.blaze {
            Some(edition::BlazeEdition::Blaze2026_11) => Self::BLAZE_2026_11,
            Some(edition::BlazeEdition::Blaze2027) => Self::BLAZE_2027,
            None => self.syntax.byte(),
        }
    }

    pub fn for_path(self, path: &str) -> Self {
        if self.blaze.is_none() && edition::is_bl_file(path) {
            Self { syntax: self.syntax, blaze: Some(edition::BlazeEdition::LATEST) }
        } else {
            self
        }
    }

    pub fn extensions(self, text: &str) -> blaze_zir::Extensions {
        self.blaze.map_or(blaze_zir::Extensions::NONE, |edition| {
            edition.default_extensions().with(blaze_zir::detect_blaze_extensions(text))
        })
    }
}

pub mod source_slot {
    //! Physical module spellings and the source identities shared by layout and outlining.

    use blaze_ids::ContentId;
    use bstd::mem::Frame;

    pub const BOTH_DOMAIN: &str = "blaze-cli module at both 1";

    /// A slot of `mod x;`: `x.rs` and `x/mod.rs` are both probed; the row's stamp and id are the one
    /// found.
    pub const MODULE: u8 = 1;
    /// The slot was found at `x/mod.rs`.
    pub const AT_MOD_RS: u8 = 2;
    /// Both `x.rs` and `x/mod.rs` are there (rustc's E0761): a finding whatever they hold, so
    /// neither is read; the id is of the slot's path, the stamp none.
    pub const BOTH: u8 = 8;
    /// The `mod x;` slot was found at a `.bl` file (`x.bl`, or `x/mod.bl` when combined with [`AT_MOD_RS`]).
    pub const AT_BL: u8 = 128;

    /// Splits a canonical checkout-relative path climbing above the checkout root
    /// (`"../../far/code.rs"`) into `(up, tail)` = `(2, "far/code.rs")`.
    /// Returns `None` for normal checkout paths, non-canonical paths (`"a/../b"`, `"./a"`),
    /// absolute paths, paths with no tail (`"../.."`), or `up > u8::MAX`.
    pub fn split_above(path: &str) -> Option<(u8, &str)> {
        if !path.starts_with("../") {
            return None;
        }
        let mut rest = path;
        let mut up: u8 = 0;
        while let Some(after) = rest.strip_prefix("../") {
            up = up.checked_add(1)?;
            rest = after;
        }
        if rest.is_empty() || rest == ".." || rest.starts_with('/') {
            return None;
        }
        if rest.split('/').any(|seg| matches!(seg, "" | "." | "..")) {
            return None;
        }
        Some((up, rest))
    }

    /// Alternative files in sweep variant order (1, 2, 3).
    pub fn alternate_paths<'f>(slot: &str, frame: &'f Frame) -> [&'f str; 3] {
        [
            real_path(slot, AT_MOD_RS, frame),
            real_path(slot, AT_BL, frame),
            real_path(slot, AT_MOD_RS | AT_BL, frame),
        ]
    }

    /// If `real` is an alternate physical path for a canonical `x.rs` module slot
    /// (`x/mod.rs`, `x/mod.bl`, or `x.bl`), returns the stem `x` so the caller can form `x.rs`.
    pub fn module_slot_stem(real: &str) -> Option<&str> {
        if let Some(stem) = real.strip_suffix("/mod.rs") {
            Some(stem)
        } else if let Some(stem) = real.strip_suffix("/mod.bl") {
            Some(stem)
        } else {
            real.strip_suffix(".bl")
        }
    }

    /// Content id of a [`BOTH`] module-slot conflict covering which candidate files exist
    /// (`bit 0 = x.rs`, `bit 1 = x/mod.rs`, `bit 2 = x.bl`, `bit 3 = x/mod.bl`).
    /// Keeps `ContentId::of(BOTH_DOMAIN, slot.as_bytes())` for the pure-Rust `x.rs` + `x/mod.rs`
    /// pair (`0b0011`) while giving every `.bl`-involving conflict mask its own digest so replacing
    /// one conflicting file with another invalidates cached diagnostics.
    pub fn both_id(slot: &str, presence_mask: u8) -> ContentId {
        if presence_mask == 0b0011 {
            ContentId::of(BOTH_DOMAIN, slot.as_bytes())
        } else {
            let mut h = blaze_ids::Hasher::new(BOTH_DOMAIN);
            h.part(slot.as_bytes()).update(&[presence_mask]);
            h.finish()
        }
    }

    /// The file a slot was found at: `x.rs`, `x/mod.rs` ([`AT_MOD_RS`]), `x.bl` ([`AT_BL`]),
    /// or `x/mod.bl` ([`AT_MOD_RS`] | [`AT_BL`]).
    pub fn real_path<'f>(slot: &str, flags: u8, frame: &'f Frame) -> &'f str {
        let (stem, suffix) = real_path_parts(slot, flags);
        let mut out = blaze_own::String::with_capacity_in(stem.len() + suffix.len(), frame);
        out.push_str(stem);
        out.push_str(suffix);
        out.into_bump_str()
    }

    /// The same spellings feed both frame paths and shared outline records.
    pub fn real_path_parts(slot: &str, flags: u8) -> (&str, &'static str) {
        let suffix = match (flags & AT_MOD_RS != 0, flags & AT_BL != 0) {
            (false, false) => return (slot, ""),
            (true, false) => "/mod.rs",
            (false, true) => ".bl",
            (true, true) => "/mod.bl",
        };
        (::edition::strip_source_ext(slot).map_or(slot, |(stem, _)| stem), suffix)
    }

    const EDITION_DOMAIN: &str = "blaze-cli engine source with edition 1";

    /// A text's digest under the edition that parses it. The lint worker verifies the file
    /// bytes with this digest. Item tasks apply the same rule to their own source.
    pub fn edition_source(text: ContentId, edition: u8) -> ContentId {
        let mut h = blaze_ids::Hasher::new(EDITION_DOMAIN);
        h.update(&text.0).update(&[edition]);
        h.finish()
    }

    const OUTLINE_SOURCE_DOMAIN: &str = "blaze-cli engine outline source 3";

    /// A slot, its module-form flags, and whether it belongs to an external non-member path package
    /// (`external: true` suppresses per-file `Lint` parts in `outline_one_extra`) determine both the
    /// physical file that names its signature parts, the directory in which its child modules are
    /// resolved, and the exact serialized `FileItems` parts (rule 21: member and external outlines of
    /// the same file must never share a CAS key).
    pub fn outline_source(source_with_edition: ContentId, flags: u8, external: bool) -> ContentId {
        let mut h = blaze_ids::Hasher::new(OUTLINE_SOURCE_DOMAIN);
        h.update(&source_with_edition.0).update(&[
            flags & (MODULE | AT_MOD_RS | BOTH | AT_BL),
            u8::from(external),
        ]);
        h.finish()
    }

    #[cfg(test)]
    mod tests {
        use super::{AT_BL, AT_MOD_RS, BOTH, ContentId, MODULE, edition_source, outline_source, split_above};
        use blaze_surface::Edition;

        #[test]
        fn canonical_ancestor_paths() {
            assert_eq!(split_above("src/main.rs"), None);
            assert_eq!(split_above("../far/code.rs"), Some((1, "far/code.rs")));
            assert_eq!(split_above("../../far/code.rs"), Some((2, "far/code.rs")));
            assert_eq!(split_above("../.."), None);
            assert_eq!(split_above("../../"), None);
            assert_eq!(split_above("../a/../b.rs"), None);
            assert_eq!(split_above("/etc/passwd"), None);
        }

        #[test]
        fn outline_source_distinguishes_external_and_member_outlines() {
            let src = edition_source(ContentId::of("outline external test", b"pub fn f() {}"), Edition::E2024.byte());
            for flags in [0u8, MODULE, AT_MOD_RS, BOTH, AT_BL] {
                let member = outline_source(src, flags, false);
                let external = outline_source(src, flags, true);
                assert_ne!(
                    member, external,
                    "Rule 21: member vs external FileItems outline_source must differ (flags={flags:#x})"
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        BlazeEdition, Edition, EffectEdition, FileEdition, UnitDriverConfig, UnsafeHazard,
        UnsafeHazardSet, syntax_of,
    };

    #[test]
    fn file_tags_and_native_tags_have_separate_domains() {
        for syntax in [Edition::E2015, Edition::E2018, Edition::E2021, Edition::E2024] {
            let file = FileEdition::from(syntax);
            assert_eq!(file.native_bytes(), [syntax.byte(), 0]);
            assert_eq!(FileEdition::from_byte(file.byte()).map(|f| (f.syntax, f.blaze)), Some((syntax, None)));
        }
        for (edition, file_tag, native_tag) in [
            (BlazeEdition::Blaze2026_11, 0x10, 1),
            (BlazeEdition::Blaze2027, 0x11, 2),
        ] {
            let syntax = syntax_of(edition.rust());
            let file = FileEdition { syntax, blaze: Some(edition) };
            assert_eq!(file.byte(), file_tag);
            assert_eq!(file.native_bytes(), [syntax.byte(), native_tag]);
            assert_eq!(FileEdition::from_byte(file_tag).map(|f| (f.syntax, f.blaze)), Some((syntax, Some(edition))));
        }
        assert!(FileEdition::from_byte(0xff).is_none());
    }

    #[test]
    fn manifest_selects_language_capabilities() -> Result<(), ::edition::NoEdition> {
        for (manifest, enabled) in [
            ("2015", false),
            ("2018", false),
            ("2021", false),
            ("2024", false),
            ("blaze-2026.11", true),
            ("blaze-2027", true),
        ] {
            let package = ::edition::PackageEdition::of_manifest(manifest)?;
            let config = UnitDriverConfig::new(package.blaze);
            assert_eq!(config.allows_dir_modules(), enabled, "{manifest}");
            assert_eq!(config.allows_pub_signature_inference(), enabled, "{manifest}");
            assert_eq!(config.unifies_const_comptime_params(), enabled, "{manifest}");
            assert_eq!(config.allows_pattern_widening(), enabled, "{manifest}");
            assert_eq!(config.allows_explicit_variance(), enabled, "{manifest}");
            assert_eq!(config.allows_is_pattern_expr(), enabled, "{manifest}");
            assert_eq!(config.allows_fn_param_defaults(), enabled, "{manifest}");
            assert_eq!(config.allows_scoped_unsafe_hazards(), enabled, "{manifest}");
            assert_eq!(config.unifies_callable_effects(), enabled, "{manifest}");
        }
        Ok(())
    }

    #[test]
    fn requires_eligibility_preserves_other_scoped_hazards() {
        let bounds = UnsafeHazardSet::singleton(UnsafeHazard::Bounds);
        assert_eq!(UnsafeHazardSet::REQUIRES_DISCHARGEABLE, bounds);
        assert!(UnsafeHazardSet::EMPTY.is_subset_of_requires_dischargeable());
        for hazard in UnsafeHazard::ALL {
            assert_eq!(UnsafeHazard::from_name(hazard.name()), Some(hazard));
            let scoped = bounds.insert(hazard);
            assert_eq!(scoped.is_subset_of_requires_dischargeable(), hazard == UnsafeHazard::Bounds);
            assert_eq!(scoped.non_dischargeable_by_requires(), scoped.difference(bounds));
        }
    }

    #[test]
    fn edition_selects_effect_and_capability_gates() {
        let legacy = UnitDriverConfig::new(None);
        assert_eq!(legacy.effect_edition(), EffectEdition::LegacyRust);
        assert!(!legacy.pure_is_ctfe() && !legacy.denies_async() && !legacy.using_caps());
        for edition in BlazeEdition::ALL {
            let config = UnitDriverConfig::new(Some(edition));
            assert_eq!(config.effect_edition(), EffectEdition::Blaze2026_11);
            assert!(config.pure_is_ctfe() && config.denies_async() && config.using_caps());
        }
    }
}
