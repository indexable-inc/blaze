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
