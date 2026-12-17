//! Library feature scanning over scope's crate-indexed source texts and cfg.

#![blaze::sans_io]

use blaze_own::Alloc;
use crate::GuardedVec;
pub use blaze_lib_features::{
    FeatureCfg, FeatureSources, Jump, LibFeaturesOpts, MOST_DEPTH, MOST_FILES, STABILITY,
    Scalar, ScanError, Vector,
};

/// Accumulates features while preserving the crate-indexed scanning API.
pub struct LibFeatures<'t, 'a>(blaze_lib_features::LibFeatures<'t, 'a>);

/// A listing: both lists sorted, each name once, no mentioned name declared.
#[derive(Debug)]
#[cfg_attr(test, derive(PartialEq))]
pub struct Listed<'t, 'a> {
    pub declared: GuardedVec<'a, &'t str>,
    pub mentioned: GuardedVec<'a, &'t str>,
    /// The files read.
    pub files: usize,
}

impl<'t, 'a> LibFeatures<'t, 'a> {
    pub fn new(opts: LibFeaturesOpts<'a>) -> Self {
        Self(blaze_lib_features::LibFeatures::new(opts))
    }

    /// Scan one crate from borrowed inputs, using `J` to cross comments and strings.
    pub fn scan_with<J: Jump, T: FeatureSources<'t> + ?Sized, C: FeatureCfg + ?Sized>(
        &mut self, texts: &T, root: &str, cfg: &C,
    ) -> Result<(), ScanError<'a>> {
        self.0.scan_with::<J, T, C>(texts, root, cfg)
    }

    /// Reuse the scanner's buffers without copying the names.
    pub fn listed(&self, alloc: Alloc<'a>) -> Listed<'t, 'a> {
        let blaze_lib_features::Listed { declared, mentioned, files } = self.0.listed(alloc);
        Listed { declared: declared.into(), mentioned: mentioned.into(), files }
    }
}

mod scope_adapter {
    use super::{FeatureCfg, FeatureSources, Jump, LibFeatures, ScanError, Vector};
    use crate::resolve::SourceTexts;
    use crate::task::Cfg;

    struct CrateTexts<'s, T: ?Sized> {
        texts: &'s T,
        krate: usize,
    }

    impl<'t, T: SourceTexts<'t> + ?Sized> FeatureSources<'t> for CrateTexts<'_, T> {
        fn read(&self, path: &str) -> Option<&'t str> {
            self.texts.read(self.krate, path)
        }
    }

    impl FeatureCfg for Cfg<'_, '_> {
        fn eval(&self, predicate: &str) -> Option<bool> {
            Cfg::eval(self, predicate)
        }
    }

    impl<'t, 'a> LibFeatures<'t, 'a> {
        /// Read the crate at `krate` from its root under the selected configuration.
        pub fn scan<T: SourceTexts<'t> + ?Sized>(&mut self, texts: &T, krate: usize, root: &str, cfg: &Cfg<'_, '_>) -> Result<(), ScanError<'a>> {
            self.scan_by::<Vector, T>(texts, krate, root, cfg)
        }

        /// [`LibFeatures::scan`] crossing comments and strings by `J`.
        pub fn scan_by<J: Jump, T: SourceTexts<'t> + ?Sized>(&mut self, texts: &T, krate: usize, root: &str, cfg: &Cfg<'_, '_>) -> Result<(), ScanError<'a>> {
            self.scan_with::<J, _, _>(&CrateTexts { texts, krate }, root, cfg)
        }
    }
}

#[cfg(test)]
mod tests;
