//! The facts handed directly to resolution. Keep the input order, including repeated
//! answers for a lock id. Layout already canonicalizes feature definitions and required
//! features. Every variable-length sequence has a count, every variant a distinct tag,
//! and Hasher::part frames each string. Destructure exhaustively so new fields need a key.

use blaze_manifest::layout::ExtraKind;
use blaze_manifest::lock::LockId;

use super::Source;
use crate::{
    ArtifactKind, ArtifactSpec, Bin, Dep, DepKind, DepSource, Extra, FeatureDef, FeatureValue,
    Lib, OutsidePatch, Package, Platform, Resolver, Text,
};

impl Source {
    /// The resolver and the two sets of checkout packages, bound to this lock.
    pub fn resolution(
        &mut self,
        resolver: Resolver,
        members: &[(LockId, Package<'_>)],
        path_packages: &[(LockId, Package<'_>)],
        outside_patches: &[OutsidePatch<'_>],
    ) -> &mut Self {
        self.0.part(b"resolver").part(&[super::resolver_tag(resolver)]);
        self.0.part(b"members");
        self.packages(members);
        self.0.part(b"path packages");
        self.packages(path_packages);
        self.0.part(b"outside patches");
        self.count(outside_patches.len());
        for OutsidePatch { source, package, path } in outside_patches {
            self.0.part(source.as_bytes()).part(package.as_bytes()).part(path.as_bytes());
        }
        self
    }

    pub(super) fn count(&mut self, n: usize) {
        match u64::try_from(n) {
            Ok(count) => self.0.part(&count.to_le_bytes()),
            Err(_) => self.0.part(&n.to_le_bytes()),
        };
    }

    pub(super) fn texts(&mut self, values: &[Text<'_>]) {
        self.count(values.len());
        for value in values {
            self.0.part(value.as_bytes());
        }
    }

    fn optional(&mut self, value: Option<&str>) {
        self.0.part(&[u8::from(value.is_some())]);
        if let Some(text) = value {
            self.0.part(text.as_bytes());
        }
    }

    fn packages(&mut self, packages: &[(LockId, Package<'_>)]) {
        self.count(packages.len());
        for (id, package) in packages {
            let Package { name, edition, lib, bins, extras, build, links, features, deps, meta, patched_from } = package;
            self.0.part(&id.0.to_le_bytes()).part(name.as_bytes());
            self.count(edition.syntax.number());
            self.optional(edition.blaze.map(|b| b.manifest()));
            self.0.part(&[u8::from(lib.is_some())]);
            if let Some(Lib { crate_name, root, proc_macro }) = lib {
                self.0.part(crate_name.as_bytes()).part(root.as_bytes()).part(&[u8::from(*proc_macro)]);
            }
            self.count(bins.len());
            for Bin { name, root, required_features } in bins.iter() {
                self.0.part(name.as_bytes()).part(root.as_bytes());
                self.texts(required_features.as_slice());
            }
            self.count(extras.len());
            for Extra { kind, name, root, harness, test, required_features } in extras.iter() {
                let tag = match kind {
                    ExtraKind::Test => 0,
                    ExtraKind::Example => 1,
                    ExtraKind::Bench => 2,
                };
                self.0.part(&[tag, u8::from(*harness), u8::from(*test)]).part(name.as_bytes()).part(root.as_bytes());
                self.texts(required_features.as_slice());
            }
            self.optional(build.as_deref());
            self.optional(links.as_deref());
            self.count(features.len());
            for FeatureDef { name, values } in features.iter() {
                self.0.part(name.as_bytes());
                self.count(values.len());
                for value in values.iter() {
                    match value {
                        FeatureValue::Feature(f) => self.0.part(b"feature").part(f.as_bytes()),
                        FeatureValue::Dep(d) => self.0.part(b"dep").part(d.as_bytes()),
                        FeatureValue::DepFeature { dep, feature, weak } => {
                            self.0.part(b"dep feature").part(dep.as_bytes()).part(feature.as_bytes()).part(&[u8::from(*weak)])
                        }
                    };
                }
            }
            self.count(deps.len());
            for dep in deps.iter() {
                self.dependency(dep);
            }
            self.texts(meta.values());
            self.texts(patched_from.as_slice());
        }
    }

    fn dependency(&mut self, dep: &Dep<'_>) {
        let Dep { key, package, kind, platform, optional, default_features, features, source, artifact } = dep;
        let tag = match kind {
            DepKind::Normal => 0,
            DepKind::Dev => 1,
            DepKind::Build => 2,
        };
        self.0.part(key.as_bytes()).part(package.as_bytes()).part(&[tag, u8::from(*optional), u8::from(*default_features)]);
        match platform {
            None => self.0.part(b"any"),
            Some(Platform::Triple(t)) => self.0.part(b"triple").part(t.as_bytes()),
            Some(Platform::Cfg(c)) => self.0.part(b"cfg").part(c.as_bytes()),
        };
        self.texts(features.as_slice());
        match source {
            DepSource::Path => { self.0.part(b"path"); }
            DepSource::OutsideAnchor { path } => { self.0.part(b"outside").part(path.as_bytes()); }
            DepSource::Registry { req } => {
                self.0.part(b"registry");
                self.optional(req.as_deref());
            }
            DepSource::Git { url } => { self.0.part(b"git").part(url.as_bytes()); }
        }
        self.0.part(&[u8::from(artifact.is_some())]);
        if let Some(ArtifactSpec { kinds, lib, target }) = artifact {
            self.count(kinds.len());
            for kind in kinds.iter() {
                match kind {
                    ArtifactKind::Bin => self.0.part(b"bin"),
                    ArtifactKind::BinName(name) => self.0.part(b"bin name").part(name.as_bytes()),
                    ArtifactKind::Cdylib => self.0.part(b"cdylib"),
                    ArtifactKind::Staticlib => self.0.part(b"staticlib"),
                };
            }
            self.0.part(&[u8::from(*lib)]);
            self.optional(target.as_deref());
        }
    }
}
