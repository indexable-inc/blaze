//! Rule 21. Hold the layout digest and lock fixed and change one package fact at a time.

use super::{
    DepKind, DepSource, Edition, ExtraKind, FeatureValue, LockId, Package, PackageEdition, Platform,
    Resolver, Vs, a, dep, pkg, record, scratch, t,
};
use crate::{ArtifactKind, ArtifactSpec, PackageMeta};

fn key(package: Package<'static>) -> blaze_ids::ContentId {
    record::Source::new().resolution(Resolver::V2, &[(LockId(0), package)], &[], &[]).finish()
}

fn artifact<'p>(package: &'p mut Package<'static>) -> &'p mut ArtifactSpec<'static> {
    crate::must_some(package.deps[0].artifact.as_mut(), "fixture artifact")
}

#[test]
fn package_facts_have_distinct_sources() {
    let mut base = pkg("app")
        .bin_requiring("tool", &["fast"])
        .extra_requiring(ExtraKind::Test, "probe", &["fast"])
        .build()
        .feature("fast", &["util?/fast"])
        .dep(dep("util").on("cfg(unix)").features(&["fast"]).req("1"))
        .facts();
    base.links = Some(t("native"));
    base.patched_from.push(t("crates-io"));
    base.deps[0].artifact = Some(ArtifactSpec {
        kinds: blaze_own::Vec::from_array_in([ArtifactKind::BinName(t("helper"))], a()),
        lib: true,
        target: Some(t("target")),
    });

    // Compare every pair, so dropping a variant tag (e.g. cfg vs triple with identical text)
    // or merging two option slots is caught even if both still differ from the baseline.
    let mut seen: Vs<(&'static str, blaze_ids::ContentId)> = scratch(a());
    let mut check = |field: &'static str, package: Package<'static>| {
        let digest = key(package);
        for (prior, held) in seen.iter() {
            assert_ne!(*held, digest, "same source for {prior} and {field}");
        }
        seen.push((field, digest));
    };
    check("baseline", base.clone());
    for (index, name) in crate::PackageMetaVars::NAMES.into_iter().enumerate() {
        let mut changed = base.clone();
        changed.meta = PackageMeta::new(core::array::from_fn(|i| t(if i == index { "changed" } else { "" })));
        check(name, changed);
    }

    let mut vary = |field: &'static str, edit: fn(&mut Package<'static>)| {
        let mut changed = base.clone();
        edit(&mut changed);
        check(field, changed);
    };
    vary("name", |p| p.name = t("other"));
    vary("syntax", |p| p.edition.syntax = Edition::Edition2024);
    vary("blaze", |p| p.edition = PackageEdition::BLAZE_DEFAULT);
    vary("next edition", |p| p.edition = PackageEdition { syntax: Edition::Edition2024, blaze: Some(edition::BlazeEdition::NEXT) });
    vary("lib", |p| p.lib = None);
    vary("lib.name", |p| crate::must_some(p.lib.as_mut(), "lib").crate_name = t("other"));
    vary("lib.root", |p| crate::must_some(p.lib.as_mut(), "lib").root = t("other.rs"));
    vary("lib.proc_macro", |p| crate::must_some(p.lib.as_mut(), "lib").proc_macro = true);
    vary("bins", |p| p.bins.clear());
    vary("bin.name", |p| p.bins[0].name = t("other"));
    vary("bin.root", |p| p.bins[0].root = t("other.rs"));
    vary("bin.required_features", |p| p.bins[0].required_features[0] = t("other"));
    vary("extras", |p| p.extras.values_mut().clear());
    vary("example", |p| p.extras[0].kind = ExtraKind::Example);
    vary("bench", |p| p.extras[0].kind = ExtraKind::Bench);
    vary("extra.name", |p| p.extras[0].name = t("other"));
    vary("extra.root", |p| p.extras[0].root = t("other.rs"));
    vary("extra.harness", |p| p.extras[0].harness = false);
    vary("extra.test", |p| p.extras[0].test = false);
    vary("extra.required_features", |p| p.extras[0].required_features[0] = t("other"));
    vary("build", |p| p.build = None);
    vary("build.root", |p| p.build = Some(t("other.rs")));
    vary("links", |p| p.links = None);
    vary("links.name", |p| p.links = Some(t("other")));
    vary("patched_from", |p| p.patched_from[0] = t("other"));
    vary("features", |p| p.features.values_mut().clear());
    vary("feature.name", |p| p.features[0].name = t("other"));
    vary("feature.values", |p| p.features[0].values.values_mut().clear());
    vary("feature", |p| p.features[0].values[0] = FeatureValue::Feature(t("util")));
    vary("feature.other", |p| p.features[0].values[0] = FeatureValue::Feature(t("other")));
    vary("dep", |p| p.features[0].values[0] = FeatureValue::Dep(t("util")));
    vary("dep.other", |p| p.features[0].values[0] = FeatureValue::Dep(t("other")));
    vary("weak", |p| p.features[0].values[0] = FeatureValue::parse("util/fast", a()));
    vary("dep_feature.dep", |p| p.features[0].values[0] = FeatureValue::parse("other?/fast", a()));
    vary("dep_feature.feature", |p| p.features[0].values[0] = FeatureValue::parse("util?/other", a()));
    vary("deps", |p| p.deps.clear());
    vary("dep.key", |p| p.deps[0].key = t("other"));
    vary("dep.package", |p| p.deps[0].package = t("other"));
    vary("dev", |p| p.deps[0].kind = DepKind::Dev);
    vary("build dep", |p| p.deps[0].kind = DepKind::Build);
    vary("platform", |p| p.deps[0].platform = None);
    vary("cfg", |p| p.deps[0].platform = Some(Platform::Cfg(t("windows"))));
    vary("triple", |p| p.deps[0].platform = Some(Platform::Triple(t("unix"))));
    vary("other triple", |p| p.deps[0].platform = Some(Platform::Triple(t("windows"))));
    vary("optional", |p| p.deps[0].optional = true);
    vary("default_features", |p| p.deps[0].default_features = false);
    vary("dep.features", |p| p.deps[0].features[0] = t("other"));
    vary("req", |p| p.deps[0].source = DepSource::Registry { req: Some(t("2")) });
    vary("no req", |p| p.deps[0].source = DepSource::Registry { req: None });
    vary("path", |p| p.deps[0].source = DepSource::Path);
    vary("outside", |p| p.deps[0].source = DepSource::OutsideAnchor { path: t("../a") });
    vary("other outside", |p| p.deps[0].source = DepSource::OutsideAnchor { path: t("../b") });
    vary("git", |p| p.deps[0].source = DepSource::Git { url: t("../a") });
    vary("other git", |p| p.deps[0].source = DepSource::Git { url: t("../b") });
    vary("artifact", |p| p.deps[0].artifact = None);
    vary("artifact.lib", |p| artifact(p).lib = false);
    vary("artifact.target", |p| artifact(p).target = None);
    vary("artifact.triple", |p| artifact(p).target = Some(t("other")));
    vary("artifact.bin_name", |p| artifact(p).kinds[0] = ArtifactKind::BinName(t("other")));
    vary("artifact.bin", |p| artifact(p).kinds[0] = ArtifactKind::Bin);
    vary("artifact.cdylib", |p| artifact(p).kinds[0] = ArtifactKind::Cdylib);
    vary("artifact.staticlib", |p| artifact(p).kinds[0] = ArtifactKind::Staticlib);
}
