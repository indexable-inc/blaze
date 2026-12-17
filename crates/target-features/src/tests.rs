use blaze_hash::{FixedState, HashMap, HashSet, MapOpts, SetOpts};
use blaze_own::{Alloc, BTreeSet, FixedVec, String, format_in};

use super::*;

/// The tests' root allocator (D102).
fn a() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

/// Every arch, in the order of the tables, then the one without a table.
const ARCH_LIST: [TargetArch; ARCHES + 1] = [
    TargetArch::Arm,
    TargetArch::AArch64,
    TargetArch::X86,
    TargetArch::Hexagon,
    TargetArch::PowerPC,
    TargetArch::Mips,
    TargetArch::Nvptx,
    TargetArch::RiscV,
    TargetArch::Wasm,
    TargetArch::Bpf,
    TargetArch::Xtensa,
    TargetArch::Csky,
    TargetArch::LoongArch,
    TargetArch::IbmZ,
    TargetArch::Sparc,
    TargetArch::M68k,
    TargetArch::Avr,
    TargetArch::Other,
];

/// rustc's `implied_target_features`' map of `arch`'s table: each name, what its (last) line
/// says it implies.
fn rustc_map(arch: TargetArch) -> HashMap<&'static str, &'static [&'static str], Alloc<'static>> {
    let mut map = HashMap::new(MapOpts { hasher: FixedState, alloc: a(), capacity: None });
    map.extend(arch.rustc_table());
    map
}

/// rustc's `implied_target_features` of each feature of `enabled`, added to it.
fn rustc_expand(
    map: &HashMap<&'static str, &'static [&'static str], Alloc<'static>>,
    enabled: &mut HashSet<&'static str, Alloc<'static>>,
) {
    // Each name enters the set once, so no walk needs more than COUNT slots.
    let mut queue: FixedVec<&'static str, COUNT> = FixedVec::new();
    assert!(queue.try_extend(enabled.iter().copied()).is_ok());
    while let Some(feature) = queue.pop() {
        if let Some(implications) = map.get(&feature) {
            for &implication in implications.iter() {
                if enabled.insert(implication) {
                    assert!(queue.push(implication).is_ok());
                }
            }
        }
    }
}

#[test]
fn archs_are_the_tables_in_order() {
    for (at, arch) in ARCH_LIST.iter().enumerate() {
        assert_eq!(arch.index(), at, "{arch:?}");
    }
    let cases = [
        ("arm", TargetArch::Arm),
        ("aarch64", TargetArch::AArch64),
        ("arm64ec", TargetArch::AArch64),
        ("x86", TargetArch::X86),
        ("x86_64", TargetArch::X86),
        ("hexagon", TargetArch::Hexagon),
        ("mips64r6", TargetArch::Mips),
        ("nvptx64", TargetArch::Nvptx),
        ("powerpc64", TargetArch::PowerPC),
        ("riscv32", TargetArch::RiscV),
        ("riscv64", TargetArch::RiscV),
        ("wasm32", TargetArch::Wasm),
        ("bpf", TargetArch::Bpf),
        ("csky", TargetArch::Csky),
        ("loongarch64", TargetArch::LoongArch),
        ("s390x", TargetArch::IbmZ),
        ("sparc64", TargetArch::Sparc),
        ("m68k", TargetArch::M68k),
        ("avr", TargetArch::Avr),
        ("xtensa", TargetArch::Xtensa),
        ("amdgpu", TargetArch::Other),
        ("msp430", TargetArch::Other),
        ("", TargetArch::Other),
    ];
    for (name, arch) in cases {
        assert_eq!(TargetArch::from_target_arch(name), arch, "{name}");
    }
    assert_eq!(TargetArch::Other.rustc_table().count(), 0);
}

#[test]
fn multiversion_rejects_mismatched_dispatch_tables_before_resolving_levels() {
    use crate::multiversion::{Plan, Refusal};

    let empty = TargetFeatureSet::EMPTY;
    for (triple, arch, level) in [
        ("wasm32-unknown-unknown", TargetArch::X86, "mvp"),
        ("x86_64-unknown-linux-gnu", TargetArch::Wasm, "relaxed-simd"),
        ("nvptx64-nvidia-cuda", TargetArch::X86, "avx2"),
        ("naga-unknown-unknown", TargetArch::Nvptx, "sm_90"),
        ("i686-unknown-linux-gnu", TargetArch::Wasm, "relaxed-simd"),
        ("thumbv7em-none-eabihf", TargetArch::X86, "avx2"),
        ("riscv64gc-unknown-linux-gnu", TargetArch::X86, "avx2"),
        ("riscv64gcv-unknown-linux-gnu", TargetArch::Wasm, "simd128"),
        ("riscv32imac_zicsr-unknown-none-elf", TargetArch::AArch64, "neon"),
        ("powerpc64le-unknown-linux-gnu", TargetArch::X86, "avx2"),
        ("wasm32", TargetArch::X86, "avx2"),
    ] {
        let result = Plan::new(triple, arch, &empty, &[level]);
        assert_eq!(result.unwrap_err(), Refusal::ArchMismatch { triple, arch });
    }
    let wasm = Plan::new("wasm32-unknown-unknown", TargetArch::Wasm, &empty, &["mvp"]);
    assert!(wasm.is_ok_and(|plan| plan.clones().is_empty()));
    let custom = Plan::new("custom-host", TargetArch::X86, &empty, &["avx2"]);
    assert!(custom.is_ok_and(|plan| plan.clones().len() == 1));
    let x86 = Plan::new("i686-unknown-linux-gnu", TargetArch::X86, &empty, &["avx2"]);
    assert!(x86.is_ok_and(|plan| plan.clones().len() == 1));
}

#[test]
fn nvptx_closure_keeps_architecture_specific_extensions_separate() {
    let set = TargetFeatureSet::of(&[TargetFeature::named("sm_100"), TargetFeature::named("ptx87")])
        .implied_in(TargetArch::Nvptx);
    for feature in ["sm_100", "sm_90", "sm_70", "ptx87", "ptx70"] {
        assert!(set.contains(TargetFeature::named(feature)), "{feature}");
    }
    assert!(!set.contains(TargetFeature::named("sm_90a")));
    assert_eq!(set.implied_in(TargetArch::Nvptx), set);
}

#[test]
fn names_are_every_table_name_once() {
    assert!(NAMES.windows(2).all(|it| matches!(it, [a, b] if a < b)), "sorted, once each");
    let mut tables = BTreeSet::new_in(a());
    for table in TARGET_FEATURE_IMPLICATIONS_RAW {
        for &(name, _, implied) in table.iter() {
            tables.insert(name);
            for &it in implied.iter() {
                tables.insert(it);
            }
        }
    }
    let mut names = BTreeSet::new_in(a());
    for &name in NAMES {
        names.insert(name);
    }
    assert_eq!(names, tables);
    assert_eq!(NAMES.len(), tables.len());
    assert_eq!(TargetFeature::COUNT, NAMES.len());
    assert!(WORDS * 64 >= COUNT && (WORDS - 1) * 64 < COUNT);
    assert!(TargetFeature::all().map(TargetFeature::name).eq(NAMES.iter().copied()));
}

#[test]
fn perfect_hash_finds_each_name_and_nothing_else() {
    for (at, &name) in NAMES.iter().enumerate() {
        let feature = TargetFeature::from_name(name).unwrap_or_else(|| panic!("{name}"));
        assert_eq!(feature.index(), at, "{name}");
        assert_eq!(feature.name(), name);
        assert_eq!(TargetFeature::named(name), feature);
    }
    let fixed = ["", " ", "avx 2", "AVX2", "sse4", "v8.10a", "crt-static", "64bit"];
    let check = |other: &str| {
        let linear = NAMES.iter().position(|it| *it == other);
        assert_eq!(TargetFeature::from_name(other).map(TargetFeature::index), linear, "{other:?}");
    };
    for other in fixed {
        check(other);
    }
    for name in NAMES {
        check(format_in!(a(), "{name}x").as_str());
        check(format_in!(a(), "+{name}").as_str());
        check(format_in!(a(), " {name}").as_str());
        let mut prefix = name.chars();
        assert!(prefix.next_back().is_some());
        check(prefix.as_str());
        let mut upper = String::from_str_in(name, a());
        upper.as_mut_str().make_ascii_uppercase();
        check(upper.as_str());
    }
}

#[test]
fn implications_are_rustcs_of_each_arch() {
    for arch in ARCH_LIST {
        let map = rustc_map(arch);
        for &name in NAMES {
            let mut old = HashSet::new(SetOpts { hasher: FixedState, alloc: a(), capacity: None });
            old.insert(name);
            rustc_expand(&map, &mut old);
            let mut old_sorted = BTreeSet::new_in(a());
            for it in old {
                old_sorted.insert(it);
            }
            let old = old_sorted;
            let feature = TargetFeature::named(name);
            let mut new = BTreeSet::new_in(a());
            for it in feature.implied_in(arch).names() {
                new.insert(it);
            }
            assert_eq!(new, old, "{name} on {arch:?}");
            assert!(feature.implied_in(arch).contains(feature));
        }
    }
    // Spot checks against rustc's tables.
    let avx512f = TargetFeature::AVX512F.implied_in(TargetArch::X86);
    for name in ["avx2", "avx", "sse4.2", "sse", "fma", "f16c"] {
        assert!(avx512f.contains(TargetFeature::named(name)), "{name}");
    }
    assert!(!avx512f.contains(TargetFeature::AVX512VL));
    let wasm = TargetFeature::RELAXED_SIMD.implied_in(TargetArch::Wasm);
    assert!(wasm.contains(TargetFeature::SIMD128));
    assert!(TargetFeature::named("e2").implied_in(TargetArch::Csky).names().eq(["e2"]));
    // A name of two tables implies what its target's table says, not both.
    let aes = TargetFeature::named("aes");
    assert!(aes.implied_in(TargetArch::X86).names().eq(["aes", "sse", "sse2"]));
    assert!(aes.implied_in(TargetArch::AArch64).names().eq(["aes", "neon"]));
    let arm = aes.implied_in(TargetArch::Arm);
    assert!(arm.contains(TargetFeature::named("vfp3")));
    assert!(!arm.contains(TargetFeature::named("sse2")));
    // A feature of another arch's table implies nothing.
    assert!(TargetFeature::AVX512F.implied_in(TargetArch::AArch64).names().eq(["avx512f"]));
    assert!(TargetFeature::AVX512F.implied_in(TargetArch::Other).names().eq(["avx512f"]));
}

#[test]
fn constants_name_their_features() {
    let named = [
        (TargetFeature::AVX512BF16, "avx512bf16"),
        (TargetFeature::AVX512F, "avx512f"),
        (TargetFeature::AVX512FP16, "avx512fp16"),
        (TargetFeature::AVX512VL, "avx512vl"),
        (TargetFeature::AVXNECONVERT, "avxneconvert"),
        (TargetFeature::AVXVNNI, "avxvnni"),
        (TargetFeature::F16C, "f16c"),
        (TargetFeature::FMA, "fma"),
        (TargetFeature::FMA4, "fma4"),
        (TargetFeature::FP16, "fp16"),
        (TargetFeature::OUTLINE_ATOMICS, "outline-atomics"),
        (TargetFeature::RELAXED_SIMD, "relaxed-simd"),
        (TargetFeature::SIMD128, "simd128"),
    ];
    for (feature, name) in named {
        assert_eq!(feature.name(), name);
        assert_eq!(TargetFeature::from_name(name), Some(feature));
    }
}

#[test]
fn spare_mask_bits_cannot_become_features() {
    assert_eq!(TargetFeature::from_bit(COUNT), None);
    assert_eq!(TargetFeature::from_bit(usize::MAX), None);
    for feature in TargetFeature::all() {
        assert_eq!(TargetFeature::from_bit(feature.index()), Some(feature));
    }
}

#[test]
fn sets_iterate_in_name_order() {
    let set =
        TargetFeatureSet::of(&[TargetFeature::FMA, TargetFeature::AVX512F, TargetFeature::F16C]);
    assert!(set.names().eq(["avx512f", "f16c", "fma"]));
    assert_eq!(format_in!(a(), "{set:?}").as_str(), r#"{"avx512f", "f16c", "fma"}"#);
    let Some(&name) = NAMES.last() else { panic!("empty feature table") };
    let last = TargetFeature::named(name);
    let all: TargetFeatureSet = TargetFeature::all().collect();
    assert!(all.iter().map(TargetFeature::index).eq(0..COUNT));
    assert!(all.contains(last) && all.is_superset(&set) && !set.is_superset(&all));
    assert!(TargetFeatureSet::EMPTY.is_empty() && !set.is_empty());
    let mut grown = TargetFeatureSet::EMPTY;
    grown.insert(last);
    assert_eq!(grown, TargetFeatureSet::EMPTY.with(last));
    assert!(grown.iter().eq([last]));
}
