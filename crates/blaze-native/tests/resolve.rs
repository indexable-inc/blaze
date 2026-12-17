//! W2: member selection, name resolution and the library table (NATIVE.md 3.3, 3.5). Objects are
//! built in the test (`support/w2_obj.rs`), no external tool. Without the piece this file does not
//! compile: "unresolved import `blaze_native::resolve`".
//!
//! Each expectation states the rule it follows:
//! - ld(1) on macOS: "A static library (aka static archive) is a collection of .o files with a
//!   table of contents that lists the global symbols in the .o files. ld will only pull .o files
//!   out of a static library if needed to resolve some symbol reference. Unlike traditional
//!   linkers, ld will continually search a static library while linking."
//! - The Rust Reference (items/external-blocks.html): "+whole-archive means that the static
//!   library is linked as a whole archive without throwing any object files away."
//! - <mach-o/nlist.h>: "The N_WEAK_REF bit of the n_desc field indicates to the dynamic linker that
//!   the undefined symbol is allowed to be missing and is to have the address of zero when missing."

#[path = "support/obj.rs"]
pub mod obj;
#[path = "support/w2_obj.rs"]
mod w2_obj;

use blaze_hash::FixedState;
use blaze_native::Platform;
use blaze_native::libraries::{Library, LibraryError, LibraryKind, Source, source};
use blaze_native::resolve::{Input, InputKind, Origin, Plan, Resolution, ResolveError, Wanted, plan};
use blaze_own::{Alloc, DropWith, LinearGuard};
use w2_obj::{Sym, archive, macho};

const MAC: Platform = Platform::MacosArm64;

fn origin(package: &'static str) -> Origin<'static> {
    Origin { package, file: "lib.a" }
}

fn run<'a>(inputs: &[Input<'a>], roots: &'a [&'a [u8]], rust: &'a [&'a [u8]]) -> Result<LinearGuard<Plan<'a>, impl FnOnce(Plan<'a>)>, ResolveError<'a>> {
    let plan = plan(MAC, inputs, Wanted { roots, rust, libraries: &[] }, FixedState, Alloc::global())?;
    Ok(LinearGuard::new(plan, |plan| plan.drop_with(Alloc::global())))
}

fn pulled(plan: &Plan<'_>) -> Vec<(u32, u32)> {
    plan.objects.iter().map(|p| (p.input, p.member)).collect()
}

fn resolution_of(plan: &Plan<'_>, name: &[u8]) -> Option<Resolution> {
    plan.names.iter().find(|(n, _)| *n == name).map(|(_, r)| *r)
}

/// ld(1): only members "needed to resolve some symbol reference" are pulled, and the search goes
/// on through what a pulled member references. Root `_a` pulls m0 (defines `_a`, references `_b`),
/// which pulls m1 (defines `_b`); m2 (defines `_c`) is never needed. Prints `pulled [(0, 0), (0, 1)]`.
#[test]
fn pulls_only_what_roots_need() {
    let m0 = macho(&[Sym::Def("_a"), Sym::Undef("_b")]);
    let m1 = macho(&[Sym::Def("_b")]);
    let m2 = macho(&[Sym::Def("_c")]);
    let lib = archive(&[("m0.o", &m0), ("m1.o", &m1), ("m2.o", &m2)]);
    let inputs = [Input { from: origin("x@1.0.0"), bytes: &lib, kind: InputKind::Archive { whole: false } }];
    let roots: [&[u8]; 1] = [b"_a"];
    let plan = run(&inputs, &roots, &[]).expect("resolves");
    println!("pulled {:?}", pulled(&plan));
    assert_eq!(pulled(&plan), vec![(0, 0), (0, 1)]);
    assert_eq!(resolution_of(&plan, b"_b"), Some(Resolution::Defined { object: 1, symbol: 0 }));
    assert_eq!(resolution_of(&plan, b"_c"), None);
}

/// The c-kzg -> blst shape: a member of the first archive references a name only the second
/// archive defines; ld64 "will continually search", so the second archive's member is pulled,
/// and its unreferenced sibling is not. Prints `pulled [(0, 0), (1, 0)]`.
#[test]
fn cross_archive_pull() {
    let kzg = macho(&[Sym::Def("_blob_to_kzg_commitment"), Sym::Undef("_blst_p1_add")]);
    let add = macho(&[Sym::Def("_blst_p1_add")]);
    let unused = macho(&[Sym::Def("_blst_unused")]);
    let ckzg = archive(&[("ckzg.o", &kzg)]);
    let blst = archive(&[("add.o", &add), ("unused.o", &unused)]);
    let inputs = [
        Input { from: origin("c-kzg@2.1.0"), bytes: &ckzg, kind: InputKind::Archive { whole: false } },
        Input { from: origin("blst@0.3.15"), bytes: &blst, kind: InputKind::Archive { whole: false } },
    ];
    let roots: [&[u8]; 1] = [b"_blob_to_kzg_commitment"];
    let plan = run(&inputs, &roots, &[]).expect("resolves");
    println!("pulled {:?}", pulled(&plan));
    assert_eq!(pulled(&plan), vec![(0, 0), (1, 0)]);
    assert!(plan.imports.is_empty());
}

#[test]
fn lazy_weak_winner_follows_pull_order_and_commons_merge_independent_maxima() {
    let first = macho(&[Sym::WeakDef("_w"), Sym::Common("_c", 32, 2)]);
    let second = macho(&[Sym::WeakDef("_w"), Sym::Common("_c", 8, 4), Sym::Def("_other")]);
    let one = archive(&[("one.o", &first)]);
    let two = archive(&[("two.o", &second)]);
    let inputs = [
        Input { from: origin("one"), bytes: &one, kind: InputKind::Archive { whole: false } },
        Input { from: origin("two"), bytes: &two, kind: InputKind::Archive { whole: false } },
    ];
    let roots: [&[u8]; 2] = [b"_w", b"_other"];
    let both = run(&inputs, &roots, &[]).expect("pull both members");
    assert_eq!(both.objects.len(), 2);
    assert_eq!(both.objects.first().map(|p| p.input), Some(0));
    assert_eq!(resolution_of(&both, b"_w"), Some(Resolution::Defined { object: 0, symbol: 0 }));
    assert_eq!(resolution_of(&both, b"_c"), Some(Resolution::Common { object: 0, symbol: 1, size: 32, align_log2: 4 }));

    let reversed: [&[u8]; 2] = [b"_other", b"_w"];
    let only_second = run(&inputs, &reversed, &[]).expect("weak definition already available");
    assert_eq!(only_second.objects.len(), 1);
    assert_eq!(only_second.objects.first().map(|p| p.input), Some(1));
}

/// Two strong definitions of one name in pulled members are an error (lld and ld64: "duplicate
/// symbol"). `_f` is pulled from the first archive; `_g` pulls the second archive's member, which
/// also defines `_f` strongly. Prints `Duplicate { name: [95, 102], .. }`.
#[test]
fn duplicate_strong_refused() {
    let first = macho(&[Sym::Def("_f")]);
    let second = macho(&[Sym::Def("_f"), Sym::Def("_g")]);
    let one = archive(&[("one.o", &first)]);
    let two = archive(&[("two.o", &second)]);
    let inputs = [
        Input { from: origin("one@1.0.0"), bytes: &one, kind: InputKind::Archive { whole: false } },
        Input { from: origin("two@1.0.0"), bytes: &two, kind: InputKind::Archive { whole: false } },
    ];
    let roots: [&[u8]; 2] = [b"_f", b"_g"];
    let err = run(&inputs, &roots, &[]).err().expect("refused");
    println!("{err:?}");
    assert_eq!(err, ResolveError::Duplicate { name: b"_f", first: origin("one@1.0.0"), second: origin("two@1.0.0") });
}

/// The secp256k1 shape (NATIVE.md 3.4): C calls back into a Rust export. The reference resolves to
/// a word, not an import, and no member is searched for it. Prints `words [[95, 99, 98]]`.
#[test]
fn rust_word_for_c_callback() {
    let ctx = macho(&[Sym::Def("_secp256k1_context_create"), Sym::Undef("_cb")]);
    let lib = archive(&[("ctx.o", &ctx)]);
    let inputs = [Input { from: origin("secp256k1-sys@0.10.1"), bytes: &lib, kind: InputKind::Archive { whole: false } }];
    let roots: [&[u8]; 1] = [b"_secp256k1_context_create"];
    let rust: [&[u8]; 1] = [b"_cb"];
    let plan = run(&inputs, &roots, &rust).expect("resolves");
    println!("words {:?}", plan.words.iter().collect::<Vec<_>>());
    assert_eq!(&plan.words[..], &[b"_cb" as &[u8]][..]);
    assert_eq!(resolution_of(&plan, b"_cb"), Some(Resolution::Rust { word: 0 }));
    assert!(plan.imports.is_empty());
}

/// aws-lc's bcm.o shape: a member references `___dso_handle`, which no member defines. The
/// linker defines it (synthetic.rs), so it is the image's own name, not an import a library
/// must supply. Twin: a member that does define it wins, as a definition does in lld (a
/// synthetic symbol is added only where the name is still undefined).
#[test]
fn dso_handle_is_the_linkers_not_an_import() {
    let bcm = macho(&[Sym::Def("_aws_lc_init"), Sym::Undef("___dso_handle")]);
    let lib = archive(&[("bcm.o", &bcm)]);
    let inputs = [Input { from: origin("aws-lc-sys@0.47.0"), bytes: &lib, kind: InputKind::Archive { whole: false } }];
    let roots: [&[u8]; 1] = [b"_aws_lc_init"];
    let plan = run(&inputs, &roots, &[]).expect("resolves");
    assert_eq!(resolution_of(&plan, b"___dso_handle"), Some(Resolution::Linker));
    assert!(plan.imports.is_empty(), "imports {:?}", plan.imports);

    let own = macho(&[Sym::Def("_aws_lc_init"), Sym::Def("___dso_handle")]);
    let lib = archive(&[("own.o", &own)]);
    let inputs = [Input { from: origin("aws-lc-sys@0.47.0"), bytes: &lib, kind: InputKind::Archive { whole: false } }];
    let plan = run(&inputs, &roots, &[]).expect("resolves");
    assert!(matches!(resolution_of(&plan, b"___dso_handle"), Some(Resolution::Defined { object: 0, .. })));
}

/// <mach-o/nlist.h>: a `N_WEAK_REF` undefined symbol "is allowed to be missing": when nothing
/// defines it, it is an import of the image, weak (every reference to it is weak); a strong
/// reference nothing defines is a strong import. Prints `imports [[95, 119], [95, 122]]`.
#[test]
fn weak_undefined_is_weak_import() {
    let m = macho(&[Sym::Def("_x"), Sym::WeakUndef("_w"), Sym::Undef("_z")]);
    let lib = archive(&[("m.o", &m)]);
    let inputs = [Input { from: origin("x@1.0.0"), bytes: &lib, kind: InputKind::Archive { whole: false } }];
    let roots: [&[u8]; 1] = [b"_x"];
    let plan = run(&inputs, &roots, &[]).expect("resolves");
    println!("imports {:?}", plan.imports.iter().collect::<Vec<_>>());
    assert_eq!(&plan.imports[..], &[b"_w" as &[u8], b"_z"][..]);
    assert_eq!(resolution_of(&plan, b"_w"), Some(Resolution::Import { index: 0, weak: true }));
    assert_eq!(resolution_of(&plan, b"_z"), Some(Resolution::Import { index: 1, weak: false }));
}

/// The Rust Reference: "+whole-archive means that the static library is linked as a whole archive
/// without throwing any object files away": with no root at all, every member is pulled, in member
/// order. Prints `pulled [(0, 0), (0, 1), (0, 2)]`.
#[test]
fn whole_archive_pulls_all() {
    let m0 = macho(&[Sym::Def("_a"), Sym::WeakDef("_b")]);
    let m1 = macho(&[Sym::Def("_b")]);
    let m2 = macho(&[Sym::Common("_c", 16, 3)]);
    let lib = archive(&[("m0.o", &m0), ("m1.o", &m1), ("m2.o", &m2)]);
    let inputs = [Input { from: origin("x@1.0.0"), bytes: &lib, kind: InputKind::Archive { whole: true } }];
    let plan = run(&inputs, &[], &[]).expect("resolves");
    println!("pulled {:?}", pulled(&plan));
    assert_eq!(pulled(&plan), vec![(0, 0), (0, 1), (0, 2)]);
    assert_eq!(resolution_of(&plan, b"_b"), Some(Resolution::Defined { object: 1, symbol: 0 }));
    assert_eq!(resolution_of(&plan, b"_c"), Some(Resolution::Common { object: 2, symbol: 0, size: 16, align_log2: 3 }));
}

/// NATIVE.md 3.5, and ld64's search of the SDK for `-l<N>` (`usr/lib/lib<N>.tbd`) and
/// `-framework <N>` (`System/Library/Frameworks/<N>.framework/<N>.tbd`): on macOS a library is
/// named by its stub, and its install name is the stub's, READ (Foundation's `Versions/C`, never
/// a `Versions/A` built from the name); a name that cannot be one file's is refused. On Linux,
/// glibc's table: `c` is `libc.so.6`, `stdc++` waits on the owner, a framework is refused.
/// TWIN (the proof is the platform's): a Linux plan refuses a library resolved for macOS.
///
/// Prints `install names ok`.
#[test]
fn install_names() {
    const LINUX: Platform = Platform::LinuxArm64;
    let foundation = Library { kind: LibraryKind::Framework, name: "Foundation" };
    let Ok(Source::Stub(at)) = source(MAC, foundation) else { panic!("a framework is named by its stub") };
    assert_eq!(format!("{at}"), "System/Library/Frameworks/Foundation.framework/Foundation.tbd");
    let stub: &[u8] = b"--- !tapi-tbd\ntbd-version: 4\ntargets: [ arm64e-macos ]\n\
        install-name: '/System/Library/Frameworks/Foundation.framework/Versions/C/Foundation'\n...\n";
    let linked = at.linked(stub).expect("the stub reads");
    assert_eq!(linked.install(), "/System/Library/Frameworks/Foundation.framework/Versions/C/Foundation");
    assert_eq!((linked.library(), linked.platform()), (foundation, MAC));
    match source(MAC, Library { kind: LibraryKind::Dylib, name: "c++" }) {
        Ok(Source::Stub(at)) => assert_eq!(format!("{at}"), "usr/lib/libc++.tbd"),
        other @ (Ok(Source::Linked(_)) | Err(_)) => panic!("`c++` is named by its stub: {other:?}"),
    }
    let bad = Library { kind: LibraryKind::Framework, name: "../x" };
    assert_eq!(source(MAC, bad), Err(LibraryError::Name { kind: LibraryKind::Framework, name: "../x" }));

    match source(LINUX, Library { kind: LibraryKind::Dylib, name: "c" }) {
        Ok(Source::Linked(c)) => assert_eq!(c.install(), "libc.so.6"),
        other @ (Ok(Source::Stub(_)) | Err(_)) => panic!("`c` is glibc's: {other:?}"),
    }
    assert!(matches!(source(LINUX, Library { kind: LibraryKind::Dylib, name: "stdc++" }), Err(LibraryError::Undecided { .. })));
    assert_eq!(source(LINUX, foundation), Err(LibraryError::FrameworkOffMac { name: "Foundation" }));

    let libraries = [linked];
    let refused = plan(LINUX, &[], Wanted { roots: &[], rust: &[], libraries: &libraries }, FixedState, blaze_own::testing::heap().alloc()).err();
    assert_eq!(refused, Some(ResolveError::Library { name: "Foundation", resolved_for: MAC }));
    println!("install names ok");
}

#[test]
fn linux_nonshared_stubs_synthesized_only_when_needed_and_overridable() {
    use blaze_native::image::Region;
    use blaze_native::layout::{Layout, lay};
    use blaze_native::synthetic::NonsharedStub;
    use obj::{ElfSection, ElfSymbol, elf, elf_symtab};

    const LINUX: Platform = Platform::LinuxArm64;
    let alloc = blaze_own::testing::heap().alloc();
    let Ok(Source::Linked(libc_so)) = source(LINUX, Library { kind: LibraryKind::Dylib, name: "c" }) else {
        panic!("c resolves on Linux");
    };
    let Ok(Source::Linked(libm_so)) = source(LINUX, Library { kind: LibraryKind::Dylib, name: "m" }) else {
        panic!("m resolves on Linux");
    };

    // Helper: minimal ELF64 AArch64 ET_REL defining `entry_fn` and referencing `ref_name` with `bind`.
    let make_elf_obj = |entry_fn: &[u8], ref_name: &[u8], bind: u8| {
        let code = [0xc0u8, 0x03, 0x5f, 0xd6]; // ret
        let (symtab, strtab) = elf_symtab(&[
            ElfSymbol { name: entry_fn, info: (1 << 4) | 2, other: 0, shndx: 1, value: 0, size: 4 },
            ElfSymbol { name: ref_name, info: (bind << 4) | 0, other: 0, shndx: 0, value: 0, size: 0 },
        ]);
        elf(&[
            ElfSection { name: b".text", kind: 1, flags: 0x6, align: 4, bytes: &code, link: 0, info: 0, entsize: 0 },
            ElfSection { name: b".symtab", kind: 2, flags: 0, align: 8, bytes: &symtab, link: 3, info: 1, entsize: 24 },
            ElfSection { name: b".strtab", kind: 3, flags: 0, align: 1, bytes: &strtab, link: 0, info: 0, entsize: 0 },
        ])
    };

    // 1. Pure-Rust image (no objects, only libc.so.6, no nonshared roots) AND native image with
    //    extra DT_NEEDED (`libm.so.6`) but no nonshared references: neither synthesizes stubs.
    for libs in [&[libc_so][..], &[libc_so, libm_so][..]] {
        let p = plan(LINUX, &[], Wanted { roots: &[b"puts"], rust: &[], libraries: libs }, FixedState, alloc)
            .expect("plan without nonshared refs");
        let p = LinearGuard::new(p, |value| value.drop_with(alloc));
        assert!(p.names.is_empty());
        assert!(p.imports.is_empty());
        let img = lay(&p, &[], Layout::LINUX_ARM64, alloc).expect("lay without nonshared refs");
        let img = LinearGuard::new(img, |value| value.drop_with(alloc));
        assert_eq!(img.region(Region::Text).expect("Text").len, 0);
    }

    // 2. Weak undefined reference (STB_WEAK = 2) in a pulled ELF object MUST NOT synthesize a
    //    stub — it stays a weak Import so optional probes like `if (pthread_atfork != NULL)` stay NULL.
    let weak_obj = make_elf_obj(b"probe_atfork", b"pthread_atfork", 2);
    let weak_inputs = [Input { from: origin("probe@1.0.0"), bytes: &weak_obj, kind: InputKind::Object }];
    let weak_libs = [libc_so];
    let weak_plan = plan(LINUX, &weak_inputs, Wanted { roots: &[b"probe_atfork"], rust: &[], libraries: &weak_libs }, FixedState, alloc)
        .expect("weak probe plan");
    let weak_plan = LinearGuard::new(weak_plan, |value| value.drop_with(alloc));
    assert!(
        matches!(resolution_of(&weak_plan, b"pthread_atfork"), Some(Resolution::Import { weak: true, .. })),
        "weak undefined nonshared reference must stay a weak import, not synthesize a stub: {:?}",
        resolution_of(&weak_plan, b"pthread_atfork")
    );

    // 3. Strong undefined reference (STB_GLOBAL = 1) in a pulled ELF object synthesizes the stub.
    let strong_obj = make_elf_obj(b"call_atfork", b"pthread_atfork", 1);
    let strong_inputs = [Input { from: origin("caller@1.0.0"), bytes: &strong_obj, kind: InputKind::Object }];
    let strong_plan = plan(LINUX, &strong_inputs, Wanted { roots: &[b"call_atfork"], rust: &[], libraries: &weak_libs }, FixedState, alloc)
        .expect("strong caller plan");
    let strong_plan = LinearGuard::new(strong_plan, |value| value.drop_with(alloc));
    assert!(
        matches!(
            resolution_of(&strong_plan, b"pthread_atfork"),
            Some(Resolution::Nonshared { stub: NonsharedStub::PthreadAtfork, .. })
        ),
        "strong undefined nonshared reference must synthesize PthreadAtfork stub"
    );

    // 4. Explicit runtime roots (e.g. Rust `extern "C"` declarations) synthesize all requested
    //    stubs with strong backing imports in `libc.so.6`.
    let native_libs = [libc_so, libm_so];
    let all_roots: [&[u8]; 5] = [b"pthread_atfork", b"__pthread_atfork", b"atexit", b"at_quick_exit", b"__stack_chk_fail_local"];
    let native_plan = plan(LINUX, &[], Wanted { roots: &all_roots, rust: &[], libraries: &native_libs }, FixedState, alloc)
        .expect("native linux plan");
    let native_plan = LinearGuard::new(native_plan, |value| value.drop_with(alloc));
    for (name, want) in [
        (&b"pthread_atfork"[..], NonsharedStub::PthreadAtfork),
        (&b"__pthread_atfork"[..], NonsharedStub::PthreadAtfork),
        (&b"atexit"[..], NonsharedStub::Atexit),
        (&b"at_quick_exit"[..], NonsharedStub::AtQuickExit),
        (&b"__stack_chk_fail_local"[..], NonsharedStub::StackChkFailLocal),
    ] {
        assert!(
            matches!(resolution_of(&native_plan, name), Some(Resolution::Nonshared { stub, .. }) if stub == want),
            "expected {want:?} for {:?}",
            core::str::from_utf8(name)
        );
    }
    let img = lay(&native_plan, &[], Layout::LINUX_ARM64, alloc).expect("native linux lay");
    let img = LinearGuard::new(img, |value| value.drop_with(alloc));
    assert_eq!(img.region(Region::Text).expect("Text").len, 20 + 24 + 20 + 12);
    for backing in [b"__register_atfork".as_slice(), b"__cxa_atexit", b"__cxa_at_quick_exit", b"__stack_chk_fail"] {
        assert!(
            img.imports.iter().any(|imp| imp.name == backing && !imp.weak),
            "missing strong backing import {:?}",
            core::str::from_utf8(backing)
        );
    }
    for name in [
        b"pthread_atfork".as_slice(),
        b"__pthread_atfork",
        b"atexit",
        b"at_quick_exit",
        b"__stack_chk_fail_local",
    ] {
        assert!(
            img.exports.iter().any(|&(n, _)| n == name),
            "missing exported stub {:?}",
            core::str::from_utf8(name)
        );
    }
    // `pthread_atfork` and `__pthread_atfork` share the exact same stub address.
    let atfork_at = img.exports.iter().find(|&&(n, _)| n == b"pthread_atfork").expect("pthread_atfork").1;
    let alias_at = img.exports.iter().find(|&&(n, _)| n == b"__pthread_atfork").expect("__pthread_atfork").1;
    assert_eq!(atfork_at, alias_at);

    // 5. Interposition: if a Rust export claims `pthread_atfork` and no alias triggers the stub,
    //    no synthetic stub is emitted; if only one alias (`__pthread_atfork`) is claimed by Rust
    //    while `pthread_atfork` is requested, the stub is emitted only for `pthread_atfork`.
    let rust_interpose = plan(
        LINUX,
        &[],
        Wanted { roots: &[b"pthread_atfork", b"atexit"], rust: &[b"pthread_atfork"], libraries: &native_libs },
        FixedState,
        alloc,
    )
    .expect("interposed plan");
    let rust_interpose = LinearGuard::new(rust_interpose, |value| value.drop_with(alloc));
    assert_eq!(resolution_of(&rust_interpose, b"pthread_atfork"), None);
    assert_eq!(resolution_of(&rust_interpose, b"__pthread_atfork"), None);
    assert!(matches!(
        resolution_of(&rust_interpose, b"atexit"),
        Some(Resolution::Nonshared { stub: NonsharedStub::Atexit })
    ));

    let partial_rust_override = plan(
        LINUX,
        &[],
        Wanted { roots: &[b"pthread_atfork"], rust: &[b"__pthread_atfork"], libraries: &native_libs },
        FixedState,
        alloc,
    )
    .expect("partial rust alias override plan");
    let partial_rust_override = LinearGuard::new(partial_rust_override, |value| value.drop_with(alloc));
    assert_eq!(resolution_of(&partial_rust_override, b"pthread_atfork"), Some(Resolution::Nonshared { stub: NonsharedStub::PthreadAtfork }));
    assert_eq!(resolution_of(&partial_rust_override, b"__pthread_atfork"), Some(Resolution::Rust { word: 0 }));
    let partial_img = lay(&partial_rust_override, &[], Layout::LINUX_ARM64, alloc).expect("partial alias lay");
    let partial_img = LinearGuard::new(partial_img, |value| value.drop_with(alloc));
    assert!(partial_img.exports.iter().any(|&(n, _)| n == b"pthread_atfork"));
    assert!(
        !partial_img.exports.iter().any(|&(n, _)| n == b"__pthread_atfork"),
        "Rust-overridden alias `__pthread_atfork` must not be exported as a stub"
    );

    // 5b. Alias completeness: requesting only `pthread_atfork` exports both `pthread_atfork` and
    //     `__pthread_atfork` at the same stub address, mirroring `libc_nonshared.a(pthread_atfork.oS)`.
    let single_alias = plan(
        LINUX,
        &[],
        Wanted { roots: &[b"pthread_atfork"], rust: &[], libraries: &weak_libs },
        FixedState,
        alloc,
    )
    .expect("single alias plan");
    let single_alias = LinearGuard::new(single_alias, |value| value.drop_with(alloc));
    assert_eq!(resolution_of(&single_alias, b"pthread_atfork"), Some(Resolution::Nonshared { stub: NonsharedStub::PthreadAtfork }));
    assert_eq!(resolution_of(&single_alias, b"__pthread_atfork"), Some(Resolution::Nonshared { stub: NonsharedStub::PthreadAtfork }));
    let single_img = lay(&single_alias, &[], Layout::LINUX_ARM64, alloc).expect("single alias lay");
    let single_img = LinearGuard::new(single_img, |value| value.drop_with(alloc));
    let single_atfork = single_img.exports.iter().find(|&&(n, _)| n == b"pthread_atfork").expect("pthread_atfork").1;
    let single_dunder = single_img.exports.iter().find(|&&(n, _)| n == b"__pthread_atfork").expect("__pthread_atfork").1;
    assert_eq!(single_atfork, single_dunder);

    // 6. Backing precedence: if a Rust `#[no_mangle]` export provides `__cxa_atexit`, the
    //    synthesized `atexit` stub routes through `Plan::words` instead of forcing a dynamic import.
    let rust_backing = plan(
        LINUX,
        &[],
        Wanted { roots: &[b"atexit"], rust: &[b"__cxa_atexit"], libraries: &weak_libs },
        FixedState,
        alloc,
    )
    .expect("rust-backed atexit plan");
    let rust_backing = LinearGuard::new(rust_backing, |value| value.drop_with(alloc));
    assert_eq!(rust_backing.words.as_slice(), &[b"__cxa_atexit".as_slice()]);
    assert!(
        rust_backing.imports.is_empty(),
        "backing Rust export must not force a dynamic import: {:?}",
        rust_backing.imports.as_slice()
    );
    assert_eq!(resolution_of(&rust_backing, b"__cxa_atexit"), Some(Resolution::Rust { word: 0 }));
    assert_eq!(resolution_of(&rust_backing, b"atexit"), Some(Resolution::Nonshared { stub: NonsharedStub::Atexit }));
    let rust_backed_img = lay(&rust_backing, &[], Layout::LINUX_ARM64, alloc).expect("rust-backed atexit lay");
    let rust_backed_img = LinearGuard::new(rust_backed_img, |value| value.drop_with(alloc));
    assert_eq!(rust_backed_img.words.as_slice(), &[b"__cxa_atexit".as_slice()]);
    assert!(rust_backed_img.imports.is_empty());
    assert!(rust_backed_img.exports.iter().any(|&(n, _)| n == b"atexit"));

    // 7. Backing precedence: if a pulled C object defines `__cxa_atexit`, `atexit` routes to
    //    the C definition with no dynamic import.
    let c_backing_obj = make_elf_obj(b"__cxa_atexit", b"puts", 1);
    let ar_bytes = archive(&[("custom_atexit.o", &c_backing_obj)]);
    let c_backing_inputs = [Input { from: origin("custom@1.0.0"), bytes: &ar_bytes, kind: InputKind::Archive { whole: false } }];
    let c_backing = plan(
        LINUX,
        &c_backing_inputs,
        Wanted { roots: &[b"atexit"], rust: &[], libraries: &weak_libs },
        FixedState,
        alloc,
    )
    .expect("c-backed atexit plan");
    let c_backing = LinearGuard::new(c_backing, |value| value.drop_with(alloc));
    assert!(
        matches!(resolution_of(&c_backing, b"__cxa_atexit"), Some(Resolution::Defined { .. })),
        "archive member defining `__cxa_atexit` must be pulled for `atexit` stub: {:?}",
        resolution_of(&c_backing, b"__cxa_atexit")
    );
    assert!(
        !c_backing.imports.iter().any(|&n| n == b"__cxa_atexit"),
        "pulled C `__cxa_atexit` must not be imported dynamically"
    );
    let c_backed_img = lay(&c_backing, &c_backing_inputs, Layout::LINUX_ARM64, alloc).expect("c-backed atexit lay");
    let c_backed_img = LinearGuard::new(c_backed_img, |value| value.drop_with(alloc));
    assert!(c_backed_img.exports.iter().any(|&(n, _)| n == b"atexit"));
}

/// End-to-end ELF `elf::read` -> `resolve::plan` -> `layout::lay` for custom `linkme_ITEMS`
/// sections across two ELF objects plus an empty 0-element `linkme_EMPTY` slice:
/// `__start_linkme_ITEMS` / `__stop_linkme_ITEMS` resolve as `Resolution::Linker` (not imports),
/// bracket the contiguous 16-byte merged section across both objects, and `__start_linkme_EMPTY`
/// == `__stop_linkme_EMPTY`.
#[test]
fn elf_custom_link_section_end_to_end_resolve_and_lay() {
    use blaze_native::layout::{Layout, lay};
    use obj::{ElfSection, ElfSymbol, elf, elf_rela, elf_symtab};

    const LINUX: Platform = Platform::LinuxArm64;
    let alloc = blaze_own::testing::heap().alloc();

    // Object 0: `.data` holding `[__start_linkme_ITEMS, __stop_linkme_ITEMS, __start_linkme_EMPTY, __stop_linkme_EMPTY]`
    // plus custom `linkme_ITEMS` entry 1 (`0xAAAA_AAAA_AAAA_AAAA`).
    let (sym0, str0) = elf_symtab(&[
        ElfSymbol { name: b"slice_bounds", info: (1 << 4) | 1, other: 0, shndx: 1, value: 0, size: 32 },
        ElfSymbol { name: b"__start_linkme_ITEMS", info: (1 << 4) | 0, other: 0, shndx: 0, value: 0, size: 0 },
        ElfSymbol { name: b"__stop_linkme_ITEMS", info: (1 << 4) | 0, other: 0, shndx: 0, value: 0, size: 0 },
        ElfSymbol { name: b"__start_linkme_EMPTY", info: (1 << 4) | 0, other: 0, shndx: 0, value: 0, size: 0 },
        ElfSymbol { name: b"__stop_linkme_EMPTY", info: (1 << 4) | 0, other: 0, shndx: 0, value: 0, size: 0 },
    ]);
    // R_AARCH64_ABS64 = 257
    let rela_data0 = elf_rela(&[(0, 2, 257, 0), (8, 3, 257, 0), (16, 4, 257, 0), (24, 5, 257, 0)]);
    let entry0 = 0xAAAA_AAAA_AAAA_AAAAu64.to_le_bytes();
    let obj0 = elf(&[
        ElfSection { name: b".data", kind: 1, flags: 0x3, align: 8, bytes: &[0u8; 32], link: 0, info: 0, entsize: 0 },
        ElfSection { name: b".rela.data", kind: 4, flags: 0x40, align: 8, bytes: &rela_data0, link: 4, info: 1, entsize: 24 },
        ElfSection { name: b"linkme_ITEMS", kind: 1, flags: 0x3, align: 8, bytes: &entry0, link: 0, info: 0, entsize: 0 },
        ElfSection { name: b".symtab", kind: 2, flags: 0, align: 8, bytes: &sym0, link: 5, info: 1, entsize: 24 },
        ElfSection { name: b".strtab", kind: 3, flags: 0, align: 1, bytes: &str0, link: 0, info: 0, entsize: 0 },
    ]);

    // Object 1: unrelated `.data` + custom `linkme_ITEMS` entry 2 (`0xBBBB_BBBB_BBBB_BBBB`).
    let (sym1, str1) = elf_symtab(&[
        ElfSymbol { name: b"other_data", info: (1 << 4) | 1, other: 0, shndx: 1, value: 0, size: 16 },
    ]);
    let entry1 = 0xBBBB_BBBB_BBBB_BBBBu64.to_le_bytes();
    let obj1 = elf(&[
        ElfSection { name: b".data", kind: 1, flags: 0x3, align: 8, bytes: &[0x55u8; 16], link: 0, info: 0, entsize: 0 },
        ElfSection { name: b"linkme_ITEMS", kind: 1, flags: 0x3, align: 8, bytes: &entry1, link: 0, info: 0, entsize: 0 },
        ElfSection { name: b".symtab", kind: 2, flags: 0, align: 8, bytes: &sym1, link: 4, info: 1, entsize: 24 },
        ElfSection { name: b".strtab", kind: 3, flags: 0, align: 1, bytes: &str1, link: 0, info: 0, entsize: 0 },
    ]);

    let inputs = [
        Input { from: origin("a@1.0.0"), bytes: &obj0, kind: InputKind::Object },
        Input { from: origin("b@1.0.0"), bytes: &obj1, kind: InputKind::Object },
    ];
    let p = plan(LINUX, &inputs, Wanted { roots: &[b"slice_bounds"], rust: &[], libraries: &[] }, FixedState, alloc)
        .expect("ELF plan with __start_/__stop_ resolves");
    let p = LinearGuard::new(p, |value| value.drop_with(alloc));
    assert!(p.imports.is_empty(), "section boundary symbols must not become external imports: {:?}", p.imports);
    for name in [b"__start_linkme_ITEMS".as_slice(), b"__stop_linkme_ITEMS", b"__start_linkme_EMPTY", b"__stop_linkme_EMPTY"] {
        assert_eq!(resolution_of(&p, name), Some(Resolution::Linker));
    }
    let img = lay(&p, &inputs, Layout::LINUX_ARM64, alloc).expect("ELF lay with custom sections succeeds");
    let img = LinearGuard::new(img, |value| value.drop_with(alloc));
    let read64 = |addr: u64| {
        let i = (addr - img.file_start) as usize;
        u64::from_le_bytes(img.bytes[i..i + 8].try_into().expect("8 bytes"))
    };
    let bounds_at = img.exports.iter().find(|&&(n, _)| n == b"slice_bounds").expect("slice_bounds").1;
    let start = read64(bounds_at);
    let stop = read64(bounds_at + 8);
    let empty_start = read64(bounds_at + 16);
    let empty_stop = read64(bounds_at + 24);
    assert_eq!(stop - start, 16, "two 8-byte custom section elements must be contiguous");
    assert_eq!(read64(start), 0xAAAA_AAAA_AAAA_AAAA);
    assert_eq!(read64(start + 8), 0xBBBB_BBBB_BBBB_BBBB);
    assert_eq!(empty_start, empty_stop, "empty ELF section must resolve with start == stop");
    assert!(empty_start > 0 && empty_start % 16 == 0);
}
