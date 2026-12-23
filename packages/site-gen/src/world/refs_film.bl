//! Declarative `refs` and `film` `blaze-ecs` entities (replaces `site/content/refs.flecs` and
//! `site/content/film.flecs`).

use blaze_ecs::{Entity, World};
use blaze_own::Alloc;

use crate::SiteGenError;
use crate::schema::{FilmBeat, FilmChapter, FilmNum, FilmScene, FilmText, RefEntry};

/// Complete citation table (`refs.*`).
pub const ALL_REFS: &[RefEntry] = &[
    // Zig's I/O
    RefEntry { key: "zig_016", href: "https://ziglang.org/download/0.16.0/release-notes.html", label: "Zig 0.16.0 release notes", note: "std.Io ships: I/O as an interface value passed in, no async keywords." },
    RefEntry { key: "kelley_io", href: "https://andrewkelley.me/post/zig-new-async-io-text-version.html", label: "Andrew Kelley, Zig's new async I/O", note: "Why the caller picks blocking or evented I/O by passing an Io." },
    RefEntry { key: "cro_io", href: "https://kristoff.it/blog/zig-new-async-io/", label: "Loris Cro, Zig's new async I/O", note: "The same design from the user's side; the end of function colouring." },
    RefEntry { key: "zig_25592", href: "https://github.com/ziglang/zig/pull/25592", label: "ziglang/zig#25592: std: Introduce Io interface", note: "Merged 2025-10-29." },
    RefEntry { key: "zig_23446", href: "https://github.com/ziglang/zig/issues/23446", label: "ziglang/zig#23446: stackless coroutines as low-level primitives", note: "Open. How evented I/O gets stackless frames without async/await." },
    RefEntry { key: "zig_23367", href: "https://github.com/ziglang/zig/issues/23367", label: "ziglang/zig#23367: restricted function types", note: "Open. Lets the compiler know every target of an indirect call." },
    RefEntry { key: "zig_6025", href: "https://github.com/ziglang/zig/issues/6025", label: "ziglang/zig#6025: async/await/suspend/resume", note: "Closed as not planned on 2025-07-15: Zig will not bring back the keywords." },
    RefEntry { key: "lwn_zig", href: "https://lwn.net/Articles/1046084/", label: "LWN: Zig's new I/O", note: "An outside summary of the design and its trade-offs." },
    // Capabilities and effects
    RefEntry { key: "cap_std", href: "https://github.com/bytecodealliance/cap-std", label: "cap-std", note: "A capability-oriented version of Rust's std: no ambient filesystem or network." },
    RefEntry { key: "sans_io", href: "https://sans-io.readthedocs.io/", label: "Sans-I/O", note: "Protocol code that never does I/O itself; the caller feeds it bytes and time." },
    RefEntry { key: "firezone", href: "https://www.firezone.dev/blog/sans-io", label: "Firezone: sans-IO in Rust networking code", note: "The pattern in production Rust." },
    RefEntry { key: "quinn", href: "https://github.com/quinn-rs/quinn", label: "quinn", note: "QUIC in Rust; quinn-proto is a sans-IO state machine under an async wrapper." },
    RefEntry { key: "koka", href: "https://koka-lang.github.io/koka/doc/book.html", label: "Koka", note: "Effect types and handlers, compiled without a runtime for effects." },
    RefEntry { key: "effekt", href: "https://effekt-lang.org/", label: "Effekt", note: "Effect handlers where effects are capabilities passed in, second-class." },
    RefEntry { key: "unison", href: "https://www.unison-lang.org/docs/fundamentals/abilities/", label: "Unison abilities", note: "Effects in signatures, with handlers; pure code is cached by hash." },
    RefEntry { key: "unison_idea", href: "https://www.unison-lang.org/docs/the-big-idea/", label: "Unison: the big idea", note: "Code identified by the hash of its content." },
    RefEntry { key: "scala_cc", href: "https://docs.scala-lang.org/scala3/reference/experimental/cc.html", label: "Scala 3 capture checking", note: "Types track which capabilities a value captures." },
    RefEntry { key: "wasi", href: "https://wasi.dev/", label: "WASI", note: "System interfaces for wasm, granted as capabilities by the host." },
    RefEntry { key: "ocaml_fx", href: "https://ocaml.org/manual/5.2/effects.html", label: "OCaml 5 effect handlers", note: "Untyped effects on fibers: one stack per fiber, no colouring." },
    RefEntry { key: "effects_init", href: "https://rust-lang.github.io/effects-initiative/", label: "Rust effects initiative", note: "The Rust project's work on const, async and other effect generics." },
    // Linear and affine types
    RefEntry { key: "move_goal", href: "https://goals.rust-lang.org/2026/move-trait.html", label: "Rust 2026 goal: Move trait", note: "The project goal to add the trait hierarchy below Sized." },
    RefEntry { key: "move_tracking", href: "https://github.com/rust-lang/rust/issues/149607", label: "rust-lang/rust#149607: tracking issue for Move", note: "Open." },
    RefEntry { key: "niko_mdl", href: "https://smallcultfollowing.com/babysteps/blog/2025/10/21/move-destruct-leak/", label: "Niko Matsakis, Move, Destruct, Leak", note: "The proposed hierarchy, from types that cannot move to types that may be leaked." },
    RefEntry { key: "rfc_forget", href: "https://github.com/rust-lang/rfcs/pull/3782", label: "rust-lang/rfcs#3782: Forget marker trait", note: "Open." },
    RefEntry { key: "rfc_forgettable", href: "https://github.com/rust-lang/rfcs/pull/3867", label: "rust-lang/rfcs#3867: forgettable auto trait", note: "Closed 2025-10-05." },
    RefEntry { key: "rfc_linear", href: "https://github.com/rust-lang/rfcs/issues/814", label: "rust-lang/rfcs#814: add a linear type facility", note: "Open since 2015." },
    RefEntry { key: "rfc_sized", href: "https://github.com/rust-lang/rfcs/pull/3729", label: "rust-lang/rfcs#3729: hierarchy of Sized traits", note: "Open. The ?Trait machinery the new bounds would reuse." },
    RefEntry { key: "yosh_linear", href: "https://blog.yoshuawuyts.com/linear-types-one-pager", label: "Yoshua Wuyts, linear types one-pager", note: "" },
    RefEntry { key: "unleakable", href: "https://rust-lang.github.io/effects-initiative/evaluation/unleakable-types.html", label: "Effects initiative: unleakable types", note: "" },
    RefEntry { key: "gankra_linear", href: "https://faultlore.com/blah/linear-rust/", label: "Aria Desires, The pain of real linear types in Rust", note: "Why it is hard: unwinding, generics, every std API." },
    RefEntry { key: "boats_rules", href: "https://without.boats/blog/changing-the-rules-of-rust/", label: "without.boats, Changing the rules of Rust", note: "Adding a new auto trait across editions." },
    RefEntry { key: "niko_leaks", href: "https://smallcultfollowing.com/babysteps/blog/2015/04/29/on-reference-counting-and-leaks/", label: "Niko Matsakis, On reference counting and leaks (2015)", note: "Why mem::forget became safe." },
    RefEntry { key: "joinguard", href: "https://github.com/rust-lang/rust/issues/24292", label: "rust-lang/rust#24292: JoinGuard is unsound because of reference cycles", note: "The 2015 bug that made leaking safe." },
    RefEntry { key: "austral", href: "https://austral-lang.org/", label: "Austral", note: "A systems language with linear types and capabilities." },
    RefEntry { key: "ghc_linear", href: "https://ghc.gitlab.haskell.org/ghc/doc/users_guide/exts/linear_types.html", label: "GHC LinearTypes", note: "" },
    RefEntry { key: "perceus", href: "https://www.microsoft.com/en-us/research/publication/perceus-garbage-free-reference-counting-with-reuse/", label: "Perceus: garbage-free reference counting with reuse", note: "Unique values updated in place by pure code." },
    // blaze
    RefEntry { key: "fn_cache", href: "https://github.com/indexable-inc/blaze/blob/main/compiler/src/rust/extensions.md", label: "blaze: the function cache", note: "#[blaze::cache], listed among pending extensions." },
    RefEntry { key: "sandbox", href: "https://github.com/indexable-inc/blaze/issues/147", label: "indexable-inc/blaze#147: sandbox build scripts and proc macros", note: "" },
    RefEntry { key: "borrowck", href: "https://github.com/indexable-inc/blaze/tree/main/compiler/src/rust/flow", label: "blaze: borrow checking", note: "" },
    RefEntry { key: "salsa", href: "https://github.com/salsa-rs/salsa", label: "salsa", note: "" },
    // Rust and Lean
    RefEntry { key: "verus", href: "https://github.com/verus-lang/verus", label: "Verus", note: "Verified Rust: specs and proofs in the Rust file, checked by an SMT solver." },
    RefEntry { key: "aeneas", href: "https://github.com/AeneasVerif/aeneas", label: "Aeneas", note: "Translates safe Rust to Lean as pure functions; &mut becomes a value and a backward function." },
    RefEntry { key: "charon", href: "https://github.com/AeneasVerif/charon", label: "Charon", note: "Extracts a crate's MIR into a form other tools read; Aeneas's front end." },
    RefEntry { key: "creusot", href: "https://github.com/creusot-rs/creusot", label: "Creusot", note: "Deductive verification of Rust through Why3." },
    RefEntry { key: "prusti", href: "https://github.com/prusti/prusti", label: "Prusti", note: "A static verifier for Rust, built on Viper." },
    RefEntry { key: "kani", href: "https://github.com/model-checking/kani", label: "Kani", note: "A bounded model checker for Rust." },
    RefEntry { key: "flux", href: "https://github.com/flux-rs/flux", label: "Flux", note: "Refinement types for Rust." },
    RefEntry { key: "hax", href: "https://github.com/pereq-dev/hax", label: "hax", note: "Translates a subset of Rust to Lean, F* and Rocq." },
    RefEntry { key: "minirust", href: "https://github.com/minirust/minirust", label: "MiniRust", note: "Ralf Jung's precise specification of a Rust core close to MIR." },
    RefEntry { key: "verify_std", href: "https://github.com/model-checking/verify-rust-std", label: "verify-rust-std", note: "The challenge to verify Rust's standard library, announced by AWS in November 2024." },
    RefEntry { key: "lean_repl", href: "https://github.com/leanprover-community/repl", label: "leanprover-community/repl", note: "A JSON REPL for Lean 4 that reports goals, errors and sorries." },
    RefEntry { key: "lean_ffi", href: "https://lean-lang.org/doc/reference/latest/Run-Time-Code/Foreign-Function-Interface/", label: "Lean 4 reference: foreign function interface", note: "Calling C from Lean and Lean from C; marked unstable." },
    RefEntry { key: "mathlib", href: "https://github.com/leanprover-community/mathlib4", label: "Mathlib", note: "Lean 4's library of mathematics." },
    // Inferred specs
    RefEntry { key: "rust_book_fns", href: "https://doc.rust-lang.org/book/ch03-03-how-functions-work.html", label: "The Rust Programming Language: functions", note: "Type annotations in signatures are required, a deliberate decision in Rust's design." },
    RefEntry { key: "rfc_impl_trait", href: "https://rust-lang.github.io/rfcs/1522-conservative-impl-trait.html", label: "RFC 1522: conservative impl Trait", note: "Auto traits like Send leak from the body through an impl Trait return type." },
    RefEntry { key: "milner", href: "https://doi.org/10.1016/0022-0000(78)90014-4", label: "Robin Milner, A theory of type polymorphism in programming (1978)", note: "Algorithm W: ML infers every type." },
    RefEntry { key: "damas_milner", href: "https://doi.org/10.1145/582153.582176", label: "Damas and Milner, Principal type-schemes for functional programs (1982)", note: "Every well-typed ML term has a most general type." },
    RefEntry { key: "ocaml_modules", href: "https://ocaml.org/manual/5.2/moduleexamples.html", label: "OCaml manual: the module system", note: "An .mli file states a compilation unit's interface." },
    RefEntry { key: "ocaml_comp", href: "https://ocaml.org/manual/5.2/comp.html", label: "OCaml manual: batch compilation", note: "ocamlc -i prints the interface the compiler inferred." },
    RefEntry { key: "liquid_types", href: "https://doi.org/10.1145/1375581.1375602", label: "Rondon, Kawaguchi and Jhala, Liquid types (PLDI 2008)", note: "Hindley-Milner inference plus predicate abstraction infers refinement types." },
    RefEntry { key: "liquid_haskell", href: "https://ucsd-progsys.github.io/liquidhaskell/", label: "LiquidHaskell", note: "Refinement types for Haskell, as a GHC plugin." },
    RefEntry { key: "flux_paper", href: "https://arxiv.org/abs/2207.04034", label: "Lehmann et al., Flux: Liquid Types for Rust", note: "Synthesizes loop annotations by liquid inference." },
    RefEntry { key: "infer_biabduction", href: "https://fbinfer.com/docs/separation-logic-and-bi-abduction", label: "Infer: separation logic and bi-abduction", note: "Bi-abduction splits the analysis of a large program into small independent analyses of its procedures." },
    RefEntry { key: "daikon", href: "https://plse.cs.washington.edu/daikon/", label: "Daikon", note: "Reports likely invariants observed in runs of a program." },
    RefEntry { key: "ikos", href: "https://github.com/NASA-SW-VnV/ikos", label: "IKOS", note: "NASA's static analyzer for C and C++, based on abstract interpretation." },
    RefEntry { key: "autospec", href: "https://arxiv.org/abs/2404.00762", label: "AutoSpec: specification synthesis by LLMs with static analysis and verification", note: "An LLM proposes candidate specs; each round keeps only those the verifier accepts." },
    RefEntry { key: "specgen", href: "https://arxiv.org/abs/2401.08807", label: "SpecGen: formal program specifications via LLMs", note: "LLM-generated specs for Java, mutated and filtered until they verify." },
    RefEntry { key: "nl2postcond", href: "https://arxiv.org/abs/2310.01831", label: "nl2postcond: natural language intent to postconditions", note: "Endres et al.: can LLMs turn intent in comments into checkable postconditions?" },
];

pub(crate) fn populate_refs<'a>(w: &mut World<'a>) -> Result<Entity, SiteGenError>
using alloc: Alloc<'a> {
    let refs_root = w.spawn_named("refs")?;
    for &entry in ALL_REFS {
        let e = w.spawn()?;
        w.set_parent(e, refs_root)?;
        w.set(e, entry)?;
    }
    Ok(refs_root)
}

fn add_chapter<'a>(
    w: &mut World<'a>,
    film_root: Entity,
    ch: FilmChapter,
    texts: &[(&'static str, &'static str)],
    nums: &[(&'static str, f64)],
    beats: &[FilmBeat],
) -> Result<(), SiteGenError>
using alloc: Alloc<'a> {
    let e = w.spawn()?;
    w.set_parent(e, film_root)?;
    w.set(e, ch)?;
    for &(key, text) in texts {
        let t = w.spawn()?;
        w.set_parent(t, e)?;
        w.set(t, FilmText { key, text })?;
    }
    for &(key, value) in nums {
        let n = w.spawn()?;
        w.set_parent(n, e)?;
        w.set(n, FilmNum { key, value })?;
    }
    for &b in beats {
        let be = w.spawn()?;
        w.set_parent(be, e)?;
        w.set(be, b)?;
    }
    Ok(())
}

pub(crate) fn populate_film<'a>(w: &mut World<'a>) -> Result<Entity, SiteGenError>
using alloc: Alloc<'a> {
    let film_root = w.spawn_named("film")?;

    add_chapter(
        w,
        film_root,
        FilmChapter { id: "open", title: "blaze", scene: FilmScene::Dawn, seconds: 12.0 },
        &[("hello", "hello, world")],
        &[],
        &[
            FilmBeat { text: "Remember the first thing you ever *made*?", from: 3.0, to: 6.0, card: true },
            FilmBeat { text: "Someone showed you how.", from: 6.4, to: 8.8, card: false },
            FilmBeat { text: "A few lines of code. And something *moved*.", from: 9.1, to: 11.7, card: false },
        ],
    )?;

    add_chapter(
        w,
        film_root,
        FilmChapter { id: "fork", title: "The choice", scene: FilmScene::Fork, seconds: 9.0 },
        &[
            ("left", "Python"),
            ("left_note", "fast to write, slow to run"),
            ("right", "Rust"),
            ("right_note", "fast to run, slow to build"),
        ],
        &[],
        &[
            FilmBeat { text: "Then the work got real.", from: 0.4, to: 3.0, card: false },
            FilmBeat { text: "Fast to write, or fast to run. You had to *choose*.", from: 3.4, to: 8.7, card: false },
        ],
    )?;

    add_chapter(
        w,
        film_root,
        FilmChapter { id: "safe", title: "The storm", scene: FilmScene::Storm, seconds: 12.5 },
        &[],
        &[],
        &[
            FilmBeat { text: "Now AI writes the code. More than anyone can *read*.", from: 0.4, to: 3.6, card: false },
            FilmBeat { text: "And you wonder what's left for *you*.", from: 3.9, to: 6.3, card: false },
            FilmBeat { text: "The spark was never the *code*.", from: 7.6, to: 10.2, card: true },
            FilmBeat { text: "It was *you*.", from: 10.5, to: 12.3, card: true },
        ],
    )?;

    add_chapter(
        w,
        film_root,
        FilmChapter { id: "iterate", title: "No wait", scene: FilmScene::Comet, seconds: 9.5 },
        &[("project", "bevy"), ("what", "3D game engine")],
        &[("cargo_ms", 22810.0), ("blaze_ms", 884.0)],
        &[
            FilmBeat { text: "So we built *blaze*.", from: 0.4, to: 2.8, card: true },
            FilmBeat { text: "Nothing between your idea and the machine.", from: 3.1, to: 5.7, card: false },
            FilmBeat { text: "One edit to bevy: *0.88 s*. With cargo, 22.8 s.", from: 6.0, to: 9.3, card: false },
        ],
    )?;

    add_chapter(
        w,
        film_root,
        FilmChapter { id: "native", title: "Fastest code", scene: FilmScene::Spire, seconds: 9.5 },
        &[],
        &[],
        &[
            FilmBeat { text: "It runs as the *fastest machine code* your chip allows.", from: 0.4, to: 3.4, card: false },
            FilmBeat { text: "If it can't, that's *our bug*.", from: 3.7, to: 6.0, card: false },
            FilmBeat { text: "And the mistakes are caught *before* the code runs.", from: 6.3, to: 9.2, card: false },
        ],
    )?;

    add_chapter(
        w,
        film_root,
        FilmChapter { id: "everywhere", title: "One language", scene: FilmScene::Peaks, seconds: 12.0 },
        &[],
        &[],
        &[
            FilmBeat { text: "One language for *everything* you'll build.", from: 0.4, to: 3.2, card: true },
            FilmBeat { text: "Server. Desktop. GPU. Firmware. *Neural chip.*", from: 3.5, to: 8.0, card: false },
            FilmBeat { text: "Servers and desktops today. The rest is *next*.", from: 8.4, to: 11.7, card: false },
        ],
    )?;

    add_chapter(
        w,
        film_root,
        FilmChapter { id: "today", title: "Home", scene: FilmScene::Descent, seconds: 9.5 },
        &[],
        &[],
        &[
            FilmBeat { text: "Start where you *are*.", from: 0.4, to: 3.0, card: false },
            FilmBeat { text: "Your Rust project already works. Nothing to rewrite.", from: 3.3, to: 6.4, card: false },
            FilmBeat { text: "Then it keeps getting *faster*.", from: 6.7, to: 9.2, card: false },
        ],
    )?;

    add_chapter(
        w,
        film_root,
        FilmChapter { id: "end", title: "Install", scene: FilmScene::End, seconds: 12.0 },
        &[
            ("hello", "hello, world"),
            ("tagline", "Change it like Python. Run it like machine code."),
        ],
        &[],
        &[
            FilmBeat { text: "Someone showed you how.", from: 1.6, to: 4.4, card: false },
            FilmBeat { text: "Go make the *next* one.", from: 5.0, to: 11.8, card: false },
        ],
    )?;

    Ok(film_root)
}
