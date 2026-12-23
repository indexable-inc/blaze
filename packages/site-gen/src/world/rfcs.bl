//! Declarative RFC entities in `blaze-ecs` (replaces `site/content/rfcs/*.flecs`).

use blaze_ecs::{Entity, World};
use blaze_own::Alloc;

use crate::SiteGenError;
use crate::schema::{
    Block, CodeLang, DependsOn, Description, PageRoute, RfcNumber, Status, Title,
};
use crate::world::{add_block, cite_keys};

fn add_issue<'a>(
    w: &mut World<'a>,
    section: Entity,
    refs_root: Entity,
    status_open: Entity,
    id: &'static str,
    title: &'static str,
    paragraphs: &[(&'static str, &[&str])],
) -> Result<(), SiteGenError>
using alloc: Alloc<'a> {
    let issue = add_block(w, section, Block::Issue { id, title })?;
    w.relate::<Status>(issue, status_open)?;
    for &(text, cites) in paragraphs {
        let p = add_block(w, issue, Block::Paragraph(text))?;
        if !cites.is_empty() {
            cite_keys(w, refs_root, p, cites)?;
        }
    }
    Ok(())
}

pub(crate) fn populate_rfcs<'a>(
    w: &mut World<'a>,
    rfc_prefab: Entity,
    page_rfcs: Entity,
    page_charter: Entity,
    refs_root: Entity,
    status_draft: Entity,
    status_open: Entity,
) -> Result<(Entity, Entity, Entity, Entity), SiteGenError>
using alloc: Alloc<'a> {
    let rfc_cap = build_rfc_capabilities(w, rfc_prefab, page_rfcs, page_charter, refs_root, status_draft, status_open)?;
    let rfc_lin = build_rfc_linear_types(w, rfc_prefab, page_rfcs, page_charter, rfc_cap, refs_root, status_draft, status_open)?;
    let rfc_lean = build_rfc_lean(w, rfc_prefab, page_rfcs, page_charter, rfc_cap, rfc_lin, refs_root, status_draft, status_open)?;
    let rfc_specs = build_rfc_specs(w, rfc_prefab, page_rfcs, rfc_cap, rfc_lean, refs_root, status_draft, status_open)?;
    Ok((rfc_cap, rfc_lin, rfc_lean, rfc_specs))
}

fn build_rfc_capabilities<'a>(
    w: &mut World<'a>,
    rfc_prefab: Entity,
    page_rfcs: Entity,
    page_charter: Entity,
    refs_root: Entity,
    status_draft: Entity,
    status_open: Entity,
) -> Result<Entity, SiteGenError>
using alloc: Alloc<'a> {
    let rfc = w.instantiate(rfc_prefab)?;
    w.set_name(rfc, "site.rfcs.capabilities")?;
    w.set_parent(rfc, page_rfcs)?;
    w.set(rfc, PageRoute { url: "/rfcs/capabilities", file: "rfcs/capabilities.html" })?;
    w.set(rfc, Title { text: "Capabilities and effects" })?;
    w.set(rfc, Description { text: "A function's signature says what it may touch. Effects on the surface, capabilities underneath; pure code is cacheable by construction." })?;
    w.set(rfc, RfcNumber { value: 1 })?;
    w.relate::<Status>(rfc, status_draft)?;
    w.relate::<DependsOn>(rfc, page_charter)?;

    add_block(w, rfc, Block::Lede("In the new edition, a function's signature says what it may touch: the filesystem, the network, the clock, randomness. You write effects; the compiler passes capabilities. A function that names none is pure, so blaze can cache it, sandbox it and run it sync or async without being told."))?;

    let mot = add_block(w, rfc, Block::Section { id: "motivation", title: "Motivation" })?;
    add_block(w, mot, Block::Paragraph("Any Rust function can open a file, read the clock or call into C, and nothing in its signature says so. That costs blaze three things it wants."))?;
    let ul = add_block(w, mot, Block::Ul)?;
    add_block(w, ul, Block::Li("**Caching.** The [[fn_cache]] can reuse a result only when the function cannot see anything but its arguments. Today it proves that by refusing statics, foreign calls, address exposure and the like, one rule at a time, and asks for `#[blaze::cache]`. A signature that says *pure* would make the check one line and the attribute unnecessary."))?;
    add_block(w, ul, Block::Li("**Sandboxing.** Build scripts and proc macros run with the user's full authority ([[sandbox]]). With capabilities, a build script gets read access to its crate and write access to `OUT_DIR`, and can do nothing else."))?;
    add_block(w, ul, Block::Li("**Sync and async.** Rust writes the same logic twice, once blocking and once `async`, and libraries pick a runtime for you. If I/O is a capability passed in, the caller chooses how it runs."))?;
    add_block(w, mot, Block::Paragraph("It also makes testing honest: a test passes an in-memory filesystem and a fixed clock instead of mocking globals."))?;

    let des = add_block(w, rfc, Block::Section { id: "design", title: "Design sketch" })?;
    let p = add_block(w, des, Block::Paragraph("On the surface, effects: after the return type, `/` lists what a function uses, as in Effekt (`T / Fs`, read \"T, using Fs\"). Several join with `+`, like trait bounds. Syntax is illustrative; see the open issues."))?;
    cite_keys(w, refs_root, p, &["koka", "effekt"])?;
    add_block(w, des, Block::Code {
        lang: CodeLang::Rust,
        text: "// a crate on the new edition\nfn load_config(path: &Path) -> Result<Config, Error> / Fs {\n    let text = fs::read_to_string(path)?;\n    parse(&text)\n}\n\n// No `/`: pure. blaze may cache it, and does.\nfn parse(text: &str) -> Result<Config, Error> { /* ... */ }\n\nfn main() / Fs + Net + Clock {\n    let config = load_config(\"app.toml\".as_ref())?;\n    // ...\n}",
    })?;
    let p = add_block(w, des, Block::Paragraph("Underneath, capabilities: each effect is a hidden parameter. `/ Fs` lowers to a generic parameter bounded by a trait, so `load_config` takes an `F: Fs` and calls through it. Generic, not `dyn`: each caller's choice is monomorphised and inlined, with no vtable on the hot path."))?;
    cite_keys(w, refs_root, p, &["cap_std", "effekt"])?;
    add_block(w, des, Block::Code {
        lang: CodeLang::Rust,
        text: "fn load_config<F: Fs>(fs: &F, path: &Path) -> Result<Config, Error> {\n    let text = fs.read_to_string(path)?;\n    parse(&text)\n}",
    })?;
    add_block(w, des, Block::Paragraph("A caller that has a capability passes it on implicitly; one that wants to narrow or replace it says so. A test runs the same code against an in-memory filesystem."))?;
    add_block(w, des, Block::Code {
        lang: CodeLang::Rust,
        text: "#[test]\nfn reads_defaults() -> Result<(), Error> {\n    let fs = MemFs::from([(\"app.toml\", \"port = 80\")]);\n    with fs {\n        assert_eq!(load_config(\"app.toml\".as_ref())?.port, 80);\n    }\n    Ok(())\n}",
    })?;
    add_block(w, des, Block::Paragraph("`main` receives every capability the platform has. Nothing else is ambient: a function that names no effects cannot reach one, except through `unsafe` (see the open issues)."))?;

    let sa = add_block(w, rfc, Block::Section { id: "sync_async", title: "Sync and async from one source" })?;
    let p = add_block(w, sa, Block::Paragraph("Zig 0.16 made the same choice from the other side: I/O is an `Io` value passed in, and the caller picks a blocking or an evented implementation. It dropped the `async` and `await` keywords, and code is no longer coloured by how its I/O runs."))?;
    cite_keys(w, refs_root, p, &["zig_016", "kelley_io", "cro_io", "zig_6025"])?;
    let p = add_block(w, sa, Block::Paragraph("Zig's `Io` is a runtime interface: a vtable. An evented implementation needs a stack per task, or stackless frames, which Zig does not have yet; the proposals for them are still open."))?;
    cite_keys(w, refs_root, p, &["zig_23446", "zig_23367", "lwn_zig"])?;
    add_block(w, sa, Block::Paragraph("blaze owns the compiler, so it can decide at compile time. A function that uses an I/O capability is compiled twice when needed: a direct version, which blocks, and a stackless state machine like the one `async fn` lowers to today. Which one a call gets follows from the capability the caller passes, the way a generic picks its instance. No keywords in the source, no stacks per task, and no function colouring."))?;
    let p = add_block(w, sa, Block::Paragraph("The library side is the sans-IO pattern made a rule: protocol code that never performs I/O itself, driven by whoever holds the capabilities."))?;
    cite_keys(w, refs_root, p, &["sans_io", "firezone", "quinn"])?;

    let buys = add_block(w, rfc, Block::Section { id: "buys", title: "What it buys" })?;
    let ul = add_block(w, buys, Block::Ul)?;
    add_block(w, ul, Block::Li("Automatic caching: a function with no effects, no `unsafe` and only pure callees is eligible, with no attribute. One with `/ Clock` or `/ Rand` is not, visibly."))?;
    add_block(w, ul, Block::Li("Sandboxed build scripts and proc macros, granted only what they need."))?;
    add_block(w, ul, Block::Li("One source for blocking and async code; the caller picks."))?;
    add_block(w, ul, Block::Li("Tests without global mocks: pass a fake capability."))?;
    add_block(w, ul, Block::Li("Review: a diff that adds `/ Net` to a parser is visible in the signature, not buried in a call three levels down."))?;

    let prior = add_block(w, rfc, Block::Section { id: "prior", title: "Prior art" })?;
    let ul = add_block(w, prior, Block::Ul)?;
    add_block(w, ul, Block::Li("[[zig_016]], [[kelley_io]], [[cro_io]], [[zig_25592]]: I/O as an interface the caller passes."))?;
    add_block(w, ul, Block::Li("[[cap_std]]: capability-based filesystem and network APIs for today's Rust."))?;
    add_block(w, ul, Block::Li("[[sans_io]] and [[firezone]]: protocols that never do I/O themselves."))?;
    add_block(w, ul, Block::Li("[[koka]] and [[effekt]]: typed effects and handlers, compiled without a runtime for effects; Effekt treats effects as capabilities."))?;
    add_block(w, ul, Block::Li("[[unison]]: abilities in signatures, and pure code identified and cached by hash ([[unison_idea]])."))?;
    add_block(w, ul, Block::Li("[[scala_cc]]: types that track which capabilities a value captures."))?;
    add_block(w, ul, Block::Li("[[wasi]]: the host grants capabilities to a wasm module; nothing is ambient."))?;
    add_block(w, ul, Block::Li("[[ocaml_fx]]: untyped effect handlers on fibers, the stackful alternative."))?;
    add_block(w, ul, Block::Li("[[effects_init]]: the Rust project's work on effect generics (`const`, `async`)."))?;

    let issues = add_block(w, rfc, Block::Section { id: "issues", title: "Open issues" })?;
    add_issue(w, issues, refs_root, status_open, "issues.granularity", "How fine are capabilities?", &[("`Fs` or `FsRead` and `FsWrite`? A directory, like cap-std's `Dir`, or the whole filesystem? Finer is more checkable and more to write; the charter says to pay for checkability, but only for guarantees someone relies on.", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.old_editions", "Calling old-edition code", &[("Code in editions 2015 to 2024 has ambient authority: it may do anything. Calling it from the new edition needs a capability that means everything (`/ Ambient`?), which makes caching and sandboxing impossible through it. How much of std and crates.io can be given precise effects, and how?", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.inference", "Inference and semver", &[("Must every function spell out its effects, or can private functions infer them? Inferred effects on public functions would make adding a log line a breaking change; explicit ones are noise. One option: explicit at crate boundaries, inferred inside.", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.dynamic", "Trait objects and function pointers", &[("A `dyn Fn` or `fn()` hides what it uses. Effects have to be part of the type (`dyn Fn() / Fs`), and a pure `fn()` must not be able to hold an effectful one.", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.code_size", "Two versions of every I/O function", &[("Compiling a direct and a stackless version doubles code for effectful functions that are used both ways. Only instantiate what is called, as generics do; measure what that costs real programs.", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.panics", "Is panicking an effect?", &[("Almost everything can panic. Treating it as an effect would be accurate and unusable. Likely answer: panics are not tracked, but a cached function that panics is not cached.", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.alloc", "Is allocation an effect?", &[
        ("Proposed: explicit everywhere, as in Zig. Allocation is a capability like `Fs`: a function that allocates says `/ Alloc`, and the caller chooses which allocator it gets, so a request can run on an arena, a frame on a bump allocator, a test on a counting allocator. Code with no `Alloc` cannot allocate at all, which is what real-time audio callbacks, interrupt handlers and kernel paths need and what nothing checks today.", &["kelley_io"]),
        ("Allocation does not make a function impure. A function with only `/ Alloc` gives the same answer for the same input; allocation is observable only through failure and through addresses, and the cache already refuses functions that expose addresses. So `Alloc` decides which allocator and whether any, not whether a result can be cached.", &[]),
        ("The cost is that almost everything says `/ Alloc`, and std's collections take their allocator (`Vec<T, A>`, as in Rust's unstable allocator API, or Zig's unmanaged containers that take it per call). Open: per collection or per call, how code in old editions gets one (the global allocator, passed in at the edition boundary), and whether `Alloc` is inferred inside a crate and only written at public items.", &[]),
    ])?;
    add_issue(w, issues, refs_root, status_open, "issues.threads", "Threads and Send", &[("Spawning is an effect. Can a capability cross threads? Some (`Clock`) obviously; some (a single-threaded executor's handle) not. This is `Send` again, for capabilities.", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.unsafe_ffi", "unsafe and FFI", &[("`unsafe` code and `extern` calls can do anything. A function that uses them either declares the effects it really has (trusted, like `unsafe impl Send`) or counts as ambient.", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.escape", "Capabilities in cached values", &[("A pure function must not return or capture a capability, or its cached result would carry authority from one run into another. Capability types must be non-cacheable, and the check has to see through generics.", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.syntax", "Syntax", &[("`/ Fs` after the return type (Effekt's form, the current sketch), `uses Fs`, an attribute, or bounds on a hidden generic? `/` reads well and is short, but needs checking against division in const generic and return-type positions. `with fs { ... }` for handlers, or ordinary arguments? Pick whatever reads best in diffs; nothing is decided.", &[])])?;

    add_block(w, rfc, Block::References)?;
    Ok(rfc)
}

fn build_rfc_linear_types<'a>(
    w: &mut World<'a>,
    rfc_prefab: Entity,
    page_rfcs: Entity,
    page_charter: Entity,
    rfc_cap: Entity,
    refs_root: Entity,
    status_draft: Entity,
    status_open: Entity,
) -> Result<Entity, SiteGenError>
using alloc: Alloc<'a> {
    let rfc = w.instantiate(rfc_prefab)?;
    w.set_name(rfc, "site.rfcs.linear-types")?;
    w.set_parent(rfc, page_rfcs)?;
    w.set(rfc, PageRoute { url: "/rfcs/linear-types", file: "rfcs/linear-types.html" })?;
    w.set(rfc, Title { text: "Values that must be used" })?;
    w.set(rfc, Description { text: "Types that cannot be forgotten or silently dropped, following Rust's 2026 Move/Destruct/Forget goal, in the new edition." })?;
    w.set(rfc, RfcNumber { value: 2 })?;
    w.relate::<Status>(rfc, status_draft)?;
    w.relate::<DependsOn>(rfc, page_charter)?;
    w.relate::<DependsOn>(rfc, rfc_cap)?;

    let lede = add_block(w, rfc, Block::Lede("Every Rust value today can be dropped without a word and leaked with `mem::forget`, safely. In the new edition, a type can opt out: a transaction that must be committed or rolled back, a task handle that must be joined, an effect that must be handled. We follow the Rust 2026 goal's design and names, so this can go back upstream."))?;
    cite_keys(w, refs_root, lede, &["move_goal"])?;

    let sq = add_block(w, rfc, Block::Section { id: "status_quo", title: "Where Rust is" })?;
    add_block(w, sq, Block::Paragraph("Rust's types are affine: a value is used at most once. Nothing makes you use it at least once. Drop runs at the end of scope, but `mem::forget`, `Box::leak` and reference cycles can skip it, and all of them are safe."))?;
    let p = add_block(w, sq, Block::Paragraph("That was decided in 2015, when a reference cycle through `Rc` let a scoped thread outlive its borrows (`JoinGuard`). Making leaks safe was the fix; guaranteed destructors went away with it."))?;
    cite_keys(w, refs_root, p, &["joinguard", "niko_leaks"])?;
    let p = add_block(w, sq, Block::Paragraph("Since then, APIs that must run cleanup keep ownership themselves: `thread::scope(|s| ...)` never hands the scope out. That works for sync code. It does not work for `async`, where the future is a value the caller can forget."))?;
    cite_keys(w, refs_root, p, &["niko_mdl"])?;

    let prop = add_block(w, rfc, Block::Section { id: "proposal", title: "Proposal" })?;
    let p = add_block(w, prop, Block::Paragraph("Adopt the hierarchy from the Rust 2026 project goal and Niko Matsakis's design, unchanged, in the new edition:"))?;
    cite_keys(w, refs_root, p, &["move_goal", "niko_mdl"])?;
    add_block(w, prop, Block::Code {
        lang: CodeLang::Rust,
        text: "trait Forget: Destruct {}  // can be forgotten: mem::forget, Box::leak\ntrait Destruct: Move {}    // can be dropped implicitly at end of scope\ntrait Move: Pointee {}     // can be moved\ntrait Pointee {}           // any value",
    })?;
    let p = add_block(w, prop, Block::Paragraph("Every generic parameter keeps a default `Forget` bound, so every existing signature means what it means today. Writing a weaker bound opts out of the default, the way RFC 3729 does for `Sized`: `T: Destruct` accepts values that may not be forgotten, `T: Move` accepts values that must be consumed explicitly."))?;
    cite_keys(w, refs_root, p, &["rfc_sized"])?;
    let p = add_block(w, prop, Block::Paragraph("The borrow checker enforces it: a value going out of scope needs `Destruct`, a moved value needs `Move`, and `mem::forget` asks for `Forget`. blaze has its own borrow checker, so it can implement and test this now, on real code, without waiting for rustc."))?;
    cite_keys(w, refs_root, p, &["borrowck"])?;
    add_block(w, prop, Block::Code {
        lang: CodeLang::Rust,
        text: "struct Transaction { /* ... */ }\nimpl !Forget for Transaction {}\nimpl !Destruct for Transaction {}   // must call commit or rollback\n\nimpl Transaction {\n    fn commit(self) -> Result<(), Error> { /* ... */ }\n    fn rollback(self) { /* ... */ }\n}\n\nfn transfer(db: &Db) -> Result<(), Error> / Db {\n    let tx = db.begin();\n    tx.debit(a, 10)?;   // error: `tx` is dropped on this path\n    tx.commit()\n}",
    })?;
    add_block(w, prop, Block::Paragraph("Names, syntax and the order of the traits follow upstream. Where upstream changes, this RFC changes with it."))?;

    let why = add_block(w, rfc, Block::Section { id: "why", title: "Why blaze wants it" })?;
    let ul = add_block(w, why, Block::Ul)?;
    add_block(w, ul, Block::Li("**Scoped async tasks** that borrow from the stack: the handle cannot be forgotten, so the join is guaranteed."))?;
    add_block(w, ul, Block::Li("**Effects that must be handled.** With [capabilities](/rfcs/capabilities), a pending write or an open connection can be a value that has to be finished or explicitly abandoned, not silently dropped."))?;
    add_block(w, ul, Block::Li("**GPU, DMA and FFI resources** whose cleanup must run, or must run with arguments."))?;
    let li = add_block(w, ul, Block::Li("**In-place updates in pure code.** A value the compiler knows is unique can be updated in place by a pure function, which makes pure, cacheable code cheaper."))?;
    cite_keys(w, refs_root, li, &["perceus"])?;

    let prior = add_block(w, rfc, Block::Section { id: "prior", title: "Prior art" })?;
    let ul = add_block(w, prior, Block::Ul)?;
    add_block(w, ul, Block::Li("[[move_goal]], [[move_tracking]], [[niko_mdl]]: the design this RFC adopts."))?;
    add_block(w, ul, Block::Li("[[rfc_linear]], [[rfc_forget]], [[rfc_forgettable]], [[rfc_sized]]: the RFCs around it."))?;
    add_block(w, ul, Block::Li("[[yosh_linear]], [[unleakable]], [[gankra_linear]], [[boats_rules]]: why it is hard and how editions can carry it."))?;
    add_block(w, ul, Block::Li("[[joinguard]], [[niko_leaks]]: how Rust got here."))?;
    add_block(w, ul, Block::Li("[[austral]] (linear types and capabilities together), [[ghc_linear]], [[perceus]]."))?;

    let issues = add_block(w, rfc, Block::Section { id: "issues", title: "Open issues" })?;
    add_issue(w, issues, refs_root, status_open, "issues.unwinding", "Panics and unwinding", &[("A panic between creating a `!Destruct` value and consuming it would drop it. Either such functions must not panic (pressure to track panics, see RFC 0001), or unwinding gets a separate cleanup path, or `!Destruct` code requires `panic = abort`.", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.cycles", "Rc and Arc cycles", &[("A cycle leaks without calling `forget`. `Rc<T>` and `Arc<T>` need `T: Forget`, or something weaker that still rules out cycles.", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.std_bounds", "Which std bounds to weaken", &[("`Vec`, `Option`, `Box` and channels should accept `!Forget` values, but every container that can leak (a `Vec` you `mem::forget`) has to be checked. Upstream's goal does this work; we take its answers.", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.editions", "Old-edition generics", &[("Generic code in editions 2015 to 2024 assumes `Forget` everywhere. A `!Forget` type can only be passed to it if it does not actually forget; the default bound stays, so it cannot, and old crates are not usable with these types until they relax their bounds.", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.closures", "Closures and captures", &[("A closure that captures a `!Destruct` value is itself `!Destruct`, and an `FnMut` that may run zero times cannot consume it. How do `Fn` traits carry these bounds?", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.futures", "Futures and cancellation", &[("Dropping a future cancels it. A `!Destruct` future cannot be cancelled by drop. That is the point for scoped tasks, but executors and `select!` assume they can drop futures. Upstream leaves the `Future` trait out of scope for now.", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.cache", "The function cache", &[("A cached call returns a stored copy of its result. A `!Forget` or `!Destruct` result cannot be duplicated or cached; the [[fn_cache]] has to refuse such functions.", &[])])?;

    add_block(w, rfc, Block::References)?;
    Ok(rfc)
}

fn build_rfc_lean<'a>(
    w: &mut World<'a>,
    rfc_prefab: Entity,
    page_rfcs: Entity,
    page_charter: Entity,
    rfc_cap: Entity,
    rfc_lin: Entity,
    refs_root: Entity,
    status_draft: Entity,
    status_open: Entity,
) -> Result<Entity, SiteGenError>
using alloc: Alloc<'a> {
    let rfc = w.instantiate(rfc_prefab)?;
    w.set_name(rfc, "site.rfcs.lean")?;
    w.set_parent(rfc, page_rfcs)?;
    w.set(rfc, PageRoute { url: "/rfcs/lean", file: "rfcs/lean.html" })?;
    w.set(rfc, Title { text: "Rust and Lean" })?;
    w.set(rfc, Description { text: "Rust is the program language and Lean is the proof language. blaze owns the compiler, so it joins them at MIR: each function becomes a Lean definition as it compiles, and its spec becomes a theorem." })?;
    w.set(rfc, RfcNumber { value: 3 })?;
    w.relate::<Status>(rfc, status_draft)?;
    w.relate::<DependsOn>(rfc, page_charter)?;
    w.relate::<DependsOn>(rfc, rfc_cap)?;
    w.relate::<DependsOn>(rfc, rfc_lin)?;

    add_block(w, rfc, Block::Lede("In the new edition, a function can say what it does, not only what it touches: `requires` and `ensures`, written in Rust. blaze translates each function's MIR to Lean as it compiles it, and Lean checks the claim. Easy claims are proved by tactics with no help. Hard ones carry a Lean proof next to the code, in the same file. Rust stays the language programs are written in; Lean is the language proofs are written in."))?;

    let mot = add_block(w, rfc, Block::Section { id: "motivation", title: "Motivation" })?;
    add_block(w, mot, Block::Paragraph("The charter says checkable over short: a few more words are a good trade when they let the compiler prove something. Types and capabilities prove a lot, but not that `sort` sorts or that an index is in bounds. Proofs do."))?;
    add_block(w, mot, Block::Paragraph("Proofs used to be the expensive part. Language models change that. They write tactic proofs well, and Lean tells them exactly what is left to prove, so they can try, read the goal and try again. Writing a proof is becoming as cheap as writing a test, and a proof covers every input."))?;
    let p = add_block(w, mot, Block::Paragraph("Today, proving things about Rust means a separate tool: a fork of the compiler, a translator run by hand, a different spec language, proofs in another repository. The proof drifts from the code, and almost nobody runs it."))?;
    cite_keys(w, refs_root, p, &["verus", "aeneas", "creusot"])?;
    add_block(w, mot, Block::Paragraph("blaze owns the compiler. It already lowers every function to MIR and compiles it one function at a time. It can translate each function to Lean at the same point, keep the result in the same cache, and check the proof in the same edit loop as the type check."))?;

    let des = add_block(w, rfc, Block::Section { id: "design", title: "Design sketch" })?;
    let p = add_block(w, des, Block::Paragraph("Specs are Rust. `requires` and `ensures` clauses go after the signature. A `spec fn` is ordinary Rust that may only be used in specs: it is never compiled to machine code, so it may use unbounded integers and quantifiers. Syntax is illustrative; see the open issues."))?;
    cite_keys(w, refs_root, p, &["verus"])?;
    add_block(w, des, Block::Paragraph("Each clause becomes a Lean theorem about the function's Lean definition. blaze first tries a fixed list of tactics: `omega` for integer arithmetic, `bv_decide` for bit operations, `simp` and `grind` for the rest. Most obligations in ordinary code end there, and the author writes nothing."))?;
    add_block(w, des, Block::Code {
        lang: CodeLang::Rust,
        text: "fn max(a: u32, b: u32) -> u32\n    ensures result >= a, result >= b, result == a || result == b\n{\n    if a >= b { a } else { b }\n}\n// blaze generates three theorems; omega proves each one.",
    })?;
    add_block(w, des, Block::Paragraph("When the tactics fail, the function carries a proof: a `proof by lean { ... }` block after its body, in the same `.rs` file. Inside it is plain Lean, with the obligation as the goal. The proof moves with the code, is reviewed in the same diff, and fails the build when the code changes under it."))?;
    add_block(w, des, Block::Code {
        lang: CodeLang::Rust,
        text: "spec fn sorted(v: &[i32]) -> bool {\n    forall |i: usize, j: usize| i < j && j < v.len() ==> v[i] <= v[j]\n}\n\nfn merge(a: &[i32], b: &[i32]) -> Vec<i32>\n    requires sorted(a), sorted(b)\n    ensures sorted(&result), result.len() == a.len() + b.len()\n{\n    let (mut i, mut j, mut out) = (0, 0, Vec::with_capacity(a.len() + b.len()));\n    while i < a.len() || j < b.len()\n        invariant sorted(&out), out.len() == i + j,\n            forall |k: usize| k < out.len() ==> (i < a.len() ==> out[k] <= a[i])\n                                            && (j < b.len() ==> out[k] <= b[j])\n    {\n        if j == b.len() || (i < a.len() && a[i] <= b[j]) { out.push(a[i]); i += 1; }\n        else { out.push(b[j]); j += 1; }\n    }\n    out\n}\nproof by lean {\n  -- the goal: the loop invariant holds after each push\n  intro i j out hinv hcond\n  unfold sorted at *\n  split <;> grind [List.getElem_append]\n}",
    })?;
    add_block(w, des, Block::H3 { id: "design.imports", text: "Import both ways" })?;
    let p = add_block(w, des, Block::Paragraph("Specs can name existing Lean definitions and theorems. `use lean::...` brings a Lean name into scope for specs only, so a spec can say \"sorted\" the way Mathlib says it and a proof can use every lemma Mathlib already has about it."))?;
    cite_keys(w, refs_root, p, &["mathlib"])?;
    add_block(w, des, Block::Code {
        lang: CodeLang::Rust,
        text: "use lean::List::SortedLE;   // Mathlib.Data.List.Sort\nuse lean::List::Perm;       // Lean core\n\npub fn sort(v: &mut Vec<i32>)\n    ensures SortedLE(view(v)), Perm(view(v), view(old(v)))\n{\n    // ...\n}",
    })?;
    add_block(w, des, Block::Paragraph("The other way, every Rust function appears in Lean as a definition, under its crate and module path. A Lean proof can unfold it, rewrite with it and prove lemmas about it, and other proofs can use those lemmas. `max` from the first example becomes this:"))?;
    add_block(w, des, Block::Code {
        lang: CodeLang::Plain,
        text: "def max (a b : U32) : Result U32 :=\n  if a >= b then ok a else ok b",
    })?;
    let p = add_block(w, des, Block::Paragraph("Optionally, Lean code compiled to C could be called from Rust at run time, through a capability (RFC 0001), so a verified Lean decision procedure could run inside a Rust program. This is an open question, below."))?;
    cite_keys(w, refs_root, p, &["lean_ffi"])?;
    add_block(w, des, Block::H3 { id: "design.translation", text: "MIR to Lean, one function at a time" })?;
    let p = add_block(w, des, Block::Paragraph("The translation follows Aeneas. Safe Rust's ownership rules make it possible to translate without a model of the heap: a shared borrow becomes the value, and a mutation becomes a functional update. A `&mut` argument becomes a value passed in plus a backward function that returns its new value to the caller. Loops become recursive functions. A panic becomes `Result.fail`."))?;
    cite_keys(w, refs_root, p, &["aeneas", "charon"])?;
    let p = add_block(w, des, Block::Paragraph("What MIR means is defined once, in Lean, starting from MiniRust, Ralf Jung's precise specification of a Rust core close to MIR. The translation for each kind of MIR statement is then checked against that model, so the Lean definition of a function is known to mean what its MIR means. Without the model, the translation would be one more thing to trust."))?;
    cite_keys(w, refs_root, p, &["minirust"])?;
    add_block(w, des, Block::H3 { id: "design.obligations", text: "Obligations the compiler adds" })?;
    add_block(w, des, Block::Paragraph("Some theorems are generated without a spec:"))?;
    let ul = add_block(w, des, Block::Ul)?;
    add_block(w, ul, Block::Li("**No panics where none are allowed.** A function that says it cannot panic gets an obligation at each arithmetic operation that can overflow and each index that can be out of bounds."))?;
    add_block(w, ul, Block::Li("**Loop invariants.** An `invariant` clause holds on entry and is preserved by each iteration."))?;
    add_block(w, ul, Block::Li("**Effect claims** from RFC 0001. A function with no `Alloc` gets a theorem that no path reaches the allocator, which the translation can state because calls to it are explicit in MIR."))?;
    add_block(w, des, Block::H3 { id: "design.cache", text: "The proof cache" })?;
    let p = add_block(w, des, Block::Paragraph("A proof is cached under the hash of the function's MIR plus the specs of the functions it calls, not their bodies. Changing a callee's body without changing its spec does not recheck its callers. This is the same unit as blaze's function cache, and it uses the same store."))?;
    cite_keys(w, refs_root, p, &["fn_cache"])?;
    add_block(w, des, Block::H3 { id: "design.process", text: "Lean inside the compiler" })?;
    let p = add_block(w, des, Block::Paragraph("blaze embeds Lean from the start. Lean 4 is written in Lean and compiles to C, and its runtime is a C library with a C header, `lean.h`. blaze links Lean's runtime and elaborator into its own binary, the way a C program links any library."))?;
    cite_keys(w, refs_root, p, &["lean_ffi"])?;
    add_block(w, des, Block::Paragraph("At startup, blaze initializes the Lean runtime and the modules it needs, Lean's own and Mathlib's, once. The environment they build, every definition and theorem Mathlib has, then stays in memory for as long as blaze runs. Each obligation is a call into the elaborator and the kernel: no process boundary, no pipe and no JSON, and nothing to load again between edits."))?;
    let p = add_block(w, des, Block::Paragraph("The community `repl`, which runs Lean as a subprocess and talks JSON on stdin, stays useful as a debugging fallback: an obligation can be written out and replayed there by hand. It is not how blaze checks proofs."))?;
    cite_keys(w, refs_root, p, &["lean_repl"])?;
    add_block(w, des, Block::H3 { id: "design.editor", text: "In the editor" })?;
    add_block(w, des, Block::Paragraph("blaze's language server shows the proof state inline: the goal at the cursor inside a `proof by lean` block, which obligations were proved automatically and by which tactic, and which ones failed. A failed obligation is a diagnostic on the clause it came from."))?;
    add_block(w, des, Block::H3 { id: "design.trust", text: "What a proof rests on" })?;
    add_block(w, des, Block::Paragraph("`unsafe` functions and `extern` functions cannot be translated. They state an assumed `ensures` instead, which is trusted, like `unsafe impl Send`. For every proof, the compiler lists every assumption it rests on: assumed specs, axioms used by the Lean proof, and the MIR model itself. A reviewer reads that list, not the proof."))?;
    add_block(w, des, Block::H3 { id: "design.terms", text: "Terms" })?;
    add_block(w, des, Block::Paragraph("Lean here is the verification backend, not a code-generation backend. It checks claims and produces nothing that runs. Machine code still comes from blaze's normal backends, from the same MIR, and a function with a spec is compiled the same way as one without."))?;

    let buys = add_block(w, rfc, Block::Section { id: "buys", title: "What it buys" })?;
    let ul = add_block(w, buys, Block::Ul)?;
    add_block(w, ul, Block::Li("Claims about behaviour, checked on every build: sorted, in bounds, never overflows, never allocates."))?;
    add_block(w, ul, Block::Li("Specs and proofs in the same file and the same diff as the code, so they cannot drift."))?;
    add_block(w, ul, Block::Li("Mathlib's definitions and lemmas, usable in Rust specs, instead of writing a new library of facts."))?;
    add_block(w, ul, Block::Li("Incremental proof checking: an edit rechecks the functions whose MIR or callee specs changed, and nothing else."))?;
    add_block(w, ul, Block::Li("A loop language models are good at: write the proof, read the goal Lean shows, fix it. The compiler is the referee."))?;
    add_block(w, ul, Block::Li("Review by assumptions: a diff that adds an assumed spec or an axiom shows up in the list a proof rests on."))?;

    let prior = add_block(w, rfc, Block::Section { id: "prior", title: "Prior art" })?;
    let ul = add_block(w, prior, Block::Ul)?;
    add_block(w, ul, Block::Li("[[verus]]: specs and proofs in the Rust file, `spec fn`, `requires` and `ensures`, checked by an SMT solver. The surface syntax here follows it."))?;
    add_block(w, ul, Block::Li("[[aeneas]] and [[charon]]: Rust to Lean from MIR, with backward functions for `&mut`. The translation here follows it."))?;
    add_block(w, ul, Block::Li("[[creusot]]: Rust specs in a Rust-like language, proved through Why3."))?;
    add_block(w, ul, Block::Li("[[prusti]]: Rust specs checked by the Viper verifier."))?;
    add_block(w, ul, Block::Li("[[kani]]: bounded model checking of Rust, used on std."))?;
    add_block(w, ul, Block::Li("[[flux]]: refinement types for Rust: the checkable claim lives in the type."))?;
    add_block(w, ul, Block::Li("[[hax]]: Rust to F*, Lean and Rocq, for cryptographic code."))?;
    add_block(w, ul, Block::Li("[[minirust]]: a precise specification of a Rust core close to MIR, the model the translation is checked against."))?;
    add_block(w, ul, Block::Li("[[verify_std]]: the AWS-led challenge to verify Rust's standard library, and the specs it has written so far."))?;
    add_block(w, ul, Block::Li("[[lean_ffi]] and [[mathlib]]: the Lean side. [[lean_repl]]: Lean as a subprocess that answers JSON, the usual way tools drive Lean today."))?;

    let issues = add_block(w, rfc, Block::Section { id: "issues", title: "Open issues" })?;
    add_issue(w, issues, refs_root, status_open, "issues.interior", "Interior mutability and dyn", &[("The Aeneas translation needs ownership to be visible. `Cell`, `RefCell`, `Mutex` and `dyn Trait` hide it: the first three mutate through a shared borrow, and a trait object hides which function is called. Options: a heap model for these types only, specs on each trait method, or no proofs through them.", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.closures", "Closures that capture &mut", &[("A closure that captures a `&mut` needs a backward function of its own, and a higher-order function that calls it an unknown number of times needs a spec that says what it may do to its captures. Aeneas does not support this in general yet.", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.concurrency", "Concurrency", &[("Threads, atomics and channels are outside a sequential translation. Proving things about concurrent code needs a separation logic, as Verus and Iris do, and is out of scope for the first version. Sequential functions called from threads are still provable.", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.std_specs", "Specs for std", &[("Every proof that calls `Vec::push` needs a spec for it. How much of std gets specs, who writes them, and are they proved or assumed? The verify-rust-std challenge is writing some; Aeneas ships a Lean model of parts of std. Start with what those already have.", &["verify_std"])])?;
    add_issue(w, issues, refs_root, status_open, "issues.stability", "Proofs across Lean and Mathlib versions", &[("Lean and Mathlib change often, rename lemmas and change what `simp` does. A proof that passes today can fail after an upgrade. Pin a Lean toolchain and a Mathlib commit per edition, as the issue on one Lean version per blaze release asks? And who fixes broken proofs in dependencies?", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.time", "Proof checking time in the edit loop", &[("`grind` and `bv_decide` can take seconds; blaze's rebuilds take milliseconds. Proofs probably run in the background after the type check, with results shown when they arrive, and block only the final build. Needs measuring on real code.", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.syntax", "Lean syntax inside Rust files", &[("A `proof by lean { ... }` block is not Rust tokens: Lean has its own comments, Unicode operators and indentation rules. The tokenizer has to treat the block as one opaque token, found by matching braces, and editors need to highlight it as Lean. Alternatives: a raw string, or a `.lean` file next to the `.rs` file.", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.runtime", "Calling Lean code at run time", &[("Lean compiles to C and has an FFI, so Rust could call Lean functions, gated by a capability. That pulls in Lean's runtime and reference counting. Is it worth it, and is it this RFC or another?", &["lean_ffi"])])?;
    add_issue(w, issues, refs_root, status_open, "issues.semantics", "Trusting the MIR semantics", &[("The proofs are only as good as the Lean model of MIR. MiniRust is precise but not finished, and MIR changes between Rust versions. Who maintains the model, and how is it tested against what blaze's backends actually generate?", &["minirust"])])?;
    add_issue(w, issues, refs_root, status_open, "issues.unsafe_code", "unsafe", &[("Assumed specs make `unsafe` code usable from proofs but prove nothing about it. Proving `unsafe` code correct needs a memory model in Lean, which MiniRust has. Start with assumed specs, listed in every proof that uses them, and add proofs for `unsafe` later.", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.link_size", "Binary size and build time", &[("Embedding Lean puts its toolchain inside blaze, and the proofs need Mathlib's compiled `.olean` files, several gigabytes of them. Is Lean linked into every blaze binary, or loaded only when a crate uses specs? Are Mathlib's files downloaded prebuilt, as Mathlib's own cache does, and how much does that add to installing blaze and to building it?", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.lean_threads", "Lean's runtime and blaze's threads", &[("Lean's objects are reference counted, and an object shared between threads has to be marked for atomic counts first. Each thread that calls into Lean has to be set up for it. blaze compiles on many threads. Which threads may call Lean, how a shared environment is handed to them, and what happens to the compiler when Lean panics or runs out of memory?", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.lean_version", "One Lean version per blaze release", &[("With Lean linked in, the Lean version is the one blaze was built with, and Mathlib has to match it exactly. Upgrading blaze upgrades Lean and Mathlib for every crate at once. Does each blaze release pin one Lean and one Mathlib, tied to the edition, and how do crates keep proofs that an upgrade breaks?", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.olean_mmap", "Loading .olean files", &[("Lean loads a module's compiled `.olean` file by mapping it into memory. With Mathlib that is a large part of startup. Can blaze map them once and share them across its processes and across restarts, and does the mapping need a fixed address that a host process may already be using?", &[])])?;

    add_block(w, rfc, Block::References)?;
    Ok(rfc)
}

fn build_rfc_specs<'a>(
    w: &mut World<'a>,
    rfc_prefab: Entity,
    page_rfcs: Entity,
    rfc_cap: Entity,
    rfc_lean: Entity,
    refs_root: Entity,
    status_draft: Entity,
    status_open: Entity,
) -> Result<Entity, SiteGenError>
using alloc: Alloc<'a> {
    let rfc = w.instantiate(rfc_prefab)?;
    w.set_name(rfc, "site.rfcs.specs")?;
    w.set_parent(rfc, page_rfcs)?;
    w.set(rfc, PageRoute { url: "/rfcs/specs", file: "rfcs/specs.html" })?;
    w.set(rfc, Title { text: "Inferred specs" })?;
    w.set(rfc, Description { text: "Most functions should not need a written spec. blaze infers one where a function meets its callers, records it by the function's content hash, and makes every change to it a visible diff." })?;
    w.set(rfc, RfcNumber { value: 4 })?;
    w.relate::<Status>(rfc, status_draft)?;
    w.relate::<DependsOn>(rfc, rfc_cap)?;
    w.relate::<DependsOn>(rfc, rfc_lean)?;

    add_block(w, rfc, Block::Lede("RFC 0003 lets a function say what it does with `requires` and `ensures`. This RFC makes most of those clauses unnecessary. Inside a crate, proofs read the body itself. Where a function meets callers it cannot see, blaze infers a spec, shows it in the editor, and records it by the function's content hash, like a lockfile. Callers depend on the record, not the body. An edit that weakens it shows up as a diff you accept, never as a silent change."))?;

    let mot = add_block(w, rfc, Block::Section { id: "motivation", title: "Motivation" })?;
    let p = add_block(w, mot, Block::Paragraph("Rust does not infer function signatures, on purpose. A signature is the contract with callers. If the compiler inferred it from the body, an edit to the body could change the API without anyone noticing. Rust lets this happen in one place, the auto traits of an `impl Trait` return type, and it is a known way to break callers."))?;
    cite_keys(w, refs_root, p, &["rust_book_fns", "rfc_impl_trait"])?;
    add_block(w, mot, Block::Paragraph("Specs from RFC 0003 are contracts too, and the same argument says to write them all by hand. But most functions are small, and their spec says what the body already says. Writing it twice is noise, and the written copy is the one that goes stale."))?;
    add_block(w, mot, Block::Code {
        lang: CodeLang::Rust,
        text: "fn max(a: u32, b: u32) -> u32 {\n    if a >= b { a } else { b }\n}",
    })?;
    let p = add_block(w, mot, Block::Paragraph("Unison shows a way out. Its code is content-addressed: a definition is named by the hash of its content, and callers point at that hash. Types are inferred once, then stored with the definition and shown, not recomputed. A changed body is a new definition with a new hash, so it cannot silently change what an old caller was checked against."))?;
    cite_keys(w, refs_root, p, &["unison_idea"])?;
    let p = add_block(w, mot, Block::Paragraph("This works because Unison has no source files. The codebase is a database of definitions, and text is only a view of it. Inferred facts are part of the stored definition, so you see them by looking the definition up, and the tool prints them as if they were written. In Rust the text file is the source of truth, so anything not written in it is invisible and gets recomputed on every build. That is why Rust asks you to write signatures out. blaze takes the Unison half it needs: the text stays the source for code, and inferred specs live in a store keyed by hash, which the editor and `blaze show` print next to the definition."))?;
    cite_keys(w, refs_root, p, &["unison_idea"])?;
    add_block(w, mot, Block::Paragraph("This RFC applies the same idea to specs. Infer them, show them, and freeze them under the function's hash. Inference saves the writing. Freezing keeps the contract."))?;

    let des = add_block(w, rfc, Block::Section { id: "design", title: "Design sketch" })?;
    add_block(w, des, Block::H3 { id: "design.inside", text: "Inside a crate, no spec" })?;
    let p = add_block(w, des, Block::Paragraph("RFC 0003 translates every function's MIR to a Lean definition. A caller's proof can unfold that definition and reason about the body directly. Within one crate, `max` needs no `ensures`: a caller that needs `max(a, b) >= a` gets it by unfolding `max`, and `omega` does the rest."))?;
    cite_keys(w, refs_root, p, &["aeneas"])?;
    add_block(w, des, Block::Paragraph("This works because the caller and the body are rebuilt together. When `max` changes, blaze rechecks every proof that unfolded it, in the same edit loop."))?;

    add_block(w, des, Block::H3 { id: "design.boundaries", text: "At boundaries, infer" })?;
    add_block(w, des, Block::Paragraph("Unfolding stops working at a boundary, where the body is not something a caller should see, or cannot be unfolded at all:"))?;
    let ul = add_block(w, des, Block::Ul)?;
    add_block(w, ul, Block::Li("**`pub` items.** A caller in another crate should depend on a promise, not on today's body."))?;
    add_block(w, ul, Block::Li("**Recursion.** Unfolding a recursive function does not terminate. It needs a spec to reason about calls to itself."))?;
    add_block(w, ul, Block::Li("**Loops.** A loop becomes a recursive function in Lean, so it needs an invariant, as in RFC 0003."))?;
    add_block(w, ul, Block::Li("**Opaque code.** `unsafe` blocks, `extern` functions and FFI cannot be translated. Their specs are assumed, so inference here only proposes one for a person to accept."))?;
    add_block(w, des, Block::Paragraph("At each boundary, blaze infers a spec with three tools, cheapest first:"))?;
    let ol = add_block(w, des, Block::Ol)?;
    let li = add_block(w, ol, Block::Li("**Abstract interpretation.** A fixed set of domains: integer intervals, relations between lengths and indices, and whether a pointer or `Option` can be empty. It is fast, always terminates, and gives facts like `result <= v.len()`."))?;
    cite_keys(w, refs_root, li, &["ikos"])?;
    add_block(w, ol, Block::Li("**Strongest postcondition.** For small, loop-free bodies, run the body symbolically and simplify what comes out. For `max`, this gives `result == if a >= b then a else b`."))?;
    let li = add_block(w, ol, Block::Li("**Proposed by a language model.** For the rest, a model reads the body and proposes `ensures` clauses and loop invariants. Lean must prove each one. A proposal Lean rejects is dropped. The model is a source of guesses, never of truth."))?;
    cite_keys(w, refs_root, li, &["autospec", "specgen"])?;
    add_block(w, des, Block::Paragraph("The editor shows inferred specs as inlay hints, after the signature, in the same syntax as a written spec. They look like code the author could have typed, and one action turns a hint into written text."))?;
    add_block(w, des, Block::Code {
        lang: CodeLang::Rust,
        text: "pub fn max(a: u32, b: u32) -> u32\n    // inferred: ensures result >= a, result >= b, result == a || result == b\n{\n    if a >= b { a } else { b }\n}",
    })?;

    add_block(w, des, Block::H3 { id: "design.freeze", text: "Freeze it" })?;
    add_block(w, des, Block::Paragraph("An inferred spec is recorded, not recomputed. The record is keyed by the function's content hash: the hash of its MIR and of the recorded specs of what it calls. It holds the spec and how it was found. The set of records works like `Cargo.lock`: it is written by the tool, read by the tool, and changes only as a reviewed diff."))?;
    add_block(w, des, Block::Code {
        lang: CodeLang::Toml,
        text: "# specs.lock: one record per function at a boundary\n[spec.\"mycrate::max\"]\nbody    = \"blake3:9f2c\u{2026}\"   # hash of the MIR and callee specs\nensures = [\"result >= a\", \"result >= b\", \"result == a || result == b\"]\nfound   = \"strongest postcondition\"\nproof   = \"blake3:41ab\u{2026}\"   # the Lean proof term, checked",
    })?;
    add_block(w, des, Block::Paragraph("Records are stored as content-addressed blocks. A record names its callees' records by hash, so the records form a Merkle DAG, and two machines that agree on a hash agree on everything under it. The store would be shaped like the rest of blaze's state: each record an entity, each dependency a pair pointing at a hash. That design belongs to its own RFC; this one needs only that records are immutable and addressed by hash."))?;
    let p = add_block(w, des, Block::Paragraph("Callers in other crates depend on the record, not the body. Their proofs use the recorded `ensures` as an axiom about the callee, and the proof cache keys on the record's hash. A body edit that keeps the spec changes nothing for them."))?;
    cite_keys(w, refs_root, p, &["fn_cache"])?;

    add_block(w, des, Block::H3 { id: "design.diffs", text: "Edits that change the spec" })?;
    add_block(w, des, Block::Paragraph("After an edit, blaze checks the recorded spec against the new body. If it still holds, the record keeps its spec and gets the new body hash. If it no longer holds, blaze infers again and shows the change as a diff on the spec:"))?;
    add_block(w, des, Block::Code {
        lang: CodeLang::Plain,
        text: "  pub fn max(a: u32, b: u32) -> u32\n-     // inferred: ensures result >= a, result >= b, result == a || result == b\n+     // inferred: ensures result >= a\n  2 callers relied on the removed clauses:\n    geom::clamp       uses result >= b\n    stats::running    uses result == a || result == b",
    })?;
    add_block(w, des, Block::Paragraph("The author accepts the diff or fixes the body. Accepting it updates the record and flags every caller whose proof used a removed clause; their proofs fail until they are fixed. A spec that gets stronger is accepted without asking, since no caller can break. Nothing is ever silently wrong: a caller is checked against a spec that held for the body it calls, or the build says why not."))?;

    add_block(w, des, Block::H3 { id: "design.written", text: "A written spec wins" })?;
    add_block(w, des, Block::Paragraph("A written `ensures` turns inference off for that clause. It pins the promise: the body must prove it, and an edit that breaks it is a proof failure, not a diff to accept. Write a spec when the promise is part of the API, and let inference cover the rest."))?;
    let p = add_block(w, des, Block::Paragraph("Effects follow the same rule. A written `/ Fs` pins what a function may touch. Whether an unwritten one is inferred and recorded the same way is an open issue below."))?;
    cite_keys(w, refs_root, p, &["koka"])?;

    add_block(w, des, Block::H3 { id: "design.strength", text: "Which spec to infer" })?;
    add_block(w, des, Block::Paragraph("The strongest spec of a function is its body: it says exactly what the function does. It is also useless as a contract. Every caller would depend on every detail, and every edit would be a breaking change. That is the problem Rust avoids by not inferring signatures."))?;
    add_block(w, des, Block::Paragraph("The weakest spec, `true`, promises nothing, and no caller can use it. Inference aims between them: the weakest spec that the callers' proofs need, plus facts that are cheap and stable, like bounds and lengths. Concretely:"))?;
    let ul = add_block(w, des, Block::Ul)?;
    add_block(w, ul, Block::Li("**What callers use.** Inside a workspace, blaze knows which facts callers' proofs used. Those are kept."))?;
    add_block(w, ul, Block::Li("**What the fixed domains give.** Intervals and length relations are short, and they rarely change when a body is refactored."))?;
    add_block(w, ul, Block::Li("**Not the body restated.** A clause that just repeats the body, like `result == if a >= b then a else b`, is shown in the editor but not recorded. For `max`, the recorded spec is the three clauses above, not the `if`."))?;

    let buys = add_block(w, rfc, Block::Section { id: "buys", title: "What it buys" })?;
    let ul = add_block(w, buys, Block::Ul)?;
    add_block(w, ul, Block::Li("Proofs about ordinary code without writing specs for it."))?;
    add_block(w, ul, Block::Li("Contracts that do not drift: a recorded spec changes only through a diff someone accepted."))?;
    add_block(w, ul, Block::Li("Callers in other crates check against a small, recorded promise, and a body edit that keeps it rechecks nothing."))?;
    add_block(w, ul, Block::Li("Review of behaviour changes: a pull request that weakens a public spec shows it, and names the callers it affects."))?;
    add_block(w, ul, Block::Li("A safe use for language models: they propose, Lean checks, and only the checked result is kept."))?;

    let prior = add_block(w, rfc, Block::Section { id: "prior", title: "Prior art" })?;
    let ul = add_block(w, prior, Block::Ul)?;
    add_block(w, ul, Block::Li("[[unison_idea]]: code named by the hash of its content, typechecked once and stored. The freezing here follows it."))?;
    add_block(w, ul, Block::Li("[[milner]] and [[damas_milner]]: ML infers every type, and each well-typed term has a most general one."))?;
    add_block(w, ul, Block::Li("OCaml infers a module's types, and an `.mli` file states its interface when the author wants to pin it ([[ocaml_modules]]). `ocamlc -i` prints the inferred one ([[ocaml_comp]]). Written specs overriding inferred ones follows this split."))?;
    add_block(w, ul, Block::Li("[[rust_book_fns]]: Rust requires types in signatures, by design. [[rfc_impl_trait]]: the one place a signature leaks something from the body, auto traits through `impl Trait`."))?;
    add_block(w, ul, Block::Li("[[liquid_types]] and [[liquid_haskell]]: refinement types inferred by combining Hindley-Milner with predicate abstraction."))?;
    add_block(w, ul, Block::Li("[[flux]] and [[flux_paper]]: refinement types for Rust, which infer loop annotations by liquid inference."))?;
    add_block(w, ul, Block::Li("[[infer_biabduction]]: Facebook Infer analyses each procedure on its own, with bi-abduction finding the missing parts of its precondition, which is what lets it scale to large programs."))?;
    add_block(w, ul, Block::Li("[[daikon]]: likely invariants, found by watching a program run. A source of guesses, like a language model, that a prover must still check."))?;
    add_block(w, ul, Block::Li("[[ikos]]: a sound abstract interpreter for C and C++, the kind of tool the fixed domains here would follow."))?;
    add_block(w, ul, Block::Li("[[autospec]], [[specgen]] and [[nl2postcond]]: language models proposing specs, with a verifier or tests deciding which to keep."))?;

    let issues = add_block(w, rfc, Block::Section { id: "issues", title: "Open issues" })?;
    add_issue(w, issues, refs_root, status_open, "issues.stability", "Spec stability under refactors", &[("A refactor that keeps behaviour can still change what inference finds. The model proposes different clauses, or a domain loses precision on the new shape. The rule that a recorded spec is kept while it still holds covers most of this. But when it does not hold and inference finds something different but no weaker, is that a diff to accept, or accepted silently? And how is \"no weaker\" checked, when it is itself an implication Lean has to prove?", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.lockfile", "Where the records live", &[("In the repository, as a file like `Cargo.lock`, so they are reviewed in the same diff? Or in a codebase database, as Unison keeps its code, with the repository holding only a root hash? A file is easy to review and merge but grows with every function. A database is compact but needs its own tools for review and for merges.", &["unison_idea"])])?;
    add_issue(w, issues, refs_root, status_open, "issues.cost", "Cost of inference and caching", &[("Abstract interpretation is cheap. Strongest postconditions grow with the body. A model call takes seconds and costs money. Inference should run once per body hash and be cached in the same store as the records, shared between machines. Does it run at compile time, in the background like proofs in RFC 0003, or only when a record is missing?", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.nondeterminism", "Language models are not deterministic", &[("Two runs of the same model on the same body can propose different specs. That is acceptable only because the checked result is recorded and the record is what the build uses. Two developers who infer at the same time can still record different specs for the same body. Which one wins, and should model proposals be allowed only for `pub` items, where a person reviews the result?", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.semver", "Semver and editions", &[("A weakened public spec is a breaking change, like a removed method. Should blaze refuse to publish one in a minor version, as cargo-semver-checks refuses other breaking changes? And how do records work across editions: is a crate on an old edition, with no specs, treated as having the spec `true`, or inferred from its source when it is first used?", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.effects", "Inferred effects", &[("RFC 0001 writes effects in the signature, `fn f() -> T / Fs`. Effects are easier to infer than specs: they are the union of the callees' effects. Should a function with no `/` get its effects inferred and recorded the same way? That would make most code pure-by-record without annotations, but it undoes RFC 0001's point that a signature says what a function may touch.", &["koka"])])?;
    add_issue(w, issues, refs_root, status_open, "issues.review", "Reading code when specs are not in the text", &[("A reviewer on GitHub sees no inlay hints. A spec that exists only in the records is invisible in the diff of the body. Options: render inferred specs into review tools, put a diff of the records in every pull request, or require written specs on `pub` items and infer only below them.", &[])])?;
    add_issue(w, issues, refs_root, status_open, "issues.frames", "Frame conditions", &[("A spec also has to say what a function does not change. In safe Rust, ownership answers most of this: a function can change only what it was given `&mut`. Interior mutability, statics and `unsafe` break that. How are frame conditions inferred and recorded for them, and is a missing frame condition a weakening that callers must accept?", &[])])?;

    add_block(w, rfc, Block::References)?;
    Ok(rfc)
}
