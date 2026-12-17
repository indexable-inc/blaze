//! Driver hooks for outlining files, solving name cells and expanding macros.

#![blaze::sans_io]

use blaze_id::ItemKey;
use blaze_own::{Alloc, Arena};
use crate::guarded::GuardedVec;
use blaze_zir::{Extensions, file_items::{Bodies, Outline, outline_with_defaults}};

/// Runs `f` for each index below `n` and appends results in index order.
/// Neither the captures nor the results have thread bounds. Drivers must
/// keep both on the calling thread. Typed hooks can distribute independent work.
pub trait Par {
    fn map<T, F: Fn(usize) -> T>(&self, n: usize, f: F, out: &mut GuardedVec<'_, T>);

    /// Independent files discovered by the same module walk, in discovery order. A driver
    /// can distribute these texts without lending the crate's allocator to another worker.
    fn outline_files<'a>(
        &self,
        _krate: &'a str,
        files: &[(&'a str, &'a str)],
        edition: blaze_surface::Edition,
        defaults: Extensions,
        alloc: Alloc<'a>,
        out: &mut GuardedVec<'a, Outline<'a>>,
    ) -> Result<(), crate::resolve::NamesError<'a>> {
        for &(path, text) in files {
            let file_defaults = edition::default_extensions_for_path(path, defaults);
            out.push(outline_with_defaults(text, edition, Bodies::Skipped, file_defaults, alloc));
        }
        Ok(())
    }

    /// The calling thread's solve passes into the stretch `stage` (rule 16: every stretch of
    /// a solve has a name the caller's clock can time). The stretch lasts until the thread's
    /// next mark. The library holds no clock: nothing by default.
    fn stage(&self, stage: Stage) {
        let _ = stage;
    }

    /// Inside [`Stage::Expand`]: the calling thread's expansion of a call of the macro named
    /// `macro_name` passes into `part`, which works on `size` units (bytes of text or tokens,
    /// by the part; 0 where a part has no size). The part lasts until the thread's next mark;
    /// [`ExpandPart::End`] closes the call. The library holds no clock: nothing by default.
    fn expand_part(&self, part: ExpandPart, macro_name: &str, size: usize) {
        let _ = (part, macro_name, size);
    }

    /// Inside [`Stage::Expand`]: the calling thread expands a call of the macro defined by the
    /// item `def` whose input text is `input` (for a caller that counts the calls a record
    /// keyed by the definition and the input would answer). Nothing by default.
    fn expand_call(&self, def: ItemKey, input: &str) {
        let _ = (def, input);
    }

    /// D116's equality check (end-state.md D158): a clock in nanoseconds asks
    /// each crate's solve to decide every cell again on demand over its frozen tables and
    /// compare. The library holds no clock: `None` by default, and the check does not run.
    fn decide_check(&self) -> Option<&dyn Fn() -> u64> {
        None
    }

    /// The check's report for crate `krate`. Nothing by default.
    fn decided(&self, krate: &str, check: &crate::DecideCheck<'_, &str>) {
        let _ = (krate, check);
    }

    /// The on-demand decision of D116's check, planted wrong for a driver's control of its
    /// oracle (rule 23; blaze-cli names_oracle_tests.rs). Read only while [`Par::decide_check`]
    /// asks for the check, and it plants the decision alone: the whole solve, whose answers
    /// every later stage reads, is the same. [`DecidePlant::None`] by default.
    fn decide_plant(&self) -> DecidePlant {
        DecidePlant::None
    }

    /// E4: each crate's names written per group too ([`crate::CrateNames::groups`],
    /// cells/groups.rs). Off by default: only a caller that reads the groups asks (its tests,
    /// and the engine once it plans names by group); the command's `CrateScope` does not.
    fn names_groups(&self) -> bool {
        false
    }

    /// E4's one-group solve (cells/edit.rs `OneGroup`): solve only these modules from their
    /// text, every other module of the crate answered from its group's record, and write the
    /// members' groups alone. `None` by default: the whole crate.
    fn names_members(&self) -> Option<crate::cells::Members<'_>> {
        None
    }

    /// Inside [`Stage::Solve`]: the calling thread's cell solve passes into `part` (rule 16:
    /// the solve's own stretches, for the cost of a one-group solve). The part lasts until the
    /// thread's next mark. The library holds no clock: nothing by default.
    fn names_part(&self, part: NamesPart) {
        let _ = part;
    }

    /// A one-group solve decoded the crate's module tree record of `bytes` bytes
    /// (tree_record.rs): a count of the solve's cost (rule 16), nothing by default.
    fn tree_record_read(&self, bytes: usize) {
        let _ = bytes;
    }

    /// Where one macro call's working memory is held while it is expanded (resolve.rs
    /// `expand_decls`: its input, the matcher's expansion, the rendering, the origin column,
    /// the kept entry's bytes): [`Scratch::Reset`] when this Par ran `work` itself in a
    /// scratch allocator it resets once `work` returns (everything `work` keeps it copies into
    /// the crate's own allocator at its exact size first); [`Scratch::Kept`] when it did not
    /// run `work`, which the caller then runs in the crate's allocator, as before this hook.
    ///
    /// By default [`Scratch::Kept`]: the library holds no allocator of its own (sans-IO); a
    /// driver hands one through this method (blaze-cli names/metered.rs). The two answers
    /// write equal bytes (tests/call_scratch.rs); only the frame's peak differs.
    ///
    /// The scratch is an [`Arena`] (a frame reset after `work`, by its nature a bump): `work`
    /// puts its arena-lived values there (blaze-expand's kept entry, `kept::write_entry`) and
    /// hands `arena.alloc()` to what stays allocator-general. An `Alloc` beside it would be
    /// the same allocator twice, so none is handed.
    fn call_scratch(&self, work: &mut dyn FnMut(Arena<'_>)) -> Scratch {
        let _ = work;
        Scratch::Kept
    }

    /// Where the cell core's own working memory (`Cells`, `WriteIndex`, `SolverScratch`) is held
    /// while a crate is solved (`cells::solve_and_write`): [`Scratch::Reset`] when this `Par`
    /// runs `work` in a separate frame that is rolled back and trimmed once the solved scopes
    /// are written into the crate's frame, [`Scratch::Kept`] when it stays in the crate's frame.
    fn solve_scratch(&self, work: &mut dyn FnMut(Alloc<'_>)) -> Scratch {
        let _ = work;
        Scratch::Kept
    }

    /// D189's strategy seam (rule 78): whether a body's blocks are modules of the crate
    /// ([`crate::surface::BlockScopes::Modules`], the default) or each body's own, solved by
    /// [`crate::body_scope`] after the crate's names are finished
    /// ([`crate::surface::BlockScopes::Bodies`]: the crate solve holds the bodies,
    /// `CrateNames::bodies`).
    fn block_scopes(&self) -> crate::surface::BlockScopes {
        crate::surface::BlockScopes::Modules
    }

    /// Whether to populate `Tables::by_place` (only in-memory `Names::item_at` / `blaze-ladder`
    /// link tests read it; record-based `crate_scope` builds skip it to save ~15–20 MB on `core`).
    fn track_by_place(&self) -> bool {
        true
    }
}

/// A planted bug of D116's on-demand decision ([`Par::decide_plant`]): a control, never the
/// command's choice.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecidePlant {
    None,
    /// The walk keeps a node's value at once though it read a node still open on its stack
    /// (cells `CellPlant::DecideCachesOpenCycle`): a glob cycle keeps the bottom it saw, so a
    /// name reached through the cycle is not found on demand.
    CachesOpenCycle,
}

/// Where a macro call's working memory was held ([`Par::call_scratch`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scratch {
    /// In the crate's own allocator, kept until the crate's names are done: the work was not
    /// run by the Par (the path before lane N5, and the control of its test).
    Kept,
    /// In a scratch the Par reset once the call's results were copied out.
    Reset,
}

/// A driver's scratch, as one piece of work takes it: [`Par::call_scratch`] by another name,
/// for work that has no `Par` at hand (one held body's solve, `crate::body_scope`).
pub type ScratchHook<'r> = &'r dyn Fn(&mut dyn FnMut(Arena<'_>)) -> Scratch;

impl Scratch {
    /// The hook of no driver: every piece of work runs in the caller's arena.
    pub fn kept(work: &mut dyn FnMut(Arena<'_>)) -> Scratch {
        let _ = work;
        Scratch::Kept
    }

    /// `work`'s answer, its working memory in `hook`'s scratch (reset once it returns), or in
    /// `home` when the hook kept none ([`Scratch::Kept`]). What `work` returns holds nothing of
    /// the scratch: its type names no lifetime of it. Use the result itself to decide
    /// whether work ran, so even a hook that skips or repeats the callback runs it once.
    pub fn run<T>(hook: ScratchHook<'_>, home: Arena<'_>, mut work: impl FnMut(Arena<'_>) -> T) -> T {
        let mut out = None;
        hook(&mut |scratch| {
            if out.is_none() {
                out = Some(work(scratch));
            }
        });
        match out {
            Some(answer) => answer,
            None => work(home),
        }
    }
}

#[cfg(test)]
#[test]
fn scratch_work_runs_once_even_if_the_hook_misreports_it() {
    let home = blaze_own::testing::arena();
    let mut calls = 0;
    Scratch::run(&|_| Scratch::Reset, home, |_| calls += 1);
    assert_eq!(calls, 1);
    Scratch::run(&|step| {
        step(home);
        step(home);
        Scratch::Kept
    }, home, |_| calls += 1);
    assert_eq!(calls, 2);
}

/// The stretches of one crate's solve finer than a [`Stage`] ([`Par::names_part`]), in the
/// order a solve passes them; `Outside` and `Run` repeat once per round of made modules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NamesPart {
    /// Inside [`Stage::Files`]: the module tree walked over the files read so far.
    Walk,
    /// Inside [`Stage::Files`]: the files a walk named read and outlined.
    Outline,
    /// Inside [`Stage::Files`]: a one-group solve handed the module tree record found its
    /// inputs moved (a member in no row, a file gone, rows, lines, exports or macros not the
    /// record's) and makes the tree again from the files (tree_record.rs: the stated path).
    TreeAgain,
    /// The files' blocks made modules, before the cell core.
    Blocks,
    /// The cell core loaded: the module tree and the members' texts.
    Load,
    /// The modules outside a one-group solve's members filled from their groups' records.
    Outside,
    /// The cells decided (expansions included).
    Run,
    /// Every module's scope written from the decided cells.
    Scopes,
    /// The crate's groups found (`Par::names_groups`).
    Groups,
    /// Inside [`Stage::Publish`], after the root's exports and the refused calls: each group's
    /// record written over the final scopes.
    Records,
}

/// The stretches of one crate's solve, in the order a solve passes them ([`Par::stage`]).
/// `Expand` is entered from `Solve` and returns to it, once per macro call expanded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Stage {
    /// A try starts: the handed crates' records are gathered and the local graph is made. A
    /// try that ends in a `Need` is followed by another `Try` of the same crate, never `Done`.
    Try,
    /// Files read, outlined and walked into the module tree.
    Files,
    /// Each walked module's own text lowered to declarations; the crate root planned.
    Lower,
    /// The declaration records written and read back; the module chains.
    Decls,
    /// Imports and macro paths solved to a fixed point (expansion excluded).
    Solve,
    /// One macro call expanded: the macro run, its output outlined and lowered.
    Expand,
    /// After the solve: exports published, tables merged.
    Publish,
    /// The exports and inner records written.
    Write,
    /// The read list encoded and handed to the store with the two records.
    ReadList,
    /// The names record encoded and handed to the store.
    NamesRecord,
    /// The items record encoded and handed to the store.
    ItemsRecord,
    /// The crate's kept expansions written as one set and handed to the store.
    ExpansionsRecord,
    /// The crate's own exports record decoded for its dependents.
    Decode,
    /// The crate is done on this thread.
    Done,
}

impl Stage {
    /// Every stage, in [`Stage`]'s order: `ALL[s as usize] == s`.
    pub const ALL: [Stage; 14] = [
        Stage::Try,
        Stage::Files,
        Stage::Lower,
        Stage::Decls,
        Stage::Solve,
        Stage::Expand,
        Stage::Publish,
        Stage::Write,
        Stage::ReadList,
        Stage::NamesRecord,
        Stage::ItemsRecord,
        Stage::ExpansionsRecord,
        Stage::Decode,
        Stage::Done,
    ];
}

/// The parts of one macro call's expansion ([`Stage::Expand`]), in the order a call passes
/// them ([`Par::expand_part`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum ExpandPart {
    /// The call and its macro found in the crate's tables, or asked of the defining crate.
    Find,
    /// The call's key made from its text and looked up in the crate's kept expansions
    /// ([`crate::expansions`]); on a hit its read list asked again and its record read back, and
    /// the call passes to [`ExpandPart::Render`] (size: the input's bytes).
    Kept,
    /// The definition: found prepared, or else its text lexed and its rules compiled.
    Define,
    /// The call's input text lexed into tokens (size: its bytes).
    LexInput,
    /// The call's shape taken from the input: an attribute's item, a derive's facts.
    Shape,
    /// A `macro_rules!` or `macro` run: matching and transcription (size: input tokens).
    RunRules,
    /// A function-like builtin run, its eager nested calls included (size: input tokens).
    RunBuiltin,
    /// A builtin derive or attribute run (size: input tokens).
    RunDerive,
    /// A proc macro run by the host (size: input tokens).
    RunProc,
    /// A fresh expansion written as its kept entry (size: tokens).
    Keep,
    /// The expansion's tokens written as text (size: tokens).
    Render,
    /// The text outlined: lexed and parsed again (size: its bytes).
    Outline,
    /// The outline lowered to declarations (size: the text's bytes).
    Lower,
    /// The expansion's modules made.
    Modules,
    /// The lowered tables merged into the run's.
    Tables,
    /// The blocks of the expansion's bodies that hold impls made modules.
    Blocks,
    /// The call's result stored for the solver.
    Store,
    /// The call is over.
    End,
}

impl ExpandPart {
    /// Every part, in [`ExpandPart`]'s order: `ALL[p as usize] == p`.
    pub const ALL: [ExpandPart; 18] = [
        ExpandPart::Find,
        ExpandPart::Kept,
        ExpandPart::Define,
        ExpandPart::LexInput,
        ExpandPart::Shape,
        ExpandPart::RunRules,
        ExpandPart::RunBuiltin,
        ExpandPart::RunDerive,
        ExpandPart::RunProc,
        ExpandPart::Keep,
        ExpandPart::Render,
        ExpandPart::Outline,
        ExpandPart::Lower,
        ExpandPart::Modules,
        ExpandPart::Tables,
        ExpandPart::Blocks,
        ExpandPart::Store,
        ExpandPart::End,
    ];
}

/// One thread.
pub struct Serial;

impl Par for Serial {
    fn map<T, F: Fn(usize) -> T>(&self, n: usize, f: F, out: &mut GuardedVec<'_, T>) {
        for at in 0..n {
            out.push(f(at));
        }
    }
}
