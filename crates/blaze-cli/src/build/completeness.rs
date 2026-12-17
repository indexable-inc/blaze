//! Coverage independent of call prediction, for JIT programs and export targets.

use blaze_ladder::front2::program::lazy::SharedLazyFront;
use blaze_ladder::front2::program::lazy::shared::{SingleflightClaim, TYPED_SINGLEFLIGHT_WAIT};
use blaze_ladder::front2::program::lazy::typed::is_local;
use blaze_ladder::front2::project::{BodyRef, ProjectWorld, Refused};
use blaze_ladder::front2::project_records::{Listing, list_crate_with};
use blaze_ladder::front2::source::NamesSource;
use blaze_ladder::run::make_one::NamesRecords;
use blaze_text::{PutDisplay as _, Show, Writes as _, show_with};
use bstd::{Cx, fs::{Dir, ReadWrite}, out::Out};

use crate::{body_types::TreesSeen, job_texts::Procs, run_names::{RunCrates, names_in}};
use crate::engine_start::StartError;
use crate::run_ids::{Checked, NotRunnable, ReadableRunIds, Runnable};
use crate::CliError;

use super::error::{ErrorText, Ignore};

#[derive(Default)]
pub(super) struct JitAuditReport {
    runnable: usize,
}

impl JitAuditReport {
    fn require(
        &mut self,
        item: blaze_typeck::ItemKey,
        checked: Result<Checked, NotRunnable>,
        proof: impl FnOnce() -> Result<Runnable, NotRunnable>,
    ) -> Result<(), NotRunnable> {
        // Even a coarse dependency proof cannot substitute for a workspace row.
        checked?.runs(item)?;
        proof()?;
        self.runnable += 1;
        Ok(())
    }
}

/// Enumerate functions from the program's names, independently of the RunIds
/// table. Iterating the table itself would make a missing row invisible.
/// Require a workspace check and the parent's proof for each listed function.
pub(super) fn audit_jit_runnability(
    names: NamesRecords<'_>,
    found: &crate::run_names::Found<'_>,
    ids: ReadableRunIds<'_>,
    alloc: blaze_own::Alloc<'static>,
) -> Result<JitAuditReport, CliError> {
    let mut report = JitAuditReport::default();
    let program = found.program().ok_or_else(|| CliError::Start(StartError::NoProgram))?;
    let frame = names.frame;
    let records = names.records;
    for (krate, unit) in program.closure_in(alloc).iter().enumerate() {
        if !unit.member || unit.toolchain {
            continue;
        }
        // Listing::Fns excludes declarations without a body, including
        // required trait methods, just as the whole-program walk does.
        let listed = list_crate_with(records, krate, Listing::Fns, alloc);
        for entry in listed.iter() {
            crate::check_cancelled()?;
            let Some(key) = crate::body_types::covered::body_key(records, entry.body) else {
                let shown = blaze_own::text::format(frame, core::format_args!("JIT audit cannot resolve listed body {:?}", entry.body));
                return Err(CliError::Start(StartError::BodyIds { shown: shown.as_str().into() }));
            };
            let item = blaze_ladder::front2::keys::checker_of(key);
            let checked = ids.checked(item).ok_or_else(|| NotRunnable::NoRow(ids.no_row(item)));
            if let Err(why) = report.require(item, checked, || ids.runnable(item)) {
                let (owner, name) = match entry.body {
                    BodyRef::Free(key) => (key, records.name_of(key).unwrap_or("<unnamed>")),
                    BodyRef::Member { container, name, .. } => (container, name),
                };
                let module = records.home_of(owner).and_then(|home| records.module_path(home)).unwrap_or("");
                let shown = blaze_own::text::format(
                    frame,
                    core::format_args!(
                        "JIT audit after {} runnable bodies: fn `{}::{}` ({:#x}): {why}",
                        report.runnable, module, name, item.0,
                    ),
                );
                return Err(CliError::Start(StartError::BodyIds { shown: shown.as_str().into() }));
            }
        }
        if let Some(why) = records.errors().first() {
            let shown = blaze_own::text::format(frame, core::format_args!("JIT audit could not list workspace functions: {why}"));
            return Err(CliError::Start(StartError::BodyIds { shown: shown.as_str().into() }));
        }
    }
    Ok(report)
}

#[cfg(test)]
mod jit_tests {
    use super::JitAuditReport;
    use crate::run_ids::{Checked, Missing, NotRunnable, RunIds};
    use blaze_typeck::ItemKey;

    #[test]
    fn listed_body_without_a_row_stops_the_audit() {
        let mut report = JitAuditReport::default();
        let ids = RunIds::empty_for_tests();
        let item = ItemKey(1);
        let absent = NotRunnable::NoRow(ids.no_row(item));
        assert_eq!(report.require(item, ids.checked(item).ok_or(absent), || Checked::Clean.runs(item)), Err(absent));
        assert_eq!(report.runnable, 0);
    }

    #[test]
    fn a_deferred_check_cannot_count_as_runnable() {
        let mut report = JitAuditReport::default();
        let proof = || Checked::Clean.runs(ItemKey(1));
        assert_eq!(report.require(ItemKey(1), Ok(Checked::Clean), proof), Ok(()));
        let deferred = Checked::Absent(Missing::NoRecord);
        assert_eq!(report.require(ItemKey(1), Ok(deferred), proof), Err(NotRunnable::Checked(deferred)));
        assert_eq!(report.runnable, 1);
    }
}

#[derive(Default)]
pub(super) struct Stats {
    pub target_bodies_total: usize,
    pub claimed_and_typed: usize,
    pub reused: usize,
    pub timed_out: usize,
    pub errors: usize,
}

pub(super) struct Drain<'a> {
    pub root: &'a Dir<ReadWrite>,
    pub crates: RunCrates<'a>,
    pub package: &'a str,
    pub shared: &'a SharedLazyFront,
    pub impl_shelf: Option<&'a dyn blaze_ladder::front2::buckets::ShelfSource>,
    pub err: &'a Out,
    pub heap: &'static blaze_own::Heap,
}

struct Claim<'a> {
    shared: &'a SharedLazyFront,
    key: blaze_typeck::ItemKey,
}

impl Drop for Claim<'_> {
    fn drop(&mut self) {
        self.shared.abandon_typed_claim(self.key);
    }
}

impl<'a> Drain<'a> {
    pub(super) fn run<'c>(&'c self, cx: &'c Cx, procs: Procs<'c>) -> Result<Stats, ErrorText>
    where
        'a: 'c,
    {
        let alloc = self.heap.alloc();
        let frame = cx.frame();
        let seen: &TreesSeen = frame.alloc(TreesSeen::default());
        let names = match names_in(cx, self.root, self.crates, procs, seen, self.impl_shelf, frame) {
            Ok(names) => names,
            Err(why) => {
                let text = ErrorText::show(show_with(|out| _ = out.str("opening names: ").put_display(&why)), frame, alloc);
                bstd::error::ignored(why, Ignore::KeptAsWords);
                return Err(text);
            }
        };
        let target_crates = with alloc = alloc {
            let mut targets = crate::guarded::Scratch::new();
            targets.extend_from_iter(self.crates.package_crates(self.package));
            targets
        };
        let stats = drain_records(
            cx,
            names.records,
            names.lang_crates,
            names.body_sources,
            frame,
            target_crates.as_slice(),
            self.shared,
            self.err,
            alloc,
        )?;
        let errors = names.records.errors();
        if !errors.is_empty() {
            let shown = show_with(|out| {
                out.str("reading the target's body sources:");
                for error in errors.iter() {
                    out.str("\n  ").put_display(error);
                }
            });
            return Err(ErrorText::show(shown, frame, alloc));
        }
        Ok(stats)
    }
}

#[expect(clippy::too_many_arguments, reason = "isolates ProjectWorld lifetime from TreesSeen/Procs borrow in Drain::run")]
fn drain_records<'n>(
    cx: &Cx,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    lang_crates: &[usize],
    body_sources: Option<&'n dyn blaze_ladder::front2::body_host::BodySources>,
    frame: &'n bstd::mem::Frame,
    target_crates: &[usize],
    shared: &SharedLazyFront,
    err: &Out,
    alloc: blaze_own::Alloc<'static>,
) -> Result<Stats, ErrorText> {
    let mut stats = Stats::default();
    let mut world = match ProjectWorld::from_records(records, frame, lang_crates, alloc) {
        Ok(world) => world,
        Err(why) => {
            return Err(ErrorText::show(show_with(|out| _ = out.str("opening the body world: ").put_display(&why)), frame, alloc));
        }
    };
    if let Some(sources) = body_sources {
        world.set_body_sources(sources);
    }
    for &krate in target_crates {
        let roots = list_crate_with(records, krate, Listing::FnsAndInitializers, alloc);
        for root in roots.iter() {
            if let Err(why) = crate::check_cancelled() {
                let text = ErrorText::show(show_with(|out| _ = out.put_display(&why)), frame, alloc);
                bstd::error::ignored(why, Ignore::KeptAsWords);
                return Err(text);
            }
            let reached = world.each_from(core::slice::from_ref(root), alloc, |world, body| {
                check_one_body(world, body, shared, alloc, &mut stats)
            });
            for one in reached.iter() {
                let (types, borrows) = one.got.as_ref().map_err(|(key, why)| {
                    ErrorText::format(format_args!("decoding shared typed body {key:?}: {why}"), alloc)
                })?;
                report_verdicts(cx, err, one.listed, types, borrows, alloc, &mut stats)?;
            }
        }
    }
    Ok(stats)
}

fn check_one_body<'n>(
    world: &mut ProjectWorld<'n, &'n blaze_ladder::front2::source::Records<'n>>,
    body: blaze_ladder::front2::project::BodyRef<'n>,
    shared: &SharedLazyFront,
    alloc: blaze_own::Alloc<'static>,
    stats: &mut Stats,
) -> Result<
    (blaze_ladder::front2::project::BodyVerdict<'static>, blaze_ladder::front2::borrows::BorrowVerdict<'static>),
    (blaze_typeck::ItemKey, blaze_typeck::checked_record::CheckedRecordError),
> {
    let key = world.body_key(body).filter(|&key| !is_local(key));
    let mut claim = None;
    if let Some(key) = key {
        match shared.claim_or_wait_typed(key, TYPED_SINGLEFLIGHT_WAIT) {
            SingleflightClaim::Hit(bytes) | SingleflightClaim::WaitedHit(bytes) => {
                let checked = blaze_typeck::checked_record::decode(bytes.as_slice(), alloc)
                    .map_err(|why| (key, why))?;
                // A valid record can still require fresh type-driven lowering.
                if let Some(pair) = world.check_borrows_from_checked(body, &checked, alloc) {
                    stats.reused += 1;
                    return Ok(pair);
                }
            }
            SingleflightClaim::Claimed => {
                claim = Some(Claim { shared, key });
            }
            SingleflightClaim::TimedOut => stats.timed_out += 1,
        }
    }
    let pair = world.check_borrows(body, alloc);
    if let Some(claim) = claim {
        if pair.0.is_clean() && pair.0.undecided.is_empty() && pair.1.is_clean() {
            if let Some(Ok(bytes)) = &pair.0.typed {
                stats.claimed_and_typed += 1;
                // A concurrent publisher may already have inserted this body.
                let _first = shared.put_typed_bytes(claim.key, bytes.as_slice());
            }
        }
    }
    Ok(pair)
}

fn emit_line(cx: &Cx, err: &Out, message: impl Show, alloc: blaze_own::Alloc<'static>) -> Result<(), ErrorText> {
    if let Err(why) = err.line(cx, message) {
        let text = ErrorText::show(show_with(|out| _ = out.put_display(&why)), cx.frame(), alloc);
        bstd::error::ignored(why, Ignore::KeptAsWords);
        return Err(text);
    }
    Ok(())
}

fn report_verdicts<'n>(
    cx: &Cx,
    err: &Out,
    listed: blaze_ladder::front2::project_records::Listed<'n>,
    types: &blaze_ladder::front2::project::BodyVerdict<'static>,
    borrows: &blaze_ladder::front2::borrows::BorrowVerdict<'static>,
    alloc: blaze_own::Alloc<'static>,
    stats: &mut Stats,
) -> Result<(), ErrorText> {
    // The initializer listing also contains declarations such as required trait
    // constants. Lowering identifies those by their explicit NoBody result.
    if matches!(types.refused, Some(Refused::NoBody)) {
        return Ok(());
    }
    stats.target_bodies_total += 1;
    if types.is_clean() && types.undecided.is_empty() && borrows.is_clean() {
        return Ok(());
    }
    stats.errors += 1;
    let heading = show_with(|out| {
        out.str("error: target completeness check failed for ");
        match listed.body {
            BodyRef::Free(key) => out.put_display(&key),
            BodyRef::Member { container, name, .. } => out.put_display(&container).str("::").str(name),
        };
        if let Some(at) = listed.at {
            out.str(" at file ").int(at.file).str(", byte ").int(at.start);
        }
    });
    emit_line(cx, err, heading, alloc)?;
    for diag in types.diagnostics.iter() {
        emit_line(cx, err, show_with(|out| _ = out.str("  ").str(diag.code).str(" at ").int(diag.start).str("..").int(diag.end).str(" ").str(diag.text.as_str())), alloc)?;
    }
    for diag in types.undecided.iter() {
        emit_line(cx, err, show_with(|out| _ = out.str("  ").str(diag.cause).str(" at ").int(diag.start).str("..").int(diag.end).str(" ").str(diag.text.as_str())), alloc)?;
    }
    for diag in borrows.findings.iter() {
        emit_line(cx, err, show_with(|out| _ = out.str("  ").str(diag.code).str(" at ").int(diag.start).str("..").int(diag.end).str(" ").str(diag.text)), alloc)?;
    }
    if let Some(why) = &types.refused {
        emit_line(cx, err, show_with(|out| _ = out.str("  type check refused: ").str(why.text())), alloc)?;
    }
    for gap in types.gaps.iter() {
        emit_line(cx, err, show_with(|out| _ = out.str("  type check gap: ").put_display(gap)), alloc)?;
    }
    if let Some(why) = &borrows.refused {
        emit_line(cx, err, show_with(|out| _ = out.str("  borrow check refused: ").put_display(why)), alloc)?;
    }
    Ok(())
}
