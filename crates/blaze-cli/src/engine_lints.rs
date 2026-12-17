//! The `Lints` stage of `blaze engine-check` (docs/plan/design/lints-stage.md, D135): ONE
//! task a FILE, every selected token rule in one walk of each unit it relints, its record the
//! file's units' keys with their findings SPARSE (rule 77): a clean unit holds no row and no
//! record of its own.
//!
//! THE PLAN, from text: one `Lint` task an outline that lists lint units (lints.rs `parts_in`:
//! unit 0 the file with its top-level items as holes, one unit an outline entry with its children
//! as holes, each a `Lint` part keyed by what its pass reads, lints.rs `Structural`; then the
//! file's own `Lint` part over them, lints.rs `file_part`), in `Phase { stage: Lints, wave: 0 }`,
//! named by its file ([`crate::lints::file_lints_name`]), its source the file part's (every
//! unit's name and key) with the selected rule set's id and the edition folded in ([`plan`]). The
//! files outlined are the members' (found forward from their crate roots), so only workspace
//! members are linted. A replay of a file whose units' keys all stand enters nothing, and the
//! answer holds one lint row a file, however many items it has.
//!
//! THE TASK, on the pool: its file's text read once and checked against the id its outline's key
//! was made from, NOT outlined again (its entries and chains read in place from the planner's
//! outline record, [`lint_text`]); its units listed from the outline's `Lint` parts. A unit whose
//! name and key the file's last lint record lists (under the same tool, rule set and edition)
//! is valid by its key: its findings are copied from that record, it is not linted (a function
//! of its key alone, so the copy is the bytes a relint would make: rule 26, tested). Every other
//! unit is linted by blaze-lint in one pass over its own text (lints.rs `lint_units_in`: its
//! ancestors walked for its scope, a file of many relinted units split into batches on the pool;
//! blaze-lint lib.rs: one lex, each token dispatched to the rules registered for its kind). The
//! last record is a memo, not a read: nothing in the result depends on whether it was there.
//!
//! THE RECORD ([`file_record`]): its payload the form [`FILE_FORM`], what it was made under
//! ([`Under`]: the `Lint` tool, the rule set's id, the edition), every unit's name and key in
//! name order, then each unit WITH findings (its place in that list, its item's chain, each
//! finding's rule number, range of the unit's own text and words, then the engine's findings
//! with their fixes, lints.rs `payload`): whole in the payload, as the store keeps a `Lint` row's
//! record (no drive findings); this request's drive findings are those units' findings in that
//! order, for its lines. A unit in the key list and not in the findings list is clean. Its row: `WHOLE` defined
//! at the record's out (a digest of what prints and the fixes, never of a key or a cost), no
//! read, its findings' count.
//!
//! THE LINES: each finding an own-placed entry (engine_lines.rs `PLACED_OWN`): its unit's item by
//! its chain (none for the file's unit), its children's lengths given back from today's outline
//! when printed; no level is stored (rule 81): the printer gives each the level `shown.lints`
//! says. What the jobs read is counted in the profile (lints.rs `LintCounts`).

use core::num::NonZeroU32;
use core::sync::atomic::{AtomicU64, Ordering};

use blaze_drive::{Kind, Locate, Name, Part, TaskFailure, Why};
use blaze_engine::{Buffer, Done, Phase, Planned, SVec, Stage, Task};
use blaze_ids::{ContentId, Hasher};
use blaze_lint::{Cost, Rule, RuleSet};
use blaze_own::SharedAlloc;
use bstd::clock::Clock;
use bstd::cx::Cx;
use bstd::fs::{Dir, ReadWrite};
use bstd::mem::{Frame, Tag};
use bstd::path::Path;
use bstd::sync::CachePadded;
use std::alloc::Global;

use crate::CliError;
use crate::engine_check::EngineCheckError;
use crate::engine_lines::Lines;
use crate::engine_tasks::{Outlined, WHOLE, edition_source};
use crate::lints::{AskedUnit, LintCounts};
use crate::work::{self, Record};

/// A file's lint job's frame: its text, its outline's entries, its units' scopes and findings.
const LINTS_FRAME: usize = 1 << 28;

/// Maximum relinted (`asked`) unit count for running a single-file lint job inline on the
/// coordinator's frame without spawning a pool worker or reserving a 256 MiB [`LINTS_FRAME`].
const INLINE_ASKED_MAX: usize = 256;

/// Minimum task count in a multi-file lint phase before workers claim chunks of
/// [`LINT_CLAIM_CHUNK`] files per atomic `fetch_add` (cuts bus traffic on 128 cores by 4x).
const LINT_CHUNK_THRESHOLD: usize = 64;

/// Maximum files claimed per atomic `fetch_add` on the parallel lint cursor.
const LINT_CLAIM_CHUNK: usize = 4;

/// Files claimed per atomic `fetch_add` for `task_count` files across `worker_count` workers:
/// `1` below [`LINT_CHUNK_THRESHOLD`], otherwise up to [`LINT_CLAIM_CHUNK`] without starving
/// workers when `task_count < worker_count * LINT_CLAIM_CHUNK`.
fn lint_claim_chunk(task_count: usize, worker_count: usize) -> usize {
    if task_count < LINT_CHUNK_THRESHOLD {
        return 1;
    }
    let per_worker = task_count / worker_count.max(1);
    per_worker.clamp(1, LINT_CLAIM_CHUNK)
}

/// 3: one task a FILE (lints.rs `file_part`), its source the file part's; 2: one task a unit, its
/// record ranges of its own text; 1: ranges of its whole text, holes and all.
const SOURCE_DOMAIN: &str = "blaze-cli engine lint task source 3";

/// The form of a file's lint record's payload ([`file_record`]). A record of another form is
/// refused by name when it is read back ([`Prior::of`]), never taken as no record (rule 3).
const FILE_FORM: &[u8; 4] = b"BLF1";

/// The out of a file's lint record ([`file_record`]).
const FILE_OUT_DOMAIN: &str = "blaze-cli engine lint file out 1";

/// What refuses a lint task here (rule 19).
const RULE: &str = "blaze-cli engine_lints.rs";

/// One `Lint` task for each outline (sorted by name) that lists its file's `Lint` part, whatever
/// the step's rule set: the set a unit runs is the step's joined with what its file's marks add
/// (lints.rs `lint_units_in`, blaze-lint `RootMarks::rules`), so an empty step set is no reason
/// to skip a file that denies a lint or is a sans-IO core. The marks are not in the outline's
/// record, so the plan cannot tell those files apart here; an unmarked file under an empty set
/// makes a record of no findings, kept by its key after the first run.
/// Its source (rule 21): the file part's (every unit's name and key, lints.rs `file_part`; a
/// unit's key holds its marks' key), the rule set's id (a change of the step or of `lints-add`
/// relints every unit and nothing else) and the edition.
pub(crate) fn rules_with_unsafe_policy(mut rules: RuleSet, policy: crate::names::UnsafePolicy) -> RuleSet {
    if policy.forbids_non_blessed() {
        rules = rules.with(Rule::UnsafeDisallowed);
    }
    rules
}

const EDITION_RULES: RuleSet = RuleSet::only(&Rule::BLAZE_EDITION);

fn rule_key(rules: Option<&RuleSet>) -> [u8; 32] {
    rules.map_or_else(
        || ContentId::of("blaze-cli mandatory edition lint rules", &EDITION_RULES.id()).0,
        RuleSet::id,
    )
}

pub(crate) fn plan<'h>(outlined: &[Outlined<'_>], external: &[Name], rules: Option<&RuleSet>, alloc: SharedAlloc<'h>) -> SVec<'h, Planned> {
    let mut planned = SVec::new_in(alloc);
    let set = rule_key(rules);
    for one in outlined.iter() {
        let blaze_edition = work::FileEdition::from_byte(one.edition).map_or(false, |edition| edition.blaze.is_some());
        if !blaze_edition && (rules.is_none() || external.binary_search(&one.name).is_ok()) {
            continue;
        }
        let Ok(record) = &one.made else { continue };
        let name = crate::lints::file_lints_name(crate::signature::SignatureFile::new(&one.path).subject());
        let Ok(at) = record.parts.binary_search_by_key(&name, |part| part.name) else { continue };
        let Locate::Source(whole) = record.parts[at].locate else { continue };
        let mut h = Hasher::new(SOURCE_DOMAIN);
        h.update(&whole.0).update(&set);
        planned.push(Planned { name, phase: Phase::new(Stage::Lints, 0), source: edition_source(h.finish(), one.edition), file: one.name });
    }
    planned.sort_unstable_by_key(|one| one.name);
    planned.dedup_by_key(|one| one.name);
    planned
}

/// What a file's lint record is made under, beside its units' keys: a unit's findings are a
/// function of its key and these (the code that lints, the rule set, the edition the text is
/// lexed in), so a unit is kept from a last record only when they are equal ([`Prior`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Under {
    /// The `Lint` kind's tool (home.rs `tools`: the producer's identity).
    pub(crate) tool: ContentId,
    /// The selected rule set's id (blaze-lint `RuleSet::id`).
    pub(crate) rules: [u8; 32],
    pub(crate) edition: u8,
}

/// One unit of a file as its outline lists it: its `Lint` part's name, key and place.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct UnitPart {
    pub(crate) name: Name,
    pub(crate) key: ContentId,
    pub(crate) place: u32,
}

/// The units an outline's `parts` list, but the file's own `Lint` part `whole`, in name order
/// (the parts are sorted by name, work.rs `outline_file`).
pub(crate) fn units_of(parts: &[Part], whole: Name) -> std::vec::Vec<UnitPart, Global> {
    let mut units = std::vec::Vec::new_in(Global);
    for part in parts.iter() {
        if part.name.kind != Kind::Lint || part.name == whole {
            continue;
        }
        if let Locate::Source(key) = part.locate {
            units.push(UnitPart { name: part.name, key, place: part.place });
        }
    }
    units
}

/// One unit with findings, as a file's lint record holds it: its name, its item's chain (`None`
/// for the file's unit), its drive findings (rule, own start, own end, and its words' run in
/// `words`) and the engine's findings with their fixes (lints.rs `payload`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Found {
    pub(crate) name: Name,
    pub(crate) chain: Option<u64>,
    pub(crate) findings: blaze_own::Vec<(u16, u32, u32, usize, usize), Global>,
    pub(crate) words: blaze_own::Vec<u8, Global>,
    pub(crate) fixes: blaze_own::Vec<u8, Global>,
}

/// One found-unit slice inside a validated `"BLF1"` payload (`Prior::raw`), zero-copy borrowed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct PriorFound {
    name: Name,
    chain: Option<u64>,
    /// Byte range inside `Prior::raw` starting at `chain_present: u8` through the end of `fixes`.
    body_start: usize,
    body_end: usize,
}

/// A file's last lint record, validated once into a single flat buffer ([`Prior::of`]): what it
/// was made under, zero-copy `(Name, ContentId)` lookup into `raw`, and byte-slice indices for
/// the units with findings (zero per-unit `Global` `Vec` clones on unchanged units).
pub(crate) struct Prior {
    under: Under,
    raw: std::vec::Vec<u8>,
    units_at: usize,
    units_len: usize,
    found: std::vec::Vec<PriorFound>,
}

/// Why a last lint record could not be read back (rule 19): its task is refused with it.
const UNFORMED: &str = "its file's last lint record is not of this form (engine_lints.rs `FILE_FORM`)";
const UNREAD: &str = "its file's last lint record ends inside a field or lists a unit it does not hold (engine_lints.rs `Prior::of`)";

/// Little-endian fields read off a payload, each length checked.
struct Fields<'b> {
    bytes: &'b [u8],
}

impl<'b> Fields<'b> {
    fn take(&mut self, n: usize) -> Result<&'b [u8], &'static str> {
        if self.bytes.len() < n {
            return Err(UNREAD);
        }
        let (head, rest) = self.bytes.split_at(n);
        self.bytes = rest;
        Ok(head)
    }

    fn id(&mut self) -> Result<[u8; 32], &'static str> {
        self.take(32)?.try_into().map_err(|_| UNREAD)
    }

    fn read_u8(&mut self) -> Result<u8, &'static str> {
        Ok(self.take(1)?[0])
    }

    fn read_u32(&mut self) -> Result<u32, &'static str> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().map_err(|_| UNREAD)?))
    }

    fn read_u64(&mut self) -> Result<u64, &'static str> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().map_err(|_| UNREAD)?))
    }
}

impl Prior {
    /// Zero-copy lookup of unit `idx` (`(Name, ContentId)`) directly inside `self.raw`.
    fn unit_at(&self, idx: usize) -> Option<(Name, ContentId)> {
        if idx >= self.units_len {
            return None;
        }
        let at = self.units_at.checked_add(idx.checked_mul(64)?)?;
        let slice = self.raw.get(at..at.checked_add(64)?)?;
        let subject: [u8; 32] = slice.get(0..32)?.try_into().ok()?;
        let key: [u8; 32] = slice.get(32..64)?.try_into().ok()?;
        Some((Name::new(Kind::Lint, ContentId(subject)), ContentId(key)))
    }

    /// Zero-copy borrowed `"BLF1"` entry body (`chain_present..end_of_fixes`) for `entry`.
    fn found_body(&self, entry: &PriorFound) -> Option<&[u8]> {
        self.raw.get(entry.body_start..entry.body_end)
    }

    /// `record` (a file's lint record, [`file_record`]'s) read back: every field checked once,
    /// keeping only the validated flat payload buffer and byte ranges of units with findings
    /// (zero per-unit `Global` `Vec` allocations).
    pub(crate) fn of<A: core::alloc::Allocator + Copy>(record: &Record<A>) -> Result<Prior, &'static str> {
        let payload = record.payload_bytes().map_err(|_| UNREAD)?;
        let mut at = Fields { bytes: payload };
        if at.take(4).map_err(|_| UNFORMED)? != FILE_FORM {
            return Err(UNFORMED);
        }
        let under = Under { tool: ContentId(at.id()?), rules: at.id()?, edition: at.read_u8()? };
        let count = usize::try_from(at.read_u32()?).map_err(|_| UNREAD)?;
        let units_at = payload.len().saturating_sub(at.bytes.len());
        let units_bytes = count.checked_mul(64).ok_or(UNREAD)?;
        let _ = at.take(units_bytes)?;
        let with = usize::try_from(at.read_u32()?).map_err(|_| UNREAD)?;
        // Even an empty unit carries an index, a chain flag and value, and two counts.
        if with > at.bytes.len() / (4 + 1 + 8 + 4 + 4) {
            return Err(UNREAD);
        }
        let mut found = std::vec::Vec::new();
        found.try_reserve_exact(with)
            .map_err(|_| "cannot allocate prior lint findings")?;
        for _ in 0..with {
            let unit = usize::try_from(at.read_u32()?).map_err(|_| UNREAD)?;
            if unit >= count {
                return Err(UNREAD);
            }
            let unit_off = units_at.checked_add(unit.checked_mul(64).ok_or(UNREAD)?).ok_or(UNREAD)?;
            let subject: [u8; 32] = payload.get(unit_off..unit_off.checked_add(32).ok_or(UNREAD)?)
                .ok_or(UNREAD)?.try_into().map_err(|_| UNREAD)?;
            let name = Name::new(Kind::Lint, ContentId(subject));
            let body_start = payload.len().saturating_sub(at.bytes.len());
            let chain = match at.read_u8()? {
                0 => {
                    at.read_u64()?;
                    None
                }
                1 => Some(at.read_u64()?),
                _ => return Err(UNREAD),
            };
            let findings = usize::try_from(at.read_u32()?).map_err(|_| UNREAD)?;
            for _ in 0..findings {
                let _ = at.take(2)?;
                let _ = at.read_u32()?;
                let _ = at.read_u32()?;
                let words = usize::try_from(at.read_u32()?).map_err(|_| UNREAD)?;
                let _ = at.take(words)?;
            }
            let fixes = usize::try_from(at.read_u32()?).map_err(|_| UNREAD)?;
            let _ = at.take(fixes)?;
            let body_end = payload.len().saturating_sub(at.bytes.len());
            found.push(PriorFound { name, chain, body_start, body_end });
        }
        if !at.bytes.is_empty() {
            return Err(UNREAD);
        }
        let raw = payload.to_vec();
        Ok(Prior { under, raw, units_at, units_len: count, found })
    }
}

/// Either a zero-copy kept unit borrowed directly from [`Prior::raw`], or a freshly linted unit.
enum MergedFound<'p> {
    Kept { name: Name, chain: Option<u64>, body: &'p [u8] },
    Fresh(Found),
}

impl MergedFound<'_> {
    fn name(&self) -> Name {
        match self {
            MergedFound::Kept { name, .. } => *name,
            MergedFound::Fresh(one) => one.name,
        }
    }
}

/// Zero-copy builder of a file's lint record over both borrowed kept units and freshly linted
/// units: emits byte-for-byte identical `"BLF1"` payloads, `out` digests, findings, and messages
/// to [`file_record`] without cloning unchanged units into `Global`.
fn file_record_merged(
    name: Name,
    under: &Under,
    units: &[UnitPart],
    found: &[MergedFound<'_>],
) -> Result<(Record<Global>, std::vec::Vec<(Option<u64>, usize, usize), Global>), &'static str> {
    let mut made = Record::new_in(name, Global);
    let mut placed = std::vec::Vec::with_capacity_in(found.len(), Global);
    let payload = &mut *made.payload;
    let units_u32 = u32::try_from(units.len()).map_err(|_| "a file of more lint units than a record counts")?;
    let found_u32 = u32::try_from(found.len()).map_err(|_| "a file of more found lint units than a record counts")?;
    let size = units.len().checked_mul(64).and_then(|n| n.checked_add(77)).ok_or("lint directory size overflow")?;
    payload.try_reserve(size).map_err(|_| "cannot allocate lint directory")?;
    payload.extend_from_slice(FILE_FORM);
    payload.extend_from_slice(&under.tool.0);
    payload.extend_from_slice(&under.rules);
    payload.push(under.edition);
    payload.extend_from_slice(&units_u32.to_le_bytes());
    for unit in units.iter() {
        payload.extend_from_slice(&unit.name.subject.0);
        payload.extend_from_slice(&unit.key.0);
    }
    payload.extend_from_slice(&found_u32.to_le_bytes());
    let mut out = Hasher::new(FILE_OUT_DOMAIN);
    for entry in found.iter() {
        let entry_name = entry.name();
        let unit = units
            .binary_search_by_key(&entry_name, |unit| unit.name)
            .map_err(|_| "a lint unit with findings its file's outline does not list")?;
        let unit_u32 = u32::try_from(unit).map_err(|_| "a file of more lint units than a record counts")?;
        payload.extend_from_slice(&unit_u32.to_le_bytes());
        match entry {
            MergedFound::Kept { name: kept_name, chain, body } => {
                payload.extend_from_slice(body);
                let mut at = Fields { bytes: body };
                let chain_flag = at.read_u8()?;
                let chain_val = at.read_u64()?;
                let findings_count = at.read_u32()?;
                out.update(&kept_name.subject.0)
                    .update(&[chain_flag])
                    .update(&chain_val.to_le_bytes())
                    .update(&findings_count.to_le_bytes());
                let from = made.findings.len();
                for _ in 0..findings_count {
                    let rule_bytes = at.take(2)?;
                    let rule = u16::from_le_bytes([rule_bytes[0], rule_bytes[1]]);
                    let start = at.read_u32()?;
                    let end = at.read_u32()?;
                    let words_len = at.read_u32()?;
                    let words = at.take(usize::try_from(words_len).map_err(|_| UNREAD)?)?;
                    out.update(rule_bytes)
                        .update(&start.to_le_bytes())
                        .update(&end.to_le_bytes())
                        .update(&words_len.to_le_bytes())
                        .update(words);
                    let msg_at = made.messages.len();
                    made.messages.extend_from_slice(words);
                    made.findings.push((rule, start, end, msg_at, made.messages.len()));
                }
                let fixes_len = at.read_u32()?;
                let fixes = at.take(usize::try_from(fixes_len).map_err(|_| UNREAD)?)?;
                out.update(&fixes_len.to_le_bytes()).update(fixes);
                placed.push((*chain, from, made.findings.len()));
            }
            MergedFound::Fresh(one) => {
                payload.push(u8::from(one.chain.is_some()));
                payload.extend_from_slice(&one.chain.unwrap_or(0).to_le_bytes());
                let findings_u32 = u32::try_from(one.findings.len()).map_err(|_| "a lint unit of more findings than a record counts")?;
                payload.extend_from_slice(&findings_u32.to_le_bytes());
                out.update(&one.name.subject.0)
                    .update(&[u8::from(one.chain.is_some())])
                    .update(&one.chain.unwrap_or(0).to_le_bytes())
                    .update(&findings_u32.to_le_bytes());
                let from = made.findings.len();
                for &(rule, start, end, w_from, w_to) in one.findings.iter() {
                    let words = one.words.get(w_from..w_to).ok_or("a lint finding's words past its unit's")?;
                    let words_u32 = u32::try_from(words.len()).map_err(|_| "a lint finding's words past 4 GiB")?;
                    payload.extend_from_slice(&rule.to_le_bytes());
                    payload.extend_from_slice(&start.to_le_bytes());
                    payload.extend_from_slice(&end.to_le_bytes());
                    payload.extend_from_slice(&words_u32.to_le_bytes());
                    payload.extend_from_slice(words);
                    out.update(&rule.to_le_bytes())
                        .update(&start.to_le_bytes())
                        .update(&end.to_le_bytes())
                        .update(&words_u32.to_le_bytes())
                        .update(words);
                    let msg_at = made.messages.len();
                    made.messages.extend_from_slice(words);
                    made.findings.push((rule, start, end, msg_at, made.messages.len()));
                }
                let fixes_u32 = u32::try_from(one.fixes.len()).map_err(|_| "a lint unit's fixes past 4 GiB")?;
                payload.extend_from_slice(&fixes_u32.to_le_bytes());
                payload.extend_from_slice(&one.fixes);
                out.update(&fixes_u32.to_le_bytes()).update(&one.fixes);
                placed.push((one.chain, from, made.findings.len()));
            }
        }
    }
    made.out = out.finish();
    Ok((made, placed))
}

/// A file's lint record, named `name`, made under `under` over its `units` (name order) and the
/// units with findings `found` (name order, each one of `units`): the form [`FILE_FORM`] (see
/// the module docs), and each found unit's chain with the run of its findings in the record.
/// A function of its inputs alone: relinted or kept, a unit's [`Found`] is the same bytes, so
/// the record is (rule 26).
pub(crate) fn file_record(name: Name, under: &Under, units: &[UnitPart], found: &[Found]) -> Result<(Record<Global>, std::vec::Vec<(Option<u64>, usize, usize), Global>), &'static str> {
    let mut made = Record::new_in(name, Global);
    let mut placed = std::vec::Vec::with_capacity_in(found.len(), Global);
    // Written in place, the record's own payload (rule 11); its findings and messages beside.
    let payload = &mut *made.payload;
    payload.extend_from_slice(FILE_FORM);
    payload.extend_from_slice(&under.tool.0);
    payload.extend_from_slice(&under.rules);
    payload.push(under.edition);
    payload.extend_from_slice(&u32::try_from(units.len()).map_err(|_| "a file of more lint units than a record counts")?.to_le_bytes());
    for unit in units.iter() {
        payload.extend_from_slice(&unit.name.subject.0);
        payload.extend_from_slice(&unit.key.0);
    }
    payload.extend_from_slice(&u32::try_from(found.len()).map_err(|_| "a file of more found lint units than a record counts")?.to_le_bytes());
    let mut out = Hasher::new(FILE_OUT_DOMAIN);
    for one in found.iter() {
        let unit = units.binary_search_by_key(&one.name, |unit| unit.name).map_err(|_| "a lint unit with findings its file's outline does not list")?;
        payload.extend_from_slice(&u32::try_from(unit).map_err(|_| "a file of more lint units than a record counts")?.to_le_bytes());
        payload.push(u8::from(one.chain.is_some()));
        payload.extend_from_slice(&one.chain.unwrap_or(0).to_le_bytes());
        let findings = u32::try_from(one.findings.len()).map_err(|_| "a lint unit of more findings than a record counts")?;
        payload.extend_from_slice(&findings.to_le_bytes());
        // What prints and what `--fix` reads: never the unit's key or place.
        out.update(&one.name.subject.0).update(&[u8::from(one.chain.is_some())]).update(&one.chain.unwrap_or(0).to_le_bytes());
        out.update(&findings.to_le_bytes());
        let from = made.findings.len();
        for &(rule, start, end, w_from, w_to) in one.findings.iter() {
            let words = one.words.get(w_from..w_to).ok_or("a lint finding's words past its unit's")?;
            // In the payload too: the record is read back whole from the store, whose drive
            // record keeps no findings of a `Lint` row ([`Prior::of`]).
            payload.extend_from_slice(&rule.to_le_bytes());
            payload.extend_from_slice(&start.to_le_bytes());
            payload.extend_from_slice(&end.to_le_bytes());
            let len = u32::try_from(words.len()).map_err(|_| "a lint finding's words past 4 GiB")?;
            payload.extend_from_slice(&len.to_le_bytes());
            payload.extend_from_slice(words);
            out.update(&rule.to_le_bytes()).update(&start.to_le_bytes()).update(&end.to_le_bytes()).update(&len.to_le_bytes()).update(words);
            let at = made.messages.len();
            made.messages.extend_from_slice(words);
            made.findings.push((rule, start, end, at, made.messages.len()));
        }
        let fixes = u32::try_from(one.fixes.len()).map_err(|_| "a lint unit's fixes past 4 GiB")?;
        payload.extend_from_slice(&fixes.to_le_bytes());
        payload.extend_from_slice(&one.fixes);
        out.update(&fixes.to_le_bytes()).update(&one.fixes);
        placed.push((one.chain, from, made.findings.len()));
    }
    made.out = out.finish();
    Ok((made, placed))
}

/// One file's task as its job made it, all in `Global` (it crosses to the coordinator).
pub(crate) struct Made {
    pub(crate) name: Name,
    /// The planner may reconcile found files before these findings are placed.
    file: Name,
    /// Each found unit's item chain and the run of its findings in the record ([`file_record`]).
    placed: std::vec::Vec<(Option<u64>, usize, usize), Global>,
    /// Each unit this request linted, its item's name as written (`None` for the file's unit).
    relinted: std::vec::Vec<Option<blaze_own::String<Global>>>,
    /// The units the record lists.
    units: usize,
    /// What the relinted units' passes cost: their own tokens and each rule's sites.
    cost: (u64, Cost),
    pub(crate) record: Record<Global>,
}

/// One file's job as the worker made it ([`lint_text`]): its record and what the request keeps
/// of it.
pub(crate) struct FileLinted {
    pub(crate) record: Record<Global>,
    placed: std::vec::Vec<(Option<u64>, usize, usize), Global>,
    pub(crate) relinted: std::vec::Vec<Option<blaze_own::String<Global>>>,
    units: usize,
    cost: (u64, Cost),
}

/// One file's job, made on the coordinator: its task, what the worker reads
/// of the outline (its path, source and edition, its record's payload and parts in place: the
/// planner's outline, never made again), optional already-verified in-hand file bytes, and the
/// file's last lint record when there is one.
struct FileJob<'p> {
    task: Task,
    text: FileText<'p>,
    items: blaze_surface::FileItemsView<'p>,
    payload_len: usize,
    parts: &'p [Part],
    in_hand: Option<&'p [u8]>,
    prior: Option<&'p Prior>,
}

/// What one request's `Lints` stage saw, for the command's tests: each unit it linted as
/// `path::item` (`path` alone for a file's unit), sorted, the findings its files' records hold,
/// and what its file jobs read and lexed (lints.rs `LintCounts`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct LintsSeen {
    pub(crate) entered: std::vec::Vec<std::string::String, Global>,
    pub(crate) findings: u32,
    pub(crate) counts: LintCounts,
}

/// [`LintCounts`] summed from the stage's file jobs on any worker (the `Ready` driver's run
/// reads the stage, never writes it: [`LintsStage::lint_one`]). Padded to a full 128 B cache
/// line (`CachePadded`, rule 86) to eliminate false sharing with adjacent stage fields, and
/// skips atomic RMWs for zero counters. Each a sum, so its value is the same in any order the
/// jobs end; read after the jobs are joined.
struct Tally(CachePadded<[AtomicU64; 8]>);

impl Tally {
    const fn new() -> Tally {
        Tally(CachePadded::new([const { AtomicU64::new(0) }; 8]))
    }

    fn add(&self, counts: &LintCounts) {
        for (sum, value) in self.0.iter().zip(counts.row()) {
            if value != 0 {
                sum.fetch_add(value, Ordering::Relaxed);
            }
        }
    }

    fn get(&self) -> LintCounts {
        LintCounts::of_row(core::array::from_fn(|at| self.0[at].load(Ordering::Relaxed)))
    }
}

fn add_counts(into: &mut LintCounts, more: &LintCounts) {
    into.files_read = into.files_read.saturating_add(more.files_read);
    into.files_outlined = into.files_outlined.saturating_add(more.files_outlined);
    into.units_walked = into.units_walked.saturating_add(more.units_walked);
    into.units_linted = into.units_linted.saturating_add(more.units_linted);
    into.bytes_lexed = into.bytes_lexed.saturating_add(more.bytes_lexed);
    into.variants_gathered = into.variants_gathered.saturating_add(more.variants_gathered);
    into.heads_read = into.heads_read.saturating_add(more.heads_read);
    into.batches = into.batches.saturating_add(more.batches);
}

/// Iterates the `UnitPart`s of a file's outline `parts` (excluding the file's own `Lint` part
/// `whole`) without allocating on `Global`.
fn iter_units<'p>(parts: &'p [Part], whole: Name) -> impl Iterator<Item = UnitPart> + 'p {
    parts.iter().filter_map(move |part| {
        if part.name.kind != Kind::Lint || part.name == whole {
            return None;
        }
        match part.locate {
            Locate::Source(key) => Some(UnitPart { name: part.name, key, place: part.place }),
            Locate::File { .. } | Locate::Key(_) => None,
        }
    })
}

/// Counts how many units in `job` must actually be relinted under `under` (miss in `job.prior`)
/// and total unit count without heap allocation.
fn asked_and_total_count(job: &FileJob<'_>, under: &Under) -> (usize, usize) {
    let whole = job.task.planned.name;
    let Some(prior) = job.prior.filter(|prior| prior.under == *under) else {
        let total = iter_units(job.parts, whole).count();
        return (total, total);
    };
    let mut asked = 0usize;
    let mut total = 0usize;
    let mut pu = 0usize;
    for unit in iter_units(job.parts, whole) {
        total += 1;
        while matches!(prior.unit_at(pu), Some(entry) if entry.0 < unit.name) {
            pu += 1;
        }
        if !prior.unit_at(pu).map_or(false, |entry| entry.0 == unit.name && entry.1 == unit.key) {
            asked += 1;
        }
    }
    (asked, total)
}

/// The stage: the selected rules and the tool they run under, each entered file's last lint
/// record, command-scoped verified in-hand file bytes from outlining (eliminating redundant disk
/// reads and BLAKE3 re-hashes), each task's result and refusal.
pub(crate) struct LintsStage {
    rules: Option<RuleSet>,
    /// The `Lint` kind's tool ([`Under::tool`]).
    tool: ContentId,
    /// Each entered task's last record, read back, keyed by task name ([`LintsStage::remember`]).
    /// Never iterated into output (only looked up by task name), so O(1) insert/lookup preserves
    /// deterministic output (rule 25).
    priors: blaze_hash::Map<Name, Result<Prior, &'static str>, blaze_hash::BuildKeyHasher, Global>,
    /// Verified file bytes already read by `outline_one` during this request, keyed by `FileItems`
    /// name and guarded by its `edition_source` digest. Dropped in [`LintsStage::release_priors`].
    in_hand: blaze_hash::Map<Name, (ContentId, blaze_own::Arc<[u8], SharedAlloc<'static>>), blaze_hash::BuildKeyHasher, Global>,
    /// Each task entered and made, sorted by name after its phase.
    made: std::vec::Vec<Made, Global>,
    /// Each task refused, and why (rule 19).
    refused: std::vec::Vec<(Name, Why), Global>,
    /// What the file jobs read and lexed.
    counts: Tally,
}

impl LintsStage {
    pub(crate) fn new(rules: Option<RuleSet>, tool: ContentId) -> LintsStage {
        let g = Global;
        LintsStage {
            rules,
            tool,
            priors: blaze_hash::Map::new(blaze_hash::MapOpts {
                hasher: blaze_hash::BuildKeyHasher::default(),
                alloc: g,
                capacity: None,
            }),
            in_hand: blaze_hash::Map::new(blaze_hash::MapOpts {
                hasher: blaze_hash::BuildKeyHasher::default(),
                alloc: g,
                capacity: None,
            }),
            made: std::vec::Vec::new_in(g),
            refused: std::vec::Vec::new_in(g),
            counts: Tally::new(),
        }
    }

    /// Registers already-verified file bytes read by `outline_one` for `file` (`Kind::FileItems`),
    /// keyed by `source` (`edition_source`), so `lint_file_in` borrows them zero-copy without
    /// re-reading from disk or re-hashing the whole file.
    pub(crate) fn keep_text(&mut self, file: Name, source: ContentId, bytes: blaze_own::Arc<[u8], SharedAlloc<'static>>) {
        self.in_hand.insert(file, (source, bytes));
    }

    /// Task `name`'s result, when it was entered and made this request.
    pub(crate) fn result(&self, name: Name) -> Option<&Made> {
        self.made.binary_search_by_key(&name, |one| one.name).ok().map(|at| &self.made[at])
    }

    /// Releases `name`'s handed payload bytes and reads once `put_phase` has committed them to the
    /// store (rule 51), keeping findings/messages/counts for `lines_of` and the profile.
    pub(crate) fn release_payload(&mut self, name: Name) -> usize {
        let Ok(at) = self.made.binary_search_by_key(&name, |one| one.name) else {
            return 0;
        };
        let Some(one) = self.made.get_mut(at) else {
            return 0;
        };
        let freed = one.record.release_handed();
        one.record.reads.clear();
        one.record.reads.shrink_to_fit();
        freed
    }

    /// Releases cached prior lint records and in-hand file bytes once `Stage::Lints` finishes.
    pub(crate) fn release_priors(&mut self) {
        self.priors.clear();
        self.priors.shrink_to_fit();
        self.in_hand.clear();
        self.in_hand.shrink_to_fit();
    }

    /// Task `name`'s last record (the stored answer's, engine_check.rs `lint_priors`), kept as
    /// what its units may be kept by key from. Read back here, once; one that does not read
    /// refuses the task by name when it runs (rule 3).
    pub(crate) fn remember<A: core::alloc::Allocator + Copy>(&mut self, name: Name, record: &Record<A>) {
        self.priors.insert(name, Prior::of(record));
    }

    /// Inserts an already-decoded prior (decoded in parallel on workers by `engine_check.rs`
    /// `lint_priors`) for `name`.
    pub(crate) fn remember_prior(&mut self, name: Name, prior: Result<Prior, &'static str>) {
        self.priors.insert(name, prior);
    }

    /// Task `task`'s job over the planner's outlines: its file's outline, its units, its last
    /// record; or why it is refused.
    fn job_of<'p>(&'p self, outlined: &'p [Outlined<'_>], task: &Task) -> Result<FileJob<'p>, Why> {
        let one = crate::engine_bodies::outline_for(outlined, task.planned.file).ok_or(Why::Refused { what: "a `Lint` task whose file is none of the planner's outlines", rule: RULE })?;
        let record = one.made.as_ref().map_err(|_| Why::Refused { what: "a `Lint` task whose file's outline failed", rule: RULE })?;
        let name = task.planned.name;
        if part_place(&record.parts, name).is_none() {
            return Err(Why::Refused { what: "a `Lint` task its file's outline lists no `Lint` part of", rule: RULE });
        }
        let released = |_| Why::Refused { what: "a `Lint` task whose file's outline record holds no payload", rule: RULE };
        let payload_len = record.payload_bytes().map_err(released)?.len();
        let items = record.file_items().map_err(released)?
            .map_err(|_| Why::Refused { what: "its file's outline record holds no FileItems payload", rule: RULE })?;
        let prior = match self.priors.get(&name) {
            Some(kept) => Some(kept.as_ref().map_err(|what| Why::Refused { what: *what, rule: RULE })?),
            None => None,
        };
        let in_hand = self
            .in_hand
            .get(&one.name)
            .filter(|(src, _)| *src == one.source)
            .map(|(_, bytes)| &bytes[..]);
        let text = FileText { path: &one.path[..], source: one.source, edition: one.edition };
        Ok(FileJob { task: *task, text, items, payload_len, parts: &record.parts[..], in_hand, prior })
    }

    /// What a job's record is made under.
    fn under(&self, job: &FileJob<'_>) -> Under {
        Under { tool: self.tool, rules: rule_key(self.rules.as_ref()), edition: job.text.edition }
    }

    /// Job `job` run here, on a worker using `frame` for scratch: its counts accumulated into the
    /// caller's local `counts` so workers fold counts once per batch without contending on
    /// [`LintsStage::counts`].
    fn run_job_in(&self, cx: &Cx, frame: &Frame, root: &Dir<ReadWrite>, job: &FileJob<'_>, counts: &mut LintCounts) -> Result<FileLinted, Why> {
        let under = self.under(job);
        let made = work::unwinding(|| lint_file_in(cx, frame, root, job, &under, self.rules.as_ref(), counts));
        match made {
            Ok(made) => made,
            Err(work::Panicked) => Err(Why::Refused { what: "its file's lint job panicked; that file's lint task alone failed", rule: RULE }),
        }
    }

    /// The Lints phase: each entered file linted at once on the workers, each task's row in `buffer`.
    #[expect(clippy::too_many_arguments, reason = "a phase's edge: each argument one handle of it")]
    pub(crate) fn run_phase<'a>(
        &mut self,
        cx: &Cx,
        root: &Dir<ReadWrite>,
        outlined: &[Outlined<'_>],
        workers: NonZeroU32,
        clock: &Clock,
        tasks: &[Task],
        buffer: &mut Buffer<'a>,
        times: &mut crate::engine_times::Times,
        alloc: SharedAlloc<'a>,
    ) -> Result<(), CliError> {
        if tasks.is_empty() {
            return Ok(());
        }
        let cx = cx.span("engine: the lints phase");
        let mut made: std::vec::Vec<Made, Global> = std::vec::Vec::new_in(Global);
        let mut refused: std::vec::Vec<(Name, Why), Global> = std::vec::Vec::new_in(Global);
        let mut phase_counts = LintCounts::default();
        {
            let stage = &*self;
            type Ran = Result<FileLinted, Why>;
            // Single-file fast path: run inline when relinted units are small and fit in `cx.frame()`,
            // avoiding worker spawn and 256 MiB `LINTS_FRAME` mmap/munmap.
            if let [task] = tasks {
                let began = clock.now();
                let mut counts = LintCounts::default();
                let ran: Ran = match stage.job_of(outlined, task) {
                    Err(why) => Err(why),
                    Ok(job) => {
                        let under = stage.under(&job);
                        let (asked, total) = asked_and_total_count(&job, &under);
                        let frame_free = cx.frame().reserved().saturating_sub(cx.frame().used());
                        let entries_bytes = total.saturating_mul(core::mem::size_of::<blaze_surface::Item>().saturating_add(core::mem::size_of::<UnitPart>()));
                        let est_bytes = entries_bytes.saturating_add(job.payload_len.saturating_mul(8)).saturating_add(256 << 10);
                        if asked <= INLINE_ASKED_MAX && est_bytes <= frame_free {
                            stage.run_job_in(&cx, cx.frame(), root, &job, &mut counts)
                        } else {
                            let scratch = Frame::with_reserve(LINTS_FRAME, Tag::Other)
                                .map_err(|_| CliError::Text { what: "a lint file's frame could not be reserved (engine_lints.rs)" })?;
                            stage.run_job_in(&cx, &scratch, root, &job, &mut counts)
                        }
                    }
                };
                let ns = clock.now().since(began).map_or(0, crate::engine_times::ns);
                add_counts(&mut phase_counts, &counts);
                times.push(task.planned.name, ns);
                match ran.and_then(|linted| file_done(task, linted, alloc)) {
                    Ok((done, one)) => {
                        buffer.done.push(done);
                        made.push(one);
                    }
                    Err(why) => {
                        buffer.done.push(crate::engine_tasks::failed(task, alloc));
                        refused.push((task.planned.name, why));
                    }
                }
            } else if workers.get() <= 1 {
                // Single-worker phase: run inline on the caller thread reusing one `LINTS_FRAME`
                // reset between files without waking a pool worker thread.
                let mut scratch = Frame::with_reserve(LINTS_FRAME, Tag::Other)
                    .map_err(|_| CliError::Text { what: "a lint file's frame could not be reserved (engine_lints.rs)" })?;
                for task in tasks.iter() {
                    let began = clock.now();
                    let mut counts = LintCounts::default();
                    let ran = stage
                        .job_of(outlined, task)
                        .and_then(|job| stage.run_job_in(&cx, &scratch, root, &job, &mut counts));
                    let ns = clock.now().since(began).map_or(0, crate::engine_times::ns);
                    add_counts(&mut phase_counts, &counts);
                    times.push(task.planned.name, ns);
                    match ran.and_then(|linted| file_done(task, linted, alloc)) {
                        Ok((done, one)) => {
                            buffer.done.push(done);
                            made.push(one);
                        }
                        Err(why) => {
                            buffer.done.push(crate::engine_tasks::failed(task, alloc));
                            refused.push((task.planned.name, why));
                        }
                    }
                    let _ = scratch.reset();
                }
            } else {
                // Multi-file phase: zero-recursion binary-tree fanout (`par_split`), waking all
                // cores in `O(log W)` hops, reusing one `LINTS_FRAME` per worker subtree, and
                // writing directly into exact task index slots (Rule 25, zero sort).
                enum LintWorkerErr {
                    Task(bstd::task::TaskError),
                    Frame(&'static str),
                }
                impl From<bstd::task::TaskError> for LintWorkerErr {
                    fn from(error: bstd::task::TaskError) -> Self {
                        LintWorkerErr::Task(error)
                    }
                }
                struct LintSlot {
                    out: Option<(Ran, u64)>,
                    counts: LintCounts,
                }
                let mut slots: blaze_run::guarded::GuardedVec<'a, LintSlot> = blaze_run::guarded::GuardedVec::with_capacity_in(tasks.len(), alloc.local());
                for _ in 0..tasks.len() {
                    slots.push(LintSlot { out: None, counts: LintCounts::default() });
                }
                let worker_count = tasks.len().min(usize::try_from(workers.get()).unwrap_or(1).max(1)).max(1);
                let grain = crate::par_split::balanced_grain(tasks.len(), workers, lint_claim_chunk(tasks.len(), worker_count));
                let ran = crate::par_split::for_each_mut_with::<LintSlot, Frame, LintWorkerErr, _, _>(
                    &cx,
                    workers,
                    slots.as_mut_slice(),
                    grain,
                    "engine lints worker",
                    64 << 10,
                    || {
                        Frame::with_reserve(LINTS_FRAME, Tag::Other)
                            .map_err(|_| LintWorkerErr::Frame("a lint worker's frame could not be reserved (engine_lints.rs)"))
                    },
                    |wcx, base, slice, scratch| {
                        for (offset, slot) in slice.iter_mut().enumerate() {
                            let Some(task) = tasks.get(base + offset) else { break };
                            let began = clock.now();
                            let ran = stage
                                .job_of(outlined, task)
                                .and_then(|job| stage.run_job_in(wcx, scratch, root, &job, &mut slot.counts));
                            let ns = clock.now().since(began).map_or(0, crate::engine_times::ns);
                            slot.out = Some((ran, ns));
                            let _ = scratch.reset();
                        }
                        Ok(())
                    },
                );
                match ran {
                    Ok(()) => {}
                    Err(LintWorkerErr::Task(error)) => return Err(CliError::Pool(error)),
                    Err(LintWorkerErr::Frame(what)) => return Err(CliError::Text { what }),
                }
                for (task, slot) in tasks.iter().zip(slots.into_iter()) {
                    add_counts(&mut phase_counts, &slot.counts);
                    let (ran, ns) = slot.out.ok_or_else(|| CliError::Text { what: "a lint worker did not return its file result (engine_lints.rs)" })?;
                    times.push(task.planned.name, ns);
                    match ran.and_then(|linted| file_done(task, linted, alloc)) {
                        Ok((done, one)) => {
                            buffer.done.push(done);
                            made.push(one);
                        }
                        Err(why) => {
                            buffer.done.push(crate::engine_tasks::failed(task, alloc));
                            refused.push((task.planned.name, why));
                        }
                    }
                }
            }
        }
        self.counts.add(&phase_counts);
        self.made.extend(made);
        self.refused.extend(refused);
        self.made.sort_unstable_by_key(|one| one.name);
        Ok(())
    }

    /// Task `name`'s block of the request's lines (engine_lines.rs): each found unit's findings
    /// by their start, end and rule (rule 25), each own range placed in its unit by the item's
    /// chain (none for the file's unit); a refused task's note. Nothing when it was not entered.
    /// A finding whose edition is not known is a typed stop naming the task, never dropped
    /// (rule 3).
    pub(crate) fn lines(&self, name: Name, outlined: &[Outlined<'_>], lines: &mut Lines<'_>, frame: &Frame) -> Result<(), EngineCheckError> {
        if let Some(one) = self.result(name) {
            let record = &one.record;
            // Both builders append a contiguous run per unit, including empty runs
            // for units with fixes only. Validate all runs before emitting any lines.
            let mut next = 0;
            for &(_, from, to) in &one.placed {
                if from != next || from > to || to > record.findings.len() {
                    return Err(EngineCheckError::Unplaced { body: name, what: "a lint unit's finding range is invalid or out of order" });
                }
                next = to;
            }
            if next != record.findings.len() {
                return Err(EngineCheckError::Unplaced { body: name, what: "a lint finding has no unit" });
            }
            if next == 0 {
                return Ok(());
            }
            for &(_, _, _, from, to) in record.findings.iter() {
                if record.messages.get(from..to).is_none() {
                    return Err(EngineCheckError::Unplaced { body: name, what: "a lint finding's message range is outside its record" });
                }
            }
            let (file, edition) = crate::engine_bodies::placement(outlined, one.file, name)?;
            let mut order: std::vec::Vec<usize, Global> = std::vec::Vec::new_in(Global);
            for &(chain, from, to) in one.placed.iter() {
                order.clear();
                order.extend(from..to);
                order.sort_unstable_by_key(|at| {
                    let (rule, start, end, _, _) = record.findings[*at];
                    (start, end, rule)
                });
                for &at in order.iter() {
                    let (rule, start, end, w_from, w_to) = record.findings[at];
                    let words = &record.messages[w_from..w_to];
                    // A range of the unit's own text: the printer gives its children their
                    // lengths from today's outline (engine_lines.rs `PLACED_OWN`, rule 71).
                    lines.placed_own(name, rule, start, end, &file.path, chain, edition, words);
                }
            }
            return Ok(());
        }
        if let Some((_, why)) = self.refused.iter().find(|(refused, _)| *refused == name) {
            let failure = TaskFailure { name, why: *why };
            lines.note(name, crate::engine_lines::Class::Failure, blaze_own::text::format(frame, core::format_args!("a lint task failed: {failure}")).as_bytes());
        }
        Ok(())
    }

    /// The profile's lines: the tasks entered and their findings, then each rule that tried a
    /// site or found something, by its id, with its cost (the sites it tried in the units linted
    /// this request, deterministic) and its findings; then the tokens those units' lexes made,
    /// the cost every rule shares; then what the file jobs read and the rows they wrote.
    pub(crate) fn profile(&self, into: &mut blaze_own::String<&Frame>) {
        use core::fmt::Write as _;
        let mut cost = Cost::NONE;
        let mut tokens = 0u64;
        let mut found = [0u32; Rule::COUNT];
        let (mut units, mut relinted) = (0usize, 0usize);
        for one in self.made.iter() {
            tokens = tokens.saturating_add(one.cost.0);
            cost.add_all(&one.cost.1);
            units += one.units;
            relinted += one.relinted.len();
            for (rule, ..) in one.record.findings.iter() {
                if let Some(rule) = crate::lints::rule_of(*rule) {
                    let slot = &mut found[usize::from(rule.id()) - 1];
                    *slot = slot.saturating_add(1);
                }
            }
        }
        let entered = self.made.len() + self.refused.len();
        let findings: u64 = found.iter().copied().map(u64::from).sum();
        // A report: a full frame cuts it short where it stood (engine_check.rs `profile_text`).
        let _ = write!(into, "\nlints: {entered} tasks, {findings} findings; by rule:");
        let mut first = true;
        for rule in Rule::ALL {
            let (sites, hits) = (cost.of(rule), found[usize::from(rule.id()) - 1]);
            if sites == 0 && hits == 0 {
                continue;
            }
            let _ = write!(into, "{} {} {sites} {hits}", if first { "" } else { "," }, rule.name());
            first = false;
        }
        let _ = writeln!(into);
        let _ = writeln!(into, "lints: {tokens} tokens lexed, once for every rule; {} task(s) refused", self.refused.len());
        // What the file jobs read (lints.rs `LintCounts`, its floor stated there) and the rows
        // they wrote: one a file, its clean units in its key list alone.
        let c = self.counts.get();
        let clean = self.made.iter().filter(|one| one.record.findings.is_empty()).count();
        let _ = writeln!(
            into,
            "lints: files read {}, outlined {}; units walked {} (scopes, no rule), linted {}; own bytes lexed {}; whole-file facts: variant-count {}, own heads {}; batches {}",
            c.files_read, c.files_outlined, c.units_walked, c.units_linted, c.bytes_lexed, c.variants_gathered, c.heads_read, c.batches
        );
        let _ = writeln!(
            into,
            "lints: rows written {} (one a file), {clean} clean, {} with findings; units listed {units}, relinted {relinted}, kept by key {}",
            self.made.len(),
            self.made.len() - clean,
            units.saturating_sub(relinted)
        );
    }

    /// What the command's tests read ([`LintsSeen`]).
    pub(crate) fn seen(&self, outlined: &[Outlined<'_>]) -> LintsSeen {
        let mut entered = std::vec::Vec::new_in(Global);
        let mut findings = 0u32;
        for one in self.made.iter() {
            let path = crate::engine_bodies::reported_path(outlined, one.file);
            for item in one.relinted.iter() {
                entered.push(match item {
                    Some(item) => std::format!("{path}::{}", item.as_str()),
                    None => std::string::String::from(&*path),
                });
            }
            findings = findings.saturating_add(u32::try_from(one.record.findings.len()).unwrap_or(u32::MAX));
        }
        entered.sort_unstable();
        LintsSeen { entered, findings, counts: self.counts.get() }
    }
}

/// The file a lint job reads, as its outline names it: its path, the id of its text with its
/// edition folded in (engine_tasks.rs `edition_source`) and its edition byte.
#[derive(Clone, Copy)]
struct FileText<'p> {
    path: &'p [u8],
    source: ContentId,
    edition: u8,
}

/// One file's row (`WHOLE` defined at the record's out, no read, its findings' count) and what
/// the request keeps of it: the one conversion from a worker's [`FileLinted`] to the engine's
/// `Done`, for the phase path's join and the `Ready` driver's [`LintsStage::lint_one`] alike
/// (rule 30).
fn file_done<'a>(task: &Task, linted: FileLinted, alloc: SharedAlloc<'a>) -> Result<(Done<'a>, Made), Why> {
    let FileLinted { record, placed, relinted, units, cost } = linted;
    let name = task.planned.name;
    let mut defines = SVec::with_capacity_in(1, alloc);
    defines.push((WHOLE, record.out));
    let findings = u32::try_from(record.findings.len()).unwrap_or(u32::MAX);
    let done = Done { name, key: task.key, out: record.out, defines, reads: SVec::new_in(alloc), findings, failed: false };
    Ok((done, Made { name, file: task.planned.file, placed, relinted, units, cost, record }))
}

/// What the request keeps of one task the `Ready` driver ran ([`LintsStage::lint_one`]): its
/// result, or its refusal and why, merged into the stage after the drive by [`LintsStage::keep`]
/// (a run reads the stage, never writes it: it runs on any worker).
pub(crate) enum UnitKept {
    Made(Made),
    Refused(Name, Why),
}

impl LintsStage {
    /// One file's entered `Lint` task for the `Ready` driver (D187), run directly on a `Ready`
    /// worker concurrently with `BodyCheck`: returns the engine row and what the request keeps.
    pub(crate) fn lint_one<'a>(&self, cx: &Cx, root: &Dir<ReadWrite>, one: &Outlined<'_>, task: &Task, alloc: SharedAlloc<'a>) -> (Done<'a>, UnitKept) {
        let outlined = core::slice::from_ref(one);
        let mut local_counts = LintCounts::default();
        let ran = self.job_of(outlined, task).and_then(|job| {
            let under = self.under(&job);
            let (asked, total) = asked_and_total_count(&job, &under);
            let frame_free = cx.frame().reserved().saturating_sub(cx.frame().used());
            let entries_bytes = total.saturating_mul(core::mem::size_of::<blaze_surface::Item>().saturating_add(core::mem::size_of::<UnitPart>()));
            let est_bytes = entries_bytes.saturating_add(job.payload_len.saturating_mul(8)).saturating_add(1 << 20);
            let linted = if asked <= INLINE_ASKED_MAX && est_bytes <= frame_free {
                self.run_job_in(cx, cx.frame(), root, &job, &mut local_counts)?
            } else {
                let scratch = Frame::with_reserve(LINTS_FRAME, Tag::Other).map_err(|_| Why::Refused { what: "a ready lint task's frame could not be reserved", rule: RULE })?;
                self.run_job_in(cx, &scratch, root, &job, &mut local_counts)?
            };
            file_done(task, linted, alloc)
        });
        self.counts.add(&local_counts);
        match ran {
            Ok((done, kept)) => (done, UnitKept::Made(kept)),
            Err(why) => (crate::engine_tasks::failed(task, alloc), UnitKept::Refused(task.planned.name, why)),
        }
    }

    /// What a `Ready` run of a file made, kept as the phase path keeps it: a result in name order
    /// (as [`LintsStage::result`] searches), or a refusal.
    pub(crate) fn keep(&mut self, kept: UnitKept) {
        match kept {
            UnitKept::Made(made) => {
                if self.made.last().map_or(true, |last| last.name <= made.name) {
                    self.made.push(made);
                } else {
                    let at = self.made.partition_point(|one| one.name < made.name);
                    self.made.insert(at, made);
                }
            }
            UnitKept::Refused(name, why) => self.refused.push((name, why)),
        }
    }
}

/// One file's lint job on a worker, in `frame`: borrows already-verified in-hand bytes from
/// `outline_one` when available (avoiding a second disk read and full-file BLAKE3 hash), else
/// reads its text once and checks it against its outline id (a difference is [`Why::Changed`]),
/// then runs [`lint_text_in`] over the planner's outline record.
fn lint_file_in(cx: &Cx, frame: &Frame, root: &Dir<ReadWrite>, job: &FileJob<'_>, under: &Under, rules: Option<&RuleSet>, counts: &mut LintCounts) -> Result<FileLinted, Why> {
    let refused = |what: &'static str| Why::Refused { what, rule: RULE };
    let path = core::str::from_utf8(job.text.path).map_err(|_| refused("its file's path is not UTF-8"))?;
    let erased = blaze_own::Erased::new(frame);
    let units = with alloc = erased.handle() {
        let mut units = crate::guarded::Scratch::new();
        units.extend_from_iter(iter_units(job.parts, job.task.planned.name));
        units
    };
    if let Some(in_hand) = job.in_hand {
        counts.files_read += 1;
        let text = core::str::from_utf8(in_hand).map_err(|_| refused("its file is not UTF-8"))?;
        return lint_text_in(cx, frame, text, path, job.items, job.task.planned.name, units.as_slice(), job.prior, under, rules, counts);
    }
    let mut bytes = bstd::mem::Bytes::new_in(frame, "a source file, for its lint units");
    crate::sweep::read_checkout_file(cx, root, path, &mut bytes).map_err(|err| match err {
        crate::work::Unread::Path(_) => refused("its file's path is no path"),
        crate::work::Unread::Fs(_) => refused("its file could not be read"),
        crate::work::Unread::Text(what) => refused(what),
        crate::work::Unread::Changed => Why::Changed,
    })?;
    counts.files_read += 1;
    let text = core::str::from_utf8(bytes.as_slice()).map_err(|_| refused("its file is not UTF-8"))?;
    if edition_source(ContentId::of(crate::sweep::FILE_DOMAIN, text.as_bytes()), job.text.edition) != job.text.source {
        return Err(Why::Changed);
    }
    lint_text_in(cx, frame, text, path, job.items, job.task.planned.name, units.as_slice(), job.prior, under, rules, counts)
}

/// File `path`'s lint task `name` over its `text` (checked against its outline) and its
/// planner's outline record's payload `items` (a FileItems record, read in place: the file is not
/// outlined again): each of its `units` kept from `prior` by its key ([`Prior`]) or linted
/// (lints.rs `lint_units_in`, split as `lints::Splitting` says), and the file's record made
/// ([`file_record`]). A unit that fails fails the file's task, by its why.
#[expect(clippy::too_many_arguments, reason = "one file's facts, each named; its callers are the job and its test")]
pub(crate) fn lint_text(
    cx: &Cx,
    text: &str,
    path: &str,
    items: &[u8],
    name: Name,
    units: &[UnitPart],
    prior: Option<&Prior>,
    under: &Under,
    rules: &RuleSet,
    counts: &mut LintCounts,
) -> Result<FileLinted, Why> {
    let view = blaze_surface::FileItemsView::read(items)
        .map_err(|_| Why::Refused { what: "its file's outline record holds no FileItems payload", rule: RULE })?;
    lint_text_in(cx, cx.frame(), text, path, view, name, units, prior, under, Some(rules), counts)
}

#[expect(clippy::too_many_arguments, reason = "one file's facts, each named")]
fn lint_text_in(
    cx: &Cx,
    frame: &Frame,
    text: &str,
    path: &str,
    view: blaze_surface::FileItemsView<'_>,
    name: Name,
    units: &[UnitPart],
    prior: Option<&Prior>,
    under: &Under,
    rules: Option<&RuleSet>,
    counts: &mut LintCounts,
) -> Result<FileLinted, Why> {
    let refused = |what: &'static str| Why::Refused { what, rule: RULE };
    let erased = blaze_own::Erased::new(frame);
    let alloc = erased.handle();
    let entries = with alloc = alloc {
        let mut entries = crate::guarded::Scratch::with_capacity(view.len());
        entries.extend_from_iter(view.items().map(|one| one.item));
        entries
    };
    // lint_units_sparse calls chain_of only with indices into these entries.
    u32::try_from(entries.len()).map_err(|_| refused("too many lint items in one file"))?;
    use bstd::safety::IntNarrowExt as _;
    let chain_of = |at: usize| work::stored_item_chain(view, blaze_surface::ItemIndex(at.trunc_u32()));
    // 1. Each unit kept by its key (zero-copy slice from `prior`), or asked (linear merge over
    // sorted `units` and `prior`).
    let mut found = with alloc = alloc { crate::guarded::Scratch::new() };
    let mut asked: crate::guarded::Scratch<'_, AskedUnit> = with alloc = alloc {
        crate::guarded::Scratch::new()
    };
    if let Some(prior) = prior.filter(|prior| prior.under == *under) {
        let mut pu = 0usize;
        let mut pf = 0usize;
        for unit in units.iter() {
            while matches!(prior.unit_at(pu), Some(entry) if entry.0 < unit.name) {
                pu += 1;
            }
            if prior.unit_at(pu).map_or(false, |entry| entry.0 == unit.name && entry.1 == unit.key) {
                while matches!(prior.found.get(pf), Some(entry) if entry.name < unit.name) {
                    pf += 1;
                }
                if let Some(kept) = prior.found.get(pf).filter(|entry| entry.name == unit.name) {
                    let body = prior.found_body(kept).ok_or_else(|| refused(UNREAD))?;
                    with alloc = alloc { found.push(MergedFound::Kept { name: kept.name, chain: kept.chain, body }); }
                }
            } else {
                with alloc = alloc { asked.push((unit.name, unit.place)); }
            }
        }
    } else {
        with alloc = alloc {
            asked.extend_from_iter(units.iter().map(|unit| (unit.name, unit.place)));
        }
    }
    // 2. The asked units linted. The same marks the outline's parts were keyed with (work.rs
    // `outline_file`): the file stands as its own crate root, as there (OWED there: a module
    // file's `FileIn::Module`).
    let mut relinted = std::vec::Vec::with_capacity(asked.len());
    let mut cost = (0u64, Cost::NONE);
    if !asked.is_empty() {
        let subject = crate::signature::file_subject(path);
        let edition = work::FileEdition::from_byte(under.edition).ok_or_else(|| refused("its file's edition byte is no edition"))?;
        let marks = if rules.is_some() {
            crate::lints::marks_for_file(edition, text)
        } else {
            blaze_lint::RootMarks::NONE.with_blaze_edition(edition.blaze.is_some())
        };
        let rules = rules.unwrap_or(&EDITION_RULES);
        let mut did = with alloc = alloc {
            blaze_ladder::Covariant::new(blaze_own::cap::Vec::with_capacity(asked.len()), alloc)
        };
        crate::lints::lint_units_sparse::<crate::lints::Splitting, _>(cx, entries.as_slice(), &chain_of, text, path, subject, asked.as_slice(), rules, marks, alloc, Global, counts, &mut did)
            .map_err(|err| refused(err.as_str()))?;
        // 3. Each linted unit's findings, its item named for the profile and the tests.
        for one in did.into_items() {
            let sparse = one?;
            let entry = sparse.unit.checked_sub(1).and_then(|at| entries.get(at).map(|item| (at, item)));
            relinted.push(entry.map(|(_, item)| blaze_own::String::from_str_in(crate::item_name::shown_name(item, text), Global)));
            cost.0 += u64::from(sparse.tokens);
            cost.1.add_all(&sparse.cost);
            let Some(unit_found) = sparse.found else {
                continue;
            };
            let fresh = MergedFound::Fresh(Found {
                name: sparse.name,
                chain: entry.map(|(at, _)| chain_of(at)),
                findings: unit_found.findings,
                words: unit_found.words,
                fixes: unit_found.fixes,
            });
            with alloc = alloc { found.push(fresh); }
        }
    }
    // 4. The file's record, its found units in name order (kept zero-copy or linted, identical bytes).
    found.sort_unstable_by_key(MergedFound::name);
    let (record, placed) = file_record_merged(name, under, units, found.as_slice()).map_err(refused)?;
    Ok(FileLinted { record, placed, relinted, units: units.len(), cost })
}

/// Part `name`'s place in its file, as the file's outline lists its `Lint` part: the parts are
/// sorted by name (work.rs `outline_file`), so one search. `None`: no such part.
fn part_place(parts: &[Part], name: Name) -> Option<u32> {
    let at = parts.binary_search_by_key(&name, |part| part.name).ok()?;
    matches!(parts[at].locate, Locate::Source(_)).then_some(parts[at].place)
}

#[cfg(test)]
mod chunk_tests {
    use core::convert::Infallible;
    use core::sync::atomic::AtomicUsize;

    use bstd::task::Class;

    use super::{
        CachePadded, ContentId, Cost, Cx, EngineCheckError, Frame, Global, Kind, Lines,
        LintsStage, Made, Name, NonZeroU32, Ordering, Outlined, Record, SVec, Tag, UnitKept,
        lint_claim_chunk,
    };

    #[test]
    fn lint_findings_follow_the_source_across_reconciliation() -> Result<(), crate::CliError> {
        let alloc = blaze_own::testing::heap().shared();
        let frame = Frame::with_reserve(1 << 20, Tag::Query).expect("test frame");
        let outline = |slot: u8, path: &[u8], edition: u8| {
            let name = Name::new(Kind::FileItems, ContentId([slot; 32]));
            let mut bytes = SVec::new_in(alloc);
            bytes.extend_from_slice(path);
            Outlined {
                name, path: bytes, edition, source: name.subject, outline_source: name.subject,
                made: Ok(Record::new_in(name, alloc)),
            }
        };
        let src = outline(2, b"src/lib.rs", blaze_surface::Edition::E2024.byte());
        let name = Name::new(Kind::Lint, src.name.subject);
        let mut record = Record::new_in(name, Global);
        record.messages.extend_from_slice(b"lint");
        record.findings.push((1, 0, 0, 0, 4));
        let mut stage = LintsStage::new(None, name.subject);
        stage.keep(UnitKept::Made(Made {
            name, file: src.name, record, placed: std::vec![(None, 0, 1)],
            relinted: std::vec::Vec::new(), units: 1, cost: (0, Cost::NONE),
        }));
        let files = [outline(1, b"data.txt", blaze_drive::record::DATA_FILE), src];
        let mut lines = Lines::builder_in(alloc);
        assert!(matches!(stage.lines(name, &files[..1], &mut lines, &frame), Err(EngineCheckError::Unplaced { .. })));
        assert!(lines.validated()?.blocks().next().is_none());
        stage.lines(name, &files, &mut lines, &frame).expect("place lint");
        let lines = lines.validated()?;
        let (_, block) = lines.blocks().next().expect("lint block");
        assert!(block.windows(b"src/lib.rs".len()).any(|bytes| bytes == b"src/lib.rs"));

        let mut rejected = Lines::builder_in(alloc);
        stage.made[0].record.findings[0].4 = 5;
        assert!(matches!(stage.lines(name, &files, &mut rejected, &frame), Err(EngineCheckError::Unplaced { .. })));
        stage.made[0].record.findings[0].4 = 4;
        stage.made[0].placed[0].2 = 0;
        assert!(matches!(stage.lines(name, &files, &mut rejected, &frame), Err(EngineCheckError::Unplaced { .. })));
        stage.made[0].record.findings.clear();
        stage.lines(name, &files[..1], &mut rejected, &frame).expect("empty ranges need no source");
        assert!(rejected.validated()?.blocks().next().is_none());
        Ok(())
    }

    #[test]
    fn lint_claim_chunk_scales_and_bounds_cleanly() {
        assert_eq!(lint_claim_chunk(0, 8), 1);
        assert_eq!(lint_claim_chunk(1, 8), 1);
        assert_eq!(lint_claim_chunk(63, 8), 1);
        assert_eq!(lint_claim_chunk(64, 8), 4);
        assert_eq!(lint_claim_chunk(64, 16), 4);
        assert_eq!(lint_claim_chunk(64, 64), 1);
        assert_eq!(lint_claim_chunk(256, 128), 2);
        assert_eq!(lint_claim_chunk(512, 128), 4);
        assert_eq!(lint_claim_chunk(4096, 128), 4);
    }

    #[test]
    fn chunked_claiming_visits_every_index_once_in_deterministic_order() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.shared();
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(17, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, 4 << 20).expect("root context");
        let cases = [(1usize, 1u32), (17, 4), (63, 8), (64, 8), (65, 8), (257, 8), (1024, 8)];
        for (task_count, workers) in cases {
            let max_workers = usize::try_from(workers).unwrap_or(1).max(1);
            let worker_count = task_count.min(max_workers).max(1);
            let chunk = lint_claim_chunk(task_count, worker_count);
            let cursor = CachePadded::new(AtomicUsize::new(0));
            let cursor_ref = &cursor;
            let scope = cx.scope();
            scope.narrow_workers(NonZeroU32::new(workers).expect("nonzero workers"), Class::Foreground);
            let mut running = blaze_run::guarded::GuardedVec::with_capacity_in(worker_count, cx.frame().arena().alloc());
            for _ in 0..worker_count {
                let task = scope.may_overlap("lint chunk test worker", 64 << 10, move |_cx: &Cx| {
                    let mut local = std::vec::Vec::new_in(alloc);
                    loop {
                        let start = cursor_ref.fetch_add(chunk, Ordering::Relaxed);
                        if start >= task_count {
                            break;
                        }
                        let end = start.saturating_add(chunk).min(task_count);
                        for idx in start..end {
                            let val = u64::try_from(idx).expect("idx fits u64").wrapping_mul(0x9e37_79b9_7f4a_7c15);
                            local.push((idx, val));
                        }
                    }
                    Ok::<_, Infallible>(local)
                });
                running.push(blaze_own::LinearGuard::new(task, |task| drop(task.join(&cx))));
            }
            let mut results = blaze_run::guarded::GuardedVec::with_capacity_in(task_count, alloc.local());
            for h in running.into_iter() {
                results.extend(blaze_own::LinearGuard::dismiss(h).join(&cx).expect("join lint chunk worker"));
            }
            scope.join(&cx).expect("join lint chunk scope");
            results.sort_unstable_by_key(|(idx, _)| *idx);
            let mut expected = blaze_run::guarded::GuardedVec::with_capacity_in(task_count, alloc.local());
            for idx in 0..task_count {
                expected.push((idx, u64::try_from(idx).expect("idx fits u64").wrapping_mul(0x9e37_79b9_7f4a_7c15)));
            }
            assert_eq!(results.as_slice(), expected.as_slice(), "mismatch for task_count={task_count}, workers={workers}, chunk={chunk}");
        }
    }
}
