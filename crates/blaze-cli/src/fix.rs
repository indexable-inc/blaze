//! Every finding has an id, two plain views and a fix applied by id (decision D70).
//!
//! THE ID is derived from what the finding is, never from where it prints: a digest of the item
//! it sits in (its file, its chain in the file, its text), its code and its range relative to the
//! item (rule 71), shown as a prefix in [`ALPHABET`] (lowercase, no `0 1 i l o`). Each id is
//! [`SHORT`] characters, longer only where two findings of one run share a prefix: then each of
//! the two is one past the prefix they share ([`lengths`]), so no shown id is a prefix of another
//! finding's. An edit elsewhere in the file moves the item, never its text or the range in it:
//! the id stands. An edit of the item changes it. A Rust finding's item is the innermost item of
//! the file's outline holding it; a finding in no item (a manifest's, or one between items) is
//! keyed by its line, its "item".
//!
//! `blaze check --fix <selector>...` ([`apply`]): a selector is `all`, a code (`E0425`), a path,
//! or an id or any unique prefix of one. The ids are made from today's text by the check the same
//! command just ran, so a finding whose text changed since an id was printed has another id: its
//! old id matches nothing and is refused by name. Fixes are one transaction: every refusal (no
//! match, an ambiguous prefix, a finding with no fix, two fixes that overlap, a file changed
//! between this command's check and its write) is decided before the first byte is written. Each
//! file is then replaced whole through the effect layer's durable publish (a new file synced,
//! renamed over the old, the directory synced): a crash leaves each file old or new, never a part.

use blaze_drive::Name;
use bstd::int::Cast;
use blaze_own::{Alloc, Vec};
use blaze_run::guarded::GuardedVec;
use blaze_report::frame::words::{Area, HelpKind};
use bstd::cx::Cx;
use bstd::fs::{Content, Dir, Durable, ReadWrite};
use bstd::mem::{Bytes, Frame};
use bstd::path::Path;

use crate::CliError;

/// The id's alphabet: digits and lowercase letters without the look-alikes `0 1 i l o`.
pub(crate) const ALPHABET: &[u8; 31] = b"23456789abcdefghjkmnpqrstuvwxyz";
/// The shown length of an id no other finding of the run shares a prefix with.
pub(crate) const SHORT: usize = 5;
/// The whole id: 25 characters of the alphabet hold 123 bits of the digest.
pub(crate) const FULL: usize = 25;
const ID_DOMAIN: &str = "blaze-cli finding id 1";

/// A finding's id: its whole digest in [`ALPHABET`], and how much of it is shown.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) struct Id {
    full: [u8; FULL],
    shown: u8,
}

impl Id {
    /// The id of a finding: `about` its file (or, for one of no file, what it is about), `chain`
    /// its item's chain in the file, `item` the item's text, `code` the rule's name, and its range
    /// relative to the item's start.
    pub(crate) fn of(about: &[u8], chain: u64, item: &[u8], code: &str, (start, end): (u32, u32)) -> Result<Id, CliError> {
        let len = |size| u32::try_from(size).map_err(|_| CliError::Text { what: "finding id component exceeds 32-bit length" });
        let mut h = blaze_ids::Hasher::new(ID_DOMAIN);
        h.update(&len(about.len())?.to_le_bytes()).update(about).update(&chain.to_le_bytes());
        h.update(&len(item.len())?.to_le_bytes()).update(item);
        h.update(&len(code.len())?.to_le_bytes()).update(code.as_bytes());
        h.update(&start.to_le_bytes()).update(&end.to_le_bytes());
        let digest = h.finish();
        let mut n = 0u128;
        for &byte in digest.0[..16].iter() {
            n = n << 8 | u128::from(byte);
        }
        let mut full = [0u8; FULL];
        let radix = Cast::<usize, u128>::widen(ALPHABET.len());
        for c in full.iter_mut() {
            *c = ALPHABET[Cast::<u128, usize>::truncate(n % radix)];
            n /= radix;
        }
        Ok(Id { full, shown: Cast::<usize, u8>::truncate(SHORT) })
    }

    /// The id of a finding never drawn: one only counted under its cause (print.rs
    /// `Place::Counted`, never under `--each`). No digest is made for it (tempo's no-op made
    /// 31,797, one a finding, to draw 753 lines); it shows as nothing, no selector's prefix
    /// matches it, and [`lengths`] leaves it out.
    pub(crate) const UNSHOWN: Id = Id { full: [0; FULL], shown: 0 };

    /// Whether this id is a drawn finding's ([`Id::UNSHOWN`] is not).
    pub(crate) fn is_shown(&self) -> bool {
        self.shown != 0
    }

    /// The id as shown.
    pub(crate) fn as_str(&self) -> &str {
        core::str::from_utf8(&self.full).unwrap_or("").get(..usize::from(self.shown)).unwrap_or("")
    }

    /// The whole id and its shown length: what a stored file section keeps (engine_lines.rs BER2).
    pub(crate) fn parts(&self) -> ([u8; FULL], u8) {
        (self.full, self.shown)
    }

    /// The id [`Id::parts`] gave; `None` when a byte is outside [`ALPHABET`] or the shown length is outside `SHORT..=FULL`.
    pub(crate) fn of_parts(full: [u8; FULL], shown: u8) -> Option<Id> {
        (full.iter().all(|byte| ALPHABET.contains(byte)) && (SHORT..=FULL).contains(&usize::from(shown))).then_some(Id { full, shown })
    }

    /// Whether `prefix` begins this id.
    fn starts(&self, prefix: &str) -> bool {
        !prefix.is_empty() && self.full.starts_with(prefix.as_bytes())
    }

    fn same(&self, other: &Id) -> bool {
        self.full == other.full
    }

    /// An id whose whole text is `text` (padded with `2`): a test's, to place ids side by side.
    #[cfg(test)]
    pub(crate) fn of_text(text: &str) -> Id {
        let mut full = [b'2'; FULL];
        full[..text.len()].copy_from_slice(text.as_bytes());
        Id { full, shown: Cast::<usize, u8>::truncate(SHORT) }
    }
}

impl core::fmt::Display for Id {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Each id's shown length (D70's growth rule): [`SHORT`], or one past the longest prefix it
/// shares with another finding's id. Findings with the same whole id are one finding printed
/// twice (one per configuration): they share their length.
pub(crate) fn lengths(listed: &mut [Listed<'_>], frame: &Frame) {
    let mut order: GuardedVec<'_, &mut Id> = GuardedVec::with_capacity_in(listed.len(), frame.arena().alloc());
    order.extend(listed.iter_mut().map(|row| &mut row.id).filter(|id| id.is_shown()));
    order.sort_unstable_by_key(|id| id.full);
    // Both neighbours constrain the whole run of identical ids.
    let mut rest = order.as_mut_slice();
    let mut left = Cast::<usize, u8>::truncate(SHORT);
    while let Some((first, tail)) = rest.split_first_mut() {
        let n = tail.iter().take_while(|id| first.same(id)).count();
        let (same, later) = tail.split_at_mut(n);
        let right = later.first().map_or(Cast::<usize, u8>::truncate(SHORT), |next| {
            let shared = first.full.iter().zip(next.full.iter()).take_while(|(x, y)| x == y).count();
            u8::try_from(shared + 1).unwrap_or(Cast::<usize, u8>::truncate(FULL))
        });
        let shown = same.iter().fold(first.shown.max(left).max(right), |len, id| len.max(id.shown));
        first.shown = shown;
        for id in same {
            id.shown = shown;
        }
        left = right;
        rest = later;
    }
}

/// A fix as data: `start..end` of the file replaced by `insert`, and why it is the fix (a help's
/// kind and its arguments, worded where it is printed).
#[derive(Clone, Copy, Debug)]
pub(crate) struct Change<'f> {
    pub start: u32,
    pub end: u32,
    pub insert: &'f str,
    pub reason: HelpKind,
    pub args: [&'f str; 2],
    pub given: u8,
}

impl Change<'_> {
    pub(crate) fn args(&self) -> &[&str] {
        &self.args[..usize::from(self.given).min(self.args.len())]
    }
}

/// One finding of a command, placed in today's text: what every view prints and `--fix` reads.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Listed<'f> {
    /// The file it is drawn in; `None` for a finding of no file, drawn at [`Listed::about`].
    pub path: Option<&'f str>,
    pub about: Name,
    /// The file's text as this command read it, by its digest ([`text_id`]; of no bytes for a
    /// finding of no file). Never the text: a finding costs the command's frame this struct, and
    /// a file is read again, into scratch, where it is drawn or fixed (print.rs `Scratch`).
    pub read: blaze_ids::ContentId,
    pub area: Area,
    pub rule: u16,
    /// Its words' pieces, between 0x1F bytes.
    pub words: &'f [u8],
    /// Its item's start in the file.
    pub item: u32,
    /// File-relative.
    pub start: u32,
    pub end: u32,
    pub id: Id,
    pub fix: Option<Change<'f>>,
}

impl Listed<'_> {
    /// Its rule's name (`syntax`, `E0425`): the code a selector names and a view prints.
    pub(crate) fn code(&self) -> &'static str {
        crate::print::code_of(self.area, self.rule)
    }
}

/// The span of the "item" a finding at `at` of `text` is keyed by: the innermost item of the
/// outline holding it (`edition` given: a Rust file), else its line; and the item's chain.
/// The grammar a Rust file's outline is read in for its findings' ids, the same for every file:
/// the id is then a function of the text alone, never of whether this command has the file's
/// edition at hand (a certified repeat reads no file's row). Editions differ in a few keywords,
/// not in where items begin and end, so the items found are the file's own in all but contrived
/// text, and even there the id stays deterministic.
pub(crate) const ITEM_GRAMMAR: blaze_surface::Edition = blaze_surface::Edition::E2024;

pub(crate) fn item_of(text: &str, at: u32, edition: Option<blaze_surface::Edition>, frame: &Frame) -> (u32, u32, u64) {
    let erased = blaze_own::Erased::new(frame);
    let outline = edition.map(|edition| blaze_zir::file_items::outline(text, edition, erased.handle()));
    item_in(outline.as_ref(), text, at)
}

/// The digest a [`Listed`] holds of its file's text: what `--fix` and the drawing compare the
/// file as it is now against.
pub(crate) fn text_id(text: &[u8]) -> blaze_ids::ContentId {
    blaze_ids::ContentId::of("blaze-cli a finding's file text", text)
}

/// [`item_of`] over an outline its caller made (one a file, whatever its findings' count):
/// `None` for a file that is not Rust.
pub(crate) fn item_in(outline: Option<&blaze_zir::file_items::Outline<'_>>, text: &str, at: u32) -> (u32, u32, u64) {
    if let Some(outline) = outline {
        if let Some(item) = crate::work::item_holding(outline, at) {
            return (item.range.start, item.range.end, crate::work::item_chain(outline, item, text));
        }
    }
    // Only offsets representable in a finding can delimit its line. The listing
    // rejects larger files before placing a finding.
    let bytes = &text.as_bytes()[..text.len().min(bstd::int::idx(u32::MAX))];
    let at = bstd::int::idx(at).min(bytes.len());
    let start = bytes[..at].iter().rposition(|&b| b == b'\n').map_or(0, |i| i + 1);
    let end = bytes[at..].iter().position(|&b| b == b'\n').map_or(bytes.len(), |i| at + i + 1);
    (Cast::<usize, u32>::saturate(start), Cast::<usize, u32>::saturate(end), 0)
}

/// Why `--fix` wrote nothing: each names what it is about (rule 19).
#[derive(Clone, Copy, Debug)]
pub(crate) enum Refusal<'s> {
    /// No finding of this command has this id, code or path (an id printed before its text
    /// changed is no longer any finding's).
    NoMatch { selector: &'s str },
    /// The prefix begins more than one finding's id: the first few of them, and how many.
    Ambiguous { selector: &'s str, ids: [Option<Id>; 4], count: usize },
    /// The finding has no fix to apply.
    NoFix { id: Id, code: &'static str },
    /// Two fixes change overlapping bytes of one file.
    Overlap { a: Id, b: Id },
    /// The file changed between this command's check and its write.
    Changed { id: Id },
}

impl core::fmt::Display for Refusal<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            Refusal::NoMatch { selector } => write!(f, "--fix {selector}: no finding of this check has this id, code or path (an id changes when its item's text does: check again for today's)"),
            Refusal::Ambiguous { selector, ids, count } => {
                write!(f, "--fix {selector}: the prefix begins {count} ids:")?;
                for id in ids.iter().flatten() {
                    write!(f, " {id}")?;
                }
                if count > ids.len() {
                    write!(f, " ..")?;
                }
                write!(f, "; give more of one")
            }
            Refusal::NoFix { id, code } => write!(f, "--fix {id}: this {code} finding has no fix to apply"),
            Refusal::Overlap { a, b } => write!(f, "--fix: the fixes of {a} and {b} change the same bytes: apply one, then check again"),
            Refusal::Changed { id } => write!(f, "--fix {id}: its file changed while this command ran: nothing written"),
        }
    }
}

/// How a fixed file is written: a strategy at one seam (rule 78).
pub(crate) trait Writer {
    fn replace(&self, cx: &Cx, root: &Dir<ReadWrite>, path: &Path, bytes: &[u8]) -> Result<(), CliError>;
}

/// The file replaced whole and durably: bstd's synced publish (a new file flushed, renamed over
/// the old, the directory synced). A crash leaves the old file or the new one.
#[derive(Default)]
pub(crate) struct Atomic;

impl Writer for Atomic {
    fn replace(&self, cx: &Cx, root: &Dir<ReadWrite>, path: &Path, bytes: &[u8]) -> Result<(), CliError> {
        root.publish(cx, path, Content::bytes(bytes), Durable::Yes)?;
        Ok(())
    }
}

/// THE PLANTED BUG of the crash test: the file truncated and written in place, never synced.
#[cfg(test)]
#[derive(Default)]
pub(crate) struct InPlace;

#[cfg(test)]
impl Writer for InPlace {
    fn replace(&self, cx: &Cx, root: &Dir<ReadWrite>, path: &Path, bytes: &[u8]) -> Result<(), CliError> {
        let file = root.create(cx, path)?;
        // The file is linear: closed before the append's refusal is returned.
        let appended = file.append(cx, bytes, Durable::No);
        let closed = file.close(cx, Durable::No);
        appended?;
        closed?;
        Ok(())
    }
}

/// What `--fix` applied: the findings fixed, in file order.
pub(crate) struct Applied<'f> {
    pub fixed: GuardedVec<'f, Id>,
    pub files: u32,
}

/// The findings `selectors` choose, each with a fix, or the refusal.
fn choose<'s, 'a, 'l, 'f>(listed: &'l [Listed<'f>], selectors: &[&'s str], frame: &'a Frame) -> Result<GuardedVec<'a, &'l Listed<'f>>, Refusal<'s>> {
    let mut chosen: GuardedVec<'a, &'l Listed<'f>> = GuardedVec::new_in(frame.arena().alloc());
    // Each finding contributes at most three labels, and each ID can match at
    // most FULL distinct prefixes. Visit a selector's matching range just once.
    let mut labels = GuardedVec::with_capacity_in(listed.len().saturating_mul(3), frame.arena().alloc());
    let mut by_id = GuardedVec::with_capacity_in(listed.len(), frame.arena().alloc());
    for (at, finding) in listed.iter().enumerate() {
        labels.push(("all", at));
        labels.push((finding.code(), at));
        if let Some(path) = finding.path {
            labels.push((path, at));
        }
        by_id.push((at, finding));
    }
    labels.sort_unstable();
    labels.dedup();
    by_id.sort_unstable_by_key(|&(at, finding)| (finding.id.full, at));
    by_id.dedup_by(|a, b| a.1.id.full == b.1.id.full);
    let mut seen = blaze_own::BTreeSet::new_in(frame);
    for &selector in selectors {
        if !seen.insert(selector) {
            continue;
        }
        let start = labels.partition_point(|(label, _)| *label < selector);
        let end = labels.partition_point(|(label, _)| *label <= selector);
        if start < end {
            let before = chosen.len();
            let selected = labels.get(start..end).ok_or(Refusal::NoMatch { selector })?;
            for &(_, at) in selected {
                let finding = listed.get(at).ok_or(Refusal::NoMatch { selector })?;
                if finding.fix.is_some() {
                    chosen.push(finding);
                }
            }
            if chosen.len() == before {
                let finding = selected.first().and_then(|row| listed.get(row.1)).ok_or(Refusal::NoMatch { selector })?;
                return Err(Refusal::NoFix { id: finding.id, code: finding.code() });
            }
            continue;
        }

        let at = by_id.partition_point(|row| row.1.id.full.as_slice() < selector.as_bytes());
        let tail = by_id.get_mut(at..).ok_or(Refusal::NoMatch { selector })?;
        let count = tail.partition_point(|row| row.1.id.starts(selector));
        let matches = tail.get_mut(..count).ok_or(Refusal::NoMatch { selector })?;
        if count > 1 {
            // Ambiguous IDs are shown in the original order of the findings.
            matches.sort_unstable_by_key(|row| row.0);
            let mut ids = [None; 4];
            for (slot, row) in ids.iter_mut().zip(matches.iter()) {
                *slot = Some(row.1.id);
            }
            return Err(Refusal::Ambiguous { selector, ids, count });
        }
        let &(_, first) = matches.first().ok_or(Refusal::NoMatch { selector })?;
        if first.fix.is_none() {
            return Err(Refusal::NoFix { id: first.id, code: first.code() });
        }
        chosen.push(first);
    }
    // One finding once (a selector may name it twice; one printed per configuration is one).
    chosen.sort_unstable_by_key(|row| (row.path, row.start, row.id.full));
    chosen.dedup_by(|a, b| a.id.same(&b.id));
    Ok(chosen)
}

/// `blaze check --fix <selector>...` on the findings this command's check listed: every refusal
/// decided first, then each file replaced through `W`. `Ok(Err(..))` wrote nothing.
pub(crate) fn apply<'f, 's, W: Writer>(cx: &Cx, root: &Dir<ReadWrite>, writer: &W, listed: &[Listed<'f>], selectors: &[&'s str], frame: &'f Frame) -> Result<Result<Applied<'f>, Refusal<'s>>, CliError> {
    let mut chosen = match choose(listed, selectors, frame) {
        Ok(chosen) => chosen,
        Err(refusal) => return Ok(Err(refusal)),
    };
    // By file, then by the fix's range: two that overlap are neighbours.
    chosen.sort_unstable_by_key(|row| (row.path, row.fix.map(|c| (c.start, c.end))));
    for (a, b) in chosen.iter().zip(chosen.iter().skip(1)) {
        let (Some(x), Some(y)) = (a.fix, b.fix) else { continue };
        // Two insertions at one point overlap too: their order would be a guess.
        if a.path == b.path && (y.start < x.end || (x.start == y.start && x.end == y.end)) {
            return Ok(Err(Refusal::Overlap { a: a.id, b: b.id }));
        }
    }
    // Each file as it is now must be the text the ids were made from: read once, here, and
    // kept for the write below (a finding holds its file's digest, never its text).
    let mut texts: GuardedVec<'_, &[u8]> = GuardedVec::new_in(frame.arena().alloc());
    let groups = || crate::adjacent_runs(chosen.as_slice(), |a, b| a.path == b.path);
    for group in groups() {
        let first = group.first().ok_or_else(|| CliError::Text { what: "empty file fix group" })?;
        let Some(path) = first.path else { return Ok(Err(Refusal::NoFix { id: first.id, code: first.code() })) };
        let mut now = Bytes::new_in(frame, "a file to fix");
        root.read_all(cx, &Path::new(path)?, &mut now)?;
        let read = text_id(now.as_slice());
        let source = core::str::from_utf8(now.as_slice());
        for finding in group {
            if finding.read != read {
                return Ok(Err(Refusal::Changed { id: finding.id }));
            }
            let Some(change) = finding.fix else {
                return Ok(Err(Refusal::NoFix { id: finding.id, code: finding.code() }));
            };
            let text = source.map_err(|_| CliError::Text { what: "a file to fix is not UTF-8" })?;
            if text.get(bstd::int::idx(change.start)..bstd::int::idx(change.end)).is_none() {
                return Err(CliError::Text { what: "a fix's range is outside its file or splits a UTF-8 character" });
            }
        }
        texts.push(frame.alloc_slice_copy(now.as_slice()));
    }
    let mut fixed = GuardedVec::with_capacity_in(chosen.len(), frame.arena().alloc());
    let files = u32::try_from(texts.len()).map_err(|_| CliError::Text { what: "too many files to fix" })?;
    let mut texts = texts.iter().copied();
    for group in groups() {
        let first = group.first().ok_or_else(|| CliError::Text { what: "empty file fix group" })?;
        let text = texts.next().ok_or_else(|| CliError::Text { what: "missing validated file for a fix" })?;
        let mut bytes: GuardedVec<'_, u8> = GuardedVec::with_capacity_in(text.len(), frame.arena().alloc());
        let mut from = 0usize;
        for finding in group {
            let Some(change) = finding.fix else { return Ok(Err(Refusal::NoFix { id: finding.id, code: finding.code() })) };
            // A fix's range is in the text its digest names, which `text` is.
            let (Some(kept), true) = (text.get(from..bstd::int::idx(change.start)), bstd::int::idx(change.end) <= text.len()) else {
                return Err(CliError::Text { what: "a fix's range is outside its file" });
            };
            bytes.extend_from_slice(kept);
            bytes.extend_from_slice(change.insert.as_bytes());
            from = bstd::int::idx(change.end);
            fixed.push(finding.id);
        }
        bytes.extend_from_slice(text.get(from..).ok_or_else(|| CliError::Text { what: "a fix's range is outside its file" })?);
        let path = first.path.ok_or_else(|| CliError::Text { what: "missing validated path for a fix" })?;
        writer.replace(cx, root, &Path::new(path)?, &bytes)?;
    }
    Ok(Ok(Applied { fixed, files }))
}

/// THE CHECKER'S FIX, ready for the day types are wired (blaze-typeck rules/suggest.rs): one body's `Checked::suggests`, its item's text and place, made into findings with
/// their ids and fixes. Each hole is an E0425 at a one-segment value name; `suggest::pick`
/// chooses from the record and the item's text; the fix's two item-relative ranges become one
/// file edit (the hole replaced by the item's own bytes of the chosen name). `type_words` prints
/// a candidate's type from the record's type table (the checker's printer). Called by nothing
/// yet: see main.rs `request`, where the TYPES stage's records are drawn.
#[expect(clippy::too_many_arguments, reason = "a body's record and the item's place in today's text, each one fact")]
pub(crate) fn checker_findings<'f>(
    suggests: &blaze_typeck::suggest::Suggests<'_>,
    path: &'f str,
    text: &'f [u8],
    (item, item_end, chain): (u32, u32, u64),
    about: Name,
    type_words: &dyn Fn(blaze_typeck::PTy) -> &'f str,
    alloc: Alloc<'_>,
    into: &mut Vec<Listed<'f>, &'f Frame>,
) -> Result<(), CliError> {
    use blaze_typeck::suggest::{Pick, PickError, Rules, pick};
    let invalid = || CliError::Text { what: "checker suggestion lies outside its item" };
    let item_text = text.get(bstd::int::idx(item)..bstd::int::idx(item_end)).ok_or_else(invalid)?;
    /// The item's text as `pick` reads names from it.
    struct ItemText<'t>(&'t [u8]);
    impl blaze_typeck::suggest::NameText for ItemText<'_> {
        fn bytes(&self, r: blaze_typeck::Range) -> Option<&[u8]> {
            self.0.get(bstd::int::idx(r.start)..bstd::int::idx(r.end))
        }
    }
    let names = ItemText(item_text);
    for hole in suggests.holes.iter() {
        let picked = pick(suggests, hole, &names, Rules::All, alloc)
            .map_err(|PickError::NotInText(_)| invalid())?;
        let written = item_text.get(bstd::int::idx(hole.at.start)..bstd::int::idx(hole.at.end)).ok_or_else(invalid)?;
        let start = item.checked_add(hole.at.start).ok_or_else(invalid)?;
        let end = item.checked_add(hole.at.end).ok_or_else(invalid)?;
        // `pick` trimmed the candidate to its name: `fix.from` is the bytes it inserts.
        let why = match picked {
            Pick::Unused(c) => Some((HelpKind::NeverUsed, Some(c.ty))),
            Pick::Spelled(_) => Some((HelpKind::SpelledAlike, None)),
            Pick::Nothing | Pick::Tied(..) => None,
        };
        let fix = if let Some((fix, (reason, ty))) = picked.fix(hole).zip(why) {
            let bytes = item_text.get(bstd::int::idx(fix.from.start)..bstd::int::idx(fix.from.end)).ok_or_else(invalid)?;
            let name = core::str::from_utf8(bytes).map_err(|_| CliError::Text { what: "checker suggestion splits a UTF-8 character" })?;
            let (args, given) = match ty {
                Some(ty) => ([name, type_words(ty)], 2),
                None => ([name, ""], 1),
            };
            Some(Change { start, end, insert: name, reason, args, given })
        } else {
            None
        };
        let code = "E0425";
        into.push(Listed {
            path: Some(path),
            about,
            read: text_id(text),
            area: Area::Types,
            rule: 425,
            words: written,
            item,
            start,
            end,
            id: Id::of(path.as_bytes(), chain, item_text, code, (hole.at.start, hole.at.end))?,
            fix,
        });
    }
    Ok(())
}
