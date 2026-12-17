//! THE MEMBERS RECORD (D187 piece 3, the prepare seam; rule 78: one seam, two strategies; rule
//! 77: never rebuild what a record holds; rule 51: what outlives a task is a record).
//!
//! THE CAUSE IT REMOVES: the Bodies phase's setup (engine_bodies.rs `groups`) visits EVERY member
//! of the crate list each request: its names record asked by key, its environment made from its
//! script's record, its items record opened, each file row matched to the plan's outlines (a
//! scan of the outlines a file), its module tree walked, its member row probed. On tempo's
//! ready edit that setup is most of the engine's 264 ms (the profile: "names records opened 913
//! (1123156656 bytes)", "member rows read 150 (floor: the owed members, 2)"). For a member none
//! of whose files moved, every one of those reads gives what the last request's gave: its unit,
//! its head subjects, its word on the files its tree reaches and does not hold, its row's
//! uncovered bodies, its row's key.
//!
//! THE RECORD keeps exactly that, per member the last request read whole and kept a row of
//! ([`Member`]). The setup's strategy is a type parameter ([`SetupInputs`], rule 78): the phase
//! path's ([`EveryMember`]) visits every member; the ready path's ([`StandingMembers`]) takes a
//! member that stands from the record and visits only the members a moved file is in. Both
//! write the record from the same per-member outputs (a standing member's entry is its last
//! one, unchanged): what one driver writes the other reads (rule 26).
//!
//! VALID BY ITS READ LIST (the design's third line), never by hand:
//! - the crate list it was made over (the `UnitGraph` record's out) and the tool (the
//!   `BodyCheck` kind's: the code that derived each part), in its header: either moved, no
//!   member stands;
//! - the answer it belongs to: made at serial `s` (this request's answer, the last one's plus
//!   one), it is read only by a request starting from the answer at `s` ([`Header::made_at`],
//!   as engine_scope_reads.rs `GrainsIn`: a request that saved no answer leaves a record that no
//!   request takes);
//! - per member: its unit as the crate list makes it today and its names input (name and out:
//!   every record of the member is its names task's), compared by the caller; and the outlines
//!   of the files it holds and of those its module tree reaches but it does not hold: it stands
//!   only when none is among the request's moved outlines ([`View::standing`]: the outlines
//!   entered and the files whose bodies are owed). A member with a file row no outline matched
//!   (`FileHead::NotOutlined`: a file that may appear) is never written, so never stands.
//!
//! THE FORM, little-endian, every length checked once at [`View::open`] (or in `O(1)` at header
//! open in [`IndexedView::open`] for `O(k log M)` selective member decode):
//! - Fixed header (92 bytes): `MAGIC` (`BLZMEMB\x04`, its last byte the version: an old form is
//!   refused as `Magic`, by name, and made again, D160); the graph's out (32); the tool (32);
//!   made at (u64); the member count `M` (u32); the `MemberOffset` index count `I` (u32);
//!   `payload_start` (u32: byte offset where member payloads begin).
//! - Member directory (`M` entries, sorted strictly ascending by `at: u32`, 12 bytes each):
//!   `at (u32) | offset (u32) | len (u32)` — exact payload slice of each member.
//! - Sorted [`MemberOffset`] header index (`I` entries, sorted strictly ascending by `(key: Name,
//!   at: u32)`, 45 bytes each): `key (kind u8, subject 32) | at (u32) | offset (u32) | len (u32)`,
//!   indexing each member's `unit.name`, every held file's `slot`, and every reached `not_held`
//!   file so `ready_setup` can locate and decode ONLY the `<= k` members owning edited files in
//!   `O(k log M)` without scanning all `M` members in a 5M-LOC monorepo.
//! - Contiguous member payloads from `payload_start`: each member sorted by its place in the crate
//!   list: place (u32), its unit's name (kind u8, subject 32), its crate prefix (8), test (u8),
//!   its state tag (u8: 0 held, 1 refused because its `CrateScope` failed, 2 refused because it
//!   had no `Names` task, 3 refused/unstood — never stands, 4 cut check scope whose own
//!   `CrateScope` and `items` opened cleanly but a check-scope dependency had no names record);
//!   for held (tag 0): its names input's name (33) and out (32), its row's key (32), its row's
//!   uncovered count (u32), its row's named labels (u32 count, each a u32 length and UTF-8), its
//!   held files (u32 count, each: file index u32, outline name 33, outline path as a u32 length
//!   and bytes, entries digest 32); for cut scope (tag 4): its names input's name (33) and out
//!   (32), the first missing dependency crate's name (33) and failed flag (u8), and its held files
//!   (same form as tag 0); then for all tags: its reached files it does not hold (for
//!   refused/unstood, its entire reached module tree), in the order its claims were made (u32
//!   count, each an outline name 33).

use core::fmt;

use blaze_drive::{Key, Name, Tool};
use blaze_ids::ContentId;
use blaze_ladder::Covariant;
use blaze_own::Alloc;
use blaze_own::cap::Vec;

use crate::engine_body_plan::Unit;
use crate::engine_heads::{Subject, SubjectFile};
use crate::guarded::Scratch;

/// The form's first bytes; the last is its version (`\x04` adds the member directory and sorted
/// [`MemberOffset`] header index for `O(k log M)` selective member decode).
const MAGIC: [u8; 8] = *b"BLZMEMB\x04";

/// Fixed header length before the member directory and sorted [`MemberOffset`] index:
/// `magic (8) | graph_out (32) | tool (32) | made_at (8) | count (4) | index_count (4) | payload_start (4)`.
const HEADER_LEN: usize = 8 + 32 + 32 + 8 + 4 + 4 + 4;
/// Byte width of one member directory entry (`at u32 | offset u32 | len u32`).
const MEMBER_DIR_ENTRY: usize = 4 + 4 + 4;
/// Byte width of one [`MemberOffset`] index entry (`key Name(33) | at u32 | offset u32 | len u32`).
const MEMBER_OFFSET_ENTRY: usize = NAME_LEN + 4 + 4 + 4;

/// Sentinel `Header::made_at` value for content-stable members records: unchanged body edits
/// reuse the exact prior `BLZMEMB` key across answer serials with zero re-encoding, hashing,
/// or CAS puts (validity is checked by `graph_out`, `tool`, `unit`, `names_out`, and `moved`).
pub(crate) const CONTENT_STABLE_SERIAL: u64 = 0;

/// One sorted entry in the `BLZMEMB` v4 header index mapping a file or member [`Name`] key
/// directly to its owning member's `(at, offset, len)` byte slice for `O(k log M)` selective open.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct MemberOffset {
    /// File outline [`Name`] (held or reached) or member unit [`Name`].
    pub key: Name,
    /// Owning member's place in the crate list (`Member::at`).
    pub at: u32,
    /// Absolute byte offset of the member's payload within the `BLZMEMB` record.
    pub offset: u32,
    /// Exact byte length of the member's payload within the `BLZMEMB` record.
    pub len: u32,
}

/// The setup's strategy (rule 78: a type parameter at one seam, engine_bodies.rs `groups`).
pub(crate) trait SetupInputs {
    /// Whether a member that stands is taken from the last request's record instead of visited.
    const STANDING: bool;
}

/// The phase path's: every member visited, as before the record.
pub(crate) struct EveryMember;

/// The ready path's: a member that stands taken from the record.
pub(crate) struct StandingMembers;

impl SetupInputs for EveryMember {
    const STANDING: bool = false;
}

impl SetupInputs for StandingMembers {
    const STANDING: bool = true;
}

/// One member in the members record, in the crate list's order.
pub struct Member<'r> {
    /// Its place in the crate list (`CrateGraph` index).
    pub(crate) at: u32,
    pub(crate) unit: Unit,
    /// Its held row and files ([`MemberState::Held`]), or why it was refused or unstood
    /// ([`MemberState::Refused`]).
    pub(crate) state: MemberState<'r>,
    /// Each file its module tree reaches that it does not hold (for [`MemberState::Held`], its
    /// `NotHeld` claims in order; for [`MemberState::Refused`], its entire reached module tree).
    pub(crate) not_held: Scratch<'r, Name>,
}

/// Whether a recorded member was read whole and kept a row, had a cut check scope, or was
/// refused/unstood.
pub enum MemberState<'r> {
    /// Read whole, its listing row kept by the store, and every file row in its items record
    /// matched an outline: eligible to stand whole or below its heads.
    Held(HeldMember<'r>),
    /// Its own `CrateScope` and `items` record opened cleanly and every file row matched an
    /// outline, but its check scope was cut at a dependency crate with no names record
    /// (`CutWhy::NoNamesRecord`): eligible to stand whole when none of its held or reached files
    /// moved and neither its own `CrateScope` nor the missing dependency changed.
    CutScope(CutScopeMember<'r>),
    /// Refused or otherwise not eligible to stand as a held or cut-scope member: still recorded so
    /// `Reach::of_members` knows its module tree (`not_held`), and — when [`RefusedWhy::words`]
    /// is `Some` — eligible to stand as refused when none of its reached files moved.
    Refused(RefusedWhy),
}

/// One member whose own `CrateScope` and `items` record opened cleanly and every file row matched
/// an outline, but whose check scope was cut at a dependency crate without a names record.
pub struct CutScopeMember<'r> {
    /// Its crate's own names input (`groups`' `members`): its name and the digest of its record.
    pub(crate) names: Name,
    pub(crate) names_out: ContentId,
    /// The first check-scope dependency crate without a names record (`Scope::cut_name`), and
    /// whether its `CrateScope` task failed (`true`) or it had no `Names` task (`false`).
    pub(crate) missing: Name,
    pub(crate) missing_failed: bool,
    /// Each file it holds: its index in the items record and the outline it matched.
    pub(crate) held: Covariant<'r, Vec<Held<'r>>>,
}

/// One member as a request read it whole and kept its row.
pub struct HeldMember<'r> {
    /// Its crate's names input (`groups`' `members`): its name and the digest of its record.
    pub(crate) names: Name,
    pub(crate) names_out: ContentId,
    /// Its member listing row's key (engine_member_rows.rs `row_key`), which the answer's root
    /// names beside the rows (`member_rows`).
    pub(crate) row: Key,
    /// Its row's uncovered bodies: the count and the labels the row names.
    pub(crate) uncovered: u32,
    pub(crate) named: Covariant<'r, Vec<&'r str>>,
    /// Each file it holds: its index in the items record and the outline it matched.
    pub(crate) held: Covariant<'r, Vec<Held<'r>>>,
}

/// Why a member was recorded as [`MemberState::Refused`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RefusedWhy {
    /// Its `CrateScope` task failed (`input_at(member)` was `None` and `names.failed(own_name)`).
    ScopeFailed,
    /// It had no `Names` task (`input_at(member)` was `None` and `!names.failed(own_name)`).
    NoNamesTask,
    /// Refused for another reason (scope records / check scope / items record / env / damaged row)
    /// or had a `FileHead::NotOutlined` file row: never stands, always visited by `groups`.
    Unstood,
}

impl RefusedWhy {
    /// The refusal message for standing refused members (`None` for [`RefusedWhy::Unstood`], which
    /// never stands).
    pub(crate) const fn words(self) -> Option<&'static str> {
        match self {
            RefusedWhy::ScopeFailed => Some("its crate has no names record this command: its `CrateScope` task failed, and that failure is reported at it"),
            RefusedWhy::NoNamesTask => Some("its crate has no `Names` task this command (engine_names.rs `plan`)"),
            RefusedWhy::Unstood => None,
        }
    }
}

/// A held file: what [`Subject::new`] reads of its outline, kept.
#[derive(Clone, Copy)]
pub struct Held<'r> {
    pub(crate) file: u32,
    pub(crate) slot: Name,
    pub(crate) path: &'r [u8],
    pub(crate) entries: ContentId,
}

impl Held<'_> {
    /// The head subject of the file in the unit of crate `prefix`: [`Subject::new`]'s, from the
    /// kept parts.
    #[cfg_attr(not(test), expect(dead_code, reason = "eager subject constructor kept for non-'static views and tests"))]
    pub(crate) fn subject(&self, prefix: [u8; 8]) -> Subject {
        Subject { prefix, file: self.file, slot: self.slot, signature_file: SubjectFile::Resolved(crate::signature::SignatureFile::new(self.path)), entries: self.entries }
    }
}

impl Held<'static> {
    /// Zero-hash head subject borrowing `self.path` lazily from the cached `BLZMEMB` bytes:
    /// avoids `O(N_held_files)` BLAKE3 `SignatureFile::new` digests on every body edit.
    pub(crate) fn subject_lazy(&self, prefix: [u8; 8]) -> Subject {
        Subject { prefix, file: self.file, slot: self.slot, signature_file: SubjectFile::Path(self.path), entries: self.entries }
    }
}

/// What the record was made over: a request reads it only where each is today's.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Header {
    pub(crate) graph_out: ContentId,
    pub(crate) tool: Tool,
    /// The serial of the answer of the request that made it, or [`CONTENT_STABLE_SERIAL`] (`0`)
    /// for content-stable records reused across unchanged body edits.
    pub(crate) made_at: u64,
}

impl Header {
    /// Whether a record written with `self` is valid for `today`: content-stable records
    /// (`made_at == CONTENT_STABLE_SERIAL`) match any answer serial when `graph_out` and `tool`
    /// match; non-zero serial-pinned records require exact `made_at` equality too.
    pub(crate) fn matches(&self, today: &Header) -> bool {
        self.graph_out == today.graph_out
            && self.tool == today.tool
            && (self.made_at == CONTENT_STABLE_SERIAL || self.made_at == today.made_at)
    }
}

/// Why a stored members record does not open: each names the byte it is about (rule 19).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MembersRefused {
    /// Not this form or not this version: made again, never read (D160).
    Magic,
    /// The bytes end at `at` where `what` needs `need` more.
    Short { at: usize, what: &'static str, need: usize },
    /// A count at `at` larger than the bytes after it can hold (rule 18).
    Count { at: usize, what: &'static str, count: u32 },
    /// A label at `at` that is not UTF-8.
    Utf8 { at: usize },
    /// A name's kind byte at `at` that no kind has.
    Kind { at: usize, byte: u8 },
    /// A member's state tag byte at `at` that no state has.
    State { at: usize, byte: u8 },
    /// The members or [`MemberOffset`] entries are out of sorted order at `at`.
    Order { at: usize },
    /// A directory or [`MemberOffset`] `(offset, len)` span or `payload_start` at `at` is out of
    /// bounds or disagrees with the member payload layout.
    IndexBounds { at: usize },
    /// Bytes after the last member.
    Trailing { at: usize },
}

impl fmt::Display for MembersRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MembersRefused::Magic => f.write_str("the members record is not this form or version (engine_members_record.rs `MAGIC`)"),
            MembersRefused::Short { at, what, need } => write!(f, "the members record ends at byte {at}, where {what} needs {need} more (engine_members_record.rs)"),
            MembersRefused::Count { at, what, count } => write!(f, "the members record's count of {what} at byte {at} is {count}, more than its bytes hold (engine_members_record.rs)"),
            MembersRefused::Utf8 { at } => write!(f, "the members record's label at byte {at} is not UTF-8 (engine_members_record.rs)"),
            MembersRefused::Kind { at, byte } => write!(f, "the members record's name at byte {at} has the kind byte {byte}, which no kind has (engine_members_record.rs)"),
            MembersRefused::State { at, byte } => write!(f, "the members record's member at byte {at} has the state tag {byte}, which no state has (engine_members_record.rs)"),
            MembersRefused::Order { at } => write!(f, "the members record's entry at byte {at} is out of sorted order (engine_members_record.rs)"),
            MembersRefused::IndexBounds { at } => write!(f, "the members record's offset table at byte {at} is out of bounds or inconsistent (engine_members_record.rs)"),
            MembersRefused::Trailing { at } => write!(f, "the members record has bytes after its last member, from byte {at} (engine_members_record.rs)"),
        }
    }
}

impl core::error::Error for MembersRefused {}

/// One entry in the member directory before absolute `payload_start` is added.
#[derive(Clone, Copy)]
struct DirEntry {
    at: u32,
    rel_offset: u32,
    len: u32,
}

/// The record written one member at a time, in the crate list's order; [`Writer::finish`] emits
/// the header, member directory, sorted [`MemberOffset`] index, and contiguous member payloads.
pub(crate) struct Writer<'w> {
    header: Header,
    payloads: Scratch<'w, u8>,
    dir: Scratch<'w, DirEntry>,
    offsets: Scratch<'w, MemberOffset>,
    last: Option<u32>,
    alloc: Alloc<'w>,
}

/// Where the member count is in the form: after the magic, the graph's out, the tool and the
/// serial.
#[cfg_attr(not(test), allow(dead_code, reason = "byte offset constant for header layout and cut-header tests"))]
const COUNT_AT: usize = 8 + 32 + 32 + 8;

impl<'w> Writer<'w> {
    pub(crate) fn new(header: &Header, alloc: Alloc<'w>) -> Writer<'w> {
        with alloc = alloc {
            Writer {
                header: *header,
                payloads: Scratch::new(),
                dir: Scratch::new(),
                offsets: Scratch::new(),
                last: None,
                alloc,
            }
        }
    }

    /// One member, after every member before it in the crate list.
    pub(crate) fn member(&mut self, m: &Member<'_>) {
        let alloc = self.alloc;
        with alloc = alloc {
            self.write_member(m);
        }
    }

    fn write_member(&mut self, m: &Member<'_>) using alloc: Alloc<'_> {
        debug_assert!(self.last.map_or(true, |last| last < m.at), "members are written in the crate list's order");
        self.last = Some(m.at);
        let rel_start = self.payloads.len();
        fn count(into: &mut Vec<u8>, n: usize) using alloc: Alloc<'_> {
            into.extend_from_slice(&u32::try_from(n).unwrap_or(u32::MAX).to_le_bytes());
        }
        fn bytes(into: &mut Vec<u8>, b: &[u8]) using alloc: Alloc<'_> {
            count(into, b.len());
            into.extend_from_slice(b);
        }
        fn name(into: &mut Vec<u8>, name: Name) using alloc: Alloc<'_> {
            into.push(name.kind.wire_byte());
            into.extend_from_slice(&name.subject.0);
        }
        {
            let into = &mut *self.payloads;
            into.extend_from_slice(&m.at.to_le_bytes());
            name(into, m.unit.name);
            into.extend_from_slice(&m.unit.prefix);
            into.push(u8::from(m.unit.test));
            match &m.state {
                MemberState::Held(held) => {
                    into.push(0u8);
                    name(into, held.names);
                    into.extend_from_slice(&held.names_out.0);
                    into.extend_from_slice(&held.row.0.0);
                    into.extend_from_slice(&held.uncovered.to_le_bytes());
                    count(into, held.named.len());
                    for label in held.named.iter() {
                        bytes(into, label.as_bytes());
                    }
                    count(into, held.held.len());
                    for h in held.held.iter() {
                        into.extend_from_slice(&h.file.to_le_bytes());
                        name(into, h.slot);
                        bytes(into, h.path);
                        into.extend_from_slice(&h.entries.0);
                    }
                }
                MemberState::CutScope(cut) => {
                    into.push(4u8);
                    name(into, cut.names);
                    into.extend_from_slice(&cut.names_out.0);
                    name(into, cut.missing);
                    into.push(u8::from(cut.missing_failed));
                    count(into, cut.held.len());
                    for h in cut.held.iter() {
                        into.extend_from_slice(&h.file.to_le_bytes());
                        name(into, h.slot);
                        bytes(into, h.path);
                        into.extend_from_slice(&h.entries.0);
                    }
                }
                MemberState::Refused(RefusedWhy::ScopeFailed) => into.push(1u8),
                MemberState::Refused(RefusedWhy::NoNamesTask) => into.push(2u8),
                MemberState::Refused(RefusedWhy::Unstood) => into.push(3u8),
            }
            count(into, m.not_held.len());
            for n in m.not_held.iter() {
                name(into, *n);
            }

            let rel_len = self.payloads.len().saturating_sub(rel_start);
            let rel_offset = u32::try_from(rel_start).unwrap_or(u32::MAX);
            let len = u32::try_from(rel_len).unwrap_or(u32::MAX);
            self.dir.push(DirEntry { at: m.at, rel_offset, len });

            // Index the member's own unit name, every held file outline, and every reached file outline.
            self.offsets.push(MemberOffset { key: m.unit.name, at: m.at, offset: rel_offset, len });
            match &m.state {
                MemberState::Held(held) => {
                    for h in held.held.iter() {
                        self.offsets.push(MemberOffset { key: h.slot, at: m.at, offset: rel_offset, len });
                    }
                }
                MemberState::CutScope(cut) => {
                    for h in cut.held.iter() {
                        self.offsets.push(MemberOffset { key: h.slot, at: m.at, offset: rel_offset, len });
                    }
                }
                MemberState::Refused(_) => {}
            }
            for &n in m.not_held.iter() {
                self.offsets.push(MemberOffset { key: n, at: m.at, offset: rel_offset, len });
            }
        }
    }

    /// The record's canonical deterministic bytes (rule 25).
    pub(crate) fn finish(mut self) -> Scratch<'w, u8> {
        self.offsets.sort_unstable_by(|a, b| (a.key, a.at).cmp(&(b.key, b.at)));
        crate::engine_listing_record::dedup_sorted_by_key(&mut self.offsets, |entry| (entry.key, entry.at));

        let dir_bytes = self.dir.len().saturating_mul(MEMBER_DIR_ENTRY);
        let index_bytes = self.offsets.len().saturating_mul(MEMBER_OFFSET_ENTRY);
        let payload_start = HEADER_LEN.saturating_add(dir_bytes).saturating_add(index_bytes);
        let payload_start_u32 = u32::try_from(payload_start).unwrap_or(u32::MAX);
        let member_count = u32::try_from(self.dir.len()).unwrap_or(u32::MAX);
        let index_count = u32::try_from(self.offsets.len()).unwrap_or(u32::MAX);

        with alloc = self.alloc {
            let mut out = Scratch::with_capacity(payload_start.saturating_add(self.payloads.len()));
            out.extend_from_slice(&MAGIC);
            out.extend_from_slice(&self.header.graph_out.0);
            out.extend_from_slice(&self.header.tool.0.0);
            out.extend_from_slice(&self.header.made_at.to_le_bytes());
            out.extend_from_slice(&member_count.to_le_bytes());
            out.extend_from_slice(&index_count.to_le_bytes());
            out.extend_from_slice(&payload_start_u32.to_le_bytes());

            for entry in self.dir.iter() {
                let abs_off = payload_start_u32.saturating_add(entry.rel_offset);
                out.extend_from_slice(&entry.at.to_le_bytes());
                out.extend_from_slice(&abs_off.to_le_bytes());
                out.extend_from_slice(&entry.len.to_le_bytes());
            }
            for entry in self.offsets.iter() {
                let abs_off = payload_start_u32.saturating_add(entry.offset);
                out.push(entry.key.kind.wire_byte());
                out.extend_from_slice(&entry.key.subject.0);
                out.extend_from_slice(&entry.at.to_le_bytes());
                out.extend_from_slice(&abs_off.to_le_bytes());
                out.extend_from_slice(&entry.len.to_le_bytes());
            }
            out.extend_from_slice(self.payloads.as_slice());
            out
        }
    }
}

/// A cursor over the record's bytes: every read checks its length once.
struct Cursor<'r> {
    bytes: &'r [u8],
    at: usize,
    base: usize,
}

impl<'r> Cursor<'r> {
    fn pos(&self) -> usize {
        self.base.saturating_add(self.at)
    }

    fn take(&mut self, n: usize, what: &'static str) -> Result<&'r [u8], MembersRefused> {
        let left = self.bytes.len().saturating_sub(self.at);
        if left < n {
            return Err(MembersRefused::Short { at: self.pos(), what, need: n.saturating_sub(left) });
        }
        let end = self.at.saturating_add(n);
        let out = self.bytes.get(self.at..end).ok_or(MembersRefused::Short { at: self.pos(), what, need: n })?;
        self.at = end;
        Ok(out)
    }

    fn read_u8(&mut self, what: &'static str) -> Result<u8, MembersRefused> {
        let b = self.take(1, what)?;
        b.first().copied().ok_or(MembersRefused::Short { at: self.pos(), what, need: 1 })
    }

    fn read_u32(&mut self, what: &'static str) -> Result<u32, MembersRefused> {
        let b = self.take(4, what)?;
        let mut arr = [0u8; 4];
        arr.copy_from_slice(b);
        Ok(u32::from_le_bytes(arr))
    }

    fn read_u64(&mut self, what: &'static str) -> Result<u64, MembersRefused> {
        let mut b = [0u8; 8];
        b.copy_from_slice(self.take(8, what)?);
        Ok(u64::from_le_bytes(b))
    }

    fn id(&mut self, what: &'static str) -> Result<ContentId, MembersRefused> {
        let mut b = [0u8; 32];
        b.copy_from_slice(self.take(32, what)?);
        Ok(ContentId(b))
    }

    fn name(&mut self, what: &'static str) -> Result<Name, MembersRefused> {
        let at = self.pos();
        let byte = self.read_u8(what)?;
        let kind = blaze_drive::Kind::from_u8(byte).ok_or(MembersRefused::Kind { at, byte })?;
        Ok(Name::new(kind, self.id(what)?))
    }

    fn bytes(&mut self, what: &'static str) -> Result<&'r [u8], MembersRefused> {
        let len = self.read_u32(what)?;
        self.take(usize::try_from(len).unwrap_or(usize::MAX), what)
    }

    /// A count of entries each at least `least` bytes long, checked against what is left.
    fn count(&mut self, least: usize, what: &'static str) -> Result<usize, MembersRefused> {
        let at = self.pos();
        let count = self.read_u32(what)?;
        let n = usize::try_from(count).unwrap_or(usize::MAX);
        if n.saturating_mul(least) > self.bytes.len().saturating_sub(self.at) {
            return Err(MembersRefused::Count { at, what, count });
        }
        Ok(n)
    }
}

/// The least bytes of one member (refused with 0 reached files), one held file and one name:
/// what a count is checked against.
const MEMBER_LEAST: usize = 4 + 33 + 8 + 1 + 1 + 4;
const HELD_LEAST: usize = 4 + 33 + 4 + 32;
const NAME_LEN: usize = 33;

#[inline]
fn read_le_u32(slice: &[u8]) -> Option<u32> {
    let bytes = slice.get(..4)?;
    let mut arr = [0u8; 4];
    arr.copy_from_slice(bytes);
    Some(u32::from_le_bytes(arr))
}

#[inline]
fn decode_dir_entry(dir_bytes: &[u8], idx: usize) -> Option<(u32, u32, u32)> {
    let off = idx.checked_mul(MEMBER_DIR_ENTRY)?;
    let entry = dir_bytes.get(off..off.checked_add(MEMBER_DIR_ENTRY)?)?;
    Some((read_le_u32(entry)?, read_le_u32(entry.get(4..)?)?, read_le_u32(entry.get(8..)?)?))
}

#[inline]
fn decode_member_offset_entry(index_bytes: &[u8], idx: usize, base: usize) -> Result<MemberOffset, MembersRefused> {
    let off = idx.saturating_mul(MEMBER_OFFSET_ENTRY);
    let abs = base.saturating_add(off);
    let entry = index_bytes
        .get(off..off.saturating_add(MEMBER_OFFSET_ENTRY))
        .ok_or(MembersRefused::Short { at: abs, what: "a member offset entry", need: MEMBER_OFFSET_ENTRY })?;
    let kind_byte = entry.first().copied().ok_or(MembersRefused::Short { at: abs, what: "a member offset kind", need: 1 })?;
    let kind = blaze_drive::Kind::from_u8(kind_byte).ok_or(MembersRefused::Kind { at: abs, byte: kind_byte })?;
    let mut subj = [0u8; 32];
    if let Some(src) = entry.get(1..NAME_LEN) {
        subj.copy_from_slice(src);
    } else {
        return Err(MembersRefused::Short { at: abs, what: "a member offset subject", need: 32 });
    }
    let at = read_le_u32(entry.get(NAME_LEN..).unwrap_or(&[]))
        .ok_or(MembersRefused::Short { at: abs.saturating_add(NAME_LEN), what: "a member offset place", need: 4 })?;
    let offset = read_le_u32(entry.get(NAME_LEN + 4..).unwrap_or(&[]))
        .ok_or(MembersRefused::Short { at: abs.saturating_add(NAME_LEN + 4), what: "a member offset byte offset", need: 4 })?;
    let len = read_le_u32(entry.get(NAME_LEN + 8..).unwrap_or(&[]))
        .ok_or(MembersRefused::Short { at: abs.saturating_add(NAME_LEN + 8), what: "a member offset length", need: 4 })?;
    Ok(MemberOffset { key: Name::new(kind, ContentId(subj)), at, offset, len })
}

#[inline]
fn encode_name_bytes(name: Name) -> [u8; NAME_LEN] {
    let mut out = [0u8; NAME_LEN];
    out[0] = name.kind.wire_byte();
    out[1..].copy_from_slice(&name.subject.0);
    out
}

/// Binary searches the sorted `MemberOffset` table (`index_bytes`) for the first entry whose
/// 33-byte `(kind, subject)` key is `>= needle`, returning its index in `0..count`.
fn lower_bound_index(index_bytes: &[u8], count: usize, needle: &[u8; NAME_LEN]) -> usize {
    let mut lo = 0usize;
    let mut hi = count;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let off = mid.saturating_mul(MEMBER_OFFSET_ENTRY);
        let key_slice = index_bytes.get(off..off.saturating_add(NAME_LEN)).unwrap_or(&[]);
        if key_slice < &needle[..] {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

/// Decodes one member from `c` (shared by [`View::open`] and [`IndexedView`] selective decode).
fn decode_one_member<'r>(c: &mut Cursor<'r>) -> Result<Member<'r>, MembersRefused> using alloc: Alloc<'r> {
    let at = c.read_u32("a member's place")?;
    let unit_name = c.name("a member's unit")?;
    let mut prefix = [0u8; 8];
    prefix.copy_from_slice(c.take(8, "a member's crate prefix")?);
    let test = c.read_u8("a member's test mark")? != 0;
    let state_at = c.pos();
    let state = match c.read_u8("a member's state tag")? {
        0 => {
            let names = c.name("a member's names input")?;
            let names_out = c.id("a member's names record digest")?;
            let row = Key(c.id("a member's row key")?);
            let uncovered = c.read_u32("a member's uncovered count")?;
            let labels = c.count(4, "a member's named labels")?;
            let mut named = Covariant::new(Vec::with_capacity(labels), alloc);
            for _ in 0..labels {
                let starts = c.pos();
                let b = c.bytes("a label")?;
                named.push(core::str::from_utf8(b).map_err(|_| MembersRefused::Utf8 { at: starts })?);
            }
            let held_n = c.count(HELD_LEAST, "a member's held files")?;
            let mut held = Covariant::new(Vec::with_capacity(held_n), alloc);
            for _ in 0..held_n {
                let file = c.read_u32("a held file's index")?;
                let slot = c.name("a held file's outline")?;
                let path = c.bytes("a held file's path")?;
                let entries = c.id("a held file's entries")?;
                held.push(Held { file, slot, path, entries });
            }
            MemberState::Held(HeldMember { names, names_out, row, uncovered, named, held })
        }
        1 => MemberState::Refused(RefusedWhy::ScopeFailed),
        2 => MemberState::Refused(RefusedWhy::NoNamesTask),
        3 => MemberState::Refused(RefusedWhy::Unstood),
        4 => {
            let names = c.name("a cut-scope member's names input")?;
            let names_out = c.id("a cut-scope member's names record digest")?;
            let missing = c.name("a cut-scope member's missing dependency")?;
            let missing_failed = c.read_u8("a cut-scope member's missing-failed flag")? != 0;
            let held_n = c.count(HELD_LEAST, "a cut-scope member's held files")?;
            let mut held = Covariant::new(Vec::with_capacity(held_n), alloc);
            for _ in 0..held_n {
                let file = c.read_u32("a held file's index")?;
                let slot = c.name("a held file's outline")?;
                let path = c.bytes("a held file's path")?;
                let entries = c.id("a held file's entries")?;
                held.push(Held { file, slot, path, entries });
            }
            MemberState::CutScope(CutScopeMember { names, names_out, missing, missing_failed, held })
        }
        byte => return Err(MembersRefused::State { at: state_at, byte }),
    };
    let not_n = c.count(NAME_LEN, "a member's reached files it does not hold")?;
    let mut not_held = Scratch::with_capacity(not_n);
    for _ in 0..not_n {
        not_held.push(c.name("a reached file it does not hold")?);
    }
    Ok(Member { at, unit: Unit { name: unit_name, prefix, test }, state, not_held })
}

/// Zero-allocation `O(1)` header handle over a `BLZMEMB` v4 record for `O(k log M)` selective
/// member lookup and decode without scanning all `M` members in a large workspace.
#[derive(Clone, Copy)]
pub struct IndexedView<'r> {
    pub header: Header,
    bytes: &'r [u8],
    member_count: usize,
    index_count: usize,
    index_start: usize,
    payload_start: usize,
}

#[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 BLZMEMB v4 O(k log M) selective open API wired into ready_setup in Phase 3"))]
impl<'r> IndexedView<'r> {
    /// Opens a `BLZMEMB` v4 record in **`O(1)`** time and zero allocations: checks magic, fixed
    /// header fields, and exact table boundary arithmetic without scanning member payloads.
    pub fn open(bytes: &'r [u8]) -> Result<IndexedView<'r>, MembersRefused> {
        let mut c = Cursor { bytes, at: 0, base: 0 };
        if c.take(MAGIC.len(), "the magic").map_err(|_| MembersRefused::Magic)? != &MAGIC[..] {
            return Err(MembersRefused::Magic);
        }
        let graph_out = c.id("the graph's out")?;
        let tool = Tool(c.id("the tool")?);
        let made_at = c.read_u64("the serial it was made at")?;
        let member_count = c.count(MEMBER_DIR_ENTRY + MEMBER_LEAST, "members")?;
        let index_count = c.count(MEMBER_OFFSET_ENTRY, "member offset index entries")?;
        let payload_start_at = c.pos();
        let payload_start_u32 = c.read_u32("the member payload start offset")?;
        let payload_start = usize::try_from(payload_start_u32).unwrap_or(usize::MAX);

        let dir_bytes = member_count
            .checked_mul(MEMBER_DIR_ENTRY)
            .ok_or(MembersRefused::IndexBounds { at: payload_start_at })?;
        let index_bytes = index_count
            .checked_mul(MEMBER_OFFSET_ENTRY)
            .ok_or(MembersRefused::IndexBounds { at: payload_start_at })?;
        let index_start = HEADER_LEN
            .checked_add(dir_bytes)
            .ok_or(MembersRefused::IndexBounds { at: payload_start_at })?;
        let expected_payload_start = index_start
            .checked_add(index_bytes)
            .ok_or(MembersRefused::IndexBounds { at: payload_start_at })?;
        if payload_start != expected_payload_start || payload_start > bytes.len() {
            return Err(MembersRefused::IndexBounds { at: payload_start_at });
        }
        let payload_len = bytes.len().saturating_sub(payload_start);
        if member_count.saturating_mul(MEMBER_LEAST) > payload_len {
            return Err(MembersRefused::Count {
                at: COUNT_AT,
                what: "members",
                count: u32::try_from(member_count).unwrap_or(u32::MAX),
            });
        }
        Ok(IndexedView {
            header: Header { graph_out, tool, made_at },
            bytes,
            member_count,
            index_count,
            index_start,
            payload_start,
        })
    }

    pub fn header(&self) -> Header {
        self.header
    }

    pub fn len(&self) -> usize {
        self.member_count
    }

    pub fn is_empty(&self) -> bool {
        self.member_count == 0
    }

    pub fn index_len(&self) -> usize {
        self.index_count
    }

    fn dir_bytes(&self) -> &'r [u8] {
        self.bytes.get(HEADER_LEN..self.index_start).unwrap_or(&[])
    }

    fn index_bytes(&self) -> &'r [u8] {
        self.bytes.get(self.index_start..self.payload_start).unwrap_or(&[])
    }

    /// Reads the `idx`-th entry of the sorted [`MemberOffset`] table in `O(1)`.
    pub fn member_offset_at(&self, idx: usize) -> Result<MemberOffset, MembersRefused> {
        if idx >= self.index_count {
            return Err(MembersRefused::IndexBounds { at: self.index_start });
        }
        decode_member_offset_entry(self.index_bytes(), idx, self.index_start)
    }

    /// Binary searches the sorted [`MemberOffset`] header index in `O(log I + hits)` and returns
    /// every owning member offset matching `key` (a file outline or member unit [`Name`]).
    pub fn lookup_offsets_by_key<'a>(&self, key: Name, alloc: Alloc<'a>) -> Result<Scratch<'a, MemberOffset>, MembersRefused> {
        let needle = encode_name_bytes(key);
        let index_bytes = self.index_bytes();
        let start = lower_bound_index(index_bytes, self.index_count, &needle);
        let mut out = with alloc = alloc { Scratch::new() };
        let mut idx = start;
        while idx < self.index_count {
            let off = idx.saturating_mul(MEMBER_OFFSET_ENTRY);
            let raw_key = index_bytes.get(off..off.saturating_add(NAME_LEN)).unwrap_or(&[]);
            if raw_key != &needle[..] {
                break;
            }
            with alloc = alloc { out.push(decode_member_offset_entry(index_bytes, idx, self.index_start)?); }
            idx += 1;
        }
        Ok(out)
    }

    fn decode_slice(&self, offset: u32, len: u32, expected_at: u32, alloc: Alloc<'r>) -> Result<Member<'r>, MembersRefused> {
        let start = usize::try_from(offset).unwrap_or(usize::MAX);
        let length = usize::try_from(len).unwrap_or(usize::MAX);
        let end = start.checked_add(length).ok_or(MembersRefused::IndexBounds { at: self.index_start })?;
        if start < self.payload_start || end > self.bytes.len() {
            return Err(MembersRefused::IndexBounds { at: self.index_start });
        }
        let slice = self.bytes.get(start..end).ok_or(MembersRefused::IndexBounds { at: self.index_start })?;
        let mut c = Cursor { bytes: slice, at: 0, base: start };
        let member = with alloc = alloc { decode_one_member(&mut c)? };
        if member.at != expected_at {
            return Err(MembersRefused::IndexBounds { at: start });
        }
        if c.at != slice.len() {
            return Err(MembersRefused::Trailing { at: c.pos() });
        }
        Ok(member)
    }

    /// Looks up the first member owning or matching `key` (file outline or member unit [`Name`])
    /// in `O(log I)` and decodes ONLY that single member slice.
    pub fn lookup_member_by_key(&self, key: Name, alloc: Alloc<'r>) -> Result<Option<Member<'r>>, MembersRefused> {
        let needle = encode_name_bytes(key);
        let index_bytes = self.index_bytes();
        let idx = lower_bound_index(index_bytes, self.index_count, &needle);
        if idx >= self.index_count {
            return Ok(None);
        }
        let off = idx.saturating_mul(MEMBER_OFFSET_ENTRY);
        if index_bytes.get(off..off.saturating_add(NAME_LEN)) != Some(&needle[..]) {
            return Ok(None);
        }
        let entry = decode_member_offset_entry(index_bytes, idx, self.index_start)?;
        self.decode_slice(entry.offset, entry.len, entry.at, alloc).map(Some)
    }

    /// Looks up ALL members owning or reaching `key` in `O(log I + hits)` and decodes ONLY those
    /// matching member slices (handles multi-holder files cleanly).
    pub fn lookup_members_by_key(&self, key: Name, alloc: Alloc<'r>) -> Result<Scratch<'r, Member<'r>>, MembersRefused> {
        let offsets = self.lookup_offsets_by_key(key, alloc)?;
        let mut out = with alloc = alloc { Scratch::with_capacity(offsets.len()) };
        for entry in offsets.iter() {
            with alloc = alloc { out.push(self.decode_slice(entry.offset, entry.len, entry.at, alloc)?); }
        }
        Ok(out)
    }

    /// Batch `O(k log I)` lookup for `k` edited file or unit keys: locates all owning members via
    /// binary search, deduplicates by `at`, and decodes ONLY those distinct affected members.
    pub fn lookup_members_by_keys(&self, keys: &[Name], alloc: Alloc<'r>) -> Result<Scratch<'r, Member<'r>>, MembersRefused> {
        let mut spans = with alloc = alloc { Scratch::new() };
        let index_bytes = self.index_bytes();
        for &key in keys {
            let needle = encode_name_bytes(key);
            let mut idx = lower_bound_index(index_bytes, self.index_count, &needle);
            while idx < self.index_count {
                let off = idx.saturating_mul(MEMBER_OFFSET_ENTRY);
                if index_bytes.get(off..off.saturating_add(NAME_LEN)) != Some(&needle[..]) {
                    break;
                }
                let entry = decode_member_offset_entry(index_bytes, idx, self.index_start)?;
                with alloc = alloc { spans.push((entry.at, entry.offset, entry.len)); }
                idx += 1;
            }
        }
        spans.sort_unstable();
        crate::guarded::dedup_sorted(&mut spans);
        with alloc = alloc {
            let mut out = Scratch::with_capacity(spans.len());
            for &(at, offset, len) in spans.iter() {
                out.push(self.decode_slice(offset, len, at, alloc)?);
            }
            Ok(out)
        }
    }

    /// Looks up a member by its crate list index `at` in `O(log M)` via the sorted member
    /// directory and decodes ONLY that single member slice.
    pub fn decode_member_at(&self, at: u32, alloc: Alloc<'r>) -> Result<Option<Member<'r>>, MembersRefused> {
        let dir = self.dir_bytes();
        let mut lo = 0usize;
        let mut hi = self.member_count;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let Some((mid_at, _, _)) = decode_dir_entry(dir, mid) else {
                return Err(MembersRefused::IndexBounds { at: HEADER_LEN });
            };
            if mid_at < at {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        if lo >= self.member_count {
            return Ok(None);
        }
        let Some((found_at, offset, len)) = decode_dir_entry(dir, lo) else {
            return Err(MembersRefused::IndexBounds { at: HEADER_LEN });
        };
        if found_at != at {
            return Ok(None);
        }
        self.decode_slice(offset, len, found_at, alloc).map(Some)
    }
}

/// A stored members record, opened: every member decoded once, its texts and sorted
/// [`MemberOffset`] index borrowed in place.
pub struct View<'r> {
    pub(crate) header: Header,
    /// Sorted by `at`, each once.
    members: Covariant<'r, Vec<Member<'r>>>,
    /// Verified sorted [`MemberOffset`] index bytes borrowed from the record.
    index_bytes: &'r [u8],
    index_start: usize,
    index_count: usize,
}

impl<'r> View<'r> {
    /// The record in `bytes`, its lists in `alloc`: every length, kind byte, directory span,
    /// [`MemberOffset`] entry, and member order checked here once (rule 74), nothing read after
    /// the end.
    pub(crate) fn open(bytes: &'r [u8], alloc: Alloc<'r>) -> Result<View<'r>, MembersRefused> {
        let indexed = IndexedView::open(bytes)?;
        let dir_bytes = indexed.dir_bytes();
        let index_bytes = indexed.index_bytes();

        // 1. Validate member directory: strictly ascending `at`, contiguous spans covering
        //    `payload_start..bytes.len()`.
        let mut expected_off = indexed.payload_start;
        let mut last_at: Option<u32> = None;
        for i in 0..indexed.member_count {
            let entry_pos = HEADER_LEN.saturating_add(i.saturating_mul(MEMBER_DIR_ENTRY));
            let Some((at, offset, len)) = decode_dir_entry(dir_bytes, i) else {
                return Err(MembersRefused::IndexBounds { at: entry_pos });
            };
            if last_at.map_or(false, |before| before >= at) {
                return Err(MembersRefused::Order { at: entry_pos });
            }
            last_at = Some(at);
            let off_u = usize::try_from(offset).unwrap_or(usize::MAX);
            let len_u = usize::try_from(len).unwrap_or(usize::MAX);
            if off_u != expected_off {
                return Err(MembersRefused::IndexBounds { at: entry_pos });
            }
            expected_off = off_u.checked_add(len_u).ok_or(MembersRefused::IndexBounds { at: entry_pos })?;
            if expected_off > bytes.len() {
                return Err(MembersRefused::IndexBounds { at: entry_pos });
            }
        }
        if expected_off < bytes.len() {
            return Err(MembersRefused::Trailing { at: expected_off });
        }

        // 2. Validate sorted `MemberOffset` header index: strictly ascending `(key, at)` and every
        //    entry's `(at, offset, len)` matches its member directory entry exactly.
        let mut prev_key: Option<(Name, u32)> = None;
        for i in 0..indexed.index_count {
            let entry_pos = indexed.index_start.saturating_add(i.saturating_mul(MEMBER_OFFSET_ENTRY));
            let entry = decode_member_offset_entry(index_bytes, i, indexed.index_start)?;
            if prev_key.map_or(false, |prev| prev >= (entry.key, entry.at)) {
                return Err(MembersRefused::Order { at: entry_pos });
            }
            prev_key = Some((entry.key, entry.at));
            // Verify `(entry.at, entry.offset, entry.len)` exists in the member directory.
            let mut lo = 0usize;
            let mut hi = indexed.member_count;
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                let Some((mid_at, _, _)) = decode_dir_entry(dir_bytes, mid) else {
                    return Err(MembersRefused::IndexBounds { at: entry_pos });
                };
                if mid_at < entry.at {
                    lo = mid + 1;
                } else {
                    hi = mid;
                }
            }
            let Some((found_at, dir_off, dir_len)) = decode_dir_entry(dir_bytes, lo) else {
                return Err(MembersRefused::IndexBounds { at: entry_pos });
            };
            if found_at != entry.at || dir_off != entry.offset || dir_len != entry.len {
                return Err(MembersRefused::IndexBounds { at: entry_pos });
            }
        }

        // 3. Decode every member payload and verify exact slice agreement.
        let mut members = with alloc = alloc {
            Covariant::new(Vec::with_capacity(indexed.member_count), alloc)
        };
        for i in 0..indexed.member_count {
            let entry_pos = HEADER_LEN.saturating_add(i.saturating_mul(MEMBER_DIR_ENTRY));
            let Some((at, offset, len)) = decode_dir_entry(dir_bytes, i) else {
                return Err(MembersRefused::IndexBounds { at: entry_pos });
            };
            with alloc = alloc { members.push(indexed.decode_slice(offset, len, at, alloc)?); }
        }
        Ok(View {
            header: indexed.header,
            members,
            index_bytes,
            index_start: indexed.index_start,
            index_count: indexed.index_count,
        })
    }

    /// Looks up the first member matching `key` (file outline or member unit [`Name`]) in
    /// `O(log I + log M)` using the sorted [`MemberOffset`] header index.
    #[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 BLZMEMB v4 O(log M) lookup API"))]
    pub fn lookup_member_by_key(&self, key: Name) -> Option<&Member<'r>> {
        let needle = encode_name_bytes(key);
        let idx = lower_bound_index(self.index_bytes, self.index_count, &needle);
        if idx >= self.index_count {
            return None;
        }
        let off = idx.saturating_mul(MEMBER_OFFSET_ENTRY);
        if self.index_bytes.get(off..off.saturating_add(NAME_LEN)) != Some(&needle[..]) {
            return None;
        }
        let entry = decode_member_offset_entry(self.index_bytes, idx, self.index_start).ok()?;
        self.member(entry.at)
    }

    /// Looks up ALL members owning or reaching `key` in `O(log I + hits * log M)`.
    #[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 BLZMEMB v4 O(log M) lookup API"))]
    pub fn lookup_members_by_key<'a>(&self, key: Name, alloc: Alloc<'a>) -> Scratch<'a, &Member<'r>> {
        let needle = encode_name_bytes(key);
        let mut idx = lower_bound_index(self.index_bytes, self.index_count, &needle);
        let mut out = with alloc = alloc { Scratch::new() };
        while idx < self.index_count {
            let off = idx.saturating_mul(MEMBER_OFFSET_ENTRY);
            if self.index_bytes.get(off..off.saturating_add(NAME_LEN)) != Some(&needle[..]) {
                break;
            }
            if let Ok(entry) = decode_member_offset_entry(self.index_bytes, idx, self.index_start) {
                if let Some(m) = self.member(entry.at) {
                    with alloc = alloc { out.push(m); }
                }
            }
            idx += 1;
        }
        out
    }

    /// Returns all sorted [`MemberOffset`] index entries matching `key` in `O(log I + hits)`.
    #[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 BLZMEMB v4 O(log M) lookup API"))]
    pub fn lookup_offsets_by_key<'a>(&self, key: Name, alloc: Alloc<'a>) -> Scratch<'a, MemberOffset> {
        let needle = encode_name_bytes(key);
        let mut idx = lower_bound_index(self.index_bytes, self.index_count, &needle);
        let mut out = with alloc = alloc { Scratch::new() };
        while idx < self.index_count {
            let off = idx.saturating_mul(MEMBER_OFFSET_ENTRY);
            if self.index_bytes.get(off..off.saturating_add(NAME_LEN)) != Some(&needle[..]) {
                break;
            }
            if let Ok(entry) = decode_member_offset_entry(self.index_bytes, idx, self.index_start) {
                with alloc = alloc { out.push(entry); }
            }
            idx += 1;
        }
        out
    }

    /// Iterates every decoded member in crate-list order.
    #[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 BLZMEMB v4 iterator API"))]
    pub fn iter(&self) -> core::slice::Iter<'_, Member<'r>> {
        self.members.iter()
    }

    #[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 BLZMEMB v4 helper API"))]
    pub fn is_empty(&self) -> bool {
        self.members.is_empty()
    }

    #[cfg_attr(not(test), allow(dead_code, reason = "Phase-2 BLZMEMB v4 helper API"))]
    pub fn index_len(&self) -> usize {
        self.index_count
    }

    /// The member at crate list place `at` as the last request left it, when the record was
    /// made over `today` (graph, tool, and the answer this request starts from) and no outline
    /// in `moved` (sorted) is a file it holds or reaches. `None`: visit it. A member recorded
    /// as [`RefusedWhy::Unstood`] never stands. The caller still compares the unit and the names
    /// input (or refusal state) with today's.
    pub(crate) fn standing(&self, at: u32, today: &Header, moved: &[Name]) -> Option<&Member<'r>> {
        if !self.header.matches(today) {
            return None;
        }
        let place = self.members.binary_search_by_key(&at, |m| m.at).ok()?;
        let member = &self.members[place];
        let hit = |name: &Name| moved.binary_search(name).is_ok();
        match &member.state {
            MemberState::Held(held) => {
                if held.held.iter().any(|h| hit(&h.slot)) || member.not_held.iter().any(hit) {
                    return None;
                }
            }
            MemberState::CutScope(cut) => {
                if cut.held.iter().any(|h| hit(&h.slot)) || member.not_held.iter().any(hit) {
                    return None;
                }
            }
            MemberState::Refused(RefusedWhy::ScopeFailed | RefusedWhy::NoNamesTask) => {
                if member.not_held.iter().any(hit) {
                    return None;
                }
            }
            MemberState::Refused(RefusedWhy::Unstood) => return None,
        }
        Some(member)
    }

    /// THE STAND BELOW THE HEADS (piece A, engine_bodies.rs `groups`): the member at place `at`
    /// when the record was made over `today`, no file it reaches and does not hold is in `moved`,
    /// at least one file it holds is, and each such held file's listing facts today
    /// (`entries_now` of its outline name: engine_listing_record.rs `entries_of`, which hold its
    /// surface and every entry's head and no body) are the ones the record kept. Everything the
    /// record keeps of the member is then today's (its row is keyed by its files' heads,
    /// engine_member_rows.rs THE KEY; its head subjects are its files' entries), and what a visit
    /// would add is the owed files' claims alone: the caller visits it only when a decision
    /// needs them. `None`: it stands whole ([`View::standing`]) or is visited.
    pub(crate) fn standing_below_heads(&self, at: u32, today: &Header, moved: &[Name], entries_now: impl Fn(Name) -> Option<ContentId>) -> Option<&Member<'r>> {
        if !self.header.matches(today) {
            return None;
        }
        let member = self.member(at)?;
        let MemberState::Held(held_member) = &member.state else {
            return None;
        };
        let hit = |name: &Name| moved.binary_search(name).is_ok();
        if member.not_held.iter().any(hit) {
            return None;
        }
        let mut below = false;
        for held in held_member.held.iter().filter(|held| hit(&held.slot)) {
            if entries_now(held.slot) != Some(held.entries) {
                return None;
            }
            below = true;
        }
        below.then_some(member)
    }

    pub(crate) fn len(&self) -> usize {
        self.members.len()
    }

    /// The member at crate list place `at` as the last record holds it, whatever the header:
    /// what the ready setup reads back for a member it will visit (its held and not-held files,
    /// engine_bodies.rs `BodiesStage::ready_reads`), never what a member stands on ([`View::standing`]).
    pub(crate) fn member(&self, at: u32) -> Option<&Member<'r>> {
        let place = self.members.binary_search_by_key(&at, |m| m.at).ok()?;
        Some(&self.members[place])
    }
}

#[cfg(test)]
mod tests {
    use super::{
        CONTENT_STABLE_SERIAL, COUNT_AT, ContentId, Covariant, CutScopeMember, Header, Held, HeldMember,
        IndexedView, Key, MEMBER_OFFSET_ENTRY, Member, MemberState, MembersRefused, NAME_LEN, Name,
        RefusedWhy, Scratch, Tool, Unit, Vec, View, Writer,
    };

    fn name(kind: blaze_drive::Kind, b: u8) -> Name {
        Name::new(kind, ContentId([b; 32]))
    }

    fn header(made_at: u64) -> Header {
        Header { graph_out: ContentId([1; 32]), tool: Tool(ContentId([2; 32])), made_at }
    }

    /// THE ROUND TRIP (rule 26): a record opens to what was written, and a member stands only
    /// over today's header and when no moved outline is its file. CONTROLS (rule 23): a moved
    /// held file, a moved reached file, another serial, a cut byte, an old version.
    #[test]
    fn a_members_record_round_trips_and_stands_by_its_read_list() {
        let alloc = blaze_own::testing::heap().alloc();
        let kind = blaze_drive::Kind::FileItems;
        let (held_slot, reached, other) = (name(kind, 10), name(kind, 11), name(kind, 12));
        let mut named = Covariant::new(Vec::new(), alloc);
        with alloc = alloc { named.push("a body a macro wrote"); }
        let mut held = Covariant::new(Vec::new(), alloc);
        with alloc = alloc { held.push(Held { file: 0, slot: held_slot, path: b"c5/src/lib.rs", entries: ContentId([4; 32]) }); }
        let mut not_held = with alloc = alloc { Scratch::new() };
        with alloc = alloc { not_held.push(reached); }
        let unit = Unit { name: name(blaze_drive::Kind::CrateScope, 5), prefix: [6; 8], test: false };
        let names = name(blaze_drive::Kind::CrateScope, 7);
        let names_out = ContentId([9; 32]);
        let row = Key(ContentId([8; 32]));
        let member = Member { at: 3, unit, state: MemberState::Held(HeldMember { names, names_out, row, uncovered: 1, named, held }), not_held };
        let mut writer = Writer::new(&header(9), alloc);
        writer.member(&member);
        let bytes = writer.finish();
        let view = View::open(&bytes, alloc).expect("the record opens");
        assert_eq!(view.header, header(9));
        assert_eq!(view.len(), 1);
        let got = view.standing(3, &header(9), &[other]).expect("a member none of whose files moved stands");
        let MemberState::Held(got_held) = &got.state else { panic!("expected a held member") };
        assert_eq!((got.unit, got_held.names, got_held.names_out, got_held.row, got_held.uncovered), (unit, names, names_out, row, 1));
        assert_eq!(&got_held.named[..], &["a body a macro wrote"]);
        assert_eq!(got_held.held[0].path, b"c5/src/lib.rs");
        assert_eq!(&got.not_held[..], &[reached]);
        // Written again from what was read: the same bytes (a standing member is copied whole).
        let mut again = Writer::new(&header(9), alloc);
        again.member(got);
        assert_eq!(&again.finish()[..], &bytes[..], "a member read and written again is the same bytes");
        assert!(view.standing(3, &header(9), &[held_slot]).is_none(), "CONTROL: a moved held file");
        assert!(view.standing(3, &header(9), &[reached]).is_none(), "CONTROL: a moved reached file");
        assert!(view.standing(3, &header(10), &[]).is_none(), "CONTROL: another answer's record");
        assert!(view.standing(4, &header(9), &[]).is_none(), "a member the record does not hold");
        // The last byte is in the last reached name: cutting it makes the member directory's
        // payload span exceed the truncated record, refused as `IndexBounds`.
        assert!(matches!(View::open(&bytes[..bytes.len() - 1], alloc), Err(MembersRefused::IndexBounds { .. })), "CONTROL: a cut byte");
        // A cut in the header is short of its field.
        assert!(matches!(View::open(&bytes[..COUNT_AT + 2], alloc), Err(MembersRefused::Short { what: "members", need: 2, .. })), "CONTROL: a cut header");
        let mut old = with alloc = alloc { Scratch::new() };
        with alloc = alloc { old.extend_from_slice(&bytes); }
        old[7] = 3;
        assert!(matches!(View::open(&old, alloc), Err(MembersRefused::Magic)), "CONTROL: v3 version refused");
    }

    /// CUT-SCOPE MEMBERS ROUND-TRIP AND STANDING RULES: `MemberState::CutScope` round-trips
    /// byte-identically, stands when none of its held or reached files moved, never stands below
    /// heads, and stops standing if either a held file or a reached file moved.
    #[test]
    fn cut_scope_members_round_trip_and_stand_by_their_read_list() {
        let alloc = blaze_own::testing::heap().alloc();
        let kind = blaze_drive::Kind::FileItems;
        let (held_slot, reached, other) = (name(kind, 30), name(kind, 31), name(kind, 32));
        let mut held = Covariant::new(Vec::new(), alloc);
        with alloc = alloc { held.push(Held { file: 0, slot: held_slot, path: b"b/src/lib.rs", entries: ContentId([7; 32]) }); }
        let mut not_held = with alloc = alloc { Scratch::new() };
        with alloc = alloc { not_held.push(reached); }
        let unit = Unit { name: name(blaze_drive::Kind::CrateScope, 11), prefix: [12; 8], test: false };
        let own_names = name(blaze_drive::Kind::CrateScope, 11);
        let own_out = ContentId([13; 32]);
        let missing = name(blaze_drive::Kind::CrateScope, 14);
        let member = Member {
            at: 1,
            unit,
            state: MemberState::CutScope(CutScopeMember {
                names: own_names,
                names_out: own_out,
                missing,
                missing_failed: true,
                held,
            }),
            not_held,
        };
        let mut writer = Writer::new(&header(5), alloc);
        writer.member(&member);
        let bytes = writer.finish();
        let view = View::open(&bytes, alloc).expect("the record opens");
        let got = view.standing(1, &header(5), &[other]).expect("CutScope stands when no file moved");
        let MemberState::CutScope(got_cut) = &got.state else { panic!("expected CutScope") };
        assert_eq!((got.unit, got_cut.names, got_cut.names_out, got_cut.missing, got_cut.missing_failed), (unit, own_names, own_out, missing, true));
        assert_eq!(got_cut.held.len(), 1);
        assert_eq!(got_cut.held[0].slot, held_slot);
        assert_eq!(&got.not_held[..], &[reached]);
        let mut again = Writer::new(&header(5), alloc);
        again.member(got);
        assert_eq!(&again.finish()[..], &bytes[..], "CutScope round-trips byte-for-byte");
        assert!(view.standing(1, &header(5), &[held_slot]).is_none(), "CONTROL: moved held file breaks CutScope stand");
        assert!(view.standing(1, &header(5), &[reached]).is_none(), "CONTROL: moved reached file breaks CutScope stand");
        assert!(view.standing_below_heads(1, &header(5), &[held_slot], |_| Some(ContentId([7; 32]))).is_none(), "CutScope never stands below heads");
    }

    /// REFUSED MEMBERS ROUND-TRIP AND STANDING RULES: `ScopeFailed` and `NoNamesTask` round-trip,
    /// expose their full `not_held` reach, and stand when no reached file moved; `Unstood`
    /// round-trips and exposes its reach via `member()` but NEVER stands (`standing` and
    /// `standing_below_heads` both return `None`).
    #[test]
    fn refused_members_round_trip_and_respect_standing_rules() {
        let alloc = blaze_own::testing::heap().alloc();
        let kind = blaze_drive::Kind::FileItems;
        let (f0, f1, f2, other) = (name(kind, 20), name(kind, 21), name(kind, 22), name(kind, 23));
        let unit = |b: u8| Unit { name: name(blaze_drive::Kind::CrateScope, b), prefix: [b; 8], test: false };
        let mut r0 = with alloc = alloc { Scratch::new() };
        with alloc = alloc { r0.push(f0); }
        let mut r1 = with alloc = alloc { Scratch::new() };
        with alloc = alloc { r1.push(f1); }
        let mut r2 = with alloc = alloc { Scratch::new() };
        with alloc = alloc { r2.push(f2); }
        let m0 = Member { at: 0, unit: unit(1), state: MemberState::Refused(RefusedWhy::ScopeFailed), not_held: r0 };
        let m1 = Member { at: 1, unit: unit(2), state: MemberState::Refused(RefusedWhy::NoNamesTask), not_held: r1 };
        let m2 = Member { at: 2, unit: unit(3), state: MemberState::Refused(RefusedWhy::Unstood), not_held: r2 };
        let mut writer = Writer::new(&header(4), alloc);
        writer.member(&m0);
        writer.member(&m1);
        writer.member(&m2);
        let bytes = writer.finish();
        let view = View::open(&bytes, alloc).expect("the record opens");
        assert_eq!(view.len(), 3);
        let g0 = view.standing(0, &header(4), &[other]).expect("ScopeFailed stands when no file moved");
        assert!(matches!(g0.state, MemberState::Refused(RefusedWhy::ScopeFailed)));
        assert_eq!(&g0.not_held[..], &[f0]);
        assert!(view.standing(0, &header(4), &[f0]).is_none(), "CONTROL: moved reached file breaks ScopeFailed stand");
        let g1 = view.standing(1, &header(4), &[other]).expect("NoNamesTask stands when no file moved");
        assert!(matches!(g1.state, MemberState::Refused(RefusedWhy::NoNamesTask)));
        assert_eq!(&g1.not_held[..], &[f1]);
        assert!(view.standing(1, &header(4), &[f1]).is_none(), "CONTROL: moved reached file breaks NoNamesTask stand");
        assert!(view.standing(2, &header(4), &[]).is_none(), "Unstood never stands");
        assert!(view.standing_below_heads(0, &header(4), &[f0], |_| Some(ContentId([1; 32]))).is_none(), "Refused never stands below heads");
        let g2 = view.member(2).expect("Unstood is still present for Reach::of_members");
        assert!(matches!(g2.state, MemberState::Refused(RefusedWhy::Unstood)));
        assert_eq!(&g2.not_held[..], &[f2]);
        // Re-written byte-identical.
        let mut again = Writer::new(&header(4), alloc);
        again.member(g0);
        again.member(g1);
        again.member(g2);
        assert_eq!(&again.finish()[..], &bytes[..], "refused members round-trip byte-for-byte");
        // Corrupt state tag byte is refused with `MembersRefused::State`.
        let mut bad = with alloc = alloc { Scratch::new() };
        with alloc = alloc { bad.extend_from_slice(&bytes); }
        let indexed = IndexedView::open(&bytes).expect("v4 header opens");
        let first_state_tag = indexed.payload_start + 4 + 33 + 8 + 1;
        bad[first_state_tag] = 99;
        assert!(matches!(View::open(&bad, alloc), Err(MembersRefused::State { byte: 99, .. })));
    }

    /// THE STAND BELOW THE HEADS (`View::standing_below_heads`): a member whose moved held file
    /// keeps its listing facts stands below its heads; CONTROLS (rule 23): the facts moved, no
    /// facts today (no outline), a moved reached file, another answer's record, and no held file
    /// moved (a whole stand, `View::standing`'s, not this one's).
    #[test]
    fn a_member_stands_below_its_heads_only_when_its_moved_files_keep_their_entries() {
        let alloc = blaze_own::testing::heap().alloc();
        let kind = blaze_drive::Kind::FileItems;
        let (held_slot, reached, other) = (name(kind, 10), name(kind, 11), name(kind, 12));
        let entries = ContentId([4; 32]);
        let mut held = Covariant::new(Vec::new(), alloc);
        with alloc = alloc { held.push(Held { file: 0, slot: held_slot, path: b"c5/src/lib.rs", entries }); }
        let mut not_held = with alloc = alloc { Scratch::new() };
        with alloc = alloc { not_held.push(reached); }
        let unit = Unit { name: name(blaze_drive::Kind::CrateScope, 5), prefix: [6; 8], test: true };
        let member = Member {
            at: 3,
            unit,
            state: MemberState::Held(HeldMember {
                names: name(blaze_drive::Kind::CrateScope, 7),
                names_out: ContentId([9; 32]),
                row: Key(ContentId([8; 32])),
                uncovered: 0,
                named: Covariant::new(Vec::new(), alloc),
                held,
            }),
            not_held,
        };
        let mut writer = Writer::new(&header(9), alloc);
        writer.member(&member);
        let bytes = writer.finish();
        let view = View::open(&bytes, alloc).expect("the record opens");
        let same = |_: Name| Some(entries);
        assert!(view.standing_below_heads(3, &header(9), &[held_slot], same).is_some(), "a held file moved below its heads");
        assert!(view.standing_below_heads(3, &header(9), &[held_slot], |_| Some(ContentId([5; 32]))).is_none(), "CONTROL: its entries moved");
        assert!(view.standing_below_heads(3, &header(9), &[held_slot], |_| None).is_none(), "CONTROL: no facts today");
        let mut both = [held_slot, reached];
        both.sort_unstable();
        assert!(view.standing_below_heads(3, &header(9), &both, same).is_none(), "CONTROL: a moved reached file");
        assert!(view.standing_below_heads(3, &header(10), &[held_slot], same).is_none(), "CONTROL: another answer's record");
        assert!(view.standing_below_heads(3, &header(9), &[other], same).is_none(), "no held file moved: a whole stand, not this one");
    }

    /// CONTENT-STABLE MEMBERS RECORD (`CONTENT_STABLE_SERIAL == 0`): a record written with
    /// `made_at == 0` stands and stands below heads across advancing answer serials without
    /// rewriting its bytes, while still refusing a changed `graph_out` or `tool`.
    #[test]
    fn content_stable_members_record_stands_across_serials_and_refuses_graph_or_tool_change() {
        let alloc = blaze_own::testing::heap().alloc();
        let kind = blaze_drive::Kind::FileItems;
        let (held_slot, other) = (name(kind, 40), name(kind, 41));
        let entries = ContentId([11; 32]);
        let mut held = Covariant::new(Vec::new(), alloc);
        with alloc = alloc { held.push(Held { file: 0, slot: held_slot, path: b"c/src/lib.rs", entries }); }
        let member = Member {
            at: 0,
            unit: Unit { name: name(blaze_drive::Kind::CrateScope, 1), prefix: [1; 8], test: false },
            state: MemberState::Held(HeldMember {
                names: name(blaze_drive::Kind::CrateScope, 1),
                names_out: ContentId([2; 32]),
                row: Key(ContentId([3; 32])),
                uncovered: 0,
                named: Covariant::new(Vec::new(), alloc),
                held,
            }),
            not_held: with alloc = alloc { Scratch::new() },
        };
        let mut writer = Writer::new(&header(CONTENT_STABLE_SERIAL), alloc);
        writer.member(&member);
        let bytes = writer.finish();
        let view = View::open(&bytes, alloc).expect("opens");
        assert!(view.standing(0, &header(1), &[other]).is_some(), "stands at serial 1");
        assert!(view.standing(0, &header(42), &[other]).is_some(), "stands at serial 42");
        assert!(view.standing_below_heads(0, &header(99), &[held_slot], |_| Some(entries)).is_some(), "stands below heads at serial 99");
        let diff_graph = Header { graph_out: ContentId([99; 32]), ..header(42) };
        let diff_tool = Header { tool: Tool(ContentId([98; 32])), ..header(42) };
        assert!(view.standing(0, &diff_graph, &[other]).is_none(), "CONTROL: changed graph_out is refused");
        assert!(view.standing(0, &diff_tool, &[other]).is_none(), "CONTROL: changed tool is refused");
        assert!(view.standing_below_heads(0, &diff_graph, &[held_slot], |_| Some(entries)).is_none(), "CONTROL: changed graph_out refused below heads");
    }

    /// `BLZMEMB` v4 `O(k log M)` `MemberOffset` HEADER INDEX:
    /// - `IndexedView::open` opens a 256-member record in `O(1)` without scanning member payloads.
    /// - `lookup_member_by_key`, `lookup_members_by_key`, `lookup_members_by_keys`, and
    ///   `decode_member_at` locate and decode ONLY the `<= k` members owning/reaching edited files
    ///   (including multi-holder files shared across members) and agree with `View::open`.
    /// - CONTROL (rule 23): corrupting an unrelated member's state byte breaks `View::open`, while
    ///   `IndexedView::lookup_member_by_key` for an unaffected file succeeds without ever touching
    ///   the corrupted unrelated member's payload!
    #[test]
    fn indexed_view_opens_in_o1_and_looks_up_k_members_in_o_k_log_m() {
        let alloc = blaze_own::testing::heap().alloc();
        let file_kind = blaze_drive::Kind::FileItems;
        let scope_kind = blaze_drive::Kind::CrateScope;
        let shared_file = Name::new(file_kind, ContentId::of("test shared file", b"shared/common.rs"));
        let reached_file = Name::new(file_kind, ContentId::of("test reached file", b"shared/reached.rs"));
        let missing_file = Name::new(file_kind, ContentId::of("test missing file", b"no/such/file.rs"));

        let total_members: u32 = 256;
        let mut writer = Writer::new(&header(CONTENT_STABLE_SERIAL), alloc);
        let mut unique_files: Scratch<'_, Name> = with alloc = alloc { Scratch::with_capacity(usize::try_from(total_members).unwrap_or(0)) };
        let mut unit_names: Scratch<'_, Name> = with alloc = alloc { Scratch::with_capacity(usize::try_from(total_members).unwrap_or(0)) };

        for m in 0..total_members {
            let file_name = Name::new(file_kind, ContentId::of("test member file", &m.to_le_bytes()));
            let unit_name = Name::new(scope_kind, ContentId::of("test member unit", &m.to_le_bytes()));
            with alloc = alloc { unique_files.push(file_name); }
            with alloc = alloc { unit_names.push(unit_name); }

            let mut held = Covariant::new(Vec::new(), alloc);
            with alloc = alloc {
                held.push(Held {
                    file: 0,
                    slot: file_name,
                    path: b"crate/src/lib.rs",
                    entries: ContentId::of("test entries", &m.to_le_bytes()),
                });
            }
            // Members 17 and 211 both hold `shared_file` (multi-holder file).
            if m == 17 || m == 211 {
                with alloc = alloc {
                    held.push(Held {
                        file: 1,
                        slot: shared_file,
                        path: b"shared/common.rs",
                        entries: ContentId::of("test shared entries", b"shared"),
                    });
                }
            }
            let mut not_held = with alloc = alloc { Scratch::new() };
            if m == 99 {
                with alloc = alloc { not_held.push(reached_file); }
            }
            let mut prefix = [0u8; 8];
            prefix[..4].copy_from_slice(&m.to_le_bytes());
            let member = Member {
                at: m,
                unit: Unit { name: unit_name, prefix, test: (m % 2) == 1 },
                state: MemberState::Held(HeldMember {
                    names: unit_name,
                    names_out: ContentId::of("test names out", &m.to_le_bytes()),
                    row: Key(ContentId::of("test row", &m.to_le_bytes())),
                    uncovered: 0,
                    named: Covariant::new(Vec::new(), alloc),
                    held,
                }),
                not_held,
            };
            writer.member(&member);
        }

        let bytes = writer.finish();
        let full = View::open(&bytes, alloc).expect("full view opens");
        let indexed = IndexedView::open(&bytes).expect("indexed view opens in O(1)");
        assert_eq!(full.len(), 256);
        assert_eq!(indexed.len(), 256);
        assert_eq!(full.index_len(), indexed.index_len());
        assert!(!full.is_empty() && !indexed.is_empty());

        // Single-file lookup by unique held file and by unit name.
        let target_at = 193usize;
        let by_file = indexed
            .lookup_member_by_key(unique_files[target_at], alloc)
            .expect("indexed file lookup")
            .expect("member 193 found");
        assert_eq!(by_file.at, 193);
        assert_eq!(full.lookup_member_by_key(unique_files[target_at]).map(|m| m.at), Some(193));
        assert_eq!(
            indexed.lookup_member_by_key(unit_names[42], alloc).expect("unit lookup").map(|m| m.at),
            Some(42)
        );
        assert_eq!(full.lookup_member_by_key(unit_names[42]).map(|m| m.at), Some(42));
        assert!(indexed.lookup_member_by_key(missing_file, alloc).expect("missing lookup").is_none());
        assert!(full.lookup_member_by_key(missing_file).is_none());

        // Multi-holder file lookup returns both owning members in sorted `at` order.
        let shared_members = indexed.lookup_members_by_key(shared_file, alloc).expect("multi-holder lookup");
        assert_eq!(shared_members.len(), 2);
        assert_eq!((shared_members[0].at, shared_members[1].at), (17, 211));
        let full_shared = full.lookup_members_by_key(shared_file, alloc);
        assert_eq!(full_shared.len(), 2);
        assert_eq!((full_shared[0].at, full_shared[1].at), (17, 211));

        // Reached `not_held` file lookup locates member 99.
        let reached_member = indexed
            .lookup_member_by_key(reached_file, alloc)
            .expect("reached lookup")
            .expect("member 99 found");
        assert_eq!(reached_member.at, 99);

        // Batch `O(k log M)` lookup deduplicates overlapping keys cleanly.
        let batch = indexed
            .lookup_members_by_keys(&[unique_files[17], shared_file, reached_file, missing_file], alloc)
            .expect("batch lookup");
        assert_eq!(batch.len(), 3);
        assert_eq!((batch[0].at, batch[1].at, batch[2].at), (17, 99, 211));

        // Direct `decode_member_at` in `O(log M)`.
        let decoded_200 = indexed.decode_member_at(200, alloc).expect("at 200").expect("present");
        assert_eq!(decoded_200.at, 200);
        assert!(indexed.decode_member_at(999, alloc).expect("missing at").is_none());

        // CONTROL (rule 23): corrupt member 5's state tag byte. Full `View::open` catches it,
        // while `IndexedView::lookup_member_by_key` for member 193's file NEVER decodes member 5.
        let mut damaged = with alloc = alloc { Scratch::new() };
        with alloc = alloc { damaged.extend_from_slice(&bytes); }
        let m5_offsets = indexed.lookup_offsets_by_key(unit_names[5], alloc).expect("m5 offset");
        assert_eq!(m5_offsets.len(), 1);
        let m5_state_tag = usize::try_from(m5_offsets[0].offset).unwrap_or(0) + 4 + 33 + 8 + 1;
        damaged[m5_state_tag] = 77;
        assert!(matches!(View::open(&damaged, alloc), Err(MembersRefused::State { byte: 77, .. })));
        let damaged_indexed = IndexedView::open(&damaged).expect("header still valid in O(1)");
        let ok_193 = damaged_indexed
            .lookup_member_by_key(unique_files[193], alloc)
            .expect("unaffected member 193 still decodes cleanly")
            .expect("member 193 present");
        assert_eq!(ok_193.at, 193);
        assert!(matches!(
            damaged_indexed.lookup_member_by_key(unit_names[5], alloc),
            Err(MembersRefused::State { byte: 77, .. })
        ));
    }

    /// `MemberOffset` HEADER INDEX CORRUPTION CONTROLS: unsorted index entries, out-of-bounds
    /// `(offset, len)` spans, and mismatched `payload_start` are refused by name.
    #[test]
    fn member_offset_index_order_and_bounds_corruption_refused() {
        let alloc = blaze_own::testing::heap().alloc();
        let file_kind = blaze_drive::Kind::FileItems;
        let scope_kind = blaze_drive::Kind::CrateScope;
        let mut writer = Writer::new(&header(1), alloc);
        for m in 0..2u32 {
            let mut held = Covariant::new(Vec::new(), alloc);
            with alloc = alloc {
                held.push(Held {
                    file: 0,
                    slot: name(file_kind, u8::try_from(10 + m).unwrap_or(0)),
                    path: b"src/lib.rs",
                    entries: ContentId([u8::try_from(20 + m).unwrap_or(0); 32]),
                });
            }
            writer.member(&Member {
                at: m,
                unit: Unit { name: name(scope_kind, u8::try_from(1 + m).unwrap_or(0)), prefix: [u8::try_from(m).unwrap_or(0); 8], test: false },
                state: MemberState::Held(HeldMember {
                    names: name(scope_kind, u8::try_from(1 + m).unwrap_or(0)),
                    names_out: ContentId([3; 32]),
                    row: Key(ContentId([4; 32])),
                    uncovered: 0,
                    named: Covariant::new(Vec::new(), alloc),
                    held,
                }),
                not_held: with alloc = alloc { Scratch::new() },
            });
        }
        let bytes = writer.finish();
        let indexed = IndexedView::open(&bytes).expect("opens");
        assert!(indexed.index_len() >= 4);

        // 1. Corrupt `payload_start` -> refused with `IndexBounds`.
        let mut bad_start = with alloc = alloc { Scratch::new() };
        with alloc = alloc { bad_start.extend_from_slice(&bytes); }
        let wrong_start = u32::try_from(indexed.payload_start + 1).unwrap_or(u32::MAX);
        bad_start[88..92].copy_from_slice(&wrong_start.to_le_bytes());
        assert!(matches!(IndexedView::open(&bad_start), Err(MembersRefused::IndexBounds { .. })));

        // 2. Swap first two sorted `MemberOffset` entries -> refused with `Order` by `View::open`.
        let mut bad_order = with alloc = alloc { Scratch::new() };
        with alloc = alloc { bad_order.extend_from_slice(&bytes); }
        let a0 = indexed.index_start;
        let a1 = a0 + MEMBER_OFFSET_ENTRY;
        let a2 = a1 + MEMBER_OFFSET_ENTRY;
        let mut tmp = [0u8; MEMBER_OFFSET_ENTRY];
        tmp.copy_from_slice(&bad_order[a0..a1]);
        bad_order.copy_within(a1..a2, a0);
        bad_order[a1..a2].copy_from_slice(&tmp);
        assert!(matches!(View::open(&bad_order, alloc), Err(MembersRefused::Order { .. })));

        // 3. Corrupt an index entry's offset -> refused with `IndexBounds`.
        let mut bad_off = with alloc = alloc { Scratch::new() };
        with alloc = alloc { bad_off.extend_from_slice(&bytes); }
        let off_field = a0 + NAME_LEN + 4;
        bad_off[off_field..off_field + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(matches!(View::open(&bad_off, alloc), Err(MembersRefused::IndexBounds { .. })));
    }

    /// A members record carrying the previous `BLZMEMB\x03` magic is refused as
    /// [`MembersRefused::Magic`] by both [`IndexedView::open`] and [`View::open`]
    /// (rule persisted-state-round-trips).
    #[test]
    fn rejects_previous_magic() {
        let alloc = blaze_own::testing::heap().alloc();
        let bytes = Writer::new(&header(1), alloc).finish();
        assert!(IndexedView::open(&bytes).is_ok(), "control: current BLZMEMB v4 header opens");
        assert!(View::open(&bytes, alloc).is_ok(), "control: current BLZMEMB v4 record opens");

        let mut old = with alloc = alloc { Scratch::new() };
        with alloc = alloc { old.extend_from_slice(&bytes); }
        assert_eq!(&old[..8], b"BLZMEMB\x04".as_slice());
        old[..8].copy_from_slice(b"BLZMEMB\x03");
        assert_eq!(IndexedView::open(&old).err(), Some(MembersRefused::Magic));
        assert_eq!(View::open(&old, alloc).err(), Some(MembersRefused::Magic));
    }
}
