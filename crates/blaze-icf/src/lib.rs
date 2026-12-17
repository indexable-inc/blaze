//! Deterministic read-only data deduplication and relocation-normalized function folding.

#![no_std]
#![forbid(unsafe_code)]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]

use blaze_code::record::{OWN_CODE, OWN_RELRO, Space, Symbol, Target};
use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec as CapVec};
use blaze_tier::record::{RecordView, RelocKind};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct IcfStats {
    pub icf_merged_fns: u32,
    pub icf_rounds: u32,
    pub icf_param_merged_fns: u32,
    pub icf_param_bytes_saved: u64,
    pub rodata_deduped_items: u32,
    pub rodata_deduped_bytes: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParamMergeGroup {
    pub canonical_pos: u32,
    pub member_count: u32,
    /// Index in the canonical record's target table.
    pub diff_reloc_idx: u32,
    pub saved_bytes: u64,
}

#[must_use]
pub struct DataDedupPlan {
    pub rep: CapVec<u32>,
    pub effective_align: CapVec<u32>,
    pub deduped_items: u32,
    pub deduped_bytes: u64,
}

impl DataDedupPlan {
    pub fn free(self) using alloc: Alloc<'_> {
        self.rep.free();
        self.effective_align.free();
    }
}

/// Borrowed data projected by the caller. Only eligible objects return a symbol.
/// Equal digests are candidates for exact comparison, never proof of equality.
pub trait Datum {
    fn align(&self) -> u32;
    fn byte_len(&self) -> usize;
    fn candidate(&self) -> Option<Symbol>;
    fn digest(&self) -> Digest;
    fn same_data(&self, other: &Self) -> bool;
}

fn validate_pins(pinned_symbols: &[Symbol]) -> Result<(), FoldError> {
    if !pinned_symbols.is_sorted() {
        return Err(FoldError::Incomplete("ICF pinned symbol order"));
    }
    Ok(())
}

/// `by_target` must be a permutation with candidates in strictly increasing
/// symbol order. Layout visits that order and needs each representative first.
/// `pinned_symbols` must be sorted for binary search.
pub fn dedup_readonly_data<D: Datum>(
    data: &[D],
    by_target: &[u32],
    is_init: &[bool],
    is_custom: &[bool],
    pinned_symbols: &[Symbol],
) -> Result<DataDedupPlan, FoldError> using alloc: Alloc<'_> {
    let count = u32::try_from(data.len()).map_err(|cause| FoldError::Integer {
        what: "ICF datum count", len: usize_to_u64(data.len()), cause,
    })?;
    if by_target.len() != data.len() || is_init.len() != data.len() || is_custom.len() != data.len() {
        return Err(FoldError::Incomplete("ICF datum tables"));
    }
    validate_pins(pinned_symbols)?;
    let mut rep = LinearGuard::new(
        CapVec::try_with_capacity(data.len())
            .map_err(|cause| FoldError::Allocation { what: "ICF datum representatives", cause })?,
        move |v| v.drop_with(alloc),
    );
    let mut effective_align = LinearGuard::new(
        CapVec::try_with_capacity(data.len())
            .map_err(|cause| FoldError::Allocation { what: "ICF datum alignments", cause })?,
        move |v| v.drop_with(alloc),
    );
    for i in 0..count {
        rep.push(i);
        effective_align.push(0);
    }

    let mut entries = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    let mut previous = None;
    for (rank, &i) in by_target.iter().enumerate() {
        let datum = data.get(idx(i)).ok_or(FoldError::Limit("ICF datum index", u64::from(i)))?;
        // Zero marks an unvisited index. Equal table lengths then prove coverage.
        let slot = at_mut(effective_align.as_mut_slice(), idx(i))?;
        if *slot != 0 {
            return Err(FoldError::Incomplete("duplicate ICF datum index"));
        }
        let align = datum.align();
        if !align.is_power_of_two() {
            return Err(FoldError::Limit("ICF datum alignment", u64::from(align)));
        }
        *slot = align;
        if let Some(symbol) = datum.candidate() {
            if previous.is_some_and(|prev| prev >= symbol) {
                return Err(FoldError::Incomplete("ICF candidate symbol order"));
            }
            previous = Some(symbol);
            if !*at(is_init, idx(i))? && !*at(is_custom, idx(i))? && pinned_symbols.binary_search(&symbol).is_err() {
                entries.try_push((datum.digest(), rank, i))
                    .map_err(|failure| FoldError::Allocation { what: "ICF datum hashes", cause: failure.why })?;
            }
        }
    }
    entries.as_mut_slice().sort_unstable();
    let mut deduped_items = 0;
    let mut deduped_bytes = 0u64;
    for bucket in runs(entries.as_slice(), |a, b| a.0 == b.0) {
        // A digest collision may cost a deduplication, never a quadratic search.
        let (&(_, _, canonical), rest) = bucket.split_first().ok_or(FoldError::Incomplete("empty ICF bucket"))?;
        let representative = at(data, idx(canonical))?;
        for &(_, _, current) in rest {
            let datum = at(data, idx(current))?;
            let len = datum.byte_len();
            if representative.byte_len() == len && representative.same_data(datum) {
                *at_mut(rep.as_mut_slice(), idx(current))? = canonical;
                let current_align = *at(effective_align.as_slice(), idx(current))?;
                let align = at_mut(effective_align.as_mut_slice(), idx(canonical))?;
                *align = (*align).max(current_align);
                deduped_items += 1;
                deduped_bytes = deduped_bytes.checked_add(usize_to_u64(len))
                    .ok_or(FoldError::Limit("ICF deduplicated bytes", u64::MAX))?;
            }
        }
    }
    Ok(DataDedupPlan {
        rep: LinearGuard::dismiss(rep),
        effective_align: LinearGuard::dismiss(effective_align),
        deduped_items,
        deduped_bytes,
    })
}

#[cfg(test)]
mod datum_tests {
    use super::{Datum, Digest, Symbol, dedup_readonly_data};

    #[derive(Clone, Copy)]
    struct Item {
        id: u8,
        byte: u8,
        align: u32,
    }

    impl Datum for Item {
        fn align(&self) -> u32 { self.align }
        fn byte_len(&self) -> usize { 1 }
        fn candidate(&self) -> Option<Symbol> { Some(Symbol([self.id; 32])) }
        fn digest(&self) -> Digest { Digest::new() }
        fn same_data(&self, other: &Self) -> bool { self.byte == other.byte }
    }

    #[test]
    fn rejects_invalid_alignment_permutations_and_search_order() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let first = Item { id: 1, byte: 0, align: 1 };
            let second = Item { id: 2, ..first };
            let none: &[Symbol] = &[];
            let reversed = [Symbol([2; 32]), Symbol([1; 32])];
            for (item, order, pins) in [
                (Item { align: 0, ..second }, [0, 1], none),
                (Item { align: 3, ..second }, [0, 1], none),
                (second, [0, 0], none),
                (second, [0, u32::MAX], none),
                (second, [1, 0], none),
                (first, [0, 1], none),
                (second, [0, 1], reversed.as_slice()),
            ] {
                let result = dedup_readonly_data(&[first, item], &order, &[false; 2], &[false; 2], pins);
                assert!(result.map(|plan| plan.free()).is_err());
            }
        }
    }

    #[test]
    fn digest_collision_respects_exact_bytes_pins_and_target_rank() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let first = Item { id: 1, byte: 0, align: 4 };
            let items = [
                Item { id: 4, align: 1 << 31, ..first },
                Item { id: 3, ..first },
                Item { id: 2, byte: 1, ..first },
                first,
            ];
            let plan = match dedup_readonly_data(
                &items, &[3, 2, 1, 0], &[false; 4], &[false; 4], &[Symbol([3; 32])],
            ) {
                Ok(plan) => plan,
                Err(error) => panic!("deduplication failed: {error:?}"),
            };
            assert_eq!(plan.rep.as_slice(), &[3, 1, 2, 3]);
            assert_eq!(plan.effective_align.as_slice(), &[1 << 31, 4, 4, 1 << 31]);
            assert_eq!((plan.deduped_items, plan.deduped_bytes), (1, 1));
            plan.free();
        }
    }
}

#[must_use]
pub struct IcfPlan {
    pub rep: CapVec<u32>,
    pub param_groups: CapVec<ParamMergeGroup>,
    pub stats: IcfStats,
}

impl IcfPlan {
    pub fn free(self) using alloc: Alloc<'_> {
        self.rep.free();
        self.param_groups.free();
    }
}

fn idx(value: u32) -> usize {
    #[cfg(target_pointer_width = "64")]
    {
        let [a, b, c, d] = value.to_le_bytes();
        usize::from_le_bytes([a, b, c, d, 0, 0, 0, 0])
    }
    #[cfg(target_pointer_width = "32")]
    { usize::from_le_bytes(value.to_le_bytes()) }
}

fn usize_to_u64(value: usize) -> u64 {
    #[cfg(target_pointer_width = "64")]
    { u64::from_le_bytes(value.to_le_bytes()) }
    #[cfg(target_pointer_width = "32")]
    { u64::from(u32::from_le_bytes(value.to_le_bytes())) }
}

// Internal partition indices are bounded by the checked order length. Site
// indices and signature lengths are bounded by each checked record's use count.
fn index(value: usize) -> u32 {
    blaze_own::low_u32(usize_to_u64(value))
}

#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Digest(u64, u64);

fn splitmix(mut word: u64) -> u64 {
    word = (word ^ (word >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    word = (word ^ (word >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    word ^ (word >> 31)
}

impl Digest {
    pub fn new() -> Self {
        Self(0x243F_6A88_85A3_08D3, 0x1319_8A2E_0370_7344)
    }

    pub fn word(&mut self, word: u64) {
        self.0 = splitmix(self.0 ^ word.wrapping_add(0x9E37_79B9_7F4A_7C15));
        self.1 = splitmix(self.1.wrapping_add(word ^ 0xD1B5_4A32_D192_ED03));
    }

    pub fn len(&mut self, len: usize) {
        self.word(usize_to_u64(len));
    }

    pub fn bytes(&mut self, bytes: &[u8]) {
        self.len(bytes.len());
        let chunks = bytes.chunks_exact(8);
        let rem = chunks.remainder();
        for chunk in chunks {
            let mut word = [0; 8];
            word.copy_from_slice(chunk);
            self.word(u64::from_le_bytes(word));
        }
        if !rem.is_empty() {
            let mut word = [0; 8];
            for (dst, &byte) in word.iter_mut().zip(rem) {
                *dst = byte;
            }
            self.word(u64::from_le_bytes(word));
        }
    }

    pub fn space(&mut self, space: Space) {
        self.word(u64::from(space.wire_byte()));
    }

    pub fn target(&mut self, target: Target) {
        self.space(target.space);
        self.bytes(&target.symbol.0);
    }
}

fn structure_hash(record: &RecordView<'_>, reloc_kind_tag: impl Fn(RelocKind) -> u64) -> Digest {
    let mut hash = Digest::new();
    hash.word(u64::from(record.code_align()));
    hash.word(u64::from(record.relro_align()));
    hash.word(u64::from(record.is_x86_64()));
    hash.word(u64::from(record.frame()));
    hash.len(record.pads());
    hash.len(record.traps());
    hash.len(record.position_slots());
    hash.bytes(record.code());
    hash.bytes(record.relro());
    hash.len(record.targets());
    hash.len(record.relocs());
    for k in 0..record.relocs() {
        let reloc = record.reloc(k);
        hash.word(u64::from(reloc.at));
        hash.word(u64::from(reloc.in_relro));
        hash.word(reloc_kind_tag(reloc.kind));
        hash.word(u64::from_le_bytes(reloc.addend.to_le_bytes()));
    }
    hash.len(record.words());
    for k in 0..record.words() {
        let word = record.word(k);
        hash.word(u64::from(word.at));
        hash.word(u64::from_le_bytes(word.addend.to_le_bytes()));
    }
    hash.len(record.polls());
    for k in 0..record.polls() {
        let poll = record.poll(k);
        hash.word(u64::from(poll.at) | (u64::from(poll.header) << 32));
    }
    hash.word(record.unwind_frame().map_or(0, |frame| {
        1 | (u64::from(frame.word().unwrap_or(0)) << 1)
    }));
    hash.len(record.unwind_rows());
    for k in 0..record.unwind_rows() {
        let row = record.unwind_row(k);
        hash.word(u64::from(row.start) | (u64::from(row.len) << 32));
        hash.word(u64::from(row.landing) | (u64::from(row.action.code()) << 32));
    }
    hash
}

fn same_structure(a: &RecordView<'_>, b: &RecordView<'_>) -> bool {
    a.code_align() == b.code_align()
        && a.relro_align() == b.relro_align()
        && a.is_x86_64() == b.is_x86_64()
        && a.frame() == b.frame()
        // Raw pads may exist independently of the encoded unwind rows.
        && a.pads() == b.pads()
        && (0..a.pads()).all(|k| a.pad(k) == b.pad(k))
        && a.code() == b.code()
        && a.relro() == b.relro()
        // Equal instruction bytes can describe different traps or contain
        // identical zero placeholders for different source positions.
        && a.traps() == b.traps()
        && (0..a.traps()).all(|k| a.trap(k) == b.trap(k))
        && a.position_slots() == b.position_slots()
        && (0..a.position_slots()).all(|k| a.position_slot(k) == b.position_slot(k))
        && a.targets() == b.targets()
        && a.relocs() == b.relocs()
        && (0..a.relocs()).all(|k| {
            let x = a.reloc(k);
            let y = b.reloc(k);
            (x.at, x.in_relro, x.kind, x.addend) == (y.at, y.in_relro, y.kind, y.addend)
        })
        && a.words() == b.words()
        && (0..a.words()).all(|k| {
            let x = a.word(k);
            let y = b.word(k);
            (x.at, x.addend) == (y.at, y.addend)
        })
        && a.polls() == b.polls()
        && (0..a.polls()).all(|k| a.poll(k) == b.poll(k))
        && a.unwind_frame() == b.unwind_frame()
        && a.unwind_rows() == b.unwind_rows()
        && (0..a.unwind_rows()).all(|k| a.unwind_row(k) == b.unwind_row(k))
}

#[cfg(test)]
#[test]
fn equal_code_requires_matching_frame_pads_traps_and_position_slots() {
    use blaze_code::record::{Held, Pad, PositionField, PositionPart, PositionRow, TrapKind, TrapRow};
    use blaze_code::unwind::Action;
    use blaze_tier::record::{Emitted, encoded, read, seal};

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let make = |frame, kind, site, action: Action| {
            let mut record = Emitted::new_in(alloc);
            record.frame = frame;
            record.code.extend_from_slice(&0x9400_0000u32.to_le_bytes());
            record.code.extend_from_slice(&0xd420_0000u32.to_le_bytes());
            record.pads.push(Pad { start: 0, len: 4, landing: 4, action: action.code() });
            record.relro.extend_from_slice(&[0; 8]);
            record.traps.push(TrapRow { at: 4, kind, site: None, held: Held::Unknown, subject: None });
            record.position_slots.push(PositionRow {
                part: PositionPart::Relro, at: 0, item: 1, site, field: PositionField::Line,
            });
            match seal(record) {
                Ok(sealed) => encoded(&sealed, alloc),
                Err(error) => panic!("seal test record: {error:?}"),
            }
        };
        let bytes = make(0, TrapKind::Intrinsic, 1, Action::Cleanup);
        let original = match read(bytes.as_slice()) {
            Ok(record) => record,
            Err(error) => panic!("read original: {error:?}"),
        };
        assert!(same_structure(&original, &original));
        for other in [
            make(16, TrapKind::Intrinsic, 1, Action::Cleanup),
            make(0, TrapKind::BodyEnd, 1, Action::Cleanup),
            make(0, TrapKind::Intrinsic, 2, Action::Cleanup),
            make(0, TrapKind::Intrinsic, 1, Action::Catch),
        ] {
            let candidate = match read(other.as_slice()) {
                Ok(record) => record,
                Err(error) => panic!("read candidate: {error:?}"),
            };
            assert!(!same_structure(&original, &candidate));
        }
    }
}

#[cfg(test)]
#[test]
fn record_admission_bounds_branch_fields_before_folding() {
    use blaze_tier::record::{Emitted, FormError, Reloc, seal};

    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let kind = RelocKind::Branch26;
        let admit = |at| {
            let mut record = Emitted::new_in(alloc);
            record.code.extend_from_slice(&0x9400_0000u32.to_le_bytes());
            record.relocs.push(Reloc { at, in_relro: false, kind, target: OWN_CODE, addend: 0 });
            seal(record)
        };
        assert!(admit(0).is_ok());
        for at in [4, u32::MAX - 3] {
            assert_eq!(admit(at).err(), Some(FormError::RelocOutside { at, kind }));
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TargetNorm<'r> {
    OwnCode,
    OwnRelro,
    SelfRef,
    FuncClass(u32),
    DataRep(u32),
    OutsideName(Target, &'r [u8]),
    Exact(Target),
}

impl TargetNorm<'_> {
    fn mix(self, hash: &mut Digest) {
        match self {
            Self::OwnCode => hash.word(0),
            Self::OwnRelro => hash.word(1),
            Self::SelfRef => hash.word(2),
            Self::FuncClass(class) => {
                hash.word(3);
                hash.word(u64::from(class));
            }
            Self::DataRep(rep) => {
                hash.word(4);
                hash.word(u64::from(rep));
            }
            Self::OutsideName(target, name) => {
                hash.word(5);
                hash.target(target);
                hash.bytes(name);
            }
            Self::Exact(target) => {
                hash.word(6);
                hash.target(target);
            }
        }
    }
}

#[derive(Clone, Copy)]
pub struct Node<'r> {
    pub symbol: Symbol,
    pub record: RecordView<'r>,
}

pub trait Source: Sync {
    fn members(&self) -> usize;
    fn member(&self, index: usize) -> Option<Node<'_>>;
    fn data_len(&self) -> usize;
    fn target(&self, index: usize) -> Option<Target>;
    fn tag(&self, kind: RelocKind) -> u64;
}

pub trait HashJobs {
    type Error: From<FoldError>;

    fn dispatch(
        &self, entries: &mut [Entry], job: impl Fn(&mut [Entry]) + Sync,
    ) -> Result<(), Self::Error>;
}

fn hash_positions<J: HashJobs>(
    runner: &J, entries: &mut [Entry], hash: impl Fn(u32) -> Option<Digest> + Sync,
) -> Result<(), J::Error> {
    // Bind positions to their slots before dispatch. No runner-supplied
    // offset can be used to index the input tables.
    for (pos, entry) in entries.iter_mut().enumerate() {
        entry.pos = index(pos);
        entry.hashed = false;
    }
    runner.dispatch(entries, |chunk| {
        for entry in chunk {
            if let Some(digest) = hash(entry.pos) {
                entry.hash = digest;
                entry.hashed = true;
            }
        }
    })?;
    if entries.iter().enumerate().any(|(pos, entry)| !entry.hashed || idx(entry.pos) != pos) {
        return Err(J::Error::from(FoldError::Incomplete("ICF hash position")));
    }
    entries.sort_unstable_by_key(|entry| (entry.hash, entry.pos));
    Ok(())
}

#[derive(Debug, PartialEq, Eq)]
pub enum FoldError {
    Allocation { what: &'static str, cause: blaze_own::AllocFailure },
    Integer { what: &'static str, len: u64, cause: core::num::TryFromIntError },
    Limit(&'static str, u64),
    Incomplete(&'static str),
}

impl FoldError {
    fn allocation(cause: blaze_own::AllocFailure) -> Self {
        Self::Allocation { what: "ICF tables", cause }
    }
}

fn at<T, I: core::slice::SliceIndex<[T]>>(table: &[T], index: I) -> Result<&I::Output, FoldError> {
    table.get(index).ok_or(FoldError::Incomplete("ICF table index"))
}

fn at_mut<T>(table: &mut [T], index: usize) -> Result<&mut T, FoldError> {
    table.get_mut(index).ok_or(FoldError::Incomplete("ICF table write"))
}

pub struct Records<'a, S> {
    pub source: S,
    pub order: &'a [u32],
    pub by_symbol: &'a [u32],
    pub by_target: &'a [u32],
    pub data_dedup: Option<&'a DataDedupPlan>,
}

// A complete, strictly increasing index proves both uniqueness and coverage.
// The folding order may still select only a subset of those members.
fn validate_index<K: Ord>(
    indices: &[u32], len: usize, key: impl Fn(usize) -> Option<K>, what: &'static str,
) -> Result<(), FoldError> {
    if indices.len() != len || u32::try_from(len).is_err() {
        return Err(FoldError::Incomplete(what));
    }
    let mut previous = None;
    for &raw in indices {
        let i = idx(raw);
        if i >= len {
            return Err(FoldError::Incomplete(what));
        }
        let current = key(i).ok_or(FoldError::Incomplete(what))?;
        if previous.is_some_and(|last| last >= current) {
            return Err(FoldError::Incomplete(what));
        }
        previous = Some(current);
    }
    Ok(())
}

fn validate_data_roots(
    reps: &[u32], align: &[u32], target: impl Fn(usize) -> Option<Target>,
) -> Result<(), FoldError> {
    for (i, &raw) in reps.iter().enumerate() {
        let root = idx(raw);
        if reps.get(root) != Some(&raw) || !at(align, i)?.is_power_of_two()
            || at(align, root)? < at(align, i)?
        {
            return Err(FoldError::Incomplete("ICF data representative"));
        }
        if root != i {
            let a = target(root).ok_or(FoldError::Incomplete("ICF data root"))?;
            let b = target(i).ok_or(FoldError::Incomplete("ICF data alias"))?;
            if a.space != b.space || a >= b {
                return Err(FoldError::Incomplete("ICF data representative order"));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn lookup_indices_require_complete_strict_order() {
    let key = |i: usize| [2, 1].get(i).copied();
    assert_eq!(validate_index(&[1, 0], 2, key, "index"), Ok(()));
    for order in [&[0, 1][..], &[1, 1], &[0], &[1, u32::MAX]] {
        assert!(validate_index(order, 2, key, "index").is_err());
    }
    assert!(validate_index(&[0, 1], 2, |_| Some(0), "index").is_err());
    assert!(validate_index(&[0], 1, |_| None::<u32>, "index").is_err());
}

#[cfg(test)]
#[test]
fn data_aliases_need_an_earlier_aligned_root() {
    let target = |i: usize| [0, 1, 2].get(i).map(|&byte| Target {
        space: Space::Vtable, symbol: Symbol([byte; 32]),
    });
    assert_eq!(validate_data_roots(&[0, 0], &[8, 4], target), Ok(()));
    for reps in [[0, u32::MAX], [1, 0], [1, 1]] {
        assert!(validate_data_roots(&reps, &[8, 8], target).is_err());
    }
    assert!(validate_data_roots(&[0, 0, 1], &[8, 8, 8], target).is_err());
    for align in [[4, 8], [8, 0], [8, 3]] {
        assert!(validate_data_roots(&[0, 0], &align, target).is_err());
    }
}

fn assign_positions(positions: &mut [u32], order: &[u32]) -> Result<(), FoldError> {
    for (pos, &member) in order.iter().enumerate() {
        let slot = at_mut(positions, idx(member))?;
        if *slot != u32::MAX {
            return Err(FoldError::Incomplete("duplicate ICF member"));
        }
        *slot = index(pos);
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn member_order_can_omit_but_never_repeat_a_member() {
    let mut positions = [u32::MAX; 3];
    assert_eq!(assign_positions(&mut positions, &[2, 0]), Ok(()));
    assert_eq!(positions, [1, u32::MAX, 0]);
    assert!(assign_positions(&mut [u32::MAX; 2], &[1, 1]).is_err());
    assert!(assign_positions(&mut [u32::MAX; 2], &[u32::MAX]).is_err());
}

impl<S: Source> Records<'_, S> {
    fn member(&self, pos: u32) -> Option<Node<'_>> {
        self.source.member(idx(*self.order.get(idx(pos))?))
    }

    fn validate(&self) -> Result<(), FoldError> {
        let n = self.order.len();
        if u32::try_from(n).is_err() {
            return Err(FoldError::Limit("ICF positions", usize_to_u64(n)));
        }
        let members = self.source.members();
        validate_index(self.by_symbol, members, |i| self.source.member(i).map(|node| node.symbol), "ICF symbol index")?;
        let len = self.source.data_len();
        validate_index(self.by_target, len, |i| self.source.target(i), "ICF data index")?;
        if let Some(plan) = self.data_dedup {
            if plan.rep.len() != len || plan.effective_align.len() != len {
                return Err(FoldError::Incomplete("ICF data index"));
            }
            validate_data_roots(plan.rep.as_slice(), plan.effective_align.as_slice(), |i| self.source.target(i))?;
        }
        // RecordView admission already checks each relocation/word end in
        // u64 against its own part, target indices and log2 alignments.
        // Bound the combined use index and reverse-edge scratch separately.
        let mut total = 0usize;
        for &i in self.order {
            if idx(i) >= members {
                return Err(FoldError::Limit("ICF member index", u64::from(i)));
            }
            let record = self.source.member(idx(i)).ok_or(FoldError::Incomplete("ICF member"))?.record;
            let uses = record.relocs().checked_add(record.words())
                .ok_or(FoldError::Limit("ICF target uses", u64::MAX))?;
            if u32::try_from(uses).is_err() {
                return Err(FoldError::Limit("ICF target uses", usize_to_u64(uses)));
            }
            total = total.checked_add(uses).ok_or(FoldError::Limit("ICF edges", u64::MAX))?;
        }
        if core::alloc::Layout::array::<Touch>(total).is_err() {
            return Err(FoldError::Limit("ICF edges", usize_to_u64(total)));
        }
        Ok(())
    }

    fn resolve_target_norm<'r>(
        &self,
        member: Node<'r>,
        target_idx: u32,
        class_of: &impl Fn(u32) -> Option<u32>,
    ) -> TargetNorm<'r> {
        if target_idx == OWN_CODE {
            return TargetNorm::OwnCode;
        }
        if target_idx == OWN_RELRO {
            return TargetNorm::OwnRelro;
        }
        let target = member.record.target(idx(target_idx));
        match target.space {
            Space::Func => {
                if target.symbol == member.symbol {
                    return TargetNorm::SelfRef;
                }
                if let Ok(k) = self.by_symbol.binary_search_by_key(&Some(target.symbol), |&i| {
                    self.source.member(idx(i)).map(|node| node.symbol)
                }) {
                    if let Some(class) = self.by_symbol.get(k).copied().and_then(|pos| class_of(pos)) {
                        return TargetNorm::FuncClass(class);
                    }
                }
            }
            Space::Static | Space::Vtable => {
                if let Some(plan) = self.data_dedup {
                    if let Ok(k) = self.by_target.binary_search_by_key(&Some(target), |&i| {
                        self.source.target(idx(i))
                    }) {
                        if let Some(&rep) = self.by_target.get(k).and_then(|&i| plan.rep.get(idx(i))) {
                            return TargetNorm::DataRep(rep);
                        }
                    }
                }
            }
            Space::Outside | Space::WeakOutside => {
                if let Some(name) = member.record.name(target.symbol) {
                    return TargetNorm::OutsideName(target, name.as_bytes());
                }
            }
            Space::Tls => {}
        }
        TargetNorm::Exact(target)
    }

    fn same_targets_under_classes<'r>(
        &self,
        a: Node<'r>,
        b: Node<'r>,
        class_of: &impl Fn(u32) -> Option<u32>,
    ) -> bool {
        target_uses(a.record).zip(target_uses(b.record)).all(|(x, y)| {
            self.resolve_target_norm(a, x, class_of) == self.resolve_target_norm(b, y, class_of)
        })
    }

    fn differing_target<'r>(
        &self,
        a: Node<'r>,
        b: Node<'r>,
        class_of: &impl Fn(u32) -> Option<u32>,
    ) -> Option<u32> {
        let mut difference = None;
        for (x, y) in target_uses(a.record).zip(target_uses(b.record)) {
            if self.resolve_target_norm(a, x, class_of) == self.resolve_target_norm(b, y, class_of) {
                continue;
            }
            if idx(x) >= a.record.targets() || idx(y) >= b.record.targets()
                || matches!(difference, Some(pair) if pair != (x, y))
            {
                return None;
            }
            difference = Some((x, y));
        }
        let (left, right) = difference?;
        // Changing a slot must change all and only its paired uses in the other record.
        target_uses(a.record).zip(target_uses(b.record))
            .all(|(x, y)| (x == left) == (y == right))
            .then_some(left)
    }
}

fn target_uses(record: RecordView<'_>) -> impl Iterator<Item = u32> {
    (0..record.relocs()).map(move |k| record.reloc(k).target)
        .chain((0..record.words()).map(move |k| record.word(k).target))
}

fn function_class(member_to_pos: &[u32], classes: &[u32], member: u32) -> Option<u32> {
    let pos = *member_to_pos.get(idx(member))?;
    classes.get(idx(pos)).copied()
}

#[derive(Clone, Copy, Default)]
pub struct Entry {
    hash: Digest,
    pos: u32,
    hashed: bool,
}

fn runs<T>(mut rest: &[T], same: impl Fn(&T, &T) -> bool) -> impl Iterator<Item = &[T]> {
    core::iter::from_fn(move || {
        if rest.is_empty() {
            return None;
        }
        let len = rest.iter().zip(rest.iter().skip(1)).position(|(a, b)| !same(a, b))
            .map_or(rest.len(), |i| i + 1);
        let run = rest.get(..len)?;
        rest = rest.get(len..)?;
        Some(run)
    })
}

// Refinement only splits classes. Skip hashing and sorting singletons, but keep
// their positions in the full class map for callers that reference them.
fn refinement_entries<'a>(
    classes: &[u32], next: &mut [u32], entries: &'a mut [Entry],
) -> Result<&'a mut [Entry], FoldError> {
    // Reuse the destination as scratch before seeding the unchanged classes.
    if next.len() != classes.len() {
        return Err(FoldError::Incomplete("ICF refinement classes"));
    }
    next.fill(0);
    for &class in classes {
        *at_mut(next, idx(class))? += 1;
    }
    let mut len = 0;
    for (pos, &class) in classes.iter().enumerate() {
        if *at(next, idx(class))? > 1 {
            at_mut(entries, len)?.pos = index(pos);
            len += 1;
        }
    }
    next.copy_from_slice(classes);
    entries.get_mut(..len).ok_or(FoldError::Incomplete("ICF refinement entries"))
}

fn partition(
    entries: &[Entry],
    classes: &mut [u32],
    same: impl Fn(u32, u32) -> Result<bool, FoldError>,
) -> Result<usize, FoldError> {
    let mut count = 0;
    for bucket in runs(entries, |a, b| a.hash == b.hash) {
        // Compare only with the lowest position. Nonmatching colliders
        // remain singletons, so even adversarial buckets take one pass.
        let candidate = at(bucket, 0)?.pos;
        for entry in bucket {
            let pos = entry.pos;
            let rep = if pos != candidate && same(candidate, pos)? { candidate } else { pos };
            *at_mut(classes, idx(pos))? = rep;
            count += usize::from(rep == pos);
        }
    }
    Ok(count)
}

fn discover_param_groups(
    records: &Records<'_, impl Source>,
    structures: &[Entry],
    rep: &[u32],
    class_of: &impl Fn(u32) -> Option<u32>,
    pinned_symbols: &[Symbol],
    thunk_bytes: usize,
    stats: &mut IcfStats,
) -> Result<CapVec<ParamMergeGroup>, FoldError> using alloc: Alloc<'_> {
    let mut groups = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    let mut claimed = LinearGuard::new(
        CapVec::try_from_elem(false, rep.len()).map_err(FoldError::allocation)?,
        move |v| v.drop_with(alloc),
    );
    let eligible = |pos| -> Result<bool, FoldError> {
        let member = records.member(pos).ok_or(FoldError::Incomplete("ICF candidate"))?;
        Ok(*at(rep, idx(pos))? == pos
            && member.record.code().len() > thunk_bytes
            && pinned_symbols.binary_search(&member.symbol).is_err())
    };
    let mut signatures = LinearGuard::new(CapVec::<(u32, Digest, u32)>::new(), move |v| v.drop_with(alloc));
    for bucket in runs(structures, |a, b| a.hash == b.hash) {
        let mut add_group = |pos, diff_reloc_idx, member_count: u32| -> Result<(), FoldError> {
            let merged = member_count - 1;
            let code_len = records.member(pos).ok_or(FoldError::Incomplete("ICF group"))?.record.code().len();
            let savings = code_len.checked_sub(thunk_bytes).ok_or(FoldError::Incomplete("ICF group code size"))?;
            let saved_bytes = u64::from(merged).checked_mul(usize_to_u64(savings))
                .ok_or(FoldError::Limit("ICF group bytes", u64::MAX))?;
            groups.try_push(ParamMergeGroup {
                canonical_pos: pos, member_count, diff_reloc_idx, saved_bytes,
            }).map_err(|error| FoldError::allocation(error.why))?;
            stats.icf_param_merged_fns += merged;
            stats.icf_param_bytes_saved = stats.icf_param_bytes_saved.checked_add(saved_bytes)
                .ok_or(FoldError::Limit("ICF saved bytes", u64::MAX))?;
            Ok(())
        };
        match bucket {
            [] | [_] => continue,
            [a, b] => {
                if eligible(a.pos)? && eligible(b.pos)? {
                    let a_member = records.member(a.pos).ok_or(FoldError::Incomplete("ICF candidate"))?;
                    let b_member = records.member(b.pos).ok_or(FoldError::Incomplete("ICF candidate"))?;
                    if same_structure(&a_member.record, &b_member.record) {
                        if let Some(slot) = records.differing_target(a_member, b_member, class_of) {
                            add_group(a.pos, slot, 2)?;
                        }
                    }
                }
                continue;
            }
            [_, _, _, ..] => {}
        }

        signatures.clear();
        for entry in bucket {
            if !eligible(entry.pos)? {
                continue;
            }
            let member = records.member(entry.pos).ok_or(FoldError::Incomplete("ICF candidate"))?;
            let targets = member.record.targets();
            if targets > 16 {
                continue;
            }
            for slot in 0..targets {
                let slot = index(slot);
                let mut hash = Digest::new();
                for target in (0..targets).map(index).filter(|&target| target != slot) {
                    records.resolve_target_norm(member, target, class_of).mix(&mut hash);
                }
                for target in target_uses(member.record) {
                    // Retain the use pattern as well as the target table.
                    hash.word(u64::from(target == slot));
                    if target != slot {
                        records.resolve_target_norm(member, target, class_of).mix(&mut hash);
                    }
                }
                signatures.try_push((slot, hash, entry.pos)).map_err(|error| FoldError::allocation(error.why))?;
            }
        }
        signatures.as_mut_slice().sort_unstable();
        for run in runs(signatures.as_slice(), |a, b| (a.0, a.1) == (b.0, b.1)) {
            let mut candidates = run.iter();
            let mut first = None;
            for &(slot, _, pos) in candidates.by_ref() {
                if !*at(claimed.as_slice(), idx(pos))? {
                    first = Some((slot, pos));
                    break;
                }
            }
            let Some((slot, pos)) = first else { continue };
            let canonical = records.member(pos).ok_or(FoldError::Incomplete("ICF representative"))?;
            let mut member_count = 1;
            for &(_, _, other_pos) in candidates {
                let taken = at_mut(claimed.as_mut_slice(), idx(other_pos))?;
                if *taken {
                    continue;
                }
                let other = records.member(other_pos).ok_or(FoldError::Incomplete("ICF candidate"))?;
                if same_structure(&canonical.record, &other.record)
                    && (0..canonical.record.targets()).map(index).all(|target| {
                        target == slot
                            || records.resolve_target_norm(canonical, target, class_of)
                                == records.resolve_target_norm(other, target, class_of)
                    })
                    && records.differing_target(canonical, other, class_of) == Some(slot)
                {
                    *taken = true;
                    member_count += 1;
                }
            }
            if member_count > 1 {
                *at_mut(claimed.as_mut_slice(), idx(pos))? = true;
                add_group(pos, slot, member_count)?;
            }
        }
    }
    groups.as_mut_slice().sort_unstable_by_key(|group| group.canonical_pos);
    Ok(LinearGuard::dismiss(groups))
}

#[derive(Clone, Copy)]
struct RevEdge {
    caller: u32,
    use_idx: u32,
}

#[derive(Clone, Copy)]
struct ClassSpan {
    start: u32,
    len: u32,
}

impl ClassSpan {
    fn positions(self) -> core::ops::Range<usize> {
        idx(self.start)..idx(self.start + self.len)
    }
}

#[derive(Default)]
pub struct RefinementWork {
    #[cfg(any(test, feature = "testing"))]
    pub touches: usize,
}

type Touch = (u32, u32, u32, u32); // caller class, caller, use index, splitter class

#[derive(Clone, Copy)]
struct Signature {
    hash: u32,
    start: usize,
    len: usize,
}

impl Signature {
    fn sites(self, touches: &[Touch]) -> Option<&[Touch]> {
        touches.get(self.start..)?.get(..self.len)
    }

    fn same(self, other: Self, touches: &[Touch]) -> bool {
        if self.hash != other.hash || self.len != other.len {
            return false;
        }
        let (Some(left), Some(right)) = (self.sites(touches), other.sites(touches)) else { return false };
        left.iter().zip(right).all(|(a, b)| (a.2, a.3) == (b.2, b.3))
    }
}

// A comparison sort per wave would add another log N. Use stable byte passes
// for large batches, including exact (use index, splitter) pairs on collisions.
fn sort_words<T: Copy, const N: usize>(
    rows: &mut [T],
    scratch: &mut CapVec<T>,
    key: impl Fn(T) -> Result<[u32; N], FoldError>,
) -> Result<(), FoldError> using alloc: Alloc<'_> {
    if rows.len() <= 32 {
        // Stable insertion keeps the lower-order sites sorted across passes.
        for i in 1..rows.len() {
            let value = key(*at(rows, i)?)?;
            let mut start = i;
            for &row in rows.get(..i).ok_or(FoldError::Incomplete("ICF sort prefix"))?.iter().rev() {
                if key(row)? <= value {
                    break;
                }
                start -= 1;
            }
            rows.get_mut(start..=i).ok_or(FoldError::Incomplete("ICF insertion range"))?.rotate_right(1);
        }
        return Ok(());
    }
    scratch.try_resize(rows.len(), *at(rows, 0)?).map_err(FoldError::allocation)?;
    for word in (0..N).rev() {
        for byte in 0usize..4 {
            let digit = |row| -> Result<usize, FoldError> {
                let bytes = at(&key(row)?, word)?.to_le_bytes();
                Ok(usize::from(*at(&bytes, byte)?))
            };
            let mut offsets = [0usize; 256];
            for &row in rows.iter() {
                *at_mut(&mut offsets, digit(row)?)? += 1;
            }
            let mut sum = 0;
            for count in &mut offsets {
                let len = *count;
                *count = sum;
                sum += len;
            }
            for &row in rows.iter() {
                let next = at_mut(&mut offsets, digit(row)?)?;
                *at_mut(scratch.as_mut_slice(), *next)? = row;
                *next += 1;
            }
            if scratch.len() != rows.len() {
                return Err(FoldError::Incomplete("ICF radix scratch length"));
            }
            rows.copy_from_slice(scratch.as_slice());
        }
    }
    Ok(())
}

fn group_signatures(
    touches: &[Touch],
    signatures: &mut CapVec<Signature>,
    scratch: &mut CapVec<Signature>,
) -> Result<(), FoldError> using alloc: Alloc<'_> {
    signatures.clear();
    let mut start = 0;
    for sites in runs(touches, |a, b| a.1 == b.1) {
        let hash = sites.iter().fold(0u32, |h, site| {
            let h = (h ^ site.2).wrapping_mul(0x9e37_79b9);
            (h ^ site.3).wrapping_mul(0x9e37_79b9)
        });
        signatures.try_push(Signature { hash, start, len: sites.len() }).map_err(|error| FoldError::allocation(error.why))?;
        start += sites.len();
    }
    let sigs = signatures.as_mut_slice();
    sort_words::<Signature, 2>(sigs, scratch, |s| Ok::<[u32; 2], FoldError>([index(s.len), s.hash]))?;
    let mut run_start = 0;
    while run_start < sigs.len() {
        let first = *at(sigs, run_start)?;
        let mut run_end = run_start + 1;
        while let Some(next) = sigs.get(run_end) {
            if next.hash != first.hash || next.len != first.len {
                break;
            }
            run_end += 1;
        }
        let run = sigs.get_mut(run_start..run_end).ok_or(FoldError::Incomplete("ICF signature run"))?;
        if run.iter().any(|s| !first.same(*s, touches)) {
            // Equal lengths bound all passes together by the number of touched edges.
            for i in (0..first.len).rev() {
                sort_words::<Signature, 2>(run, scratch, |s| -> Result<[u32; 2], FoldError> {
                    let site = s.sites(touches).and_then(|sites| sites.get(i))
                        .ok_or(FoldError::Incomplete("ICF signature site"))?;
                    Ok([site.2, site.3])
                })?;
            }
        }
        run_start = run_end;
    }
    Ok(())
}

struct Partition<'a> {
    elems: &'a mut [u32],
    loc: &'a mut [u32],
    class_of: &'a mut [u32],
    classes: &'a mut CapVec<ClassSpan>,
    worklist: &'a mut CapVec<u32>,
}

impl Partition<'_> {
    // Each wave drains its queue before splitting each original class at most once.
    // Membership in the largest piece follows from the parent and all its siblings.
    fn schedule(&mut self, retained: usize, new: usize) -> Result<(), FoldError> using alloc: Alloc<'_> {
        let children = new..self.classes.len();
        let mut omit = retained;
        for cid in children.clone() {
            if at(self.classes.as_slice(), cid)?.len > at(self.classes.as_slice(), omit)?.len {
                omit = cid;
            }
        }
        for cid in core::iter::once(retained).chain(children) {
            if cid != omit {
                self.worklist.push(index(cid));
            }
        }
        Ok(())
    }

    fn split(&mut self, cid: usize, touches: &[Touch], signatures: &[Signature]) -> Result<(), FoldError>
    using alloc: Alloc<'_> {
        let new = self.classes.len();
        let mut groups = runs(signatures, |a, b| a.same(*b, touches));
        // The empty signature stays put. If everyone was touched, retain the
        // first group instead, so no split ever creates an empty class.
        if signatures.len() == idx(at(self.classes.as_slice(), cid)?.len) {
            let _ = groups.next();
        }
        for group in groups {
            let child = index(self.classes.len());
            let parent = at_mut(self.classes.as_mut_slice(), cid)?;
            let len = index(group.len());
            parent.len = parent.len.checked_sub(len).ok_or(FoldError::Incomplete("ICF split size"))?;
            let start = parent.start + parent.len;
            for (offset, sig) in group.iter().enumerate() {
                let caller = at(touches, sig.start)?.1;
                let from = idx(*at(self.loc, idx(caller))?);
                let to = idx(start) + offset;
                let displaced = *at(self.elems, to)?;
                let moved = *at(self.elems, from)?;
                *at_mut(self.elems, from)? = displaced;
                *at_mut(self.elems, to)? = moved;
                *at_mut(self.loc, idx(displaced))? = index(from);
                *at_mut(self.loc, idx(caller))? = index(to);
                *at_mut(self.class_of, idx(caller))? = child;
            }
            self.classes.push(ClassSpan { start, len });
        }
        if self.classes.len() != new {
            self.schedule(cid, new)?;
        }
        Ok(())
    }

    fn reverse_edges(
        &self,
        records: &Records<'_, impl Source>,
        member_to_pos: &[u32],
        mut emit: impl FnMut(usize, RevEdge) -> Result<(), FoldError>,
    ) -> Result<(), FoldError> {
        // Normalize FuncClass to the actual position here. All other variants
        // (including self references and out-of-order symbols) are static.
        let position = |member| {
            let pos = *member_to_pos.get(idx(member))?;
            (pos != u32::MAX).then_some(pos)
        };
        for (p, &cid) in self.class_of.iter().enumerate() {
            if at(self.classes.as_slice(), idx(cid))?.len == 1 {
                continue;
            }
            let caller = index(p);
            let member = records.member(caller).ok_or(FoldError::Incomplete("ICF caller"))?;
            for (i, target) in target_uses(member.record).enumerate() {
                if let TargetNorm::FuncClass(q) = records.resolve_target_norm(member, target, &position) {
                    emit(idx(q), RevEdge { caller, use_idx: index(i) })?;
                }
            }
        }
        Ok(())
    }
}

fn refine_splits(
    records: &Records<'_, impl Source>,
    member_to_pos: &[u32],
    rep: &mut [u32],
    class_of: &mut [u32],
    stats: &mut IcfStats,
    _work: &mut RefinementWork,
) -> Result<(), FoldError> using alloc: Alloc<'_> {
    let n = rep.len();
    let mut elems = LinearGuard::new(CapVec::try_from_elem(u32::MAX, n).map_err(FoldError::allocation)?, move |v| v.drop_with(alloc));
    let mut loc = LinearGuard::new(CapVec::try_from_elem(0u32, n).map_err(FoldError::allocation)?, move |v| v.drop_with(alloc));
    let mut classes = LinearGuard::new(CapVec::try_with_capacity(n).map_err(FoldError::allocation)?, move |v| v.drop_with(alloc));
    // Each initial class queues at most once. Each split queues one item per new class.
    let mut worklist = LinearGuard::new(
        CapVec::try_with_capacity(n).map_err(FoldError::allocation)?, move |v| v.drop_with(alloc),
    );
    let mut part = Partition {
        elems: elems.as_mut_slice(), loc: loc.as_mut_slice(), class_of,
        classes: &mut classes, worklist: &mut worklist,
    };

    // Representatives precede their peers. Use loc to translate them to dense
    // ids, and temporarily store the structural parent in each span's start.
    for (p, slot) in part.class_of.iter_mut().enumerate() {
        let canonical = idx(*slot);
        if canonical == p {
            *at_mut(part.loc, p)? = index(part.classes.len());
            part.classes.push(ClassSpan { start: *at(rep, p)?, len: 0 });
        }
        let cid = *at(part.loc, canonical)?;
        *slot = cid;
        at_mut(part.classes.as_mut_slice(), idx(cid))?.len += 1;
    }
    // Before scattering, elems[parent] is the largest child. Ascending ids
    // and strict comparison omit exactly one child even for equal sizes.
    for (cid, class) in part.classes.iter().enumerate() {
        let largest = at_mut(part.elems, idx(class.start))?;
        if *largest == u32::MAX || class.len > at(part.classes.as_slice(), idx(*largest))?.len {
            *largest = index(cid);
        }
    }
    let mut end = 0;
    for (cid, class) in part.classes.iter_mut().enumerate() {
        if *at(part.elems, idx(class.start))? != index(cid) {
            part.worklist.push(index(cid));
        }
        end += class.len;
        class.start = end;
    }
    for (p, &cid) in part.class_of.iter().enumerate().rev() {
        let class = at_mut(part.classes.as_mut_slice(), idx(cid))?;
        class.start = class.start.checked_sub(1).ok_or(FoldError::Incomplete("ICF class offset"))?;
        *at_mut(part.loc, p)? = class.start;
        *at_mut(part.elems, idx(class.start))? = index(p);
    }

    // Count into end offsets, then fill backwards to leave start offsets.
    let mut rev_off = LinearGuard::new(CapVec::try_from_elem(0usize, n + 1).map_err(FoldError::allocation)?, move |v| v.drop_with(alloc));
    part.reverse_edges(records, member_to_pos, |q, _| {
        *at_mut(rev_off.as_mut_slice(), q)? += 1;
        Ok(())
    })?;
    let mut edges = 0;
    for offset in rev_off.iter_mut() {
        edges += *offset;
        *offset = edges;
    }
    let mut rev_edges = LinearGuard::new(
        CapVec::try_from_elem(RevEdge { caller: 0, use_idx: 0 }, edges).map_err(FoldError::allocation)?,
        move |v| v.drop_with(alloc),
    );
    part.reverse_edges(records, member_to_pos, |q, edge| {
        let offset = at_mut(rev_off.as_mut_slice(), q)?;
        *offset = offset.checked_sub(1).ok_or(FoldError::Incomplete("ICF edge offset"))?;
        *at_mut(rev_edges.as_mut_slice(), *offset)? = edge;
        Ok(())
    })?;

    let mut touches = LinearGuard::new(CapVec::<Touch>::new(), move |v| v.drop_with(alloc));
    let mut touch_scratch = LinearGuard::new(CapVec::<Touch>::new(), move |v| v.drop_with(alloc));
    let mut signatures = LinearGuard::new(CapVec::<Signature>::new(), move |v| v.drop_with(alloc));
    let mut sig_scratch = LinearGuard::new(CapVec::<Signature>::new(), move |v| v.drop_with(alloc));
    let mut wl_head = 0;
    while wl_head < part.worklist.len() {
        let wave_end = part.worklist.len();
        // Each structural class omits one child. Later splits enqueue exactly
        // one splitter per additional class. Thus at most n - 1 entries can
        // ever be drained, and the initial round plus all waves fit in u32.
        if wave_end >= n {
            return Err(FoldError::Limit("ICF refinement worklist", usize_to_u64(wave_end)));
        }
        let wave = at(part.worklist.as_slice(), wl_head..wave_end)?;
        // Freeze the whole wave before splitting any callers. Splitters are
        // disjoint, so each (caller, use index) contributes at most one touch.
        touches.clear();
        for &splitter in wave {
            let span = at(part.classes.as_slice(), idx(splitter))?;
            for &pos in at(part.elems, span.positions())? {
                let q = idx(pos);
                let start = *at(rev_off.as_slice(), q)?;
                let end = *at(rev_off.as_slice(), q + 1)?;
                for edge in at(rev_edges.as_slice(), start..end)? {
                    #[cfg(any(test, feature = "testing"))]
                    {
                        _work.touches = _work.touches.checked_add(1)
                            .ok_or(FoldError::Limit("ICF refinement touches", u64::MAX))?;
                    }
                    let cid = *at(part.class_of, idx(edge.caller))?;
                    if at(part.classes.as_slice(), idx(cid))?.len > 1 {
                        touches.try_push((cid, edge.caller, edge.use_idx, splitter)).map_err(|error| FoldError::allocation(error.why))?;
                    }
                }
            }
        }
        wl_head = wave_end;
        sort_words::<Touch, 4>(touches.as_mut_slice(), &mut touch_scratch, |(c, p, i, s)| {
            Ok::<[u32; 4], FoldError>([c, p, i, s])
        })?;
        for class in runs(touches.as_slice(), |a, b| a.0 == b.0) {
            group_signatures(class, &mut signatures, &mut sig_scratch)?;
            part.split(idx(at(class, 0)?.0), class, signatures.as_slice())?;
        }
        stats.icf_rounds += 1;
    }
    for class in part.classes.iter() {
        let positions = at(part.elems, class.positions())?;
        let canonical = *positions.iter().min().ok_or(FoldError::Incomplete("empty ICF class"))?;
        for &p in positions {
            *at_mut(rep, idx(p))? = canonical;
        }
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn reversed_hash_jobs_choose_the_first_exact_match_even_on_collision() {
    struct Reverse;
    impl HashJobs for Reverse {
        type Error = FoldError;

        fn dispatch(
            &self, entries: &mut [Entry], job: impl Fn(&mut [Entry]) + Sync,
        ) -> Result<(), Self::Error> {
            for entry in entries.iter_mut().rev() {
                job(core::slice::from_mut(entry));
            }
            Ok(())
        }
    }
    let mut entries = [Entry::default(); 4];
    assert_eq!(hash_positions(&Reverse, &mut entries, |_| Some(Digest::new())), Ok(()));
    let mut classes = [u32::MAX; 4];
    assert_eq!(partition(&entries, &mut classes, |a, b| Ok(a % 2 == b % 2)), Ok(3));
    // The two odd colliders stay separate. Only verified pairs can fold.
    assert_eq!(classes, [0, 1, 0, 3]);
}

#[cfg(test)]
#[test]
fn equal_sized_splits_queue_one_child_per_new_class() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut classes = LinearGuard::new(CapVec::<ClassSpan>::with_capacity(3), move |v| v.drop_with(alloc));
        classes.push(ClassSpan { start: 0, len: 3 });
        let mut worklist = LinearGuard::new(CapVec::<u32>::with_capacity(3), move |v| v.drop_with(alloc));
        let mut part = Partition {
            elems: &mut [0, 1, 2], loc: &mut [0, 1, 2], class_of: &mut [0; 3],
            classes: &mut classes, worklist: &mut worklist,
        };
        let touches = [(0, 0, 0, 1), (0, 1, 0, 2), (0, 2, 0, 3)];
        let signatures = [0, 1, 2].map(|start| Signature { hash: 0, start, len: 1 });
        assert_eq!(part.split(0, &touches, &signatures), Ok(()));
        assert_eq!(part.worklist.as_slice(), &[1, 2]);
        assert_eq!(&*part.class_of, &[0, 1, 2]);
    }
}

fn member_positions(records: &Records<'_, impl Source>) -> Result<CapVec<u32>, FoldError> using alloc: Alloc<'_> {
    let mut positions = LinearGuard::new(
        CapVec::try_from_elem(u32::MAX, records.source.members()).map_err(FoldError::allocation)?,
        move |v| v.drop_with(alloc),
    );
    assign_positions(positions.as_mut_slice(), records.order)?;
    Ok(LinearGuard::dismiss(positions))
}

pub fn fold_records<J: HashJobs>(
    records: &Records<'_, impl Source>,
    pinned_symbols: &[Symbol],
    is_x86_64: bool,
    runner: &J,
    refine: bool,
    work: &mut RefinementWork,
) -> Result<IcfPlan, J::Error> using alloc: Alloc<'_> {
    // Only the exporter's planted-bug control may skip target equivalence.
    #[cfg(not(any(test, feature = "testing")))]
    if !refine {
        return Err(J::Error::from(FoldError::Incomplete("ICF target refinement disabled")));
    }
    validate_pins(pinned_symbols)?;
    let n = records.order.len();
    records.validate()?;
    let member_to_pos = LinearGuard::new(member_positions(records)?, move |v| v.drop_with(alloc));
    let member_to_pos = member_to_pos.as_slice();
    let mut structures = LinearGuard::new(
        CapVec::try_from_elem(Entry::default(), n).map_err(FoldError::allocation)?,
        move |v| v.drop_with(alloc),
    );
    let mut rep = LinearGuard::new(CapVec::try_from_elem(0u32, n).map_err(FoldError::allocation)?, move |v| v.drop_with(alloc));
    let is_pinned = |symbol| pinned_symbols.binary_search(&symbol).is_ok();
    hash_positions(runner, structures.as_mut_slice(), |pos| {
        let member = records.member(pos)?;
        let mut hash = structure_hash(&member.record, |kind| records.source.tag(kind));
        if is_pinned(member.symbol) {
            hash.bytes(&member.symbol.0);
        }
        Some(hash)
    })?;
    let class_count = partition(structures.as_slice(), rep.as_mut_slice(), |a, b| {
        let a = records.member(a).ok_or(FoldError::Incomplete("ICF candidate"))?;
        let b = records.member(b).ok_or(FoldError::Incomplete("ICF candidate"))?;
        Ok(!is_pinned(a.symbol) && !is_pinned(b.symbol) && same_structure(&a.record, &b.record))
    })?;

    let mut stats = IcfStats::default();
    if let Some(plan) = records.data_dedup {
        stats.rodata_deduped_items = plan.deduped_items;
        stats.rodata_deduped_bytes = plan.deduped_bytes;
    }
    if refine && n != 0 {
        let mut entries = LinearGuard::new(
            CapVec::try_from_elem(Entry::default(), n).map_err(FoldError::allocation)?,
            move |v| v.drop_with(alloc),
        );
        let mut next = LinearGuard::new(CapVec::try_from_elem(0u32, n).map_err(FoldError::allocation)?, move |v| v.drop_with(alloc));
        let classes = rep.as_slice();
        let class_of = |member| function_class(member_to_pos, classes, member);
        hash_positions(runner, entries.as_mut_slice(), |pos| {
            let member = records.member(pos)?;
            let mut hash = Digest::new();
            hash.word(u64::from(*classes.get(idx(pos))?));
            for target in target_uses(member.record) {
                records.resolve_target_norm(member, target, &class_of).mix(&mut hash);
            }
            Some(hash)
        })?;
        let singletons = n - active.len();
        let refined = singletons + partition(active, next.as_mut_slice(), |a, b| {
            Ok(at(classes, idx(a))? == at(classes, idx(b))?
                && records.same_targets_under_classes(
                    records.member(a).ok_or(FoldError::Incomplete("ICF candidate"))?,
                    records.member(b).ok_or(FoldError::Incomplete("ICF candidate"))?,
                    &class_of,
                ))
        })?;
        drop(entries);
        stats.icf_rounds += 1;
        if refined != class_count {
            refine_splits(
                records, member_to_pos, rep.as_mut_slice(), next.as_mut_slice(), &mut stats, work,
            )?;
        }
    }

    stats.icf_merged_fns = index(rep.iter().enumerate().filter(|&(p, &r)| index(p) != r).count());
    let class_of = |member| function_class(member_to_pos, rep.as_slice(), member);
    let thunk_bytes = if is_x86_64 { 12 } else { 16 };
    let param_groups = discover_param_groups(
        records, structures.as_slice(), rep.as_slice(), &class_of, pinned_symbols,
        thunk_bytes, &mut stats,
    )?;
    Ok(IcfPlan { rep: LinearGuard::dismiss(rep), param_groups, stats })
}

#[cfg(any(test, feature = "testing"))]
#[derive(Debug, PartialEq, Eq)]
pub enum VerifyError {
    Setup(FoldError),
    Length { expected: usize, actual: usize },
    InvalidFold { canonical: u32, member: u32 },
}

/// Independently compare each folded pair under the final map.
#[cfg(any(test, feature = "testing"))]
pub fn verify(
    records: &Records<'_, impl Source>, rep: &[u32],
) -> Result<(), VerifyError> using alloc: Alloc<'_> {
    if rep.len() != records.order.len() {
        return Err(VerifyError::Length { expected: records.order.len(), actual: rep.len() });
    }
    records.validate().map_err(VerifyError::Setup)?;
    let member_to_pos = LinearGuard::new(
        member_positions(records).map_err(VerifyError::Setup)?, move |v| v.drop_with(alloc),
    );
    let class_of = |member| function_class(member_to_pos.as_slice(), rep, member);
    for (pos, &canonical) in rep.iter().enumerate() {
        let pos = index(pos);
        let invalid = || VerifyError::InvalidFold { canonical, member: pos };
        if canonical > pos || rep.get(idx(canonical)) != Some(&canonical) {
            return Err(invalid());
        }
        if canonical != pos {
            let a = records.member(canonical).ok_or_else(invalid)?;
            let b = records.member(pos).ok_or_else(invalid)?;
            if !same_structure(&a.record, &b.record)
                || !records.same_targets_under_classes(a, b, &class_of)
            {
                return Err(invalid());
            }
        }
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn copied_hash_cannot_replace_a_missing_position() {
    struct Duplicate;
    impl HashJobs for Duplicate {
        type Error = FoldError;

        fn dispatch(
            &self, entries: &mut [Entry], job: impl Fn(&mut [Entry]) + Sync,
        ) -> Result<(), Self::Error> {
            let [first, second] = entries else { return Err(FoldError::Incomplete("expected two slots")) };
            job(core::slice::from_mut(first));
            *second = *first;
            Ok(())
        }
    }

    let mut entries = [Entry::default(); 2];
    assert_eq!(
        hash_positions(&Duplicate, &mut entries, |_| Some(Digest::new())),
        Err(FoldError::Incomplete("ICF hash position")),
    );
}

#[cfg(test)]
#[test]
fn colliding_site_hashes_still_group_by_exact_positions() {
    let alloc = blaze_own::testing::heap().alloc();
    with alloc = alloc {
        let mut touches = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
        let mut signatures = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
        let mut scratch = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
        // Cancel each prefix hash with the final splitter. Both signatures
        // use identical positions, so only the splitter ids distinguish them.
        let mix = 0x9e37_79b9u32;
        for caller in 0..64u32 {
            let first = caller % 2;
            let prefix = (first.wrapping_mul(mix) ^ 1).wrapping_mul(mix);
            touches.push((0, caller, 0, first));
            touches.push((0, caller, 1, prefix));
        }
        let touches = touches.as_slice();
        assert!(group_signatures(touches, &mut signatures, &mut scratch).is_ok());
        assert_eq!(signatures[0].hash, signatures[32].hash);
        let mut groups = runs(signatures.as_slice(), |a, b| a.same(*b, touches));
        assert_eq!(groups.next().map(|group| group.len()), Some(32));
        assert_eq!(groups.next().map(|group| group.len()), Some(32));
        assert!(groups.next().is_none());
    }
}
