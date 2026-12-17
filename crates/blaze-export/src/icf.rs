//! Deterministic read-only data deduplication and relocation-normalized function folding.
#![blaze::sans_io]
#![forbid(unsafe_code)]

use blaze_code::record::{OWN_CODE, OWN_RELRO, Space, Symbol, Target};
use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec as CapVec};
use blaze_tier::record::{RecordView, RelocKind};

pub(crate) use adapter::{dedup_readonly_data, fold_records_fixed_point_par};
#[cfg(test)]
use adapter::{Inputs, Jobs};
#[cfg(test)]
use super::{input::Data, layout::Member};

mod adapter {
    use super::*;
    use super::super::error::ExportError;
    use super::super::input::{Data, DataPlace};
    use super::super::layout::{Member, reloc_kind_tag};
    use super::super::par::ExportRunner;
    use super::super::plant::{self, Plant};

    // Exporter integration. The folding algorithm below consumes only record views,
    // symbols and data targets, and delegates its two parallel hashing passes.
    pub(super) struct Inputs<'a, 'r> {
        pub(super) members: &'a [Member<'r>],
        pub(super) data: &'a [Data<'r>],
    }

    impl Source for Inputs<'_, '_> {
        fn members(&self) -> usize { self.members.len() }
        fn member(&self, index: usize) -> Option<Node<'_>> {
            let member = self.members.get(index)?;
            Some(Node { symbol: member.symbol, record: member.record })
        }
        fn data_len(&self) -> usize { self.data.len() }
        fn target(&self, index: usize) -> Option<Target> { self.data.get(index).map(|data| data.target) }
        fn tag(&self, kind: RelocKind) -> u64 { reloc_kind_tag(kind) }
    }

    impl From<FoldError> for ExportError {
        fn from(error: FoldError) -> Self {
            match error {
                FoldError::Allocation(cause) => Self::Allocation { what: "ICF tables", cause },
                FoldError::Limit(what, len) => Self::TooLarge { what, len },
                FoldError::Incomplete(what) => Self::IncompleteWorker { what },
            }
        }
    }

    pub(super) struct Jobs<'a, R>(pub(super) &'a R);

    impl<R: ExportRunner> HashJobs for Jobs<'_, R> {
        type Error = ExportError;

        fn hash_positions(
            &self, entries: &mut [Entry], hash: impl Fn(u32) -> Option<Digest> + Sync,
        ) -> Result<(), ExportError> {
            // Bind positions to their slots before dispatch. No runner-supplied
            // offset can be used to index the input tables.
            for (pos, entry) in entries.iter_mut().enumerate() {
                entry.pos = index(pos);
                entry.hashed = false;
            }
            self.0.try_for_each_chunk_mut(entries, 128, |_, chunk| {
                for entry in chunk {
                    if let Some(digest) = hash(entry.pos) {
                        entry.hash = digest;
                        entry.hashed = true;
                    }
                }
            }).map_err(|error| ExportError::Runner { what: "ICF hashing", error })?;
            if entries.iter().any(|entry| !entry.hashed) {
                return Err(ExportError::IncompleteWorker { what: "ICF hash position" });
            }
            entries.sort_unstable_by_key(|entry| (entry.hash, entry.pos));
            Ok(())
        }
    }

    pub(crate) fn fold_records_fixed_point_par<R: ExportRunner>(
        members: &[Member<'_>],
        order: &[u32],
        by_symbol: &[u32],
        data: &[Data<'_>],
        by_target: &[u32],
        data_dedup: Option<&DataDedupPlan>,
        pinned_symbols: &[Symbol],
        is_x86_64: bool,
        runner: &R,
    ) -> Result<IcfPlan, ExportError> using alloc: Alloc<'_> {
        let records = Records { source: Inputs { members, data }, order, by_symbol, by_target, data_dedup };
        fold_records(&records, pinned_symbols, is_x86_64, &Jobs(runner),
            !plant::on(Plant::MergeNonIdenticalIcf), &mut RefinementWork::default())
    }

    fn data_hash(data: &Data<'_>) -> Digest {
        let mut hash = Digest::new();
        hash.space(data.target.space);
        hash.bytes(data.bytes);
        hash.len(data.words.len());
        for word in data.words {
            hash.word(u64::from(word.at));
            hash.word(u64::from_le_bytes(word.addend.to_le_bytes()));
            hash.word(u64::from(word.target.is_some()));
            if let Some(target) = word.target {
                hash.target(target);
            }
        }
        hash.len(data.outside.len());
        for (symbol, name) in data.outside {
            hash.bytes(&symbol.0);
            hash.bytes(name.as_bytes());
        }
        hash
    }

    fn same_data(a: &Data<'_>, b: &Data<'_>) -> bool {
        a.target.space == b.target.space
            && a.bytes == b.bytes
            && a.words == b.words
            && a.outside == b.outside
    }

    pub(crate) fn dedup_readonly_data(
        data: &[Data<'_>],
        by_target: &[u32],
        is_init: &[bool],
        is_custom: &[bool],
        pinned_symbols: &[Symbol],
    ) -> Result<DataDedupPlan, ExportError> using alloc: Alloc<'_> {
        let count = u32::try_from(data.len()).map_err(|cause| ExportError::Integer {
            what: "ICF datum count", len: usize_to_u64(data.len()), cause,
        })?;
        if by_target.len() != data.len() || is_init.len() != data.len() || is_custom.len() != data.len() {
            return Err(ExportError::IncompleteWorker { what: "ICF datum tables" });
        }
        let mut rep = LinearGuard::new(
            CapVec::try_with_capacity(data.len())
                .map_err(|cause| ExportError::Allocation { what: "ICF datum representatives", cause })?,
            move |v| v.drop_with(alloc),
        );
        let mut effective_align = LinearGuard::new(
            CapVec::try_with_capacity(data.len())
                .map_err(|cause| ExportError::Allocation { what: "ICF datum alignments", cause })?,
            move |v| v.drop_with(alloc),
        );
        for (i, datum) in (0..count).zip(data) {
            rep.push(i);
            effective_align.push(datum.align);
        }

        let mut entries = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
        for (rank, &i) in by_target.iter().enumerate() {
            let datum = data.get(idx(i)).ok_or(ExportError::TooLarge {
                what: "ICF datum index", len: u64::from(i),
            })?;
            // Named statics have allocation identity even when their read-only bytes match.
            if datum.place == DataPlace::ReadOnly
                && datum.target.space == Space::Vtable
                && !datum.bytes.is_empty()
                && !*at(is_init, idx(i))?
                && !*at(is_custom, idx(i))?
                && pinned_symbols.binary_search(&datum.target.symbol).is_err()
            {
                entries.try_push((data_hash(datum), rank, i))
                    .map_err(|failure| ExportError::Allocation { what: "ICF datum hashes", cause: failure.why })?;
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
                if same_data(representative, datum) {
                    *at_mut(rep.as_mut_slice(), idx(current))? = canonical;
                    let align = at_mut(effective_align.as_mut_slice(), idx(canonical))?;
                    *align = (*align).max(datum.align);
                    deduped_items += 1;
                    deduped_bytes = deduped_bytes.checked_add(usize_to_u64(datum.bytes.len()))
                        .ok_or(ExportError::TooLarge { what: "ICF deduplicated bytes", len: u64::MAX })?;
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
}

// Folding core. All exporter-specific types stay above this boundary.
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

#[must_use]
pub struct IcfPlan {
    pub rep: CapVec<u32>,
    pub param_groups: CapVec<ParamMergeGroup>,
    pub stats: IcfStats,
}

impl IcfPlan {
    #[cfg(test)]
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
struct Digest(u64, u64);

fn splitmix(mut word: u64) -> u64 {
    word = (word ^ (word >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    word = (word ^ (word >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    word ^ (word >> 31)
}

impl Digest {
    fn new() -> Self {
        Self(0x243F_6A88_85A3_08D3, 0x1319_8A2E_0370_7344)
    }

    fn word(&mut self, word: u64) {
        self.0 = splitmix(self.0 ^ word.wrapping_add(0x9E37_79B9_7F4A_7C15));
        self.1 = splitmix(self.1.wrapping_add(word ^ 0xD1B5_4A32_D192_ED03));
    }

    fn len(&mut self, len: usize) {
        self.word(usize_to_u64(len));
    }

    fn bytes(&mut self, bytes: &[u8]) {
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

    fn space(&mut self, space: Space) {
        self.word(u64::from(space.wire_byte()));
    }

    fn target(&mut self, target: Target) {
        self.space(target.space);
        self.bytes(&target.symbol.0);
    }
}

fn structure_hash(record: &RecordView<'_>, reloc_kind_tag: impl Fn(RelocKind) -> u64) -> Digest {
    let mut hash = Digest::new();
    hash.word(u64::from(record.code_align()));
    hash.word(u64::from(record.relro_align()));
    hash.word(u64::from(record.is_x86_64()));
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
        && a.code() == b.code()
        && a.relro() == b.relro()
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
struct Node<'r> {
    symbol: Symbol,
    record: RecordView<'r>,
}

trait Source: Sync {
    fn members(&self) -> usize;
    fn member(&self, index: usize) -> Option<Node<'_>>;
    fn data_len(&self) -> usize;
    fn target(&self, index: usize) -> Option<Target>;
    fn tag(&self, kind: RelocKind) -> u64;
}

trait HashJobs {
    type Error: From<FoldError>;

    fn hash_positions(
        &self, entries: &mut [Entry], hash: impl Fn(u32) -> Option<Digest> + Sync,
    ) -> Result<(), Self::Error>;
}

enum FoldError {
    Allocation(blaze_own::AllocFailure),
    Limit(&'static str, u64),
    Incomplete(&'static str),
}

fn at<T, I: core::slice::SliceIndex<[T]>>(table: &[T], index: I) -> Result<&I::Output, FoldError> {
    table.get(index).ok_or(FoldError::Incomplete("ICF table index"))
}

fn at_mut<T, I: core::slice::SliceIndex<[T]>>(table: &mut [T], index: I) -> Result<&mut I::Output, FoldError> {
    table.get_mut(index).ok_or(FoldError::Incomplete("ICF table write"))
}

struct Records<'a, S> {
    source: S,
    order: &'a [u32],
    by_symbol: &'a [u32],
    by_target: &'a [u32],
    data_dedup: Option<&'a DataDedupPlan>,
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
        if self.by_symbol.iter().any(|&i| idx(i) >= members) {
            return Err(FoldError::Incomplete("ICF symbol index"));
        }
        if let Some(plan) = self.data_dedup {
            let len = self.source.data_len();
            if plan.rep.len() != len || self.by_target.iter().any(|&i| idx(i) >= len) {
                return Err(FoldError::Incomplete("ICF data index"));
            }
        }
        // RecordView proves every relocation/word target. Bound the combined
        // use index and the largest reverse-edge scratch table separately.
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
                    if let Some(class) = self.by_symbol.get(k).copied().and_then(class_of) {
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
struct Entry {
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
        CapVec::try_from_elem(false, rep.len()).map_err(FoldError::Allocation)?,
        move |v| v.drop_with(alloc),
    );
    let eligible = |pos| -> Result<bool, FoldError> {
        let member = records.member(pos).ok_or(FoldError::Incomplete("ICF candidate"))?;
        Ok(*at(rep, idx(pos))? == pos
            && member.record.code().len() > thunk_bytes
            && pinned_symbols.binary_search(&member.symbol).is_err())
    };
    let mut signatures = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    for bucket in runs(structures, |a, b| a.hash == b.hash) {
        let mut add_group = |pos, diff_reloc_idx, member_count: u32| -> Result<(), FoldError> {
            let merged = member_count - 1;
            let code_len = records.member(pos).ok_or(FoldError::Incomplete("ICF group"))?.record.code().len();
            let saved_bytes = u64::from(merged).checked_mul(usize_to_u64(code_len - thunk_bytes))
                .ok_or(FoldError::Limit("ICF group bytes", u64::MAX))?;
            groups.try_push(ParamMergeGroup {
                canonical_pos: pos, member_count, diff_reloc_idx, saved_bytes,
            }).map_err(|error| FoldError::Allocation(error.why))?;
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
                signatures.try_push((slot, hash, entry.pos)).map_err(|error| FoldError::Allocation(error.why))?;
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
struct RefinementWork {
    #[cfg(test)]
    touches: usize,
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
            for &row in at(rows, ..i)?.iter().rev() {
                if key(row)? <= value {
                    break;
                }
                start -= 1;
            }
            at_mut(rows, start..=i)?.rotate_right(1);
        }
        return Ok(());
    }
    scratch.try_resize(rows.len(), *at(rows, 0)?).map_err(FoldError::Allocation)?;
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
        signatures.try_push(Signature { hash, start, len: sites.len() }).map_err(|error| FoldError::Allocation(error.why))?;
        start += sites.len();
    }
    let sigs = signatures.as_mut_slice();
    sort_words(sigs, scratch, |s| Ok([index(s.len), s.hash]))?;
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
        let run = at_mut(sigs, run_start..run_end)?;
        if run.iter().any(|s| !first.same(*s, touches)) {
            // Equal lengths bound all passes together by the number of touched edges.
            for i in (0..first.len).rev() {
                sort_words(run, scratch, |s| {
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
    let mut elems = LinearGuard::new(CapVec::try_from_elem(u32::MAX, n).map_err(FoldError::Allocation)?, move |v| v.drop_with(alloc));
    let mut loc = LinearGuard::new(CapVec::try_from_elem(0u32, n).map_err(FoldError::Allocation)?, move |v| v.drop_with(alloc));
    let mut classes = LinearGuard::new(CapVec::try_with_capacity(n).map_err(FoldError::Allocation)?, move |v| v.drop_with(alloc));
    // Each initial class queues at most once. Each split queues one item per new class.
    let mut worklist = LinearGuard::new(
        CapVec::try_with_capacity(n).map_err(FoldError::Allocation)?, move |v| v.drop_with(alloc),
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
    let mut rev_off = LinearGuard::new(CapVec::try_from_elem(0usize, n + 1).map_err(FoldError::Allocation)?, move |v| v.drop_with(alloc));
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
        CapVec::try_from_elem(RevEdge { caller: 0, use_idx: 0 }, edges).map_err(FoldError::Allocation)?,
        move |v| v.drop_with(alloc),
    );
    part.reverse_edges(records, member_to_pos, |q, edge| {
        let offset = at_mut(rev_off.as_mut_slice(), q)?;
        *offset = offset.checked_sub(1).ok_or(FoldError::Incomplete("ICF edge offset"))?;
        *at_mut(rev_edges.as_mut_slice(), *offset)? = edge;
        Ok(())
    })?;

    let mut touches = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    let mut touch_scratch = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    let mut signatures = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    let mut sig_scratch = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    let mut wl_head = 0;
    while wl_head < part.worklist.len() {
        let wave_end = part.worklist.len();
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
                    #[cfg(test)]
                    {
                        _work.touches += 1;
                    }
                    let cid = *at(part.class_of, idx(edge.caller))?;
                    if at(part.classes.as_slice(), idx(cid))?.len > 1 {
                        touches.try_push((cid, edge.caller, edge.use_idx, splitter)).map_err(|error| FoldError::Allocation(error.why))?;
                    }
                }
            }
        }
        wl_head = wave_end;
        sort_words(touches.as_mut_slice(), &mut touch_scratch, |(c, p, i, s)| Ok([c, p, i, s]))?;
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

fn member_positions(records: &Records<'_, impl Source>) -> Result<CapVec<u32>, FoldError> using alloc: Alloc<'_> {
    let mut positions = LinearGuard::new(
        CapVec::try_from_elem(u32::MAX, records.source.members()).map_err(FoldError::Allocation)?,
        move |v| v.drop_with(alloc),
    );
    for (pos, &member) in records.order.iter().enumerate() {
        *at_mut(positions.as_mut_slice(), idx(member))? = index(pos);
    }
    Ok(LinearGuard::dismiss(positions))
}

fn fold_records<J: HashJobs>(
    records: &Records<'_, impl Source>,
    pinned_symbols: &[Symbol],
    is_x86_64: bool,
    runner: &J,
    refine: bool,
    work: &mut RefinementWork,
) -> Result<IcfPlan, J::Error> using alloc: Alloc<'_> {
    let n = records.order.len();
    records.validate()?;
    let member_to_pos = LinearGuard::new(member_positions(records)?, move |v| v.drop_with(alloc));
    let member_to_pos = member_to_pos.as_slice();
    let mut structures = LinearGuard::new(
        CapVec::try_from_elem(Entry::default(), n).map_err(FoldError::Allocation)?,
        move |v| v.drop_with(alloc),
    );
    let mut rep = LinearGuard::new(CapVec::try_from_elem(0u32, n).map_err(FoldError::Allocation)?, move |v| v.drop_with(alloc));
    let is_pinned = |symbol| pinned_symbols.binary_search(&symbol).is_ok();
    runner.hash_positions(structures.as_mut_slice(), |pos| {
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
            CapVec::try_from_elem(Entry::default(), n).map_err(FoldError::Allocation)?,
            move |v| v.drop_with(alloc),
        );
        let mut next = LinearGuard::new(CapVec::try_from_elem(0u32, n).map_err(FoldError::Allocation)?, move |v| v.drop_with(alloc));
        let classes = rep.as_slice();
        let class_of = |member| function_class(member_to_pos, classes, member);
        runner.hash_positions(entries.as_mut_slice(), |pos| {
            let member = records.member(pos)?;
            let mut hash = Digest::new();
            hash.word(u64::from(*classes.get(idx(pos))?));
            for target in target_uses(member.record) {
                records.resolve_target_norm(member, target, &class_of).mix(&mut hash);
            }
            Some(hash)
        })?;
        let refined = partition(entries.as_slice(), next.as_mut_slice(), |a, b| {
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

/// Checks representative links and independently compares each folded pair under the final map.
/// Returns the representative and member positions of the first invalid fold.
#[cfg(test)]
pub fn verify_icf_soundness(
    members: &[Member<'_>],
    order: &[u32],
    by_symbol: &[u32],
    data: &[Data<'_>],
    by_target: &[u32],
    data_dedup: Option<&DataDedupPlan>,
    rep: &[u32],
) -> Result<(), (u32, u32)> {
    if rep.len() != order.len() {
        let boundary = index(rep.len().min(order.len()));
        return Err((boundary, boundary));
    }
    let records = Records { source: Inputs { members, data }, order, by_symbol, by_target, data_dedup };
    if records.validate().is_err() {
        return Err((u32::MAX, u32::MAX));
    }
    let alloc = blaze_own::testing::heap().alloc();
    let member_to_pos = with alloc = alloc {
        LinearGuard::new(member_positions(&records).map_err(|_| (u32::MAX, u32::MAX))?, move |v| v.drop_with(alloc))
    };
    let class_of = |member| function_class(member_to_pos.as_slice(), rep, member);
    for (pos, &canonical) in rep.iter().enumerate() {
        let pos = index(pos);
        if canonical > pos || rep.get(idx(canonical)) != Some(&canonical) {
            return Err((canonical, pos));
        }
        if canonical != pos {
            let a = records.member(canonical).ok_or((canonical, pos))?;
            let b = records.member(pos).ok_or((canonical, pos))?;
            if !same_structure(&a.record, &b.record)
                || !records.same_targets_under_classes(a, b, &class_of)
            {
                return Err((canonical, pos));
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::par::SequentialExportRunner;
    use blaze_tier::record::{
        Declare, DeclaredKind, Declares, Emitted, Reloc, RelocKind, declare, encoded, read, seal,
    };

    struct Functions;

    impl Declares for Functions {
        fn declared(&self, _: Target) -> Option<Declare<'_>> {
            Some(Declare { kind: DeclaredKind::Instance, item: 1, name: b"function" })
        }
    }

    fn symbol(p: usize) -> Symbol {
        let mut bytes = [0; 32];
        bytes[..4].copy_from_slice(&index(p + 1).to_be_bytes());
        Symbol(bytes)
    }

    fn check_graph(
        count: usize,
        calls: impl Fn(usize) -> [Option<usize>; 2],
        check: impl FnOnce(&[u32]),
    ) -> usize {
        check_graph_in_order(count, calls, None, |rep, _| check(rep))
    }

    fn check_graph_in_order(
        count: usize,
        calls: impl Fn(usize) -> [Option<usize>; 2],
        order: Option<&[u32]>,
        check: impl FnOnce(&[u32], u32),
    ) -> usize {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut bytes = LinearGuard::new(CapVec::with_capacity(count), move |v| v.drop_with(alloc));
            for p in 0..count {
                let mut emitted = Emitted::new_in(alloc);
                for q in calls(p).into_iter().flatten() {
                    let at = index(emitted.code.len());
                    emitted.code.extend_from_slice(&0x9400_0000u32.to_le_bytes());
                    let target = emitted.target(Target { space: Space::Func, symbol: symbol(q) });
                    emitted.relocs.push(Reloc {
                        at, in_relro: false, kind: RelocKind::Branch26, target, addend: 0,
                    });
                }
                emitted.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes());
                declare(&mut emitted, &Functions).unwrap();
                bytes.push(encoded(&seal(emitted).unwrap(), alloc));
            }
            let mut members = LinearGuard::new(CapVec::with_capacity(count), move |v| v.drop_with(alloc));
            let mut by_symbol = LinearGuard::new(CapVec::with_capacity(count), move |v| v.drop_with(alloc));
            for (p, record) in bytes.iter().enumerate() {
                members.push(Member {
                    symbol: symbol(p), record: read(record.as_slice()).unwrap(), tier: None,
                });
                by_symbol.push(index(p));
            }
            // Big-endian symbols stay sorted by member number for every layout.
            let by_symbol = by_symbol.as_slice();
            let records = Records {
                source: Inputs { members: members.as_slice(), data: &[] },
                order: order.unwrap_or(by_symbol), by_symbol, by_target: &[], data_dedup: None,
            };
            let mut work = RefinementWork::default();
            let plan = LinearGuard::new(
                fold_records(&records, &[], false, &Jobs(&SequentialExportRunner), true, &mut work).unwrap(),
                move |v| with alloc = alloc { v.free() },
            );
            assert_eq!(verify_icf_soundness(
                records.source.members, records.order, records.by_symbol, &[], &[], None, plan.rep.as_slice(),
            ), Ok(()));
            check(plan.rep.as_slice(), plan.stats.icf_rounds);
            work.touches
        }
    }

    #[test]
    fn invalid_indices_fail_before_record_access() {
        let mut records = Records {
            source: Inputs { members: &[], data: &[] },
            order: &[u32::MAX], by_symbol: &[], by_target: &[], data_dedup: None,
        };
        assert!(matches!(records.validate(), Err(FoldError::Limit("ICF member index", _))));
        records.order = &[];
        records.by_symbol = &[0];
        assert!(matches!(records.validate(), Err(FoldError::Incomplete("ICF symbol index"))));
    }

    #[test]
    fn permutations_preserve_folded_pairs_and_rounds() {
        // Splitters 1 and 2 distinguish 5/6 at the same site. Both 5/6 and
        // 7/8 are queued too, so mutating either mid-wave can skip a round.
        let calls = [
            [None, None],
            [Some(0), None], [Some(1), None], [Some(3), None], [Some(4), None],
            [Some(1), Some(0)], [Some(2), Some(0)],
            [Some(5), Some(1)], [Some(6), Some(1)],
            [Some(7), Some(0)], [Some(8), Some(0)], [Some(7), Some(0)],
        ];
        let classes = [0usize, 1, 2, 3, 3, 5, 6, 7, 8, 9, 10, 9];
        for order in [
            [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
            [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0],
            [2, 8, 4, 6, 0, 11, 5, 10, 3, 1, 9, 7],
        ] {
            check_graph_in_order(calls.len(), |p| calls[p], Some(&order), |rep, rounds| {
                let mut first = [u32::MAX; 12];
                for (p, &member) in order.iter().enumerate() {
                    let class = classes[idx(member)];
                    first[class] = first[class].min(index(p));
                    assert_eq!(rep[p], first[class], "member {member} in {order:?}");
                }
                // Initial partition, three successive splits, then the final drain.
                assert_eq!(rounds, 5, "order {order:?}");
            });
        }
    }

    #[test]
    fn twin_wrapper_chains_scale_with_affected_calls() {
        let chain = |n: usize| check_graph(
            2 * n,
            |p| [((p + 1) % n != 0).then_some(p + 1), None],
            |rep| {
                for i in 0..n {
                    assert_eq!(rep[i], index(i));
                    assert_eq!(rep[n + i], index(i));
                }
            },
        );
        let small = chain(64);
        let large = chain(512);
        assert!(small > 0 && large > 0);
        assert!(large <= 16 * small, "reverse-edge touches grew from {small} to {large}");
    }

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
            assert_eq!(groups.next().unwrap().len(), 32);
            assert_eq!(groups.next().unwrap().len(), 32);
            assert!(groups.next().is_none());
        }
    }

    #[test]
    fn swapped_call_sites_distinguish_round_one_children() {
        // a calls itself, b calls a. Only round one distinguishes their targets.
        let calls = [
            [Some(2), Some(3)], [Some(3), Some(2)], [Some(2), None], [Some(2), None],
        ];
        let touches = check_graph(calls.len(), |p| calls[p], |rep| {
            assert_ne!(rep[2], rep[3]);
            assert_ne!(rep[0], rep[1]);
        });
        assert_eq!(touches, 2);
    }
}
