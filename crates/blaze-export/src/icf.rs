//! Deterministic read-only data deduplication and relocation-normalized function folding.
#![blaze::sans_io]

use blaze_code::record::{OWN_CODE, OWN_RELRO, Space, Symbol, Target};
use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec as CapVec};
use blaze_tier::record::RecordView;

use crate::input::{Data, DataPlace};
use crate::layout::{Member, reloc_kind_tag};
use crate::par::{ExportRunner, usize_to_u64};
use crate::plant::{self, Plant};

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
    usize::try_from(value).expect("ICF index fits usize")
}

fn index(value: usize) -> u32 {
    u32::try_from(value).expect("ICF index fits u32")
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
            word[..rem.len()].copy_from_slice(rem);
            self.word(u64::from_le_bytes(word));
        }
    }

    fn space(&mut self, space: Space) {
        self.word(u64::from(space as u8));
    }

    fn target(&mut self, target: Target) {
        self.space(target.space);
        self.bytes(&target.symbol.0);
    }
}

fn data_hash(data: &Data<'_>) -> Digest {
    let mut hash = Digest::new();
    hash.space(data.target.space);
    hash.bytes(data.bytes);
    hash.len(data.words.len());
    for word in data.words {
        hash.word(u64::from(word.at));
        hash.word(word.addend.cast_unsigned());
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
) -> DataDedupPlan using alloc: Alloc<'_> {
    let mut rep = LinearGuard::new(CapVec::with_capacity(data.len()), move |v| v.drop_with(alloc));
    let mut effective_align = LinearGuard::new(
        CapVec::with_capacity(data.len()),
        move |v| v.drop_with(alloc),
    );
    for (i, datum) in data.iter().enumerate() {
        rep.push(index(i));
        effective_align.push(datum.align);
    }

    let mut entries = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    for (rank, &i) in by_target.iter().enumerate() {
        let datum = &data[idx(i)];
        // Named statics have allocation identity even when their read-only bytes match.
        if datum.place == DataPlace::ReadOnly
            && datum.target.space == Space::Vtable
            && !datum.bytes.is_empty()
            && !is_init[idx(i)]
            && !is_custom[idx(i)]
            && pinned_symbols.binary_search(&datum.target.symbol).is_err()
        {
            entries.push((data_hash(datum), rank, i));
        }
    }
    entries.as_mut_slice().sort_unstable();
    let mut deduped_items = 0;
    let mut deduped_bytes = 0;
    for bucket in entries.as_slice().chunk_by(|a, b| a.0 == b.0) {
        for (k, &(_, _, current)) in bucket.iter().enumerate() {
            let datum = &data[idx(current)];
            if let Some(&(_, _, canonical)) = bucket[..k].iter().find(|&&(_, _, candidate)| {
                rep[idx(candidate)] == candidate && same_data(&data[idx(candidate)], datum)
            }) {
                rep[idx(current)] = canonical;
                let align = &mut effective_align[idx(canonical)];
                *align = (*align).max(datum.align);
                deduped_items += 1;
                deduped_bytes += usize_to_u64(datum.bytes.len());
            }
        }
    }
    DataDedupPlan {
        rep: LinearGuard::dismiss(rep),
        effective_align: LinearGuard::dismiss(effective_align),
        deduped_items,
        deduped_bytes,
    }
}

fn structure_hash(record: &RecordView<'_>) -> Digest {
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
        hash.word(reloc.addend.cast_unsigned());
    }
    hash.len(record.words());
    for k in 0..record.words() {
        let word = record.word(k);
        hash.word(u64::from(word.at));
        hash.word(word.addend.cast_unsigned());
    }
    hash.len(record.polls());
    for k in 0..record.polls() {
        hash.word(u64::from(record.poll(k).at));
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

struct Records<'a, 'r> {
    members: &'a [Member<'r>],
    order: &'a [u32],
    by_symbol: &'a [u32],
    data: &'a [Data<'r>],
    by_target: &'a [u32],
    data_dedup: Option<&'a DataDedupPlan>,
}

impl<'r> Records<'_, 'r> {
    fn member(&self, pos: u32) -> Member<'r> {
        self.members[idx(self.order[idx(pos)])]
    }

    fn resolve_target_norm(
        &self,
        member: Member<'r>,
        target_idx: u32,
        class_of: &impl Fn(u32) -> Option<u32>,
    ) -> TargetNorm<'r> {
        match target_idx {
            OWN_CODE => return TargetNorm::OwnCode,
            OWN_RELRO => return TargetNorm::OwnRelro,
            _ => {}
        }
        let target = member.record.target(idx(target_idx));
        match target.space {
            Space::Func => {
                if target.symbol == member.symbol {
                    return TargetNorm::SelfRef;
                }
                if let Ok(k) = self.by_symbol.binary_search_by_key(&target.symbol, |&i| {
                    self.members[idx(i)].symbol
                }) {
                    if let Some(class) = class_of(self.by_symbol[k]) {
                        return TargetNorm::FuncClass(class);
                    }
                }
            }
            Space::Static | Space::Vtable => {
                if let Some(plan) = self.data_dedup {
                    if let Ok(k) = self.by_target.binary_search_by_key(&target, |&i| {
                        self.data[idx(i)].target
                    }) {
                        return TargetNorm::DataRep(plan.rep[idx(self.by_target[k])]);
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

    fn same_targets_under_classes(
        &self,
        a: Member<'r>,
        b: Member<'r>,
        class_of: &impl Fn(u32) -> Option<u32>,
    ) -> bool {
        target_uses(a.record).zip(target_uses(b.record)).all(|(x, y)| {
            self.resolve_target_norm(a, x, class_of) == self.resolve_target_norm(b, y, class_of)
        })
    }

    fn differing_target(
        &self,
        a: Member<'r>,
        b: Member<'r>,
        class_of: &impl Fn(u32) -> Option<u32>,
    ) -> Option<u32> {
        let mut difference = None;
        for (x, y) in target_uses(a.record).zip(target_uses(b.record)) {
            if self.resolve_target_norm(a, x, class_of) == self.resolve_target_norm(b, y, class_of) {
                continue;
            }
            if idx(x) >= a.record.targets() || idx(y) >= b.record.targets()
                || difference.is_some_and(|pair| pair != (x, y))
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
    let pos = member_to_pos[idx(member)];
    (pos != u32::MAX).then(|| classes[idx(pos)])
}

#[derive(Clone, Copy, Default)]
struct Entry {
    hash: Digest,
    pos: u32,
}

fn hash_positions(
    runner: &impl ExportRunner,
    entries: &mut [Entry],
    hash: impl Fn(u32) -> Digest + Sync,
) {
    runner.for_each_chunk_mut(entries, 128, |start, chunk| {
        for (k, entry) in chunk.iter_mut().enumerate() {
            let pos = index(start + k);
            *entry = Entry { hash: hash(pos), pos };
        }
    });
    entries.sort_unstable_by_key(|entry| (entry.hash, entry.pos));
}

fn partition(
    entries: &[Entry],
    classes: &mut [u32],
    same: impl Fn(u32, u32) -> bool,
) -> usize {
    let mut count = 0;
    for bucket in entries.chunk_by(|a, b| a.hash == b.hash) {
        for (k, entry) in bucket.iter().enumerate() {
            let pos = entry.pos;
            let rep = bucket[..k].iter().map(|candidate| candidate.pos)
                .find(|&candidate| classes[idx(candidate)] == candidate && same(candidate, pos))
                .unwrap_or(pos);
            classes[idx(pos)] = rep;
            count += usize::from(rep == pos);
        }
    }
    count
}

fn discover_param_groups(
    records: &Records<'_, '_>,
    structures: &[Entry],
    rep: &[u32],
    class_of: &impl Fn(u32) -> Option<u32>,
    pinned_symbols: &[Symbol],
    thunk_bytes: usize,
    stats: &mut IcfStats,
) -> CapVec<ParamMergeGroup> using alloc: Alloc<'_> {
    let mut groups = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    let mut claimed = LinearGuard::new(
        CapVec::from_elem(false, rep.len()),
        move |v| v.drop_with(alloc),
    );
    let eligible = |pos| {
        let member = records.member(pos);
        rep[idx(pos)] == pos
            && member.record.code().len() > thunk_bytes
            && pinned_symbols.binary_search(&member.symbol).is_err()
    };
    let mut signatures = LinearGuard::new(CapVec::new(), move |v| v.drop_with(alloc));
    for bucket in structures.chunk_by(|a, b| a.hash == b.hash) {
        let mut add_group = |pos, diff_reloc_idx, member_count: u32| {
            let merged = member_count - 1;
            let code_len = records.member(pos).record.code().len();
            let saved_bytes = u64::from(merged) * usize_to_u64(code_len - thunk_bytes);
            groups.push(ParamMergeGroup {
                canonical_pos: pos, member_count, diff_reloc_idx, saved_bytes,
            });
            stats.icf_param_merged_fns += merged;
            stats.icf_param_bytes_saved += saved_bytes;
        };
        match bucket {
            [] | [_] => continue,
            [a, b] => {
                if eligible(a.pos) && eligible(b.pos) {
                    let a_member = records.member(a.pos);
                    let b_member = records.member(b.pos);
                    if same_structure(&a_member.record, &b_member.record) {
                        if let Some(slot) = records.differing_target(a_member, b_member, class_of) {
                            add_group(a.pos, slot, 2);
                        }
                    }
                }
                continue;
            }
            _ => {}
        }

        signatures.clear();
        for entry in bucket.iter().filter(|entry| eligible(entry.pos)) {
            let member = records.member(entry.pos);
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
                signatures.push((slot, hash, entry.pos));
            }
        }
        signatures.as_mut_slice().sort_unstable();
        for run in signatures.as_slice().chunk_by(|a, b| (a.0, a.1) == (b.0, b.1)) {
            let Some(first) = run.iter().position(|entry| !claimed[idx(entry.2)]) else { continue };
            let (slot, _, pos) = run[first];
            let canonical = records.member(pos);
            let mut member_count = 1;
            for &(_, _, other_pos) in &run[first + 1..] {
                if claimed[idx(other_pos)] {
                    continue;
                }
                let other = records.member(other_pos);
                if same_structure(&canonical.record, &other.record)
                    && (0..canonical.record.targets()).map(index).all(|target| {
                        target == slot
                            || records.resolve_target_norm(canonical, target, class_of)
                                == records.resolve_target_norm(other, target, class_of)
                    })
                    && records.differing_target(canonical, other, class_of) == Some(slot)
                {
                    claimed[idx(other_pos)] = true;
                    member_count += 1;
                }
            }
            if member_count > 1 {
                claimed[idx(pos)] = true;
                add_group(pos, slot, member_count);
            }
        }
    }
    groups.as_mut_slice().sort_unstable_by_key(|group| group.canonical_pos);
    LinearGuard::dismiss(groups)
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
) -> IcfPlan using alloc: Alloc<'_> {
    let records = Records { members, order, by_symbol, data, by_target, data_dedup };
    let n = order.len();
    assert!(u32::try_from(n).is_ok(), "ICF order exceeds the u32 position space");
    let mut member_to_pos = LinearGuard::new(
        CapVec::from_elem(u32::MAX, members.len()),
        move |v| v.drop_with(alloc),
    );
    for (pos, &member) in order.iter().enumerate() {
        member_to_pos[idx(member)] = index(pos);
    }
    let member_to_pos = member_to_pos.as_slice();
    let mut structures = LinearGuard::new(
        CapVec::from_elem(Entry::default(), n),
        move |v| v.drop_with(alloc),
    );
    let mut rep = LinearGuard::new(CapVec::from_elem(0u32, n), move |v| v.drop_with(alloc));
    let is_pinned = |symbol| pinned_symbols.binary_search(&symbol).is_ok();
    hash_positions(runner, structures.as_mut_slice(), |pos| {
        let member = records.member(pos);
        let mut hash = structure_hash(&member.record);
        if is_pinned(member.symbol) {
            hash.bytes(&member.symbol.0);
        }
        hash
    });
    let mut class_count = partition(structures.as_slice(), rep.as_mut_slice(), |a, b| {
        let a = records.member(a);
        let b = records.member(b);
        !is_pinned(a.symbol) && !is_pinned(b.symbol) && same_structure(&a.record, &b.record)
    });

    let mut stats = IcfStats::default();
    if let Some(plan) = data_dedup {
        stats.rodata_deduped_items = plan.deduped_items;
        stats.rodata_deduped_bytes = plan.deduped_bytes;
    }
    if !plant::on(Plant::MergeNonIdenticalIcf) && n != 0 {
        let mut entries = LinearGuard::new(
            CapVec::from_elem(Entry::default(), n),
            move |v| v.drop_with(alloc),
        );
        let mut next = LinearGuard::new(CapVec::from_elem(0u32, n), move |v| v.drop_with(alloc));
        // Refinement only splits classes, so each nonterminal round increases the count.
        loop {
            let classes = rep.as_slice();
            let class_of = |member| function_class(member_to_pos, classes, member);
            hash_positions(runner, entries.as_mut_slice(), |pos| {
                let member = records.member(pos);
                let mut hash = Digest::new();
                hash.word(u64::from(classes[idx(pos)]));
                for target in target_uses(member.record) {
                    records.resolve_target_norm(member, target, &class_of).mix(&mut hash);
                }
                hash
            });
            let refined = partition(entries.as_slice(), next.as_mut_slice(), |a, b| {
                classes[idx(a)] == classes[idx(b)]
                    && records.same_targets_under_classes(
                        records.member(a), records.member(b), &class_of,
                    )
            });
            rep.as_mut_slice().copy_from_slice(next.as_slice());
            stats.icf_rounds += 1;
            if refined == class_count {
                break;
            }
            class_count = refined;
        }
    }

    stats.icf_merged_fns = index(rep.iter().enumerate().filter(|&(p, &r)| index(p) != r).count());
    let class_of = |member| function_class(member_to_pos, rep.as_slice(), member);
    let thunk_bytes = if is_x86_64 { 12 } else { 16 };
    let param_groups = discover_param_groups(
        &records, structures.as_slice(), rep.as_slice(), &class_of, pinned_symbols,
        thunk_bytes, &mut stats,
    );
    IcfPlan { rep: LinearGuard::dismiss(rep), param_groups, stats }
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
    let records = Records { members, order, by_symbol, data, by_target, data_dedup };
    let class_of = |member| order.iter().position(|&i| i == member).map(|p| rep[p]);
    for (pos, &canonical) in rep.iter().enumerate() {
        let pos = index(pos);
        if canonical > pos || rep.get(idx(canonical)) != Some(&canonical) {
            return Err((canonical, pos));
        }
        if canonical != pos {
            let a = records.member(canonical);
            let b = records.member(pos);
            if !same_structure(&a.record, &b.record)
                || !records.same_targets_under_classes(a, b, &class_of)
            {
                return Err((canonical, pos));
            }
        }
    }
    Ok(())
}
