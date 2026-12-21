//! Resolve syntactic relationships before projecting any node into model space.

use std::collections::{BTreeMap, BTreeSet};

use crate::{
    features::{self, MOTIF_DIM, SKETCH_DIM, embed},
    proc::{fnv1a_64, fnv1a_hex},
    types::{
        DirEdge, DirEdgeKind, Fields, Function, Index, InvariantSig, Parsed, SheafDomain,
        SheafDomainKind, SheafMember, Slice, SliceKind,
    },
};

#[derive(Clone, Copy)]
struct Node<'a> {
    file: &'a Parsed,
    f: &'a Function,
}

const CLIQUE_LIMIT: usize = 24;
const WINDOW: usize = 3;

type Counts = [u32; MOTIF_DIM];

fn directed(index: &mut Index, src: usize, dst: usize, kind: DirEdgeKind, weight: f32) {
    index.dir_edges.push(DirEdge {
        src,
        dst,
        kind,
        weight,
    });
}

fn domain(
    index: &mut Index,
    kind: SheafDomainKind,
    label: String,
    group: &[usize],
    signature: impl Fn(usize) -> InvariantSig,
) {
    if group.len() >= 2 {
        let members = group
            .iter()
            .map(|&slice| SheafMember {
                slice,
                sig: signature(slice),
            })
            .collect();
        index.sheaf_domains.push(SheafDomain {
            kind,
            label,
            members,
        });
    }
}

fn excerpt(code: &str, limit: usize) -> String {
    if code.len() <= limit {
        return code.to_owned();
    }
    let mut end = limit.saturating_sub(4);
    while !code.is_char_boundary(end) {
        end -= 1;
    }
    format!("{}\n…", &code[..end])
}

fn code_len(len: usize) -> Result<u32, &'static str> {
    u32::try_from(len).map_err(|_| "slice exceeds 4 GiB code size limit")
}

fn append_code(blob: &mut String, code: &str) -> Result<(u64, u32, u32), String> {
    let offset = u64::try_from(blob.len()).map_err(|_| "code offset exceeds u64")?;
    let len = code_len(code.len())?;
    let lines = u32::try_from(code.lines().count()).map_err(|_| "too many lines in slice")?;
    blob.try_reserve(code.len()).map_err(|e| e.to_string())?;
    blob.push_str(code);
    Ok((offset, len, lines))
}

impl Node<'_> {
    fn single(
        self,
        counts: Counts,
        ids: &mut BTreeSet<String>,
        code_blob: &mut String,
    ) -> Result<Slice, String> {
        let Self { file, f } = self;
        // Body revisions must not inherit the old version's explicit verdict.
        // Ordinary line shifts, on the other hand, leave IDs unchanged.
        let key = format!(
            "{}\0{}\0{}\0{:?}\0{:?}\0{}:{}:{}\0{}",
            file.krate,
            file.path,
            f.module,
            f.impl_target,
            f.trait_name,
            f.public,
            f.is_unsafe,
            f.is_async,
            f.code,
        );
        let mut id = format!("fn-{}", fnv1a_hex(key.as_bytes()));
        if !ids.insert(id.clone()) {
            id = format!("{id}-{}-{}", f.start, f.end);
            ids.insert(id.clone());
        }
        let (code_offset, code_len, code_lines) = append_code(code_blob, &f.code)?;
        Ok(Slice {
            id,
            kind: SliceKind::Fn,
            krate: file.krate.clone(),
            path: file.path.clone(),
            module: f.module.clone(),
            name: f.name.clone(),
            line_start: f.line_start,
            line_end: f.line_end,
            code_offset,
            code_len,
            code_lines,
            members: Vec::new(),
            counts,
            vector: embed(&counts, &f.sketch),
        })
    }
}

// Count distinct owners, not occurrences. A repeated statement inside one
// function cannot be its own sibling. Coarse hashes also abstract operators
// and literal values, so their excess over exact hits measures drift.
fn clones(nodes: &[Node<'_>], counts: &mut [Counts], index: &mut Index, sigs: &[InvariantSig]) {
    let mut exact = BTreeMap::<u64, u32>::new();
    let mut coarse = BTreeMap::<u64, u32>::new();
    for node in nodes {
        let mut shapes = BTreeSet::new();
        let mut families = BTreeSet::new();
        for &(shape, family) in &node.f.subtrees {
            if shapes.insert(shape) {
                let n = exact.entry(shape).or_default();
                *n = n.saturating_add(1);
            }
            if families.insert(family) {
                let n = coarse.entry(family).or_default();
                *n = n.saturating_add(1);
            }
        }
    }
    let mut shared = BTreeMap::<u64, Vec<(u64, usize)>>::new();
    for (slice, (node, row)) in nodes.iter().zip(counts).enumerate() {
        for (shape, family) in node.f.subtrees.iter().copied().collect::<BTreeSet<_>>() {
            let same = exact[&shape];
            let drift = coarse[&family].saturating_sub(same);
            row[features::CLONE] = row[features::CLONE].saturating_add(same - 1);
            row[features::NEAR_CLONE] = row[features::NEAR_CLONE].saturating_add(drift);
            if coarse[&family] > 1 {
                shared.entry(family).or_default().push((shape, slice));
            }
        }
    }
    for (family, variants) in shared {
        if variants.iter().all(|v| v.0 == variants[0].0) {
            continue;
        }
        // Variants arrive in slice order, with each (shape, slice) unique.
        // A multi-shape owner can form a cross-shape pair with any other owner.
        let large = usize::try_from(coarse[&family]).unwrap_or(usize::MAX) > CLIQUE_LIMIT;
        let mut group = Vec::new();
        let mut recent = Vec::<(usize, Option<u64>)>::new();
        for owner in variants.chunk_by(|a, b| a.1 == b.1) {
            let (shape, slice) = owner[0];
            let single = (owner.len() == 1).then_some(shape);
            group.push(slice);
            // Refresh a shape's representative without linking exact copies.
            if large && single.is_some() {
                recent.retain(|&(_, prev)| prev != single);
            }
            let limit = if large { WINDOW } else { CLIQUE_LIMIT };
            for &(other, prev) in recent.iter().take(limit) {
                if single.is_some() && single == prev {
                    continue;
                }
                directed(index, slice, other, DirEdgeKind::NearClone, 0.85);
                directed(index, other, slice, DirEdgeKind::NearClone, 0.85);
            }
            recent.insert(0, (slice, single));
            if large {
                recent.truncate(WINDOW);
            }
        }
        domain(
            index,
            SheafDomainKind::NearClone,
            format!("{family:016x}"),
            &group,
            |i| sigs[i],
        );
    }
}

fn link(index: &mut Index, a: usize, b: usize, kind: &str) {
    if a != b {
        index.edges.push((a.min(b), a.max(b), kind.to_owned()));
    }
}

// Small neighborhoods are cliques. For ubiquitous identifiers retain a
// connected local window instead of materializing quadratic adjacency.
fn previous(group: &[usize], pos: usize) -> &[usize] {
    let start = if group.len() <= CLIQUE_LIMIT {
        0
    } else {
        pos.saturating_sub(WINDOW)
    };
    &group[start..pos]
}

fn connect(index: &mut Index, group: &[usize], kind: &str) {
    for (i, &member) in group.iter().enumerate() {
        for &other in previous(group, i) {
            link(index, member, other, kind);
        }
    }
}

// The equal range is ineligible (the writer itself, or its entire crate).
// Expand outwards from both boundaries, breaking distance ties to the left.
fn nearby(
    group: &[usize],
    writer: usize,
    bounded: bool,
    compare: impl Fn(usize) -> std::cmp::Ordering,
) -> impl Iterator<Item = usize> + '_ {
    let mut left = group.partition_point(|&i| compare(i).is_lt());
    let mut right = group.partition_point(|&i| !compare(i).is_gt());
    std::iter::from_fn(move || {
        if left > 0 && (right == group.len() || writer - group[left - 1] <= group[right] - writer) {
            left -= 1;
            Some(group[left])
        } else {
            let next = *group.get(right)?;
            right += 1;
            Some(next)
        }
    })
    .take(if bounded { WINDOW } else { CLIQUE_LIMIT })
}

#[derive(Default)]
struct Bundle {
    flag: bool,
    split: bool,
}

type Bundles = BTreeMap<Vec<usize>, Bundle>;

fn couple(
    files: &[Parsed],
    nodes: &[Node<'_>],
    counts: &mut [Counts],
    index: &mut Index,
    bundles: &mut Bundles,
    sigs: &mut [InvariantSig],
) {
    let mut fields = BTreeMap::<(&str, &str), Option<&Fields>>::new();
    let mut groups = BTreeMap::<(&str, &str, &str, &str, &str), Vec<usize>>::new();
    for file in files {
        for (target, def) in &file.structs {
            // Fall back to a definition from another file only if unambiguous.
            fields
                .entry((&file.krate, target))
                .and_modify(|d| *d = None)
                .or_insert(Some(def));
        }
    }
    let mut owners = BTreeMap::<(&str, &str, &str, &str), Vec<usize>>::new();
    for (i, node) in nodes.iter().enumerate() {
        let Some(target) = node.f.impl_target.as_deref() else {
            continue;
        };
        let file = node.file;
        if matches!(
            node.f.name.as_str(),
            "new" | "init" | "default" | "initialize"
        ) {
            owners
                .entry((&file.krate, &file.path, &node.f.module, target))
                .or_default()
                .push(i);
        }
        if let Some(def) = file.structs.get(target).or_else(|| {
            fields
                .get(&(file.krate.as_str(), target))
                .copied()
                .flatten()
        }) {
            sigs[i].holds_lock |=
                !def.locks.is_disjoint(&node.f.reads) || !def.locks.is_disjoint(&node.f.writes);
        }
        for field in node.f.reads.union(&node.f.writes) {
            groups
                .entry((&file.krate, &file.path, &node.f.module, target, field))
                .or_default()
                .push(i);
        }
    }
    for ((krate, path, module, target, field), group) in groups {
        let def = nodes[group[0]]
            .file
            .structs
            .get(target)
            .or_else(|| fields.get(&(krate, target)).copied().flatten());
        let flag = def.is_some_and(|d| d.bools.contains(field))
            || matches!(field, "state" | "flag" | "flags")
            || field.ends_with("_state")
            || field.ends_with("_flag")
            || group
                .iter()
                .any(|&i| nodes[i].f.bool_assignments.contains(field));
        let lock = def.is_some_and(|d| d.locks.contains(field));
        let arena = def.is_some_and(|d| d.allocs.contains(field));
        let kind = if flag {
            "bool"
        } else if lock {
            "lock"
        } else if arena {
            "allocator"
        } else {
            "field"
        };
        connect(index, &group, kind);
        domain(
            index,
            SheafDomainKind::Field,
            format!("{krate}:{path}:{module}::{target}.{field}"),
            &group,
            |i| {
                let f = nodes[i].f;
                let writes_flag = flag && f.writes.contains(field);
                InvariantSig {
                    writes_flag,
                    resets_on_err: !writes_flag || !f.unreset_exits.contains(field),
                    ..sigs[i]
                }
            },
        );
        if let Some(constructors) = owners.get(&(krate, path, module, target)) {
            for &owner in constructors {
                if nodes[owner].f.identifiers.contains(field) {
                    for &member in &group {
                        if owner != member {
                            directed(index, owner, member, DirEdgeKind::OwnsField, 1.1);
                        }
                    }
                }
            }
        }
        let readers: Vec<_> = group
            .iter()
            .copied()
            .filter(|&i| nodes[i].f.reads.contains(field))
            .collect();
        let mut writers = Vec::new();
        let mut asymmetric = false;
        for &i in &group {
            let f = nodes[i].f;
            // Equal counts can hide disjoint reader and writer sets.
            asymmetric |=
                f.writes.contains(field) != (f.reads.contains(field) || f.resets.contains(field));
            if f.writes.contains(field) {
                writers.push(i);
                for reader in nearby(&readers, i, readers.len() > CLIQUE_LIMIT, |j| j.cmp(&i)) {
                    directed(
                        index,
                        i,
                        reader,
                        DirEdgeKind::WritesToRead,
                        if flag { 1.5 } else { 1.2 },
                    );
                }
                if flag {
                    sigs[i].writes_flag = true;
                    sigs[i].resets_on_err &= !f.unreset_exits.contains(field);
                    let row = &mut counts[i];
                    row[features::FLAG_WRITE] = row[features::FLAG_WRITE].max(1);
                    if !f.resets.contains(field) {
                        row[features::FLAG_NO_RESET] = row[features::FLAG_NO_RESET].max(1);
                    }
                    if row[features::QUESTION] > 0 {
                        row[features::FLAG_TRY] = row[features::FLAG_TRY].max(1);
                    }
                    if row[features::RETURN_ERR] > 0 {
                        row[features::FLAG_ERR] = row[features::FLAG_ERR].max(1);
                    }
                }
            }
        }
        if writers.is_empty() && !lock {
            continue;
        }
        let split = writers.len() > 1;
        for &i in &group {
            if group.len() > 1 && !writers.is_empty() && asymmetric {
                counts[i][features::ASYMMETRY] = counts[i][features::ASYMMETRY].saturating_add(1);
            }
            if split && nodes[i].f.writes.contains(field) {
                counts[i][features::SPLIT_WRITER] =
                    counts[i][features::SPLIT_WRITER].saturating_add(1);
            }
        }
        // Anchor every bundle in a writer (or lock holder). Every other
        // participant appears at least once, even for very large impls.
        let anchor = writers.first().copied().unwrap_or(group[0]);
        let mut others: Vec<_> = group.into_iter().filter(|&i| i != anchor).collect();
        others.sort_by_key(|&i| !nodes[i].f.writes.contains(field));
        for pair in others.chunks(2) {
            let mut members = vec![anchor];
            members.extend_from_slice(pair);
            members.sort_unstable();
            let bundle = bundles.entry(members).or_default();
            bundle.flag |= flag;
            bundle.split |= pair.iter().any(|&i| nodes[i].f.writes.contains(field));
        }
    }
}

fn append_bundles(
    nodes: &[Node<'_>],
    index: &mut Index,
    bundles: Bundles,
    code_blob: &mut String,
) -> Result<(), String> {
    for (group, boost) in bundles {
        let &anchor = group.first().ok_or("empty bundle")?;
        let first = index.slices.get(anchor).ok_or("invalid bundle anchor")?;
        let limit = 12000 / group.len();
        let mut counts = [0u32; MOTIF_DIM];
        let mut sketch = [0f32; SKETCH_DIM];
        let mut members = Vec::new();
        let mut names = Vec::new();
        let mut parts = Vec::new();
        let mut line_end = 0;
        for &i in &group {
            let node = nodes.get(i).ok_or("invalid bundle member")?;
            let s = index.slices.get(i).ok_or("missing bundle slice")?;
            members.push(s.id.clone());
            names.push(s.name.clone());
            parts.push(excerpt(&node.f.code, limit));
            line_end = line_end.max(s.line_end);
            for (total, value) in counts.iter_mut().zip(s.counts) {
                *total = total.saturating_add(value);
            }
            for (total, value) in sketch.iter_mut().zip(node.f.sketch) {
                *total += value;
            }
        }
        if boost.flag {
            counts[features::COUPLED_BOOL] = counts[features::COUPLED_BOOL].saturating_add(1);
        }
        if boost.split {
            counts[features::SPLIT_WRITER] = counts[features::SPLIT_WRITER].saturating_add(1);
        }
        let id = format!("bundle-{}", fnv1a_hex(members.join("\0").as_bytes()));
        let (code_offset, code_len, code_lines) = append_code(code_blob, &parts.join("\n\n"))?;
        let bundle = Slice {
            id,
            kind: SliceKind::CoupledBundle,
            krate: first.krate.clone(),
            path: first.path.clone(),
            module: first.module.clone(),
            name: names.join(" + "),
            line_start: first.line_start,
            line_end,
            code_offset,
            code_len,
            code_lines,
            members,
            counts,
            vector: embed(&counts, &sketch),
        };
        let next = index.slices.len();
        index.slices.push(bundle);
        for i in group {
            link(index, i, next, "member");
            directed(index, next, i, DirEdgeKind::OwnsField, 1.1);
        }
    }
    Ok(())
}

#[derive(Default)]
struct Sites {
    producers: Vec<usize>,
    consumers: Vec<usize>,
}

fn roles(name: &str) -> (bool, bool) {
    let words = features::stems(name);
    let producer = words.iter().any(|s| {
        matches!(
            s.as_str(),
            "encode"
                | "encoder"
                | "serialize"
                | "write"
                | "writer"
                | "save"
                | "emit"
                | "produce"
                | "producer"
                | "pack"
                | "export"
                | "persist"
        )
    });
    let consumer = words.iter().any(|s| {
        matches!(
            s.as_str(),
            "decode"
                | "decoder"
                | "deserialize"
                | "read"
                | "reader"
                | "load"
                | "parse"
                | "consume"
                | "consumer"
                | "unpack"
                | "import"
                | "restore"
        )
    });
    (producer, consumer)
}

fn symbols(files: &[Parsed], nodes: &[Node<'_>], index: &mut Index, sigs: &[InvariantSig]) {
    let mut types = BTreeSet::new();
    let mut defs = BTreeMap::<&str, Vec<usize>>::new();
    let mut local = BTreeMap::<(&str, &str), Vec<usize>>::new();
    let mut in_file = BTreeMap::<(&str, &str, &str), Vec<usize>>::new();
    let mut shared = BTreeMap::<(&str, &str), Vec<usize>>::new();
    let mut sites = BTreeMap::<&str, Sites>::new();
    let mut role_cache = BTreeMap::<&str, (bool, bool)>::new();
    for file in files {
        types.extend(file.structs.keys().map(String::as_str));
        types.extend(file.enums.keys().map(String::as_str));
        types.extend(file.traits.iter().map(String::as_str));
    }
    for (i, node) in nodes.iter().enumerate() {
        let f = node.f;
        defs.entry(&f.name).or_default().push(i);
        local
            .entry((&node.file.krate, &f.name))
            .or_default()
            .push(i);
        in_file
            .entry((&node.file.krate, &node.file.path, &f.name))
            .or_default()
            .push(i);
        for name in &f.matches {
            shared.entry(("match", name)).or_default().push(i);
        }
        for name in &f.params {
            if f.allocs.contains(name) {
                shared.entry(("allocator", name)).or_default().push(i);
            }
            if f.locks.contains(name) {
                shared.entry(("lock", name)).or_default().push(i);
            }
        }
    }
    let mut enum_writers = vec![false; nodes.len()];
    let mut pairs = BTreeSet::new();
    for (i, node) in nodes.iter().enumerate() {
        let f = node.f;
        let (mut producer, mut consumer) =
            *role_cache.entry(&f.name).or_insert_with(|| roles(&f.name));
        for name in &f.calls {
            // Include wrappers that read or write a shared format via a helper.
            let (writes, reads) = *role_cache.entry(name).or_insert_with(|| roles(name));
            producer |= writes;
            consumer |= reads;
            // Prefer the same crate for overloaded method names. Avoid
            // treating a ubiquitous spelling like new as a resolved call.
            let candidates = local
                .get(&(node.file.krate.as_str(), name.as_str()))
                .or_else(|| defs.get(name.as_str()))
                .filter(|group| group.len() <= 16)
                .or_else(|| {
                    in_file.get(&(
                        node.file.krate.as_str(),
                        node.file.path.as_str(),
                        name.as_str(),
                    ))
                });
            if let Some(group) = candidates {
                for &target in group {
                    link(index, i, target, "call");
                    directed(index, i, target, DirEdgeKind::Call, 1.0);
                    // A direct caller consumes the producer's output. Use the
                    // resolved candidates so a local overload wins here too.
                    if writes && nodes[target].file.krate != node.file.krate {
                        pairs.insert((target, i));
                    }
                }
            }
        }
        enum_writers[i] = producer || !f.writes.is_empty();
        if enum_writers[i] {
            for name in f.identifiers.difference(&f.matches) {
                if let Some(matchers) = shared.get(&("match", name.as_str())) {
                    for matcher in nearby(matchers, i, matchers.len() > CLIQUE_LIMIT, |j| j.cmp(&i))
                    {
                        directed(index, i, matcher, DirEdgeKind::MatchesEnum, 0.9);
                    }
                }
            }
        }
        if !producer && !consumer {
            continue;
        }
        // Type references include impl/trait headers and signature tokens.
        // File constants also cover helpers referring to a local magic alias.
        let mut keys = BTreeSet::<&str>::new();
        keys.extend(f.identifiers.iter().map(String::as_str).filter(|s| {
            types.contains(*s)
                || s.starts_with("b\"")
                || s.starts_with("br\"")
                || s.starts_with("br#")
        }));
        keys.extend(f.impl_target.as_deref());
        keys.extend(f.trait_name.as_deref());
        keys.extend(
            f.identifiers
                .iter()
                .filter_map(|name| node.file.magics.get(name).map(String::as_str)),
        );
        for key in keys {
            let entry = sites.entry(key).or_default();
            if producer {
                entry.producers.push(i);
            }
            if consumer {
                entry.consumers.push(i);
            }
        }
    }
    for ((kind, name), mut group) in shared {
        connect(index, &group, kind);
        if kind == "match" {
            domain(index, SheafDomainKind::Enum, name.to_owned(), &group, |i| {
                sigs[i]
            });
            // Writers precede consumers. Keep source order for peers.
            group.sort_by_key(|&i| !enum_writers[i]);
            for (pos, &matcher) in group.iter().enumerate() {
                for &other in previous(&group, pos) {
                    directed(index, other, matcher, DirEdgeKind::MatchesEnum, 0.9);
                }
            }
        }
    }
    for entry in sites.values() {
        let bounded = entry.producers.len() > CLIQUE_LIMIT || entry.consumers.len() > CLIQUE_LIMIT;
        // build sorts by crate first, so even a long run of local consumers
        // can be skipped without scanning it for each producer.
        for &writer in &entry.producers {
            for reader in nearby(&entry.consumers, writer, bounded, |j| {
                nodes[j].file.krate.cmp(&nodes[writer].file.krate)
            }) {
                pairs.insert((writer, reader));
            }
        }
    }
    index.seams.extend(pairs);
}

pub fn build(mut files: Vec<Parsed>) -> Result<(Index, Vec<u8>), String> {
    files.sort_by(|a, b| (&a.krate, &a.path).cmp(&(&b.krate, &b.path)));
    let mut nodes = Vec::new();
    let mut capacity = 0usize;
    for file in &mut files {
        file.functions.sort_by_key(|f| f.start);
    }
    for file in &files {
        for f in &file.functions {
            if !f.test {
                // Reject oversized input before reserving the blob or hashing a copy.
                code_len(f.code.len())?;
                capacity = capacity.checked_add(f.code.len()).ok_or("code size overflow")?;
                nodes.push(Node { file, f });
            }
        }
    }
    let mut counts: Vec<_> = nodes.iter().map(|node| node.f.counts).collect();
    let mut bundles = Bundles::new();
    let mut index = Index::default();
    let mut sigs: Vec<_> = nodes
        .iter()
        .map(|node| InvariantSig {
            writes_flag: false,
            resets_on_err: true,
            holds_lock: node.f.counts[features::LOCK] > 0 || !node.f.locks.is_empty(),
            exhaustive_enum_arms: node.f.counts[features::WILDCARD] == 0,
        })
        .collect();
    couple(
        &files,
        &nodes,
        &mut counts,
        &mut index,
        &mut bundles,
        &mut sigs,
    );
    clones(&nodes, &mut counts, &mut index, &sigs);
    symbols(&files, &nodes, &mut index, &sigs);
    let mut ids = BTreeSet::new();
    let mut code_blob = String::new();
    code_blob.try_reserve(capacity).map_err(|e| e.to_string())?;
    for (node, row) in nodes.iter().zip(counts) {
        index
            .slices
            .push(node.single(row, &mut ids, &mut code_blob)?);
    }
    append_bundles(&nodes, &mut index, bundles, &mut code_blob)?;
    index.edges.sort_unstable();
    index.edges.dedup();
    let key = |e: &DirEdge| (e.src, e.dst, e.kind);
    index.dir_edges.sort_unstable_by(|a, b| {
        key(a)
            .cmp(&key(b))
            .then_with(|| b.weight.total_cmp(&a.weight))
    });
    index.dir_edges.dedup_by_key(|e| key(e));
    index.code_digest = fnv1a_64(code_blob.as_bytes());
    index.code_bytes_len = u64::try_from(code_blob.len()).map_err(|_| "code size exceeds u64")?;
    Ok((index, code_blob.into_bytes()))
}

#[cfg(test)]
mod tests {
    use super::{
        Bundle, Bundles, DirEdge, DirEdgeKind, Index, SheafDomainKind, append_bundles, build,
        code_len, features,
    };
    use crate::syntax::parse;

    #[test]
    fn invalid_bundle_and_oversized_code_are_rejected() {
        if let Ok(too_large) = usize::try_from(u64::from(u32::MAX) + 1) {
            assert!(code_len(too_large).is_err());
        }
        let mut index = Index::default();
        let mut blob = String::new();
        for group in [Vec::new(), vec![usize::MAX]] {
            let mut bundles = Bundles::new();
            bundles.insert(group, Bundle::default());
            assert!(append_bundles(&[], &mut index, bundles, &mut blob).is_err());
            assert!(blob.is_empty());
        }
    }

    #[test]
    fn ubiquitous_relationships_have_linear_edge_and_seam_counts() -> Result<(), String> {
        for n in [24usize, 25, 100, 200] {
            // For large groups put a whole crate of local consumers before
            // the eligible ones. At 24 keep both sides exactly at the cutoff.
            let source = if n <= 24 {
                "fn encode() {} "
            } else {
                "fn encode_decode() {} "
            };
            let mut a = parse("a", "lib.rs", &source.repeat(n));
            let mut b = parse("b", "lib.rs", &"fn decode() {} ".repeat(n));
            for (i, f) in a.functions.iter_mut().enumerate() {
                f.impl_target = Some("Wire".into());
                f.reads.insert("data".into());
                f.writes.insert("data".into());
                f.identifiers.insert("Mode".into());
                f.subtrees = vec![(u64::try_from(i).map_err(|_| "fixture index")?, 1)];
            }
            for f in &mut b.functions {
                f.impl_target = Some("Wire".into());
                f.matches.insert("Mode".into());
            }
            let (index, _) = build(vec![a, b])?;
            let count = |kind| index.dir_edges.iter().filter(|e| e.kind == kind).count();
            let width = if n <= 24 { n } else { 3 };
            let peers: usize = (0..n).map(|i| i.min(width)).sum();
            assert_eq!(count(DirEdgeKind::NearClone), 2 * peers);
            assert_eq!(count(DirEdgeKind::WritesToRead), n * width.min(n - 1));
            assert_eq!(count(DirEdgeKind::MatchesEnum), n * width + peers);
            assert_eq!(index.seams.len(), n * width);
            assert!(
                index
                    .seams
                    .iter()
                    .all(|&(i, j)| i < n && j >= n && j < n + width)
            );
        }
        Ok(())
    }

    #[test]
    fn constructors_calls_and_enum_flow_keep_their_direction() -> Result<(), String> {
        let (index, _) = build(vec![parse(
            "a",
            "src/lib.rs",
            r#"
            enum Mode { Idle, Ready }
            struct Session { state: Mode }
            impl Session {
                fn new() -> Self { Self { state: Mode::Idle } }
                fn start(&mut self) { self.state = Mode::Ready; }
                fn ready(&self) -> bool {
                    match self.state { Mode::Ready => true, Mode::Idle => false }
                }
                fn poll(&self) { if self.ready() { visit(); } }
            }
            fn inspect(mode: Mode) { match mode { Mode::Idle => idle(), Mode::Ready => run() } }
            "#,
        )])?;
        let has = |src, dst, kind, weight| {
            index.dir_edges.contains(&DirEdge {
                src,
                dst,
                kind,
                weight,
            })
        };
        assert!(has(0, 2, DirEdgeKind::OwnsField, 1.1));
        assert!(has(1, 2, DirEdgeKind::WritesToRead, 1.5));
        assert!(has(1, 2, DirEdgeKind::MatchesEnum, 0.9));
        assert!(has(3, 2, DirEdgeKind::Call, 1.0));
        assert!(!has(2, 3, DirEdgeKind::Call, 1.0));
        assert!(
            index
                .sheaf_domains
                .iter()
                .any(|d| d.kind == SheafDomainKind::Enum
                    && d.label == "Mode"
                    && d.members.len() == 2)
        );
        Ok(())
    }

    #[test]
    fn field_signatures_and_data_flow_are_specific_to_each_field() -> Result<(), String> {
        let (index, _) = build(vec![parse(
            "a",
            "src/lib.rs",
            r#"
            struct State { dirty: bool, active: bool, data: u32 }
            impl State {
                fn read(&self) -> (bool, bool, u32) { (self.active, self.dirty, self.data) }
                fn write(&mut self) -> Option<()> {
                    self.dirty = true;
                    self.active = true;
                    self.data = 1;
                    self.active = false;
                    save()?;
                    self.dirty = false;
                    Some(())
                }
            }
        "#,
        )])?;
        let sig = |suffix: &str| {
            index
                .sheaf_domains
                .iter()
                .find(|d| d.label.ends_with(suffix))
                .map(|domain| domain.members[1].sig)
                .ok_or("missing field domain")
        };
        let active = sig(".active")?;
        assert!(active.writes_flag && active.resets_on_err);
        let dirty = sig(".dirty")?;
        assert!(dirty.writes_flag && !dirty.resets_on_err);
        assert!(!sig(".data")?.writes_flag && sig(".data")?.resets_on_err);
        let flow: Vec<_> = index
            .dir_edges
            .iter()
            .filter(|e| e.kind == DirEdgeKind::WritesToRead)
            .copied()
            .collect();
        assert_eq!(
            flow,
            vec![DirEdge {
                src: 1,
                dst: 0,
                kind: DirEdgeKind::WritesToRead,
                weight: 1.5
            }]
        );
        Ok(())
    }

    #[test]
    fn balanced_counts_can_hide_disjoint_accesses() -> Result<(), String> {
        let (index, blob) = build(vec![parse(
            "a",
            "src/lib.rs",
            r#"
            mod left {
                struct State { active: bool }
                impl State {
                    fn begin(&mut self) { self.active = true; }
                    fn check(&self) -> Option<bool> { probe()?; Some(self.active) }
                }
            }
            mod right {
                struct State { active: bool }
                impl State { fn unrelated(&mut self) { self.active = false; } }
            }
        "#,
        )])?;
        assert_eq!(index.slices.len(), 4);
        let bundle = &index.slices[3];
        assert_eq!(bundle.members.len(), 2);
        let code = |i: usize| {
            let s = &index.slices[i];
            crate::store::source_text(&blob, s.code_offset, s.code_len)
        };
        assert_eq!(code(3)?, format!("{}\n\n{}", code(0)?, code(1)?));
        assert_eq!(
            usize::try_from(bundle.code_lines).map_err(|_| "line count")?,
            code(3)?.lines().count()
        );
        assert_eq!(bundle.counts[features::ASYMMETRY], 2);
        assert_eq!(bundle.counts[features::FLAG_TRY], 0);
        assert_eq!(index.slices[2].counts[features::ASYMMETRY], 0);
        Ok(())
    }

    #[test]
    fn renamed_and_drifted_clones_are_distinct() -> Result<(), String> {
        let (index, _) = build(vec![parse(
            "a",
            "src/lib.rs",
            r#"
            fn first(a: i32) -> i32 { a + 1 + 2 }
            fn second(b: i32) -> i32 { b + 1 + 2 }
            fn changed(c: i32) -> i32 { c - 1 + 2 }
        "#,
        )])?;
        assert_eq!(index.slices[0].counts[features::CLONE], 1);
        assert_eq!(index.slices[0].counts[features::NEAR_CLONE], 1);
        assert_eq!(index.slices[2].counts[features::CLONE], 0);
        assert_eq!(index.slices[2].counts[features::NEAR_CLONE], 2);
        let siblings: Vec<_> = index
            .dir_edges
            .iter()
            .filter(|e| e.kind == DirEdgeKind::NearClone)
            .map(|e| (e.src, e.dst))
            .collect();
        assert_eq!(siblings, vec![(0, 2), (1, 2), (2, 0), (2, 1)]);
        Ok(())
    }

    #[test]
    fn only_users_of_the_shared_magic_are_paired() -> Result<(), String> {
        let (index, _) = build(vec![
            parse(
                "a",
                "src/lib.rs",
                r#"
                const TAG: &[u8] = b"WIRE";
                fn send() { write_bytes(TAG); }
                fn encode_other() {}
            "#,
            ),
            parse(
                "b",
                "src/lib.rs",
                r#"
                const MAGIC: &[u8] = b"WIRE";
                fn decode() { check(MAGIC); }
                fn read_other() {}
            "#,
            ),
        ])?;
        assert_eq!(index.seams, vec![(0, 2)]);
        Ok(())
    }
}
