//! Which of a batch of keys the bucket holds: the root, its key list, the heads of the shards
//! the keys fall in, then the blocks they fall in, each step's requests in parallel and each
//! object checked before it is used. Heads, blocks and key lists are immutable and cached; a
//! key found absent is cached as absent under that root's digest (the negative cache), so
//! asking again under the same root costs only the root.
//!
//! A [`Find`] owns only its own walk. What it reads and keeps across finds (the [`Trusted`] key
//! lists, the [`Cache`]) and where it counts its checks (the [`Ledger`]) are the caller's, handed
//! to each [`Find::step_with`]; [`Finding`] binds them for a driver. Everything owned is in the
//! allocator `'a` its caller names.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use blaze_cas::plain::Namespace;
use blaze_ids::ContentId;
use blaze_own::{Alloc, BTreeMap, BTreeSet, DropWith, LinearGuard, String, cap};

use crate::{
    bucket::{Asks, Failure, Machine, Misuse, Op, Pending, Replies, Reply, Step, failed},
    name::{self, ObjectName, Toolchain},
    shard::{self, Entry, Head, Root, ShardRef},
    trust::{Ledger, PublicKey, Refusal, Roles, Trusted, Why},
};

/// Blocks kept in a [`Cache`] before it lets go of them all.
pub const BLOCKS_CACHED: usize = 4096;

/// What this client has fetched and checked, each checked once (decision 18): shard heads and
/// blocks (immutable, by digest), the last root of each namespace (by the digest of its bytes,
/// so the same root read again is not checked again), and the negative cache. Key lists are
/// [`Trusted`]'s, checked once a process. Letting go of blocks past [`BLOCKS_CACHED`] is the
/// one way a block is checked again: a memory bound, counted like any other check.
#[derive(Debug)]
pub struct Cache<'a> {
    heads: BTreeMap<ContentId, (Namespace, u64, Head<'a>), Alloc<'a>>,
    blocks: shard::EntryMap<'a, (ContentId, usize)>,
    /// Deterministic LRU tracking for `blocks`: avoids cliff-edge wholesale wipes on huge monorepos.
    block_tick: u64,
    block_last_use: BTreeMap<(ContentId, usize), u64, Alloc<'a>>,
    block_lru: BTreeSet<(u64, ContentId, usize), Alloc<'a>>,
    roots: BTreeMap<u64, RootSeen<'a>, Alloc<'a>>,
    absent: BTreeMap<u64, (ContentId, BTreeSet<[u8; 32], Alloc<'a>>), Alloc<'a>>,
}

impl Drop for Cache<'_> {
    fn drop(&mut self) {
        shard::clear_entries(&mut self.blocks);
    }
}

impl<'a> Cache<'a> {
    /// Nothing held yet; what is kept is kept in `alloc`.
    pub fn new(alloc: Alloc<'a>) -> Cache<'a> {
        Cache {
            heads: BTreeMap::new_in(alloc),
            blocks: BTreeMap::new_in(alloc),
            block_tick: 0,
            block_last_use: BTreeMap::new_in(alloc),
            block_lru: BTreeSet::new_in(alloc),
            roots: BTreeMap::new_in(alloc),
            absent: BTreeMap::new_in(alloc),
        }
    }

    fn touch_block(&mut self, key: (ContentId, usize)) -> Result<(), blaze_own::AllocFailure> {
        self.block_tick = self.block_tick.wrapping_add(1);
        let tick = self.block_tick;
        let fresh = (tick, key.0, key.1);
        self.block_lru.try_insert(fresh).map_err(|error| error.why)?;
        match self.block_last_use.try_insert(key, tick) {
            Ok(Some(prev)) if prev != tick => { self.block_lru.remove(&(prev, key.0, key.1)); }
            Ok(Some(_) | None) => {}
            Err(error) => {
                self.block_lru.remove(&fresh);
                return Err(error.why);
            }
        }
        Ok(())
    }

    /// Evicts only the least-recently-used excess blocks down to `BLOCKS_CACHED`, keeping the hot
    /// working set warm instead of wiping the whole cache on huge monorepos.
    pub(crate) fn trim_blocks(&mut self) {
        while self.blocks.len() > BLOCKS_CACHED {
            let Some(&(tick, shard, i)) = self.block_lru.first() else {
                shard::clear_entries(&mut self.blocks);
                self.block_last_use.clear();
                break;
            };
            self.block_lru.remove(&(tick, shard, i));
            self.block_last_use.remove(&(shard, i));
            if let Some(entries) = self.blocks.remove(&(shard, i)) {
                entries.drop_with(self.block_alloc());
            }
        }
    }

    pub(crate) fn block_alloc(&self) -> Alloc<'a> {
        *self.blocks.allocator()
    }

    pub(crate) fn keep_block(&mut self, shard: ContentId, i: usize, #[blaze::consumes] entries: cap::Vec<Entry>) -> Result<(), blaze_own::AllocFailure> {
        shard::keep_entries(&mut self.blocks, (shard, i), entries)?;
        if let Err(error) = self.touch_block((shard, i)) {
            if let Some(block) = self.blocks.remove(&(shard, i)) {
                block.drop_with(self.block_alloc());
            }
            if let Some(tick) = self.block_last_use.remove(&(shard, i)) {
                self.block_lru.remove(&(tick, shard, i));
            }
            return Err(error);
        }
        Ok(())
    }

    /// Keeps a block a merge checked, while fewer than [`BLOCKS_CACHED`] are held: a merge
    /// walks whole runs, and past the bound a block is let go (and, if needed again, checked
    /// again, counted), never held without limit.
    pub(crate) fn keep_merged_block(&mut self, shard: ContentId, i: usize, #[blaze::consumes] entries: cap::Vec<Entry>) -> Result<(), blaze_own::AllocFailure> {
        if self.blocks.len() < BLOCKS_CACHED {
            self.keep_block(shard, i, entries)?;
        } else {
            entries.drop_with(self.block_alloc());
        }
        Ok(())
    }

    pub(crate) fn keep_head(&mut self, shard: ContentId, namespace: Namespace, generation: u64, head: Head<'a>) -> Result<(), blaze_own::AllocFailure> {
        self.heads.try_insert(shard, (namespace, generation, head)).map_err(|error| error.why)?;
        Ok(())
    }

    /// Every entry of `shard`, when its head and every block of it are held (each checked once,
    /// when it was kept): a merge that needs the shard again takes them without a fetch.
    #[cfg(feature = "sign")]
    pub(crate) fn whole(&self, shard: &ShardRef, namespace: Namespace, generation: u64, alloc: Alloc<'_>) -> Result<Option<cap::Vec<Entry>>, blaze_own::AllocFailure> {
        let Some(head) = self.head(shard, namespace, Some(generation)) else { return Ok(None) };
        let count = crate::index(shard.count);
        if count > shard::SHARD_MOST {
            return Ok(None);
        }
        let mut out = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(alloc));
        with alloc = alloc {
            out.try_reserve_exact(count)?;
            for i in 0..head.blocks().len() {
                let Some(block) = self.block(&shard.digest, i) else { return Ok(None) };
                out.try_extend_from_slice(block)?;
            }
        }
        Ok(Some(LinearGuard::dismiss(out)))
    }

    pub(crate) fn head(&self, shard: &ShardRef, namespace: Namespace, expected_generation: Option<u64>) -> Option<&Head<'a>> {
        let (owner, generation, head) = self.heads.get(&shard.digest)?;
        if *owner != namespace || expected_generation.is_some_and(|expected| expected != *generation) || head.count != shard.count || head.blocks().first()?.0 != shard.first {
            return None;
        }
        Some(head)
    }

    pub(crate) fn block(&self, shard: &ContentId, i: usize) -> Option<&[Entry]> {
        self.blocks.get(&(*shard, i)).map(|it| it.as_slice())
    }

    /// The blocks held now (a test's view of the bound).
    pub fn blocks_held(&self) -> usize {
        self.blocks.len()
    }
}

/// The root as read and trusted.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct RootSeen<'a> {
    pub root: Root<'a>,
    pub etag: String<Alloc<'a>>,
    pub digest: ContentId,
    pub signer: PublicKey,
    pub bytes_len: u64,
}

/// What a find answered.
#[derive(Debug)]
pub struct Answer<'a> {
    /// None: the namespace has no root for this toolchain yet.
    pub root: Option<RootSeen<'a>>,
    /// The entries of the keys found, in key order, from the newest run holding each.
    found: cap::Vec<Entry>,
    alloc: Alloc<'a>,
}

impl Drop for Answer<'_> {
    fn drop(&mut self) {
        blaze_own::replace_linear(&mut self.found, cap::Vec::new()).drop_with(self.alloc);
    }
}

impl<'a> Answer<'a> {
    pub fn found(&self) -> &[Entry] {
        self.found.as_slice()
    }

    /// No root, nothing found.
    pub fn none(alloc: Alloc<'a>) -> Answer<'a> {
        Answer { root: None, found: cap::Vec::new(), alloc }
    }
}

#[derive(Debug)]
enum Asking {
    Root,
    Keys(u64),
    Head(ShardRef),
    Blocks { shard: ShardRef, first: usize, n: usize },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Phase {
    Start,
    Root,
    Keys,
    Heads,
    Blocks,
}

/// The find machine: its own walk only (see the module's doc).
pub struct Find<'a> {
    alloc: Alloc<'a>,
    namespace: Namespace,
    toolchain: Toolchain,
    root_name: ObjectName,
    root_object: ObjectName,
    keys: cap::Vec<[u8; 32]>,
    pending: Pending<'a, Asking>,
    phase: Phase,
    seen: Option<RootSeen<'a>>,
    /// Shard digest to the generation of the run naming it (for its object's name).
    generation_of: BTreeMap<ContentId, (u64, [u8; 32], u32), Alloc<'a>>,
}

impl Drop for Find<'_> {
    fn drop(&mut self) {
        blaze_own::replace_linear(&mut self.keys, cap::Vec::new()).drop_with(self.alloc);
    }
}

impl<'a> Find<'a> {
    /// A find of `keys` in `namespace`'s root `root_name` for `toolchain` (the [`Trusted`] it is
    /// stepped with reads that toolchain), in `alloc`.
    pub fn new(namespace: Namespace, root_name: &str, keys: &[[u8; 32]], toolchain: Toolchain, alloc: Alloc<'a>) -> Result<Find<'a>, Failure<'a>> {
        let root_object = name::root(namespace, &toolchain, root_name).map_err(|it| Refusal::new(root_name, None, Why::Name(it)))?;
        let mut keys = with alloc = alloc { cap::Vec::try_from_slice(keys)? };
        keys.sort_unstable();
        keys.dedup();
        Ok(Find {
            alloc,
            namespace,
            toolchain,
            root_name: ObjectName::cut(root_name),
            root_object,
            keys,
            pending: Pending::new(alloc),
            phase: Phase::Start,
            seen: None,
            generation_of: BTreeMap::new_in(alloc),
        })
    }

    pub fn root_name(&self) -> &str {
        self.root_name.as_str()
    }

    fn shard_object(&self, digest: &ContentId) -> Result<(ObjectName, u64), Failure<'a>> {
        let (generation, _, _) = self.generation_of.get(digest).copied()
            .ok_or_else(|| Refusal::new(&self.root_object, None, Why::Malformed("shard not named by root")))?;
        let object = name::shard(self.namespace, &self.toolchain, generation, digest)
            .map_err(|why| Refusal::new(&self.root_object, None, Why::Name(why)))?;
        Ok((object, generation))
    }

    fn on(&mut self, asking: Asking, reply: Reply<'a>, trusted: &mut Trusted<'a>, cache: &mut Cache<'a>, ledger: &Ledger<'_>) -> Result<(), Failure<'a>> {
        let alloc = self.alloc;
        match asking {
            Asking::Root => match reply {
                Reply::Missing => Ok(()),
                Reply::Got { bytes, etag } => {
                    let bytes_len = crate::wide(bytes.len());
                    if bytes_len > shard::ROOT_MOST {
                        return Err(Refusal::new(&self.root_object, None, Why::TooLarge { len: bytes_len, most: shard::ROOT_MOST }).into());
                    }
                    let digest = shard::root_digest(&bytes);
                    let seen = match cache.roots.get(&self.namespace.0) {
                        // The root this client checked last: taken as checked.
                        Some(known) if known.digest == digest => RootSeen { etag, ..known.clone() },
                        Some(_) | None => {
                            let (root, signer) = Root::decode(&self.root_object, &bytes, self.namespace, alloc, ledger)?;
                            RootSeen { root, etag, digest, signer, bytes_len }
                        }
                    };
                    self.seen = Some(seen);
                    Ok(())
                }
                other => Err(failed(self.root_object, other)),
            },
            Asking::Keys(serial) => {
                let object = name::keys(self.namespace, serial).map_err(|why| Refusal::new(&self.root_object, None, Why::Name(why)))?;
                match reply {
                    Reply::Got { bytes, .. } => {
                        trusted.take_named_list(&object, self.namespace, serial, &bytes, ledger)?;
                        Ok(())
                    }
                    other => Err(failed(object, other)),
                }
            }
            Asking::Head(shard) => {
                let (object, expected) = self.shard_object(&shard.digest)?;
                match reply {
                    Reply::Got { bytes, .. } => {
                        let (head, generation) = Head::decode_for(&object, &bytes, &shard, self.namespace, Some(expected), alloc, ledger)?;
                        cache.keep_head(shard.digest, self.namespace, generation, head)?;
                        Ok(())
                    }
                    other => Err(failed(object, other)),
                }
            }
            Asking::Blocks { shard, first, n } => {
                let (object, expected) = self.shard_object(&shard.digest)?;
                let bytes = match reply {
                    Reply::Got { bytes, .. } => bytes,
                    other => return Err(failed(object, other)),
                };
                let mut at = 0usize;
                for i in first..first + n {
                    let head = cache.head(&shard, self.namespace, Some(expected)).ok_or(Failure::Misused(Misuse::BlocksWithoutHead { object }))?;
                    let len = head.block_entries(i) * shard::ENTRY;
                    let Some(block) = bytes.get(at..at + len) else {
                        return Err(Refusal::new(&object, None, Why::Length { len: crate::wide(bytes.len()), wanted: crate::wide(at + len) }).into());
                    };
                    let entries = shard::decode_block(&object, head, i, block, cache.block_alloc(), ledger)?;
                    cache.keep_block(shard.digest, i, entries)?;
                    at += len;
                }
                if at != bytes.len() {
                    return Err(Refusal::new(&object, None, Why::Length { len: crate::wide(bytes.len()), wanted: crate::wide(at) }).into());
                }
                Ok(())
            }
        }
    }

    /// The keys still to look up: those not cached absent under this root.
    fn open_keys<'s>(&'s self, seen: &RootSeen<'_>, cache: &'s Cache<'a>) -> impl Iterator<Item = [u8; 32]> + 's {
        let absent = cache.absent.get(&self.namespace.0).filter(|(digest, _)| *digest == seen.digest);
        self.keys.iter().copied().filter(move |key| !absent.is_some_and(|(_, keys)| keys.contains(key)))
    }

    fn authorize_root(&self, seen: &RootSeen<'_>, trusted: &Trusted<'_>) -> Result<(), Failure<'a>> {
        let list = trusted.list(self.namespace).ok_or(Failure::Misused(Misuse::NoKeyList))?;
        let required = seen.root.keys_serial.max(trusted.seen(self.namespace));
        if list.serial < required {
            return Err(Refusal::new(&self.root_object, None, Why::StaleKeyList { serial: list.serial, seen: required }).into());
        }
        list.allows(&self.root_object, &seen.signer, Roles::ROOT, seen.root.issued)?;
        Ok(())
    }

    /// Moves on once nothing is pending: the next phase's asks, or the answer.
    fn advance(&mut self, now: u64, out: &mut Asks<'a>, trusted: &Trusted<'a>, cache: &mut Cache<'a>) -> Result<Option<Answer<'a>>, Failure<'a>> {
        let alloc = self.alloc;
        loop {
            match self.phase {
                Phase::Start => {
                    // Bounded between finds, never during one: evict only LRU excess so warm
                    // shards stay hot.
                    cache.trim_blocks();
                    self.pending.ask(out, now, Op::Get { name: self.root_object, range: None, most: shard::ROOT_MOST }, Asking::Root)?;
                    self.phase = Phase::Root;
                    return Ok(None);
                }
                Phase::Root => {
                    let Some(seen) = &self.seen else { return Ok(Some(Answer::none(alloc))) };
                    let serial = seen.root.keys_serial.max(trusted.seen(self.namespace));
                    self.phase = Phase::Keys;
                    // A key list is checked once a process: the one held is used while it is the
                    // one the root names or a newer one (which decides revocations).
                    if trusted.list(self.namespace).map_or(true, |it| it.serial < serial) {
                        let name = name::keys(self.namespace, serial).map_err(|why| Refusal::new(&self.root_object, None, Why::Name(why)))?;
                        self.pending.ask(out, now, Op::Get { name, range: None, most: crate::trust::KEY_LIST_MOST }, Asking::Keys(serial))?;
                        return Ok(None);
                    }
                }
                Phase::Keys => {
                    let seen = self.seen.as_ref().ok_or(Failure::Misused(Misuse::RootAnswerStalled))?;
                    self.authorize_root(seen, trusted)?;
                    for run in &seen.root.runs {
                        if run.generation > seen.root.generation {
                            return Err(Refusal::new(&self.root_object, None, Why::Malformed("run newer than its root")).into());
                        }
                        for shard in run.shards() {
                            let identity = (run.generation, shard.first, shard.count);
                            if let Some(previous) = self.generation_of.try_insert(shard.digest, identity).map_err(|error| error.why)? {
                                if previous != identity {
                                    return Err(Refusal::new(&self.root_object, None, Why::Malformed("inconsistent references to one shard")).into());
                                }
                            }
                        }
                    }
                    cache.roots.try_insert(self.namespace.0, seen.clone()).map_err(|error| error.why)?;
                    self.phase = Phase::Heads;
                    let mut wanted: BTreeMap<ContentId, ShardRef, Alloc<'a>> = BTreeMap::new_in(alloc);
                    for key in self.open_keys(seen, cache) {
                        for run in &seen.root.runs {
                            if let Some(i) = run.shard_of(&key) {
                                let &shard = run.shards().get(i).ok_or_else(|| {
                                    Refusal::new(&self.root_object, None, Why::Malformed("shard index outside run"))
                                })?;
                                if !cache.heads.contains_key(&shard.digest) {
                                    wanted.try_insert(shard.digest, shard).map_err(|error| error.why)?;
                                }
                            }
                        }
                    }
                    for (_, shard) in wanted {
                        let (name, _) = self.shard_object(&shard.digest)?;
                        let most = crate::wide(shard::head_len(shard.count));
                        self.pending.ask(out, now, Op::Get { name, range: Some((0, most)), most }, Asking::Head(shard))?;
                    }
                    if !self.pending.is_empty() {
                        return Ok(None);
                    }
                }
                Phase::Heads => {
                    let seen = self.seen.as_ref().ok_or(Failure::Misused(Misuse::RootAnswerStalled))?;
                    self.phase = Phase::Blocks;
                    let mut wanted: BTreeMap<ContentId, (ShardRef, BTreeSet<usize, Alloc<'a>>), Alloc<'a>> = BTreeMap::new_in(alloc);
                    for key in self.open_keys(seen, cache) {
                        for run in &seen.root.runs {
                            let Some(i) = run.shard_of(&key) else { continue };
                            let &shard = run.shards().get(i).ok_or_else(|| {
                                Refusal::new(&self.root_object, None, Why::Malformed("shard index outside run"))
                            })?;
                            let head = cache.head(&shard, self.namespace, Some(run.generation)).ok_or_else(|| {
                                Refusal::new(&self.root_object, None, Why::Malformed("cached shard disagrees with the root"))
                            })?;
                            let Some(b) = head.block_of(&key) else { continue };
                            if !cache.blocks.contains_key(&(shard.digest, b)) {
                                wanted.try_get_or_insert_with(&shard.digest, |digest| (*digest, (shard, BTreeSet::new_in(alloc))))
                                    .map_err(|error| error.why)?.1.try_insert(b).map_err(|error| error.why)?;
                            }
                        }
                    }
                    let mut asks = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(alloc));
                    for (digest, (shard, blocks)) in wanted {
                        let head = &cache.heads.get(&digest)
                            .ok_or_else(|| Refusal::new(&self.root_object, None, Why::Malformed("missing cached shard head")))?.2;
                        let mut blocks = blocks.into_iter().peekable();
                        while let Some(first) = blocks.next() {
                            let mut last = first;
                            while let Some(next) = blocks.next_if(|&index| last.checked_add(1) == Some(index)) {
                                last = next;
                            }
                            let (at, _) = head.block_range(first);
                            let (last_at, last_len) = head.block_range(last);
                            let len = last_at + last_len - at;
                            with alloc = alloc {
                                asks.try_push((shard, first, last - first + 1, at, len)).map_err(|err| err.why)?;
                            }
                        }
                    }
                    for &(shard, first, n, at, len) in asks.as_slice() {
                        let (name, _) = self.shard_object(&shard.digest)?;
                        self.pending.ask(out, now, Op::Get { name, range: Some((at, len)), most: len }, Asking::Blocks { shard, first, n })?;
                    }
                    if !self.pending.is_empty() {
                        return Ok(None);
                    }
                }
                Phase::Blocks => {
                    // The caller can replace authority between steps, even during block reads.
                    let seen = self.seen.as_ref().ok_or(Failure::Misused(Misuse::RootAnswerStalled))?;
                    self.authorize_root(seen, trusted)?;
                    return self.answer(seen, cache).map(Some);
                }
            }
        }
    }

    fn answer(&self, seen: &RootSeen<'a>, cache: &mut Cache<'a>) -> Result<Answer<'a>, Failure<'a>> {
        let alloc = self.alloc;
        // Detach from the negative cache before updating block recency.
        let mut open = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(alloc));
        with alloc = alloc {
            open.try_extend_from_iter(self.open_keys(seen, cache))?;
        }
        let mut found = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(alloc));
        let mut absent = LinearGuard::new(cap::Vec::new(), |v| v.drop_with(alloc));
        for &key in open.as_slice() {
            let mut hit = None;
            for run in &seen.root.runs {
                let Some(i) = run.shard_of(&key) else { continue };
                let &shard = run.shards().get(i).ok_or_else(|| {
                    Refusal::new(&self.root_object, None, Why::Malformed("shard index outside run"))
                })?;
                let Some(head) = cache.head(&shard, self.namespace, Some(run.generation)) else {
                    let (object, _) = self.shard_object(&shard.digest)?;
                    return Err(Failure::Misused(Misuse::BlocksWithoutHead { object }));
                };
                let Some(b) = head.block_of(&key) else { continue };
                let entries = cache.blocks.get(&(shard.digest, b)).ok_or_else(|| {
                    Refusal::new(&self.root_object, None, Why::Malformed("missing shard block during lookup"))
                })?;
                if let Some(limit) = run.covers(i).1 {
                    if entries.last().is_some_and(|entry| entry.key >= limit) || head.blocks().last().is_some_and(|block| block.0 >= limit) {
                        return Err(Refusal::new(&self.root_object, None, Why::Malformed("overlapping shards in a run")).into());
                    }
                }
                if let Ok(at) = entries.binary_search_by(|it| it.key.cmp(&key)) {
                    hit = Some(*entries.get(at).ok_or_else(|| {
                        Refusal::new(&self.root_object, None, Why::Malformed("entry index outside shard block"))
                    })?);
                }
                cache.touch_block((shard.digest, b))?;
                if hit.is_some() {
                    break;
                }
            }
            match hit {
                Some(entry) => {
                    with alloc = alloc { found.try_push(entry).map_err(|err| err.why)?; }
                }
                None => {
                    with alloc = alloc {
                        absent.try_push(key).map_err(|err| err.why)?;
                    }
                }
            }
        }
        let cached = cache.absent.try_get_or_insert_with(&self.namespace.0, |key| (*key, (seen.digest, BTreeSet::new_in(alloc))))
            .map_err(|error| error.why)?;
        if cached.0 != seen.digest {
            *cached = (seen.digest, BTreeSet::new_in(alloc));
        }
        for &key in absent.iter() {
            cached.1.try_insert(key).map_err(|error| error.why)?;
        }
        Ok(Answer { root: Some(seen.clone()), found: LinearGuard::dismiss(found), alloc })
    }

    /// One step, over the caller's key lists, cache and ledger: the machine's step with what it
    /// reads handed in, so a machine that holds those (a push) can step a find it holds.
    pub fn step_with(&mut self, now_ms: u64, replies: Replies<'a>, trusted: &mut Trusted<'a>, cache: &mut Cache<'a>, ledger: &Ledger<'_>) -> Step<'a, Answer<'a>> {
        if let Some(cause) = replies.failure() {
            return Step::Done(Err(Failure::Allocation(cause)));
        }
        if trusted.toolchain != self.toolchain {
            return Step::Done(Err(Refusal::new(&self.root_object, None, Why::Toolchain).into()));
        }
        for (ticket, reply) in replies {
            let asking = match self.pending.take(ticket) {
                Ok(it) => it,
                Err(failure) => return Step::Done(Err(failure)),
            };
            if let Err(failure) = self.on(asking, reply, trusted, cache, ledger) {
                return Step::Done(Err(failure));
            }
        }
        let mut out = Asks::new(self.alloc);
        if !self.pending.is_empty() {
            return Step::ask(out);
        }
        match self.advance(now_ms, &mut out, trusted, cache) {
            Ok(Some(answer)) => Step::Done(Ok(answer)),
            Ok(None) => Step::ask(out),
            Err(failure) => Step::Done(Err(failure)),
        }
    }
}

/// A [`Find`] bound to the key lists, cache and ledger it reads: the [`Machine`] a driver runs.
pub struct Finding<'s, 'a> {
    pub find: Find<'a>,
    pub trusted: &'s mut Trusted<'a>,
    pub cache: &'s mut Cache<'a>,
    pub ledger: &'s Ledger<'a>,
}

impl<'a> Machine<'a> for Finding<'_, 'a> {
    type Out = Answer<'a>;
    type Item = ();

    fn step(&mut self, now_ms: u64, replies: Replies<'a>) -> Step<'a, Answer<'a>> {
        self.find.step_with(now_ms, replies, self.trusted, self.cache, self.ledger)
    }
}

#[cfg(test)]
#[test]
fn persisted_serial_governs_lookup_and_missing_authority_blocks_negative_cache() {
    let alloc = blaze_own::testing::heap().alloc();
    let ns = Namespace::PUBLIC;
    let mut trusted = Trusted::new(Toolchain::new("nightly").expect("toolchain"), alloc);
    let mut cache = Cache::new(alloc);
    let ledger = Ledger::new(alloc);
    let mut find = Find::new(ns, "main", &[[1; 32]], trusted.toolchain.clone(), alloc).expect("find");
    find.seen = Some(RootSeen {
        root: Root { namespace: ns, generation: 1, keys_serial: 1, issued: 0, previous: ContentId([0; 32]), runs: crate::wire::Bounded::empty(alloc) },
        etag: String::new_in(alloc),
        digest: ContentId([1; 32]),
        signer: PublicKey([2; 32]),
        bytes_len: 176,
    });
    trusted.saw(ns, 2).expect("remember serial");
    find.phase = Phase::Root;
    let Step::Ask(asks) = find.step_with(0, Replies::new(alloc), &mut trusted, &mut cache, &ledger) else { panic!("expected key list request") };
    assert_eq!(asks.iter().next().expect("key ask").op.name(), &name::keys(ns, 2).expect("key list"));
    assert!(matches!(find.pending.take(asks.iter().next().expect("key ask").ticket), Ok(Asking::Keys(2))));

    // Resume at the final boundary with no current list, as after an anchor change.
    find.phase = Phase::Blocks;
    let result = find.step_with(1, Replies::new(alloc), &mut trusted, &mut cache, &ledger);
    assert!(matches!(result, Step::Done(Err(Failure::Misused(Misuse::NoKeyList)))));
    assert!(cache.absent.is_empty());
}
