//! Invocation-owned inputs shared by sequential target requests on the same runtime.

use core::cell::RefCell;
use core::fmt;
use core::sync::atomic::{AtomicUsize, Ordering};
use std::collections::HashMap;
use std::sync::{Arc, Mutex};

use blaze_ids::ContentId;
use blaze_own::{Alloc, Heap};
use blaze_scope::resolve::SharedOutline;
use blaze_zir::file_items::Outline;
use bstd::Cx;
use bstd::clock::Clock;
use bstd::fs::{Dir, FsError, FsKind, FsOp, ReadWrite};
use bstd::mem::Bytes;
use bstd::out::Out;
use bstd::path::Path;

use crate::{CliError, phases::Phases, source_io::WorkspaceSourceLoader};
use crate::sweep::{FromMeta, Stamp, Stamps};

#[derive(Clone, Copy, Debug)]
pub(crate) struct MultiTargetStats {
    pub(crate) multi_target_count: usize,
    pub(crate) multi_target_source_reads: usize,
    pub(crate) multi_target_shared_zir_hits: usize,
}

impl fmt::Display for MultiTargetStats {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "multi_target_count={} multi_target_shared_zir_hits={} multi_target_source_reads={}",
            self.multi_target_count, self.multi_target_shared_zir_hits, self.multi_target_source_reads)
    }
}

pub(crate) struct Session {
    pub(crate) store: Option<crate::store::Opened>,
    inputs: Arc<Inputs>,
}

impl Session {
    pub(crate) fn new(count: usize, heap: &'static Heap, clock: &Clock) -> Self {
        Self {
            store: None,
            inputs: Arc::new(Inputs {
                count,
                heap,
                clock: clock.clone(),
                index: AtomicUsize::new(0),
                reads: AtomicUsize::new(0),
                hits: AtomicUsize::new(0),
                sources: Mutex::new(Sources::default()),
                outlines: Mutex::new(HashMap::new()),
            }),
        }
    }

    pub(crate) fn enter_target(&self, index: usize) -> Binding {
        self.inputs.index.store(index, Ordering::Relaxed);
        Binding::enter(Some(Arc::clone(&self.inputs)))
    }

    pub(crate) fn finish(self, cx: &Cx, phases: &mut Phases, err: &Out) -> Result<(), CliError> {
        phases.multi_target = Some(self.inputs.stats());
        if let Some(opened) = self.store {
            crate::store::after_answer_printed(cx, opened.lent, &opened.home, false, phases.clock(), err)?;
        }
        Ok(())
    }
}

#[derive(Default)]
struct Sources {
    loader: Option<WorkspaceSourceLoader>,
    files: HashMap<String, (Stamp, Vec<u8>)>,
}

struct Parsed {
    outline: SharedOutline<'static>,
    first_target: usize,
    last_target: usize,
}

type OutlineSlot = Arc<Mutex<Option<Parsed>>>;

pub(crate) struct Inputs {
    count: usize,
    heap: &'static Heap,
    clock: Clock,
    index: AtomicUsize,
    reads: AtomicUsize,
    hits: AtomicUsize,
    sources: Mutex<Sources>,
    outlines: Mutex<HashMap<(ContentId, u8), OutlineSlot>>,
}

impl Inputs {
    fn stats(&self) -> MultiTargetStats {
        MultiTargetStats {
            multi_target_count: self.count,
            multi_target_source_reads: self.reads.load(Ordering::Relaxed),
            multi_target_shared_zir_hits: self.hits.load(Ordering::Relaxed),
        }
    }

    /// Validate the filesystem stamp on every lookup. Generated files may change between
    /// requests, even when a build script produces them at the same path.
    pub(crate) fn read_source(
        &self, cx: &Cx, root: &Dir<ReadWrite>, path: &Path, into: &mut Bytes<'_>,
    ) -> Result<usize, FsError> {
        let error = |kind| FsError { op: FsOp::Read, path: root.name().clone(), kind };
        let stamps = FromMeta::now(&self.clock);
        let source = root.stat(cx, path)?.ok_or_else(|| error(FsKind::NotFound))?;
        if source.dir {
            return Err(error(FsKind::IsADirectory));
        }
        let mut guard = self.sources.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        let Sources { loader, files } = &mut *guard;
        let loader = loader.get_or_insert_with(|| WorkspaceSourceLoader::open(cx, root));
        if loader.root_name() != root.name() {
            let n = root.read_all(cx, path, into)?;
            self.reads.fetch_add(1, Ordering::Relaxed);
            return Ok(n);
        }
        let stamp = stamps.stamp(path.as_str(), &source).filter(|stamp| {
            cx.is_simulated() || stamp.settled(stamps.swept_at_ns(), stamps.granularity_ns())
        });
        if let Some((_, bytes)) = files.get(path.as_str()).filter(|(cached, _)| Some(*cached) == stamp) {
            into.try_extend(bytes).map_err(|why| error(FsKind::Stopped(why)))?;
            return Ok(bytes.len());
        }
        let start = into.as_slice().len();
        let n = loader.read_source_bytes(cx, path, source.len, into)?;
        let read = bstd::int::Cast::<usize, u64>::widen(n);
        if read != source.len || root.stat(cx, path)? != Some(source) {
            return Err(error(FsKind::Moved { stated: source.len, read }));
        }
        if let Some(stamp) = stamp {
            let loaded = into.as_slice().get(start..).ok_or_else(|| error(FsKind::Moved { stated: source.len, read }))?;
            files.insert(path.as_str().to_owned(), (stamp, loaded.to_vec()));
        }
        self.reads.fetch_add(1, Ordering::Relaxed);
        Ok(n)
    }

    fn outline<'a>(&self, text: &str, edition: crate::work::FileEdition, alloc: Alloc<'a>) -> Outline<'a> {
        let key = (ContentId::of(crate::sweep::FILE_DOMAIN, text.as_bytes()), edition.byte());
        let slot = Arc::clone(
            self.outlines
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .entry(key)
                .or_default(),
        );
        let mut slot = slot.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        let index = self.index.load(Ordering::Relaxed);
        let parsed = slot.get_or_insert_with(|| Parsed {
            outline: SharedOutline::parse_with_extensions(text, edition.syntax, edition.extensions(text), self.heap.shared()),
            first_target: index,
            last_target: index,
        });
        if parsed.first_target != index && parsed.last_target != index {
            self.hits.fetch_add(1, Ordering::Relaxed);
            parsed.last_target = index;
        }
        parsed.outline.copy_into(alloc)
    }
}

std::thread_local! {
    static ACTIVE: RefCell<Option<Arc<Inputs>>> = const { RefCell::new(None) };
}

/// Bind inputs on the command thread and explicitly pass the binding to scoped workers.
pub(crate) struct Binding(Option<Arc<Inputs>>);

impl Binding {
    pub(crate) fn enter(inputs: Option<Arc<Inputs>>) -> Self {
        Self(ACTIVE.with(|active| active.replace(inputs)))
    }
}

impl Drop for Binding {
    fn drop(&mut self) {
        ACTIVE.with(|active| { active.replace(self.0.take()); });
    }
}

pub(crate) fn active() -> Option<Arc<Inputs>> {
    ACTIVE.with(|active| active.borrow().clone())
}

pub(crate) fn active_stats() -> Option<MultiTargetStats> {
    active().map(|inputs| inputs.stats())
}

pub(crate) fn outline<'a>(text: &str, edition: crate::work::FileEdition, alloc: Alloc<'a>) -> Outline<'a> {
    match active() {
        Some(inputs) => inputs.outline(text, edition, alloc),
        None => blaze_zir::file_items::outline_with_extensions(text, edition.syntax, blaze_zir::Bodies::Skipped, edition.extensions(text), alloc),
    }
}
