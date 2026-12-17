//! Simulated front, worker completions and loop state shared by the tiered driver tests.
use blaze_ladder::body_ids::{BodyId, Make, Read, RowKind};
use blaze_ladder::run::RunError as LadderRunError;
use blaze_ladder::run::special::{EntryLine, SpecialMade, StartHead};
use blaze_mem::ArenaLocal;
use bstd::procs::Scripted;

use super::{
    Alloc, BodyIds, Bounds, Builder, ByHash, CapVec, CasKey, Chosen, CodeStore, CodeSymbol, CompileDone,
    CompileMade, CompileResult, ContentId, Covariant, Deadline, Driver, Duration, EntryError, EntryForm,
    ExportLtoMachine, Form, Frame, Front, ItemKey, JitWorkerId, Lazy, LoopError, ParentError, Publication,
    SharedAlloc, TierUpDispatch, TierUpFront, TierUpOutcome, TierUpWorkerId, TieredPool, Vec, WireOut, WireSymbol,
    run_parent, tiered_jit_error, wire_out,
};
use crate::code_pool::compile_blzlir_to_opt_in;
use crate::run_ids::{Checked, NotRunnable, Runnable};
use crate::run_parent::{Gate, Start};

pub(super) fn name_of(item: u128) -> [u8; 20] {
    let mut name = [0; 20];
    name[..16].copy_from_slice(&item.to_le_bytes());
    name
}

pub(super) fn sym_of(item: u128) -> [u8; 32] {
    blaze_ladder::symbols::fn_symbol_of_name(&name_of(item)).0
}

pub(super) fn make_entry(item: u128, alloc: SharedAlloc<'static>) -> Vec<u8, SharedAlloc<'static>> {
    let mut entry = Vec::new_in(alloc);
    entry.extend_from_slice(&item.to_le_bytes());
    entry
}

pub(super) struct EmptyForm;
impl Form for EmptyForm {
    fn declared(&self, _: &[u8], _: &mut blaze_ladder::body_ids::DeclaredList<'_>) -> Result<(), EntryError> {
        Ok(())
    }
}

pub(super) struct SimStart {
    symbol: [u8; 32],
    roots: Covariant<'static, CapVec<(ItemKey, [u8; 20])>>,
}

impl Start for SimStart {
    fn head(&self) -> StartHead {
        StartHead {
            line: EntryLine { form: EntryForm::Unit, symbol: CodeSymbol(self.symbol) },
            personality: None,
        }
    }
    fn root_count(&self) -> usize { self.roots.len() }
    fn root_row(&self, i: usize) -> (ItemKey, &[u8]) {
        let (item, name) = &self.roots[i];
        (*item, name)
    }
    fn maker_entry(&self) -> Option<ItemKey> { self.roots.first().map(|root| root.0) }
    fn special(&self, _: &CodeSymbol, _: &Builder, _: &mut dyn CodeStore, _: Alloc<'_>) -> Result<Option<SpecialMade>, ParentError> {
        Ok(None)
    }
}

#[derive(Clone, Copy)]
pub(super) struct SimIds {
    read: Option<Read>,
    key: fn(ItemKey) -> Option<ContentId>,
}

impl BodyIds for SimIds {
    fn body_check(&self, item: ItemKey) -> Option<BodyId<'_>> {
        Some(BodyId { key: (self.key)(item)?, reads: self.read.as_slice() })
    }
    fn today(&self, fact: &[u8; 32]) -> Option<[u8; 32]> {
        self.read.filter(|read| read.fact == *fact).map(|read| read.digest)
    }
    fn crate_fact(&self, _: ItemKey) -> Option<Read> { self.read }
}

impl Gate for SimIds {
    fn runnable(&self, item: ItemKey) -> Result<Runnable, NotRunnable> {
        Checked::Clean.runs(item)
    }
}

pub(super) struct NoSerialMaker;
impl Make for NoSerialMaker {
    type Error = LadderRunError;
    type Grant = crate::code_pool::PoolGrant<Runnable>;
    fn make(&mut self, _: &Self::Grant, _: ItemKey, _: &[u8], _: &mut blaze_ladder::body_ids::EntryBuffer<'_>) -> Result<(), LadderRunError> {
        panic!("unexpected main-thread compilation")
    }
    fn make_static(&mut self, _: &Self::Grant, _: ItemKey, _: &mut blaze_ladder::body_ids::EntryBuffer<'_>) -> Result<(), LadderRunError> {
        panic!("unexpected main-thread static compilation")
    }
    fn make_thread_local(&mut self, _: &Self::Grant, _: ItemKey, _: &mut blaze_ladder::body_ids::EntryBuffer<'_>) -> Result<(), LadderRunError> {
        panic!("unexpected main-thread TLS compilation")
    }
}

pub(super) struct SimFront {
    symbol: [u8; 32],
    roots: &'static [u128],
    ids: SimIds,
    form: &'static dyn Form,
    pub(super) statics: fn(&[u8], &mut Covariant<'_, CapVec<WireSymbol>>) -> Result<(), EntryError>,
    pub(super) text_bytes: fn(ItemKey) -> Option<usize>,
}

impl SimFront {
    pub(super) fn empty(symbol: [u8; 32], form: &'static dyn Form) -> Self {
        Self {
            symbol, roots: &[], form,
            ids: SimIds { read: None, key: |_| None },
            statics: |_, _| Ok(()),
            text_bytes: |_| None,
        }
    }

    pub(super) fn new(roots: &'static [u128], form: &'static dyn Form, fact: [u8; 32], digest: [u8; 32]) -> Self {
        Self {
            roots,
            ids: SimIds {
                read: Some(Read { fact, digest }),
                key: |item| Some(ContentId::of("tiered driver simulated body", &item.0.to_le_bytes())),
            },
            ..Self::empty(sym_of(roots[0]), form)
        }
    }

    pub(super) fn with_key(mut self, key: fn(ItemKey) -> Option<ContentId>) -> Self {
        self.ids.key = key;
        self
    }
}

impl Publication for SimFront {
    fn for_publication(&mut self, _: [u8; 32], _: &[u8], _: bool, _: &mut Covariant<'_, CapVec<u8>>) -> Result<bool, ParentError> {
        Ok(false)
    }
}

impl Front for SimFront {
    type Start = SimStart;
    type Ids = SimIds;
    type Maker = NoSerialMaker;
    fn start(&mut self) -> Result<SimStart, ParentError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut roots = Covariant::new(CapVec::new(), alloc);
        for &item in self.roots {
            with alloc = alloc { roots.push((ItemKey(item), name_of(item))); }
        }
        Ok(SimStart { symbol: self.symbol, roots })
    }
    fn ids(&mut self) -> Result<SimIds, ParentError> { Ok(self.ids) }
    fn maker(&mut self, _: &SimStart, _: &SimIds) -> Result<NoSerialMaker, ParentError> { Ok(NoSerialMaker) }
    fn form(&self) -> &dyn Form { self.form }
    fn record_of<'e>(&self, entry: &'e [u8]) -> Result<&'e [u8], EntryError> { Ok(entry) }
    fn statics_named(&self, entry: &[u8], out: &mut Covariant<'_, CapVec<WireSymbol>>) -> Result<(), EntryError> {
        (self.statics)(entry, out)
    }
    fn each_vtable(&self, _: [u8; 32], _: &[u8], _: &mut dyn FnMut(WireSymbol, &[u8]) -> Result<(), ParentError>) -> Result<(), ParentError> {
        Ok(())
    }
    fn item_text_bytes(&mut self, item: ItemKey) -> Option<usize> { (self.text_bytes)(item) }
}

pub(super) struct SimIo<'a> {
    pub(super) signals: Scripted<'static>,
    pub(super) inbox: Vec<u8, Alloc<'a>>,
    pub(super) out: WireOut<Alloc<'a>>,
    pub(super) startup: Covariant<'a, CapVec<(run_parent::PooledJob, u64)>>,
    pub(super) opt: Covariant<'a, CapVec<(CasKey, CasKey)>>,
    pub(super) lir: Covariant<'a, CapVec<CasKey>>,
    pub(super) bounds: Bounds,
}

impl<'a> SimIo<'a> {
    pub(super) fn new(alloc: Alloc<'a>) -> Self {
        Self {
            signals: Scripted::new(&[]),
            inbox: Vec::new_in(alloc),
            out: wire_out(alloc),
            startup: Covariant::new(CapVec::new(), alloc),
            opt: Covariant::new(CapVec::new(), alloc),
            lir: Covariant::new(CapVec::new(), alloc),
            bounds: Bounds {
                tick: Duration::from_millis(20),
                write: run_parent::WRITE_BOUND,
                until: Deadline::at(Duration::from_secs(30)),
                grace: Duration::from_secs(2),
            },
        }
    }
}

pub(super) fn finish_tier_up<'t>(
    queue: &mut Covariant<'_, CapVec<(TierUpWorkerId, TierUpDispatch<'t>)>>,
    machine: ExportLtoMachine,
    arena: &ArenaLocal<'t>,
    lower: impl FnOnce([u8; 32]) -> Option<&'t [u8]>,
) -> Option<TierUpOutcome<'t>> {
    if queue.is_empty() {
        return None;
    }
    let (worker, dispatch) = queue.remove_swap(0);
    let (slot, symbol, base_key, lir) = match dispatch {
        TierUpDispatch::FromCachedLir { slot, symbol, base_key, blzlir_bytes } => (slot, symbol, base_key, Some(blzlir_bytes)),
        TierUpDispatch::LowerAndOptimize { slot, job } => (slot, job.symbol, job.base_key, lower(job.symbol)),
    };
    let compiled = lir.and_then(|bytes| {
        let mut frame = Frame::new(bstd::mem::Tag::Other).expect("worker frame");
        compile_blzlir_to_opt_in(bytes, machine, &mut frame, arena)
    });
    Some(TierUpOutcome { worker, slot, symbol, base_key, compiled, built_lir: None, inlined_callees: &[], cancelled: false })
}

#[derive(Clone, Copy)]
pub(super) enum SimWork {
    Demand(u128),
    Speculative(u128),
}

pub(super) struct SimPool<'a, 't> {
    seed: u64,
    work: SimWork,
    shared: SharedAlloc<'static>,
    machine: ExportLtoMachine,
    tier_local: ArenaLocal<'t>,
    leaf_blzlir: &'t [u8],
    in_flight_compiles: Covariant<'a, CapVec<(JitWorkerId, run_parent::PooledJob, u8)>>,
    in_flight_tier_ups: Covariant<'a, CapVec<(TierUpWorkerId, TierUpDispatch<'t>)>>,
    pub(super) compile_counts: ByHash<[u8; 32], usize, Alloc<'a>>,
    pub(super) tier_up_dispatches: usize,
    pub(super) max_concurrent_compiles: usize,
    pub(super) fail_dispatch_symbol: Option<[u8; 32]>,
}

impl<'r, 'a, 'm, 't, StoreD: Driver> TieredPool<'r, 'a, 'm, 't, SimFront, StoreD> for SimPool<'a, 't> {
    fn serve_procs(&mut self) -> Result<(), LoopError> {
        Ok(())
    }

    fn dispatch_compile(
        &mut self,
        worker: JitWorkerId,
        job: run_parent::PooledJob,
        _lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, SimFront, StoreD>, Chosen<'r, 'a>>,
    ) -> Result<(), LoopError> {
        if self.fail_dispatch_symbol == Some(job.symbol) {
            return Err(tiered_jit_error(
                job.symbol,
                "sim: Tier-0 compile inbox closed while handing symbol",
                self.shared,
            ));
        }
        let count = self.compile_counts.entry(job.symbol).or_insert(0);
        *count += 1;
        // Seeded per-symbol delay so worker 1 can finish before worker 0 across seeds.
        let delay = (self.seed ^ u64::from(job.symbol[0]) ^ u64::from(worker.0)) % 3 + 1;
        let delay = u8::try_from(delay).expect("simulated delay is one to three ticks");
        with alloc = self.in_flight_compiles.get().1 { self.in_flight_compiles.push((worker, job, delay)); }
        if self.in_flight_compiles.len() > self.max_concurrent_compiles {
            self.max_concurrent_compiles = self.in_flight_compiles.len();
        }
        Ok(())
    }

    fn try_recv_compile(&mut self) -> Result<Option<CompileDone>, LoopError> {
        for i in 0..self.in_flight_compiles.len() {
            if self.in_flight_compiles[i].2 > 0 {
                self.in_flight_compiles[i].2 -= 1;
            }
            if self.in_flight_compiles[i].2 == 0 {
                let (worker, job, _) = self.in_flight_compiles.remove_swap(i);
                let item = job.order.tabled.0;
                let entry = make_entry(item, self.shared);
                let (hot, make_ns) = match self.work {
                    SimWork::Demand(hot) => (hot, 100),
                    SimWork::Speculative(hot) => (hot, 50),
                };
                let lir = (job.order.kind == RowKind::Instance && item == hot).then(|| {
                    let mut v = Vec::with_capacity_in(self.leaf_blzlir.len(), self.shared);
                    v.extend_from_slice(self.leaf_blzlir);
                    v
                });
                return Ok(Some(CompileDone {
                    worker,
                    symbol: job.symbol,
                    result: Ok(CompileResult::Made(CompileMade { entry, lir, wave_calls: None, poly_artifact: None, quotient_hits: 0, make_ns, sizes: None })),
                }));
            }
        }
        Ok(None)
    }

    fn dispatch_tier_up(
        &mut self,
        worker: TierUpWorkerId,
        job: TierUpDispatch<'t>,
        _lazy: &mut Lazy<'r, 'a, TierUpFront<'a, 'm, SimFront, StoreD>, Chosen<'r, 'a>>,
    ) -> Result<bool, LoopError> {
        self.tier_up_dispatches += 1;
        with alloc = self.in_flight_tier_ups.get().1 { self.in_flight_tier_ups.push((worker, job)); }
        Ok(true)
    }

    fn try_recv_tier_up(&mut self) -> Option<TierUpOutcome<'t>> {
        let leaf = self.leaf_blzlir;
        // The multi-thread case can lower only its hot item. The speculative case needs cached LIR.
        let eligible = match self.work {
            SimWork::Demand(hot) => Some(sym_of(hot)),
            SimWork::Speculative(_) => None,
        };
        finish_tier_up(&mut self.in_flight_tier_ups, self.machine, &self.tier_local, |symbol| {
            (Some(symbol) == eligible).then_some(leaf)
        })
    }
}

impl<'a, 't> SimPool<'a, 't> {
    pub(super) fn new(
        alloc: Alloc<'a>,
        seed: u64,
        machine: ExportLtoMachine,
        tier_local: ArenaLocal<'t>,
        leaf_blzlir: &'t [u8],
        work: SimWork,
    ) -> Self {
        Self {
            seed: seed.wrapping_mul(match work {
                SimWork::Demand(_) => 31,
                SimWork::Speculative(_) => 17,
            }),
            work, machine, tier_local, leaf_blzlir,
            shared: blaze_own::testing::heap().shared(),
            in_flight_compiles: Covariant::new(CapVec::new(), alloc),
            in_flight_tier_ups: Covariant::new(CapVec::new(), alloc),
            compile_counts: ByHash::new_in(alloc),
            tier_up_dispatches: 0,
            max_concurrent_compiles: 0,
            fail_dispatch_symbol: None,
        }
    }
}
