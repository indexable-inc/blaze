//! Code records on the run path, keyed in full (docs/plan/design/run.md, "End state",
//! "The code record"; pieces 3 and 7).
//!
//! ONE INSTANCE, ONE RECORD. [`make_entry`] is the unit the run's parent makes when a stub's
//! first call asks for a symbol it has no record of: the instance's built LIR emitted by
//! `blaze_emit::emit_record` with every outside reference named by symbol or C name
//! ([`InstanceNames`]: no slot number, no address, no `Via`), sealed into its one canonical form,
//! encoded, and wrapped in an ENTRY with what the record declares (each instance its targets
//! and vtables reach, by instance name, so the asker can make a callee from its symbol alone).
//! A function's address is its body's address through its import word; there is no slot stub
//! in this form.
//!
//! THE KEY ([`code_key`]) is computed from text before the work, from exactly these parts:
//!
//! 1. the instance's SYMBOL (symbols.rs: its item's key and its ground arguments);
//! 2. the digest of its CHECKED BODY's result ([`body_digest`]): the fn's tokens without
//!    trivia (a comment or a blank changes nothing) and the checker's read list, each question
//!    with the digest of the answer it got (a callee's signature, an ADT's definition, an impl
//!    bucket, a constant): a body edit changes its own digest and the digest of every body
//!    whose check read what moved, and no other;
//! 3. the instance's GROUND FACTS: what each projection of the fn's own types normalizes to at
//!    the instance (`blaze_build::instance_key_normalized` over the item's identity, never its
//!    text), so an edited `type Item` of an impl changes the instances that see it;
//! 4. the TARGET: the triple and the core's features the emitter reads (`Isa`);
//! 5. the TIER whose emitter made the code (`blaze_tier::TierName`, [`EMITTING`]: today the
//!    Reference emitter's, whatever tier the command asked for);
//! 6. the builder's SETTINGS that change code ([`Settings`]: overflow checks, debug
//!    assertions, the panic strategy);
//! 7. the TOOLCHAIN's identity (`blaze_toolchain::ToolchainId`);
//! 8. the legalization version and record form ([`ENTRY_FORM`] and blaze-code's `MAGIC`).
//!
//! Then the code builder's identity (D105 `ProducerId<CodeBuilder>`) and the program
//! package's edition ([`Builder`]).
//!
//! Nothing of the machine: no path, time, address, host name, slot or ground-table index.
//!
//! NOT IN THE KEY: what the BUILD reads beyond the checked body (the layouts of the ADTs an
//! instance lowers with, constant values, the impl a call resolves to, vtable shapes). That is
//! the entry's READ LIST ([`reads`]): rows of (question, answer digest), recorded around the
//! world the builder is handed and checked against today's facts when the entry is found
//! (run.md: "Key: symbol, body digest, target, tier, settings, toolchain; read list for the
//! rest"). What neither holds is said in [`reads`]' module doc (macro definitions, the editions
//! of the program's other crates, lang items and attributes of workspace crates).
//!
//! THE STORE is [`CodeStore`] (`get`, `put`): the run's parent implements it over the home's
//! packs; [`MemoryStore`] is the in-memory one the tests use. Two different values under one key
//! is a typed refusal ([`StoreError::TwoValues`], rule 21), never a second write.

use core::fmt;
use std::boxed::Box;

use blaze_build::sink_bridge::{
    SinkBridgeError, is_verified_lir_direct_eligible, select_stage_b_cold_direct_isel,
};
use blaze_build::PreparedAirStageB;
use blaze_build::tls;
use blaze_code::record::{Space, Symbol, Target, TrapSource};
use blaze_emit::opt::direct_isel::{DirectIselError, DirectIselOpts, DirectIselOut};
use blaze_emit::{AddressWord, CallMode, EmitError, EmitProfile, Isa, Os, RecordEmitError, no_address_word};
use blaze_hash::cap::Map as CapMap;
use blaze_ids::producer::{CodeBuilder, ProducerId};
use blaze_ids::{ContentId, Hasher};
use blaze_lir::{Op, Verified};
use blaze_own::cap::Vec as CapVec;
use blaze_own::Alloc;
pub use blaze_tier::TierName;
use blaze_tier::{Arch, CallClobbers, Machine, Named, Names, Outside, TierError};
use blaze_tier::record::{
    Declare, DeclaredKind, Declares, FormError, MAGIC, RecordView, declare, encode,
    read as read_record, seal,
};
use blaze_toolchain::ToolchainId;
use edition::PackageEdition;
use blaze_typeck::ItemKey;

use crate::front2::body_reads::ReadsDigest;
use crate::front2::poly_canon::{OptTier, PolyShapeKey};
use crate::front2::program::lazy::SharedBytes;
use parser::{Edition, LexedStr};

use crate::guarded::{Covariant, Guarded, dedup_sorted, guard, unique_prefix_by};
use crate::symbols::{SymbolError, TlsAbi, fn_symbol_of_name, static_symbol, tls_desc_symbol, tls_getter_symbol, tls_symbol, vtable_trees};

#[path = "code_reads.rs"]
pub mod reads;

use reads::ReadList;

/// Output shared by the machine-code and static-datum encoders. Both
/// `blaze_tier::record::encode` and `blaze_code::datum::SealedDatum::encode` require
/// a vector with a stored allocator. Keep that allocation through publication.
/// Neither writer accepts a capability vector or a byte sink, and converting
/// after encoding would copy the entire record.
pub type EncodedRecord<'a> = blaze_own::Vec<u8, Alloc<'a>>;

/// A static's entry (its datum record and what its words reach): run.md, "Statics in the run".
#[path = "static_entry.rs"]
pub mod statics;

/// The version of the entry form and of what a key means: stepped when either changes, so an
/// old store's entries are never found (and never misread) by a new blaze. 4: an entry declares
/// the statics its record names (by item key), and a static has an entry of its own
/// ([`statics`]). 5: an entry also declares the thread-locals its record names (by item key),
/// and a thread-local's template has an entry of its own (`statics::make_template_entry`).
/// 6: a code entry carries the datum of each vtable its record names ([`VtableDatum`]).
/// 7: wide pointers cross calls in two registers and transparent values use their field's ABI.
/// 8: the instance names an entry declares are symbols.rs' form 2 (a shared forest, each
/// distinct type once), never form 1's trees: an entry of 7 is refused by its form, never
/// listed by `body_ids::each_item` as a forest.
/// 9: a static's entry carries the datum of each vtable its datum names (`statics`).
/// 10: call targets and vtable entries canonicalize polymorphizable generic instances via
/// `front2::poly_canon`, guarded by `ReadKind::PolyBodyText`.
/// 11: unified `bzcode10` (`blaze-tier::RecordView`) code records across all architectures.
pub const ENTRY_FORM: u32 = 11;

/// One vtable a code record names, as the entry carries it (run.md, "Statics in the run": a
/// vtable is data the child places before the record, as a static's datum is): its symbol
/// (symbols.rs `vtable_symbol`, from the trait reference and the concrete type) and its datum
/// (blaze-code datum.rs, read-only): the header words (the drop glue's entry, or 0, the size,
/// the alignment), then each method's entry, each fn word a `Space::Func` target by the
/// instance's symbol and each supertrait's table a `Space::Vtable` target. The datum names
/// instances by symbol, never by code, so an edit of a method's body moves that method's record
/// alone; the datum's bytes are content-named in the records folder, so every record naming one
/// vtable files it once.
#[derive(Clone, Copy, Debug)]
pub struct VtableDatum<'d> {
    pub symbol: Symbol,
    pub datum: &'d [u8],
}

/// The symbol is the entire identity, even if multiple call sites name one table.
pub(crate) fn canonical_vtables<'v, 'd>(tables: &'v mut [VtableDatum<'d>]) -> &'v [VtableDatum<'d>] {
    tables.sort_unstable_by(|a, b| a.symbol.0.cmp(&b.symbol.0));
    unique_prefix_by(tables, |a, b| a.symbol == b.symbol)
}

/// The first eight bytes of every entry.
pub const ENTRY_MAGIC: [u8; 8] = *b"bzcent01";

const KEY_DOMAIN: &str = "blaze-ladder code record key 2";
const POLY_KEY_DOMAIN: &str = "blaze-ladder poly code key 1";
const BODY_DOMAIN: &str = "blaze-ladder checked body 1";

/// A code record's key in the store ([`code_key`]).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CodeKey(pub ContentId);

impl fmt::Display for CodeKey {
    /// The first 12 hex digits.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&blaze_hex::Hex(self.0.0.get(..6).ok_or(fmt::Error)?), f)
    }
}

/// What a panic does: part of the key, since unwinding code carries landing pads.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PanicStrategy {
    Unwind,
    Abort,
}

/// The builder's settings that change code.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Settings {
    /// The profile's `overflow-checks` (D101): the walk of a record run builds with exactly
    /// this (run.rs `build_records`), so two profiles never share a record.
    pub overflow_checks: blaze_build::OverflowChecks,
    pub debug_assertions: bool,
    pub panic: PanicStrategy,
    // Only Builder::for_windows_hosted opts into launcher-managed guest TLS.
    windows_hosted_tls: bool,
}

impl Settings {
    /// What the baseline tier builds at `overflow_checks` with the program's panic strategy
    /// `panic` (UNWIND.md 3.1; no default: the caller names it), no debug assertions. On the
    /// record path this IS where the program's strategy lives: the walk and the program's
    /// inputs are made from it (run.rs `build_records_new`). Debug assertions decide what
    /// core's `intrinsics::ub_checks()` is in the code built (blaze-build `UbChecks`), so they
    /// are in the key for that.
    pub const fn baseline(overflow_checks: blaze_build::OverflowChecks, panic: blaze_build::Panic) -> Settings {
        Settings { overflow_checks, debug_assertions: false, panic: crate::panic_strategy::strategy(panic), windows_hosted_tls: false }
    }
}

/// The default cold-JIT tier whose emitter makes entries (`make_entry_with_vtables` ->
/// `EmitProfile::Fast`). [`Builder::emits`] accepts both [`TierName::Fast`] and
/// [`TierName::Reference`] (the baseline oracle tier) and refuses optimizing tiers whose records
/// must never be stored under baseline code keys.
pub const EMITTING: TierName = TierName::Fast;

/// What every record of one run is built for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Builder {
    pub isa: Isa,
    /// The tier whose emitter makes the code: the byte the key holds is the emitter that ran,
    /// never the tier the command asked for ([`EMITTING`]).
    pub tier: TierName,
    pub settings: Settings,
    pub toolchain: ToolchainId,
    /// The code builder's own identity (D105 `Row::CodeBuilder`): the digest of the code that
    /// builds and emits the entry, so a blaze whose builder changed finds none of an older one's.
    pub producer: ProducerId<CodeBuilder>,
    /// The program package's edition (its manifest's `edition`, read once by
    /// `PackageEdition::of_manifest`): the lowering reads it beyond the checker's list (front2
    /// reads.rs `NotListed`). The editions of the run's other crates are not in it: the front
    /// end gives no instance its own crate's edition (said in [`code_key`]'s doc).
    pub edition: PackageEdition,
}

/// A builder naming a tier whose emitter [`make_entry`] does not call.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NotEmitting {
    pub named: TierName,
}

impl fmt::Display for NotEmitting {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "the code builder names the {} tier, but every entry is made by the {} emitter: a key naming {} would hold code it did not make", self.named.as_str(), EMITTING.as_str(), self.named.as_str())
    }
}

impl Builder {
    /// Baseline Windows ARM64 guest using launcher-managed TLS. Unwinding
    /// guests require the checked Rust ARM64 SEH personality. The launcher
    /// must keep code and TLS alive through every guest thread and callback.
    /// No tier-up or boot images.
    pub fn for_windows_hosted(mut self) -> Option<Self> {
        self.settings.windows_hosted_tls = true;
        self.windows_hosted_tls().then_some(self)
    }

    pub(crate) fn windows_hosted_tls(&self) -> bool {
        self.settings.windows_hosted_tls
            && self.isa.os == Os::Windows
            && self.isa.arch == Arch::Arm64
            && matches!(self.tier, TierName::Fast | TierName::Reference)
    }

    /// The hosted getter and the PE loader use different descriptor layouts.
    /// Keep all existing native keys unchanged.
    pub fn hash_tls(&self, h: &mut Hasher) {
        if self.windows_hosted_tls() {
            h.part(&blaze_code::tls::windows_hosted_descriptor().0);
        }
    }

    /// Whether an exported executable needs the indexed TLS getter and ender.
    pub fn needs_indexed_tls(&self) -> bool {
        TlsAbi::for_machine(blaze_emit::opt::portable_machine(self.isa)) == TlsAbi::Indexed
    }

    /// The builder, refused when its tier is not one of the baseline/fast emitting tiers
    /// (`TierName::Fast` or `TierName::Reference`).
    pub fn emits(self) -> Result<Builder, NotEmitting> {
        if matches!(self.tier, TierName::Fast | TierName::Reference) {
            Ok(self)
        } else {
            Err(NotEmitting { named: self.tier })
        }
    }
}

/// The target triple of the code `isa` describes.
pub fn triple(isa: Isa) -> &'static str {
    match (isa.arch, isa.os) {
        (blaze_emit::Arch::X86_64, Os::Linux) => crate::crates::X86_64_LINUX,
        (blaze_emit::Arch::X86_64, Os::MacOs) => "x86_64-apple-darwin",
        (blaze_emit::Arch::X86_64, Os::Windows) => "x86_64-pc-windows-msvc",
        (blaze_emit::Arch::Nvptx64, _) => "nvptx64-nvidia-cuda",
        (blaze_emit::Arch::Amdgpu, _) => "amdgcn-amd-amdhsa",
        (blaze_emit::Arch::Arm64, Os::MacOs) => crate::crates::AARCH64_DARWIN,
        (blaze_emit::Arch::Arm64, Os::Linux) => crate::crates::AARCH64_LINUX,
        (blaze_emit::Arch::Arm64, Os::Windows) => "aarch64-pc-windows-msvc",
    }
}

/// The instance's own parts of its key.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct KeyParts {
    pub symbol: Symbol,
    /// [`body_digest`] of the fn whose body (or signature) the instance is built from.
    pub body: ContentId,
    /// The instance's ground facts (the module doc, part 3).
    pub ground: ContentId,
}

/// Canonical code identity before an instance-specific symbol is bound.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PolyKeyParts {
    pub item: ItemKey,
    pub shape_key: PolyShapeKey,
    pub opt_tier: OptTier,
    pub body: ContentId,
    pub sink_variant: u8,
}

/// A canonical poly entry to publish or retain when its instance finishes.
#[derive(Clone)]
pub enum PolyCanonicalArtifact {
    Publish { key: CodeKey, bytes: SharedBytes },
    Retain { key: CodeKey, target: CodeKey, bytes: SharedBytes },
}

/// Keys canonical code separately from instance code, covering the shape, body, sink and
/// optimization tier as well as every code-changing builder input.
pub fn poly_code_key(parts: &PolyKeyParts, builder: &Builder) -> CodeKey {
    let mut h = Hasher::new(POLY_KEY_DOMAIN);
    h.part(&parts.item.0.to_le_bytes());
    h.id(&parts.shape_key.0);
    h.part(&[parts.opt_tier.wire_byte()]);
    h.id(&parts.body);
    h.part(&[parts.sink_variant]);
    // GPU triples do not encode the host OS; retain every ISA field in this identity.
    let arch = match builder.isa.arch {
        blaze_emit::Arch::Arm64 => 0,
        blaze_emit::Arch::X86_64 => 1,
        blaze_emit::Arch::Nvptx64 => 2,
        blaze_emit::Arch::Amdgpu => 3,
    };
    let os = match builder.isa.os {
        Os::MacOs => 0,
        Os::Linux => 1,
    };
    h.part(&[arch, os]);
    hash_builder(&mut h, builder, KeyPlant::None);
    CodeKey(h.finish())
}

/// A bug the key tests plant, to show the oracle catches it (rule 23).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum KeyPlant {
    None,
    /// The tier left out of the key: a fast and an optimized record would share it.
    WithoutTier,
    /// The overflow setting left out of the key: a dev and a release record would share it.
    WithoutOverflow,
    /// The code builder's identity left out: two blazes' builders would share a key.
    WithoutProducer,
    /// The edition left out: a 2021 and a 2024 program's record would share a key.
    WithoutEdition,
}

/// The key of the code record of `parts` built by `builder`: the eight parts of the module doc,
/// then the code builder's identity and the program package's edition, each length-prefixed
/// in that order. The tier byte is `TierName`'s own (`Reference` 0, `Fast` 1, `Optimized` 2):
/// the emitter that made the code. The edition of a crate other than the program's is not in
/// it (the front end names no instance's crate edition): an edition edit of a dependency
/// alone moves no key, a gap the read list does not close either.
pub fn code_key(parts: &KeyParts, builder: &Builder) -> CodeKey {
    code_key_planted(parts, builder, KeyPlant::None)
}

/// [`code_key`] with `plant` in it.
pub fn code_key_planted(parts: &KeyParts, builder: &Builder, plant: KeyPlant) -> CodeKey {
    let mut h = Hasher::new(KEY_DOMAIN);
    h.part(&parts.symbol.0);
    h.id(&parts.body);
    h.id(&parts.ground);
    hash_builder(&mut h, builder, plant);
    CodeKey(h.finish())
}

fn hash_builder(h: &mut Hasher, builder: &Builder, plant: KeyPlant) {
    hash_builder_with_producer(h, builder, &builder.producer, plant);
}

/// Hashes every code-changing [`Builder`] input together with `producer` (shared by
/// [`code_key`], [`poly_code_key`], and `body_ids::record_key` so builder inputs such as
/// `edition` and LIR legalizer version cannot drift across key paths).
pub(crate) fn hash_builder_with_producer(
    h: &mut Hasher,
    builder: &Builder,
    producer: &ProducerId<CodeBuilder>,
    plant: KeyPlant,
) {
    h.part(triple(builder.isa).as_bytes());
    h.part(&[u8::from(builder.isa.lse)]);
    builder.hash_tls(h);
    if plant != KeyPlant::WithoutTier {
        h.part(&[match builder.tier {
            TierName::Reference => 0,
            TierName::Fast => 1,
            TierName::Optimizer => 2,
        }]);
    }
    let s = builder.settings;
    let panic: u8 = match s.panic {
        PanicStrategy::Unwind => 0,
        PanicStrategy::Abort => 1,
    };
    let overflow = s.overflow_checks.on() && plant != KeyPlant::WithoutOverflow;
    h.part(&[u8::from(overflow), u8::from(s.debug_assertions), panic]);
    h.part(&builder.toolchain.0);
    if plant != KeyPlant::WithoutProducer {
        h.id(producer.id());
    }
    if plant != KeyPlant::WithoutEdition {
        let blaze = match builder.edition.blaze {
            None => 0,
            Some(edition::BlazeEdition::Blaze2026_11) => 1,
            Some(edition::BlazeEdition::Blaze2027) => 2,
        };
        let syntax = match builder.edition.syntax {
            edition::Edition::Edition2015 => 0,
            edition::Edition::Edition2018 => 1,
            edition::Edition::Edition2021 => 2,
            edition::Edition::Edition2024 => 3,
        };
        h.part(&[syntax, blaze]);
    }
    blaze_lir::legalize::hash_version(h);
    h.part(&ENTRY_FORM.to_le_bytes());
    h.part(&MAGIC);
}

/// A `core::hash::Hasher` that appends every integer little-endian at a fixed width (`usize`
/// and `isize` as 8 bytes), so a derived `Hash` writes the same bytes on every machine.
pub(crate) struct Fixed<'v, 'a>(pub(crate) &'v mut Covariant<'a, CapVec<u8>>);

impl core::hash::Hasher for Fixed<'_, '_> {
    /// Never asked by a derived `Hash`; the bytes written are the value.
    fn finish(&self) -> u64 {
        blaze_own::Int::widen_to::<u64>(self.0.len())
    }
    fn write(&mut self, bytes: &[u8]) {
        with alloc = self.0.get().1 { self.0.extend_from_slice(bytes) };
    }
    fn write_u8(&mut self, v: u8) {
        with alloc = self.0.get().1 { self.0.push(v) };
    }
    fn write_u16(&mut self, v: u16) {
        self.write(&v.to_le_bytes());
    }
    fn write_u32(&mut self, v: u32) {
        self.write(&v.to_le_bytes());
    }
    fn write_u64(&mut self, v: u64) {
        self.write(&v.to_le_bytes());
    }
    fn write_u128(&mut self, v: u128) {
        self.write(&v.to_le_bytes());
    }
    fn write_usize(&mut self, v: usize) {
        self.write(&blaze_own::Int::widen_to::<u64>(v).to_le_bytes());
    }
    fn write_i8(&mut self, v: i8) {
        self.write(&v.to_le_bytes());
    }
    fn write_i16(&mut self, v: i16) {
        self.write(&v.to_le_bytes());
    }
    fn write_i32(&mut self, v: i32) {
        self.write(&v.to_le_bytes());
    }
    fn write_i64(&mut self, v: i64) {
        self.write(&v.to_le_bytes());
    }
    fn write_i128(&mut self, v: i128) {
        self.write(&v.to_le_bytes());
    }
    fn write_isize(&mut self, v: isize) {
        self.write(&blaze_own::Int::widen_to::<i64>(v).to_le_bytes());
    }
}

/// The digest of a fn's checked body (the module doc, part 2): `text` (the fn item's text) as
/// its tokens without whitespace or comments, each length-prefixed, then whether it was checked
/// and, if so, the digest of its read list ([`ReadsDigest`]: each question, sorted as the
/// checker keeps them, with its answer's hash), filed when the body was checked (front2
/// body_reads.rs). A fn with no checked body (a shim built from a signature alone) digests its
/// text only. Tokens are lexed as edition 2024: which tokens are trivia does not depend on the
/// edition, and the edition itself is a lowering input (the module doc, "Not in the key").
/// [`ENTRY_FORM`] 2: the list enters as its digest.
pub fn body_digest(text: &str, reads: Option<ReadsDigest>) -> ContentId {
    let mut h = Hasher::new(BODY_DOMAIN);
    let lexed = LexedStr::new(Edition::Edition2024, text);
    let mut tokens: u64 = 0;
    for i in 0..lexed.len() {
        if !lexed.kind(i).is_trivia() {
            h.part(lexed.text(i).as_bytes());
            tokens += 1;
        }
    }
    h.update(&tokens.to_le_bytes());
    match reads {
        None => h.update(&[0]),
        Some(list) => h.update(&[1]).update(&list.0.0),
    };
    h.finish()
}

/// How one function reference place is named.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Callee<'n> {
    /// A program function instance, by its symbol.
    Symbol(Symbol),
    /// A C library function, by its name.
    C(&'n str),
}

/// One foreign (`extern`) static referenced by a function: its item key, its C symbol name, and
/// whether it carries `#[linkage = "extern_weak"]` (resolves to null when undefined).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ForeignStatic<'n> {
    pub item: ItemKey,
    pub name: &'n str,
    pub weak: bool,
}

/// The names of what one built instance references, by reference place (blaze-build's
/// `Built::refs`, `statics`, `vtables`, `thread_locals`): `blaze_emit::Names` over the run's
/// tables, replacing `Target::Slot` and the `via` table.
pub struct InstanceNames<'n> {
    pub funcs: &'n [Callee<'n>],
    /// The statics, by item key: each is named by its symbol (symbols.rs `static_symbol`) and
    /// declared by the entry, so the run's parent can send it before the record.
    pub statics: &'n [ItemKey],
    /// The statics among `statics` an `extern` block declares, each with its C symbol (its
    /// `#[link_name]`, else its name) and weak flag: its place is that symbol (bound as a foreign
    /// fn is, blaze-emit record.rs `target_of`), and the entry does not declare it, since it has
    /// no record of its own (the Reference, "External blocks", "Statics": no initializer).
    pub c_statics: &'n [ForeignStatic<'n>],
    pub vtables: &'n [Symbol],
    /// The thread-locals, by item key: each is named by its symbol (symbols.rs `tls_symbol`)
    /// and declared by the entry, so the run's parent can send its template before the record.
    pub tls: &'n [ItemKey],
}

impl<'n> InstanceNames<'n> {
    fn name_with(&self, of: Outside, foreign: impl FnOnce(ItemKey) -> Option<ForeignStatic<'n>>) -> Option<Named<'n>> {
        match of {
            Outside::Func(place) => self.funcs.get(usize::try_from(place).ok()?).map(|callee| match *callee {
                Callee::Symbol(symbol) => Named::Symbol(symbol),
                Callee::C(name) => Named::C(name),
            }),
            Outside::Static(place) => self.statics.get(usize::try_from(place).ok()?).map(|&s| match foreign(s) {
                Some(cs) if cs.weak => Named::WeakC(cs.name),
                Some(cs) => Named::C(cs.name),
                None => Named::Symbol(static_symbol(s)),
            }),
            Outside::Vtable(place) => self.vtables.get(usize::try_from(place).ok()?).map(|&s| Named::Symbol(s)),
            Outside::Tls(place) => self.tls.get(usize::try_from(place).ok()?).map(|&s| Named::Symbol(tls_symbol(s))),
            Outside::TlsDesc => Some(Named::Symbol(tls_desc_symbol())),
            Outside::TlsGetter => Some(Named::Symbol(tls_getter_symbol())),
        }
    }
}

impl Names for InstanceNames<'_> {
    fn name(&self, of: Outside) -> Option<Named<'_>> {
        self.name_with(of, |key| self.c_statics.iter().find(|cs| cs.item == key).copied())
    }

    /// None: an instance's routines are bound after its own references (front2/builtins_shim.rs
    /// `Bound::bind` appends them to `funcs`) and handed beside these names as `Routines`;
    /// [`Routed`] puts the two together for a tier behind the seam.
    fn routines(&self) -> blaze_tier::RoutinePlaces {
        blaze_tier::RoutinePlaces::NONE
    }
}

/// An instance's names with the routine table its `funcs` holds the routines at: what a tier
/// behind the seam (`blaze_tier::Tier::emit`) is handed, so the routine table is the seam's input
/// (D197 root 6, piece (a)). [`make_entry`] calls the Reference emitter directly today
/// ([`EMITTING`]) and takes the table as `Routines`; it hands a `Routed` once the run places the
/// seam's record form (piece (b)).
pub struct Routed<'n> {
    pub names: &'n InstanceNames<'n>,
    pub routines: blaze_tier::RoutinePlaces,
}

impl Names for Routed<'_> {
    fn name(&self, of: Outside) -> Option<Named<'_>> {
        self.names.name(of)
    }

    fn routines(&self) -> blaze_tier::RoutinePlaces {
        self.routines
    }
}

/// Machine emission may resolve every static repeatedly. Keep the first row for
/// each item in scratch, leaving the caller's ordered tables untouched.
pub(crate) struct IndexedNames<'a, 'n> {
    routed: Routed<'n>,
    tls: TlsAbi,
    foreign: Guarded<'a, CapMap<ItemKey, usize>>,
}

impl<'n> Routed<'n> {
    pub(crate) fn indexed<'a>(self, scratch: Alloc<'a>, tls: TlsAbi) -> IndexedNames<'a, 'n> {
        let foreign = with alloc = scratch {
            let mut index = guard(CapMap::with_capacity(self.names.c_statics.len()), alloc);
            for (at, row) in self.names.c_statics.iter().enumerate() {
                index.0.entry(row.item).or_insert(at);
            }
            index
        };
        IndexedNames { routed: self, tls, foreign }
    }
}

impl Names for IndexedNames<'_, '_> {
    fn name(&self, of: Outside) -> Option<Named<'_>> {
        let names = self.routed.names;
        match of {
            Outside::TlsDesc => Some(Named::Symbol(self.tls.descriptor())),
            Outside::TlsGetter => self.tls.getter().map(Named::Symbol),
            Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_) | Outside::Tls(_) => {
                names.name_with(of, |key| names.c_statics.get(*self.foreign.0.get(&key)?).copied())
            }
        }
    }

    fn routines(&self) -> blaze_tier::RoutinePlaces {
        self.routed.routines
    }
}

/// One instance an entry declares: the fn it is tabled as (whose body or signature builds it)
/// and its instance name (symbols.rs `encode_instance_into`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Declared<'b> {
    pub tabled: ItemKey,
    pub name: &'b [u8],
}

/// Why an instance has no code record.
#[derive(Debug)]
pub enum CodeRecordError {
    /// The emitter refused it.
    Emit(RecordEmitError),
    /// The AIR backend could not stream a verified body into its sink.
    AirSink(SinkBridgeError),
    AirBuild(blaze_build::BuildError),
    /// The record did not seal.
    Seal(FormError),
    /// A BLZLIR03 section could not be written.
    LirWrite(blaze_lir::persist::SectionWriteError),
    /// A reference has no symbol.
    Symbol(SymbolError),
    /// The store refused it.
    Store(StoreError),
    /// An entry found in the store does not read.
    Entry(EntryError),
    /// A found entry declares an instance tabled as `tabled`, which this program has no fn for.
    NoTabledFn { tabled: ItemKey },
    /// A fn with a checked body whose read-list digest the front end did not file
    /// ([`crate::seam::FrontEnd::body_reads`]).
    NoReads { item: ItemKey },
    /// The thread-local getter (blaze-build `tls::index::getter`) did not build.
    Getter(blaze_lir::BuildError),
    /// The thread-local ender (blaze-build `tls::index::ender`) did not build.
    Ender(blaze_lir::BuildError),
    /// The C entry shim (blaze-build `start::c_main_shim`, run/special.rs) did not build.
    Shim(blaze_build::BuildError),
    /// An `f128` operation needs a soft-float routine the program's compiler_builtins does
    /// not give (front2/builtins_shim.rs).
    Routine(crate::front2::builtins_shim::BuiltinsRefused),
    /// The build's read list could not be made, or a found entry's could not be asked again.
    Reads(reads::ReadsError),
    /// The run's builder names a tier whose emitter does not make entries.
    NotEmitting(NotEmitting),
    /// A vtable the record names did not make a datum (blaze-code datum.rs names the rule).
    VtableDatum(blaze_code::datum::DatumError),
}

impl fmt::Display for CodeRecordError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CodeRecordError::Emit(why) => why.fmt(f),
            CodeRecordError::AirSink(why) => why.fmt(f),
            CodeRecordError::AirBuild(why) => why.fmt(f),
            CodeRecordError::Seal(why) => why.fmt(f),
            CodeRecordError::LirWrite(why) => write!(f, "BLZLIR03 section write failed: {why:?}"),
            CodeRecordError::Symbol(why) => why.fmt(f),
            CodeRecordError::Store(why) => why.fmt(f),
            CodeRecordError::Entry(why) => why.fmt(f),
            CodeRecordError::NoTabledFn { tabled } => write!(f, "a stored code record declares an instance of fn {:#x}, which the program does not have: the key missed an input (rule 21)", tabled.0),
            CodeRecordError::NoReads { item } => write!(f, "fn {:#x} has a checked body but no read-list digest was filed for it (front2 body_reads.rs): its record's key would miss what its check read", item.0),
            CodeRecordError::Getter(why) => write!(f, "the thread-local getter did not build: {why}"),
            CodeRecordError::Ender(why) => write!(f, "the thread-local ender did not build: {why}"),
            CodeRecordError::Shim(why) => write!(f, "the C entry shim did not build: {why}"),
            CodeRecordError::Routine(why) => why.fmt(f),
            CodeRecordError::Reads(why) => why.fmt(f),
            CodeRecordError::NotEmitting(why) => why.fmt(f),
            CodeRecordError::VtableDatum(why) => write!(f, "a vtable the record names did not make its datum (code_records.rs `VtableDatum`): {why}"),
        }
    }
}

impl std::error::Error for CodeRecordError {}

/// One instance's entry: `func` (an instance's built LIR, blaze-build `Built::func`, or the
/// thread-local getter's) emitted for `isa` with its references named by `names` (from the
/// instance's reference tables), sealed and encoded, then `declared`. The unit the parent
/// makes for a stub's first call. Allocate `declared` with `alloc` since legalization
/// can append declarations for soft-float routines.
///
/// The form, little-endian: [`ENTRY_MAGIC`], [`ENTRY_FORM`] (4), the bytes of instructions at
/// the code's start (4), the record's length (4) and bytes (blaze-code `Sealed::encode`), the
/// count of declared instances (4), and each: its tabled fn's key (16), its name's length (4)
/// and bytes, sorted by (tabled, name) and each once; the count of declared statics (4) and
/// each one's item key (16), ascending and each once: every static `names` holds (form 4: the
/// parent sends each before the record, run.md "Statics in the run"); the declared
/// thread-locals in the same form (form 5: every thread-local `names` holds, whose template the
/// parent sends before the record); the vtables' data (form 6: [`make_entry_with_vtables`]);
/// then the count of read-list rows (4) and
/// each: its question's length (4) and bytes, and its answer's digest (32), sorted by question
/// and each once ([`reads`]). An entry made here reads nothing beyond its key: no row.
pub fn make_entry<'a, 'd>(
    func: Verified<'_>,
    names: &InstanceNames<'_>,
    routines: crate::front2::builtins_shim::Routines<'d>,
    declared: &mut CapVec<Declared<'d>>,
    isa: Isa,
    alloc: Alloc<'a>,
) -> Result<EncodedRecord<'a>, CodeRecordError> {
    make_entry_reading(func, names, routines, declared, &ReadList::empty(alloc), isa, alloc)
}

/// [`make_entry`] with the build's read list `reads` ([`reads::ReadLog::seal`]).
pub fn make_entry_reading<'a, 'd>(
    func: Verified<'_>,
    names: &InstanceNames<'_>,
    routines: crate::front2::builtins_shim::Routines<'d>,
    declared: &mut CapVec<Declared<'d>>,
    reads: &ReadList<'_>,
    isa: Isa,
    alloc: Alloc<'a>,
) -> Result<EncodedRecord<'a>, CodeRecordError> {
    make_entry_with_vtables(func, names, &mut [], routines, declared, reads, &[], isa, alloc)
}

/// Target declarer for sealing `bzcode10` code records emitted by `make_entry_with_vtables`
/// and `emit_code_record_for_machine_with_abi`.
struct EntryDeclares<'a, 'd> {
    funcs: Guarded<'a, CapMap<Symbol, Declare<'d>>>,
    statics: Guarded<'a, CapMap<Symbol, ItemKey>>,
    vtables: Guarded<'a, CapMap<Symbol, ()>>,
    tls: Guarded<'a, CapMap<Symbol, ItemKey>>,
    tls_getter: Symbol,
    tls_desc: Symbol,
}

impl<'a, 'd> EntryDeclares<'a, 'd> {
    fn new(declared: &[Declared<'d>], names: &InstanceNames<'_>, tls: TlsAbi, scratch: Alloc<'a>) -> Self {
        with alloc = scratch {
            let mut index = Self {
                funcs: guard(CapMap::with_capacity(declared.len() + names.funcs.len()), alloc),
                statics: guard(CapMap::with_capacity(names.statics.len()), alloc),
                vtables: guard(CapMap::with_capacity(names.vtables.len()), alloc),
                tls: guard(CapMap::with_capacity(names.tls.len()), alloc),
                tls_getter: tls_getter_symbol(),
                tls_desc: tls.descriptor(),
            };
            // The first nonempty declaration wins over any entry-local callee.
            for d in declared {
                if !d.name.is_empty() {
                    index.funcs.0.entry(fn_symbol_of_name(d.name)).or_insert(Declare {
                        kind: DeclaredKind::Instance, item: d.tabled.0, name: d.name,
                    });
                }
            }
            for &callee in names.funcs {
                if let Callee::Symbol(symbol) = callee {
                    index.funcs.0.entry(symbol).or_insert(Declare {
                        kind: DeclaredKind::Instance, item: 0, name: b"synthetic:fn",
                    });
                }
            }
            for &item in names.statics {
                index.statics.0.entry(static_symbol(item)).or_insert(item);
            }
            for &symbol in names.vtables {
                index.vtables.0.entry(symbol).or_insert(());
            }
            for &item in names.tls {
                index.tls.0.entry(tls_symbol(item)).or_insert(item);
            }
            index
        }
    }
}

impl Declares for EntryDeclares<'_, '_> {
    fn declared(&self, t: Target) -> Option<Declare<'_>> {
        match t.space {
            Space::Func if t.symbol == self.tls_getter => {
                Some(Declare { kind: DeclaredKind::TlsGetter, item: 0, name: &[] })
            }
            Space::Func => self.funcs.0.get(&t.symbol).copied(),
            Space::Static if t.symbol == self.tls_desc => {
                Some(Declare { kind: DeclaredKind::TlsDescriptor, item: 0, name: &[] })
            }
            Space::Static => {
                let item = self.statics.0.get(&t.symbol)?;
                Some(Declare { kind: DeclaredKind::Static, item: item.0, name: &[] })
            }
            Space::Vtable => self.vtables.0.contains_key(&t.symbol)
                .then_some(Declare { kind: DeclaredKind::Vtable, item: 0, name: b"synthetic:vt" }),
            Space::Tls => {
                let item = self.tls.0.get(&t.symbol)?;
                Some(Declare { kind: DeclaredKind::ThreadLocal, item: item.0, name: &[] })
            }
            Space::Outside | Space::WeakOutside => None,
        }
    }
}

#[test]
fn entry_declarations_require_known_targets() {
    let static_item = ItemKey(1);
    let tls_item = ItemKey(2);
    let synth_fn = fn_symbol_of_name(b"local_synth");
    let synth_vt = Symbol([0x5a; 32]);
    let real_fn = fn_symbol_of_name(b"declared_fn");
    let names = InstanceNames {
        funcs: &[Callee::Symbol(synth_fn), Callee::Symbol(real_fn), Callee::Symbol(tls_getter_symbol())],
        statics: &[static_item],
        c_statics: &[],
        vtables: &[synth_vt],
        tls: &[tls_item],
    };
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let declares = EntryDeclares::new(&[
        Declared { tabled: ItemKey(5), name: b"declared_fn" },
        Declared { tabled: ItemKey(4), name: b"declared_fn" },
    ], &names, TlsAbi::Indexed, alloc);
    for (space, symbol, kind, item) in [
        (Space::Func, real_fn, DeclaredKind::Instance, 5),
        (Space::Func, tls_getter_symbol(), DeclaredKind::TlsGetter, 0),
        (Space::Static, static_symbol(static_item), DeclaredKind::Static, static_item.0),
        (Space::Tls, tls_symbol(tls_item), DeclaredKind::ThreadLocal, tls_item.0),
        (Space::Static, tls_desc_symbol(), DeclaredKind::TlsDescriptor, 0),
        (Space::Func, synth_fn, DeclaredKind::Instance, 0),
        (Space::Vtable, synth_vt, DeclaredKind::Vtable, 0),
    ] {
        let declaration = crate::must_some(declares.declared(Target { space, symbol }), "target declaration");
        assert_eq!(declaration.kind, kind);
        assert_eq!(declaration.item, item);
    }
    assert_eq!(
        crate::must_some(declares.declared(Target { space: Space::Func, symbol: synth_fn }), "target declaration").name,
        b"synthetic:fn"
    );
    assert_eq!(
        crate::must_some(declares.declared(Target { space: Space::Vtable, symbol: synth_vt }), "target declaration").name,
        b"synthetic:vt"
    );
    let unknown = ItemKey(3);
    let unknown_fn = fn_symbol_of_name(b"missing_fn");
    let unknown_vt = Symbol([0xa5; 32]);
    for (space, symbol) in [
        (Space::Static, static_symbol(unknown)),
        (Space::Tls, tls_symbol(unknown)),
        (Space::Func, unknown_fn),
        (Space::Vtable, unknown_vt),
    ] {
        let target = Target { space, symbol };
        assert!(declares.declared(target).is_none());
        let mut record = blaze_tier::record::Emitted::new_in(alloc);
        record.target(target);
        assert_eq!(declare(&mut record, &declares), Err(FormError::DeclaredMissing { symbol, space }));
    }
}

/// Outcome of selecting deforested direct-to-`MFunc` fast instruction selection via
/// [`blaze_emit::opt::direct_isel::DirectFastIselSink`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DirectIselAttempt {
    /// Emitted directly via `DirectFastIselSink -> allocate_mfunc_fast -> mverify(PostRa) -> mencode_preverified`.
    Hit,
    /// Stage A AIR drove the selector without a materialized LIR function.
    AirStreamHit,
    /// Tier policy selected the FuncSink path before running instruction selection.
    Unsupported,
}

/// Session counters for live [`blaze_emit::opt::direct_isel::DirectFastIselSink`] cold AArch64 emission (Rule 23).
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct DirectIselCounters {
    pub hits: u64,
    pub unsupported: u64,
    pub air_direct_stream_hits: u64,
    pub verified_func_materializations: u64,
    pub func_sink_op_block_allocs: u64,
}

impl DirectIselCounters {
    #[inline]
    pub fn record(&mut self, attempt: DirectIselAttempt) {
        match attempt {
            DirectIselAttempt::Hit | DirectIselAttempt::AirStreamHit => {
                self.hits = self.hits.saturating_add(1);
                self.air_direct_stream_hits = self.air_direct_stream_hits
                    .saturating_add(u64::from(attempt == DirectIselAttempt::AirStreamHit));
            }
            DirectIselAttempt::Unsupported => self.unsupported = self.unsupported.saturating_add(1),
        }
    }
}

pub(crate) fn tier_err_to_code_record(err: TierError) -> CodeRecordError {
    match err {
        TierError::NoName { of, .. } => CodeRecordError::Emit(RecordEmitError::NoSymbol { of }),
        TierError::TooLarge { what, .. } => {
            CodeRecordError::Emit(RecordEmitError::Emit(EmitError::TooLarge { what }))
        }
        TierError::Refused { what, .. } => {
            CodeRecordError::Emit(RecordEmitError::Emit(EmitError::Record { why: what }))
        }
        TierError::Machine { .. } => {
            CodeRecordError::Emit(RecordEmitError::Emit(EmitError::Record {
                why: "target machine not supported by optimizer tier",
            }))
        }
        TierError::Record { .. } => {
            CodeRecordError::Emit(RecordEmitError::Emit(EmitError::Record {
                why: "optimizer tier produced invalid bzcode10 record",
            }))
        }
        TierError::Pass { .. } => {
            CodeRecordError::Emit(RecordEmitError::Emit(EmitError::Record {
                why: "optimizer mid-end pass failed",
            }))
        }
        TierError::PassBrokeVerify { .. } => {
            CodeRecordError::Emit(RecordEmitError::Emit(EmitError::Record {
                why: "optimizer mid-end pass broke LIR verification",
            }))
        }
    }
}

fn is_safe_for_cold_preserve_all_direct(view: blaze_lir::View<'_>) -> bool {
    if (view.head.attrs & blaze_lir::func::FnAttrs::NAKED) != 0
        || (0..view.len()).any(|inst| matches!(view.op(inst), Op::TailCall | Op::TailCallIndirect))
    {
        return false;
    }
    if (view.head.attrs & blaze_lir::func::FnAttrs::NOUNWIND) != 0 {
        return true;
    }
    !(0..view.len()).any(|inst| matches!(view.op(inst), Op::Call | Op::CallIndirect))
}

fn collect_direct_call_clobbers<'a>(
    view: blaze_lir::View<'_>,
    callee_clobbers: &[(u32, CallClobbers)],
    alloc: Alloc<'a>,
) -> Covariant<'a, CapVec<(u32, CallClobbers)>> {
    let mut inst_call_clobbers = Covariant::new(CapVec::new(), alloc);
    if !callee_clobbers.is_empty() {
        for inst in 0..view.len() {
            if view.op(inst) != Op::Call {
                continue;
            }
            let Some(&extra_at) = view.data.get(inst) else { continue };
            let Ok(extra_idx) = usize::try_from(extra_at) else { continue };
            let Some(&ref_word) = view.extra.get(extra_idx) else { continue };
            let Some(rec) = view.refs.get(blaze_lir::func::RefId(ref_word).index()) else { continue };
            if blaze_lir::func::RefKind::from_word(rec.kind) != Some(blaze_lir::func::RefKind::Func) {
                continue;
            }
            let Ok(pos) = callee_clobbers.binary_search_by_key(&rec.place, |&(p, _)| p) else { continue };
            let Some(&(_, clobbers)) = callee_clobbers.get(pos) else { continue };
            let Ok(inst_u32) = u32::try_from(inst) else { continue };
            with alloc = alloc {
                inst_call_clobbers.push((inst_u32, clobbers));
            }
        }
    }
    inst_call_clobbers
}

#[derive(Clone, Copy)]
pub(crate) enum CodeBody<'a, 'f> {
    PreparedAir(&'a PreparedAirStageB<'f>),
    Lir(Verified<'a>),
}

impl<'a> CodeBody<'a, '_> {
    pub(crate) fn lir(self) -> Option<Verified<'a>> {
        match self {
            Self::PreparedAir(_) => None,
            Self::Lir(lir) => Some(lir),
        }
    }
}

fn sink_error(error: SinkBridgeError) -> CodeRecordError {
    match error {
        SinkBridgeError::Direct(DirectIselError::Tier(error)) => {
            tier_err_to_code_record(error)
        }
        error => CodeRecordError::AirSink(error),
    }
}

/// Attempts direct-to-`MFunc` cold AArch64 emission via [`blaze_emit::opt::direct_isel::DirectFastIselSink`] ->
/// `allocate_mfunc_fast` -> `mverify(PostRa)` -> `mencode_preverified` (zero `InstSelSoa`,
/// `InstLowerSoa`, `BlockLayout`, or `check_misel_subset` passes).
///
/// Returns:
/// - `Ok(Some((emitted, insts, clobbers)))` when `DirectFastIselSink` emitted and verified the body.
/// - `Ok(None)` when the body is outside the cold scalar subset, has a forward-reference block
///   layout order, has a back-edge loop, or targets a
///   non-AArch64 ISA so callers cleanly route to standard `emit_opt_record_*`.
/// - `Err(err)` on any backend, symbol or verification failure after selection.
#[expect(clippy::too_many_arguments, reason = "explicit cold AArch64 direct fast-isel inputs without hidden ambient state")]
pub(crate) fn try_emit_direct_fast_isel_a64<'a>(
    func: Verified<'_>,
    names: &'a dyn Names,
    traps: &[TrapSource],
    machine: Machine,
    call_mode: CallMode,
    scratch_gpr_order: Option<[u8; 16]>,
    preserve_all_cold: bool,
    inst_call_clobbers: &'a [(u32, CallClobbers)],
    internal_fast: bool,
    alloc: Alloc<'a>,
) -> Result<Option<(blaze_tier::Emitted<'a>, u32, CallClobbers)>, CodeRecordError> {
    if machine.arch != Arch::Arm64 {
        return Ok(None);
    }
    let mut opts = DirectIselOpts::new(machine, call_mode);
    opts.scratch_gpr_order = scratch_gpr_order;
    opts.call_clobbers = inst_call_clobbers;
    opts.internal_fast = internal_fast;

    if !is_verified_lir_direct_eligible(func, Some(machine.os), internal_fast, alloc) {
        return Ok(None);
    }

    let view = func.view();
    opts.preserve_all_cold =
        preserve_all_cold && !internal_fast && is_safe_for_cold_preserve_all_direct(view);

    let out = select_stage_b_cold_direct_isel(&func, names, opts, alloc).map_err(sink_error)?;
    finish_direct_record(out, traps, alloc).map(Some)
}

fn finish_direct_record<'a>(
    mut out: DirectIselOut<'a>,
    traps: &[TrapSource],
    alloc: Alloc<'a>,
) -> Result<(blaze_tier::Emitted<'a>, u32, CallClobbers), CodeRecordError> {
    blaze_emit::apply_trap_sources(&mut out.emitted, traps, alloc);
    let insts = u32::try_from(out.emitted.code.len())
        .map_err(|_| CodeRecordError::Emit(RecordEmitError::Emit(EmitError::TooLarge { what: "code" })))?;
    Ok((out.emitted, insts, out.clobbers))
}

#[expect(clippy::too_many_arguments, reason = "the entry's parts, each its own input")]
pub fn make_entry_with_vtables<'a, 'd>(
    func: Verified<'_>,
    names: &InstanceNames<'_>,
    vtables: &mut [VtableDatum<'_>],
    routines: crate::front2::builtins_shim::Routines<'d>,
    declared: &mut CapVec<Declared<'d>>,
    reads: &ReadList<'_>,
    traps: &[TrapSource],
    isa: Isa,
    alloc: Alloc<'a>,
) -> Result<EncodedRecord<'a>, CodeRecordError> {
    let (out, _attempt) =
        make_entry_with_vtables_tracked(func, names, vtables, routines, declared, reads, traps, isa, alloc)?;
    Ok(out)
}

/// [`make_entry_with_vtables`] returning whether [`blaze_emit::opt::direct_isel::DirectFastIselSink`] emitted the cold AArch64
/// body directly (`DirectIselAttempt::Hit`) or delegated to the general backend by tier policy.
#[expect(clippy::too_many_arguments, reason = "the entry's parts, each its own input")]
pub fn make_entry_with_vtables_tracked<'a, 'd>(
    func: Verified<'_>,
    names: &InstanceNames<'_>,
    vtables: &mut [VtableDatum<'_>],
    routines: crate::front2::builtins_shim::Routines<'d>,
    declared: &mut CapVec<Declared<'d>>,
    reads: &ReadList<'_>,
    traps: &[TrapSource],
    isa: Isa,
    alloc: Alloc<'a>,
) -> Result<(EncodedRecord<'a>, DirectIselAttempt), CodeRecordError> {
    make_body_entry_with_vtables(CodeBody::Lir(func), names, vtables, routines, declared, reads, traps, isa, false, alloc)
}

#[expect(clippy::too_many_arguments, reason = "the entry's parts, each its own input")]
pub(crate) fn make_body_entry_with_vtables<'a, 'd>(
    body: CodeBody<'_, '_>,
    names: &InstanceNames<'_>,
    vtables: &mut [VtableDatum<'_>],
    routines: crate::front2::builtins_shim::Routines<'d>,
    declared: &mut CapVec<Declared<'d>>,
    reads: &ReadList<'_>,
    traps: &[TrapSource],
    isa: Isa,
    windows_hosted_tls: bool,
    alloc: Alloc<'a>,
) -> Result<(EncodedRecord<'a>, DirectIselAttempt), CodeRecordError> {
    // The entry key records the target ISA and LSE setting. Use the same baseline
    // on every host that can build this entry.
    let opts = portable_selection(isa);
    let tls = if windows_hosted_tls { TlsAbi::WindowsArm64Hosted } else { TlsAbi::for_machine(opts.machine) };
    let indexed = Routed { names, routines: names.routines() }.indexed(alloc, tls);
    let (mut record, insts, called, attempt) = match body {
        CodeBody::PreparedAir(air) => {
            let selected = air.select(&indexed, opts, alloc).map_err(|error| match error {
                blaze_build::BuildError::AirSink(why) => sink_error(why),
                error => CodeRecordError::AirBuild(error),
            })?;
            let (record, insts, _) = finish_direct_record(selected, traps, alloc)?;
            (record, insts, blaze_emit::Called::NONE, DirectIselAttempt::AirStreamHit)
        }
        CodeBody::Lir(func) => {
            let machine = opts.machine;
            let selected = try_emit_direct_fast_isel_a64(
                func, &indexed, traps, machine, opts.call_mode, None, false, &[], false, alloc,
            )?;
            if let Some((record, insts, _)) = selected {
                (record, insts, blaze_emit::Called::NONE, DirectIselAttempt::Hit)
            } else {
                let made = blaze_emit::opt::emit_opt_record_routed(
                    func, &indexed, routines.places(), blaze_emit::OptRecordAbiOpts::for_machine_fast(machine),
                    traps, alloc,
                )
                .map_err(|why| routines.refusal(why))?;
                (made.record, made.insts, made.called, DirectIselAttempt::Unsupported)
            }
        }
    };
    // Which soft-float routines the record calls is the emitter's answer (only legalize maps an
    // `f128` operation to its routine): exactly those are declared, as any instance it reaches.
    for r in called.iter() {
        with alloc = alloc { declared.push(routines.declared(r)?) };
    }
    declared.sort_unstable_by(|a, b| (a.tabled, a.name).cmp(&(b.tabled, b.name)));
    dedup_sorted(declared);
    // Seal into canonical `bzcode10` (carries landing pads, unwind frame/rows, traps, positions).
    declare(&mut record, &EntryDeclares::new(declared.as_slice(), names, tls, alloc))
        .map_err(CodeRecordError::Seal)?;
    let sealed = seal(record).map_err(CodeRecordError::Seal)?;
    let mut out = EncodedRecord::new_in(alloc);
    out.extend_from_slice(&ENTRY_MAGIC);
    out.extend_from_slice(&ENTRY_FORM.to_le_bytes());
    out.extend_from_slice(&insts.to_le_bytes());
    let len = |n: usize, what: &'static str| u32::try_from(n).map_err(|_| CodeRecordError::Seal(FormError::TooLarge { what }));
    let record_len_at = out.len();
    out.extend_from_slice(&0u32.to_le_bytes());
    let record_start = out.len();
    encode(&sealed, &mut out);
    let record_len = len(out.len() - record_start, "entry's record")?;
    out.as_mut_slice().get_mut(record_len_at..record_start)
        .ok_or(CodeRecordError::Entry(EntryError::Truncated { what: "record's length" }))?
        .copy_from_slice(&record_len.to_le_bytes());
    out.extend_from_slice(&len(declared.len(), "entry's declared instances")?.to_le_bytes());
    for d in declared.iter() {
        out.extend_from_slice(&d.tabled.0.to_le_bytes());
        out.extend_from_slice(&len(d.name.len(), "declared instance's name")?.to_le_bytes());
        out.extend_from_slice(d.name);
    }
    let own = local_statics(names.statics, names.c_statics, alloc);
    put_statics(&own.0, |bytes| out.extend_from_slice(bytes), alloc)
        .map_err(|what| CodeRecordError::Seal(FormError::TooLarge { what }))?;
    // Form 5: the thread-locals, in the same keys form (each one's template is sent before the
    // record, as a static is).
    put_statics(names.tls, |bytes| out.extend_from_slice(bytes), alloc)
        .map_err(|what| CodeRecordError::Seal(FormError::TooLarge { what }))?;
    // Form 6: the vtables' data, ascending by symbol, each once (one vtable named at two sites
    // is one datum: its symbol is its whole identity).
    let vtables = canonical_vtables(vtables);
    out.extend_from_slice(&len(vtables.len(), "entry's vtables")?.to_le_bytes());
    for v in vtables.iter() {
        out.extend_from_slice(&v.symbol.0);
        out.extend_from_slice(&len(v.datum.len(), "vtable's datum")?.to_le_bytes());
        out.extend_from_slice(v.datum);
    }
    out.extend_from_slice(&len(reads.len(), "entry's read list")?.to_le_bytes());
    for (question, answer) in reads.rows() {
        out.extend_from_slice(&len(question.len(), "read-list question")?.to_le_bytes());
        out.extend_from_slice(question);
        out.extend_from_slice(&answer.0);
    }
    Ok((out, attempt))
}

/// AIR preparation and cached record emission must agree on the target and call ABI.
pub(crate) fn portable_selection(isa: Isa) -> DirectIselOpts<'static> {
    DirectIselOpts::new(blaze_emit::opt::portable_machine(isa), CallMode::GotSlot)
}

/// Target [`Machine`] for export, including the host's optional macOS ARM64 features.
pub fn export_machine(isa: Isa) -> Machine {
    let mut machine = blaze_emit::opt::portable_machine(isa);
    if isa.os == Os::MacOs && isa.arch == Arch::Arm64 {
        let (sme, sme2, cssc, sha3) = blaze_sys::host::macos_arm64_optional_features();
        if sme {
            machine.features |= Machine::SME;
        }
        if sme2 {
            machine.features |= Machine::SME2;
        }
        if cssc {
            machine.features |= Machine::CSSC;
        }
        if sha3 {
            machine.features |= Machine::SHA3;
        }
    }
    machine
}

/// Emits a sealed canonical `CodeRecord` for `func` targeting explicit host `machine` features
/// (e.g. `Machine::SME2 | Machine::CSSC | Machine::SHA3` from [`export_machine`]), returning the
/// encoded `CodeRecord` bytes and any `SoftFloat` routines that legalization called.
///
/// Unlike [`make_entry_with_vtables`], this produces raw `CodeRecord` bytes (not an `ENTRY`
/// wrapper for `CodeStore`) so host-specific LTO records stay ephemeral in the export buffer and
/// never pollute portable cached store entries (Rule 25).
pub fn emit_code_record_for_machine<'a, 'd>(
    func: Verified<'_>,
    names: &InstanceNames<'_>,
    routines: crate::front2::builtins_shim::Routines<'d>,
    traps: &[TrapSource],
    machine: blaze_tier::Machine,
    alloc: Alloc<'a>,
) -> Result<(EncodedRecord<'a>, Covariant<'a, CapVec<Declared<'d>>>), CodeRecordError> {
    let (code, extra_declared, _clobbers) = emit_code_record_for_machine_with_abi(
        func,
        names,
        routines,
        traps,
        blaze_emit::OptRecordAbiOpts::for_machine(machine),
        alloc,
    )?;
    Ok((code, extra_declared))
}

/// Emits a sealed canonical `CodeRecord` for `func` with explicit [`blaze_emit::EmitProfile`],
/// Zero-ABI, and bottom-up IPRA options ([`blaze_emit::OptRecordAbiOpts`]), returning the encoded
/// `CodeRecord` bytes, any `SoftFloat` routines called by legalization, and the emitted function's
/// exact [`blaze_tier::CallClobbers`] summary for downstream callers.
///
/// Unlike [`make_entry_with_vtables`], this produces raw `CodeRecord` bytes (not an `ENTRY`
/// wrapper for `CodeStore`) so host-specific LTO records stay ephemeral in the export buffer and
/// never pollute portable cached store entries (Rule 25).
pub fn emit_code_record_for_machine_with_profile_and_abi<'a, 'd>(
    func: Verified<'_>,
    names: &InstanceNames<'_>,
    routines: crate::front2::builtins_shim::Routines<'d>,
    traps: &[TrapSource],
    profile: EmitProfile,
    abi_opts: blaze_emit::OptRecordAbiOpts<'_>,
    alloc: Alloc<'a>,
) -> Result<(EncodedRecord<'a>, Covariant<'a, CapVec<Declared<'d>>>, CallClobbers), CodeRecordError> {
    let (code, extra_declared, clobbers, _attempt) =
        emit_code_record_for_machine_with_profile_and_abi_tracked(
            func, names, routines, traps, profile, abi_opts, alloc,
        )?;
    Ok((code, extra_declared, clobbers))
}

/// [`emit_code_record_for_machine_with_profile_and_abi`] returning `Some(DirectIselAttempt)` for
/// cold AArch64 (`EmitProfile::Fast`) emissions so callers can record exact live `DirectFastIselSink`
/// hit vs unsupported counters (Rule 23).
pub fn emit_code_record_for_machine_with_profile_and_abi_tracked<'a, 'd>(
    func: Verified<'_>,
    names: &InstanceNames<'_>,
    routines: crate::front2::builtins_shim::Routines<'d>,
    traps: &[TrapSource],
    profile: EmitProfile,
    abi_opts: blaze_emit::OptRecordAbiOpts<'_>,
    alloc: Alloc<'a>,
) -> Result<(EncodedRecord<'a>, Covariant<'a, CapVec<Declared<'d>>>, CallClobbers, Option<DirectIselAttempt>), CodeRecordError> {
    let tls = TlsAbi::for_machine(abi_opts.machine);
    let indexed = Routed { names, routines: names.routines() }.indexed(alloc, tls);
    let inst_call_clobbers = if profile == EmitProfile::Fast
        && abi_opts.machine.arch == Arch::Arm64
        && abi_opts.internal_fast_callees.is_empty()
    {
        collect_direct_call_clobbers(func.view(), abi_opts.callee_clobbers, alloc)
    } else {
        Covariant::new(CapVec::new(), alloc)
    };
    let (mut record, called, clobbers, direct_attempt) = if profile == EmitProfile::Fast
        && abi_opts.machine.arch == Arch::Arm64
    {
        let direct_res = if abi_opts.internal_fast_callees.is_empty() {
            try_emit_direct_fast_isel_a64(
                func,
                &indexed,
                traps,
                abi_opts.machine,
                CallMode::GotSlot,
                abi_opts.scratch_order.map(|o| o.gpr),
                abi_opts.preserve_all_cold,
                inst_call_clobbers.as_slice(),
                abi_opts.internal_fast,
                alloc,
            )?
        } else {
            None
        };
        match direct_res {
            Some((rec, _insts, clob)) => (rec, blaze_emit::Called::NONE, clob, Some(DirectIselAttempt::Hit)),
            None => {
                let (rec, _insts, called, clob) =
                    blaze_emit::emit_opt_record_for_machine_with_profile_and_abi(
                        func,
                        &indexed,
                        routines.places(),
                        profile,
                        abi_opts,
                        traps,
                        alloc,
                    )
                    .map_err(|why| routines.refusal(why))?;
                (rec, called, clob, Some(DirectIselAttempt::Unsupported))
            }
        }
    } else {
        let (rec, _insts, called, clob) =
            blaze_emit::emit_opt_record_for_machine_with_profile_and_abi(
                func,
                &indexed,
                routines.places(),
                profile,
                abi_opts,
                traps,
                alloc,
            )
            .map_err(|why| routines.refusal(why))?;
        (rec, called, clob, None)
    };
    let mut extra_declared = Covariant::new(CapVec::new(), alloc);
    for r in called.iter() {
        with alloc = alloc { extra_declared.push(routines.declared(r)?) };
    }
    declare(&mut record, &EntryDeclares::new(extra_declared.as_slice(), names, tls, alloc))
        .map_err(CodeRecordError::Seal)?;
    let sealed = seal(record).map_err(CodeRecordError::Seal)?;
    let mut code = EncodedRecord::new_in(alloc);
    encode(&sealed, &mut code);
    Ok((code, extra_declared, clobbers, direct_attempt))
}

/// Emits a sealed canonical `CodeRecord` for `func` with explicit Zero-ABI, bottom-up IPRA, and
/// 2-tier hot/cold options ([`blaze_emit::OptRecordAbiOpts`]), delegating to
/// [`emit_code_record_for_machine_with_profile_and_abi`] with `abi_opts.emit_profile()`.
pub fn emit_code_record_for_machine_with_abi<'a, 'd>(
    func: Verified<'_>,
    names: &InstanceNames<'_>,
    routines: crate::front2::builtins_shim::Routines<'d>,
    traps: &[TrapSource],
    abi_opts: blaze_emit::OptRecordAbiOpts<'_>,
    alloc: Alloc<'a>,
) -> Result<(EncodedRecord<'a>, Covariant<'a, CapVec<Declared<'d>>>, blaze_tier::CallClobbers), CodeRecordError> {
    emit_code_record_for_machine_with_profile_and_abi(
        func,
        names,
        routines,
        traps,
        abi_opts.emit_profile(),
        abi_opts,
        alloc,
    )
}

/// Foreign statics are resolved by C symbol and have no entry to send.
pub(crate) fn local_statics<'a>(
    statics: &[ItemKey],
    foreign: &[ForeignStatic<'_>],
    alloc: Alloc<'a>,
) -> crate::guarded::Guarded<'a, CapVec<ItemKey>> {
    with alloc = alloc {
        let mut excluded = guard(blaze_hash::cap::Set::with_capacity(foreign.len()), alloc);
        for entry in foreign {
            excluded.0.insert(entry.item);
        }
        let mut own = guard(CapVec::with_capacity(statics.len()), alloc);
        own.0.extend_from_iter(statics.iter().copied().filter(|s| !excluded.0.contains(s)));
        own
    }
}

/// Emit the declared statics block, their count (4), then each item key (16), ascending
/// and each once (a record may name one static at two places). `Err` names what is too large.
pub(crate) fn put_statics(statics: &[ItemKey], mut write: impl FnMut(&[u8]), alloc: Alloc<'_>) -> Result<(), &'static str> {
    let mut sorted = with alloc = alloc { guard(CapVec::from_slice(statics), alloc) };
    sorted.0.sort_unstable();
    dedup_sorted(&mut sorted.0);
    let count = u32::try_from(sorted.0.len()).map_err(|_| "entry's declared statics")?;
    write(&count.to_le_bytes());
    for item in sorted.0.iter() {
        write(&item.0.to_le_bytes());
    }
    Ok(())
}

const GETTER_DOMAIN: &str = "blaze-ladder thread-local getter body 2";

/// How a walk's [`Met`] names the thread-local getter.
pub const GETTER_NAME: &str = "the thread-local getter";

/// The thread-local getter's own key parts. One function a program, made by blaze-build's
/// `tls::index::getter` from no text: its body digest is that generator's form (the domain,
/// stepped when `tls::index::getter` changes) and the C functions it calls
/// (`tls::index::GETTER_IMPORTS`); it has no ground facts. Every record that touches a
/// thread-local calls it by [`tls_getter_symbol`], so it is a program part the record walk
/// makes once (run.rs `build_from`), not an instance a caller declares. Its twin for the key's
/// destructor is `crate::tls_index::ender_parts`.
pub fn getter_parts() -> KeyParts {
    let mut body = Hasher::new(GETTER_DOMAIN);
    for name in tls::index::GETTER_IMPORTS {
        body.part(name.as_bytes());
    }
    let mut ground = Hasher::new(GETTER_DOMAIN);
    ground.part(b"no ground facts");
    KeyParts { symbol: tls_getter_symbol(), body: body.finish(), ground: ground.finish() }
}

/// The thread-local getter's entry: its LIR emitted with its calls named as the C functions
/// they are, declaring no instance.
pub fn make_getter_entry<'a>(isa: Isa, alloc: Alloc<'a>) -> Result<EncodedRecord<'a>, CodeRecordError> {
    let func = tls::index::getter(alloc).map_err(CodeRecordError::Getter)?;
    let funcs = tls::index::GETTER_IMPORTS.map(Callee::C);
    let names = InstanceNames { funcs: &funcs, statics: &[], c_statics: &[], vtables: &[], tls: &[] };
    let mut declared = Covariant::new(CapVec::new(), alloc);
    make_entry(func.verified(), &names, crate::front2::builtins_shim::Routines::NONE, &mut declared, isa, alloc)
}

/// Why an entry's bytes do not read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EntryError {
    /// Not an entry: its first bytes are not [`ENTRY_MAGIC`].
    Magic,
    /// An entry of another form version (an old store): refused, never misread.
    Form { found: u32 },
    /// The entry ends inside a part (`what`).
    Truncated { what: &'static str },
    /// Bytes after the last read-list row.
    Trailing,
    /// Read-list rows not sorted by question, or one question twice.
    ReadsOrder,
    /// The record inside does not read.
    Record(FormError),
    /// The instructions' length is past the record's code.
    Instructions(AddressWord),
    /// The declared statics are not ascending, or one comes twice.
    StaticsOrder,
    /// A static's entry holds a datum that does not read (blaze-code datum.rs).
    Datum(blaze_code::datum::DatumError),
    /// The entry's vtables are not ascending by symbol, or one comes twice.
    VtablesOrder,
    /// A vtable's datum in a code entry does not read (blaze-code datum.rs).
    VtableDatum(blaze_code::datum::DatumError),
}

impl fmt::Display for EntryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let rule = "a code record's entry (blaze-ladder code_records.rs `make_entry`)";
        match *self {
            EntryError::Magic => write!(f, "not {rule}: its first bytes are not the entry's magic"),
            EntryError::Form { found } => write!(f, "{rule} of form {found}, and this blaze reads form {ENTRY_FORM}: the store is from another blaze"),
            EntryError::Truncated { what } => write!(f, "{rule} ends inside its {what}"),
            EntryError::Trailing => write!(f, "{rule} has bytes after its last read-list row"),
            EntryError::ReadsOrder => write!(f, "{rule}'s read list is not sorted by question, each once"),
            EntryError::Record(why) => write!(f, "{rule}'s record does not read: {why}"),
            EntryError::Instructions(why) => write!(f, "{rule}: {why}"),
            EntryError::StaticsOrder => write!(f, "{rule}'s declared statics are not ascending by item key, each once"),
            EntryError::Datum(why) => write!(f, "a static's entry (code_records.rs `statics::make_static_entry`) holds a datum that does not read: {why}"),
            EntryError::VtablesOrder => write!(f, "{rule}'s vtables are not ascending by symbol, each once"),
            EntryError::VtableDatum(why) => write!(f, "{rule} holds a vtable's datum that does not read: {why}"),
        }
    }
}

impl std::error::Error for EntryError {}

/// An entry read in place.
#[derive(Clone, Copy)]
pub struct EntryView<'b> {
    pub insts: u32,
    pub record: RecordView<'b>,
    /// The declared instances' bytes (checked whole by [`EntryView::read`]).
    declared: &'b [u8],
    count: u32,
    /// The declared statics' item keys, 16 bytes each (checked ascending by [`EntryView::read`]).
    statics: &'b [u8],
    /// The declared thread-locals' item keys, in the statics' form.
    thread_locals: &'b [u8],
    /// The vtables' rows' bytes (checked whole, in order, each datum read, by [`EntryView::read`]).
    vtables: &'b [u8],
    vtables_count: u32,
    /// The read list's rows' bytes (checked whole and in order by [`EntryView::read`]).
    reads: &'b [u8],
    reads_count: u32,
}

#[derive(Clone)]
struct Cursor<'b> {
    bytes: &'b [u8],
    at: usize,
}

/// A resumable cursor over the canonical read-list rows of an entry or LIR stub.
#[derive(Clone)]
pub struct ReadRows<'b> {
    cursor: Cursor<'b>,
    remaining: u32,
}

impl<'b> ReadRows<'b> {
    pub(crate) fn new(bytes: &'b [u8], remaining: u32) -> Self {
        Self { cursor: Cursor { bytes, at: 0 }, remaining }
    }
}

impl<'b> Iterator for ReadRows<'b> {
    type Item = Result<(&'b [u8], ContentId), EntryError>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.remaining == 0 {
            return None;
        }
        self.remaining -= 1;
        Some(self.cursor.read_row())
    }
}

/// A 16-byte little-endian item key.
fn key_of(bytes: &[u8]) -> u128 {
    let mut wide = [0u8; 16];
    wide.copy_from_slice(bytes);
    u128::from_le_bytes(wide)
}

/// Each item key of a checked statics block, in order.
fn each_key(block: &[u8], mut each: impl FnMut(ItemKey)) {
    for key in block.chunks_exact(16) {
        each(ItemKey(key_of(key)));
    }
}

impl<'b> Cursor<'b> {
    fn take(&mut self, n: usize, what: &'static str) -> Result<&'b [u8], EntryError> {
        let end = self.at.checked_add(n).ok_or(EntryError::Truncated { what })?;
        let out = self.bytes.get(self.at..end).ok_or(EntryError::Truncated { what })?;
        self.at = end;
        Ok(out)
    }
    fn u32(&mut self, what: &'static str) -> Result<u32, EntryError> {
        let b = self.take(4, what)?;
        Ok(u32::from_le_bytes(b.try_into().map_err(|_| EntryError::Truncated { what })?))
    }
    fn size(&mut self, what: &'static str) -> Result<usize, EntryError> {
        usize::try_from(self.u32(what)?).map_err(|_| EntryError::Truncated { what })
    }
    fn declared(&mut self) -> Result<Declared<'b>, EntryError> {
        let key = key_of(self.take(16, "declared instance's fn")?);
        let len = self.size("declared instance's name length")?;
        let name = self.take(len, "declared instance's name")?;
        Ok(Declared { tabled: ItemKey(key), name })
    }
    /// The declared instances' block: the count, then each row checked; (its bytes, count).
    fn declared_block(&mut self) -> Result<(&'b [u8], u32), EntryError> {
        let count = self.u32("count of declared instances")?;
        let start = self.at;
        for _ in 0..count {
            self.declared()?;
        }
        let block = self.bytes.get(start..self.at).ok_or(EntryError::Truncated { what: "declared instances" })?;
        Ok((block, count))
    }
    /// The declared statics' block ([`put_statics`]): the count, then the keys, checked
    /// ascending and each once; their bytes.
    fn statics_block(&mut self) -> Result<&'b [u8], EntryError> {
        let count = self.size("count of declared statics")?;
        let keys = self.take(count.checked_mul(16).ok_or(EntryError::Truncated { what: "declared statics" })?, "declared statics")?;
        let mut last: Option<u128> = None;
        for key in keys.chunks_exact(16) {
            let key = key_of(key);
            if last.is_some_and(|before| before >= key) {
                return Err(EntryError::StaticsOrder);
            }
            last = Some(key);
        }
        Ok(keys)
    }
    /// One vtable row: its symbol and its datum, read (`DatumView::read`).
    fn vtable(&mut self) -> Result<(Symbol, blaze_code::datum::DatumView<'b>), EntryError> {
        let mut symbol = [0u8; 32];
        symbol.copy_from_slice(self.take(32, "vtable's symbol")?);
        let len = self.size("vtable's datum length")?;
        let datum = blaze_code::datum::DatumView::read(self.take(len, "vtable's datum")?).map_err(EntryError::VtableDatum)?;
        Ok((Symbol(symbol), datum))
    }
    fn read_row(&mut self) -> Result<(&'b [u8], ContentId), EntryError> {
        let len = self.size("read-list question's length")?;
        let question = self.take(len, "read-list question")?;
        let mut answer = [0u8; 32];
        answer.copy_from_slice(self.take(32, "read-list answer")?);
        Ok((question, ContentId(answer)))
    }
}

impl<'b> EntryView<'b> {
    /// Reads `bytes` as an entry: the form, the record (`CodeView::read`), the instructions'
    /// length against its code, and every declared instance.
    pub fn read(bytes: &'b [u8]) -> Result<EntryView<'b>, EntryError> {
        Self::read_pinned(bytes, None)
    }

    /// Only the exact nested record can reuse a proof. The enclosing entry's
    /// framing, declarations, vtables and read list are checked independently.
    pub fn read_pinned(
        bytes: &'b [u8], proof: Option<blaze_tier::record::VerifiedRecordBytes<'b>>,
    ) -> Result<EntryView<'b>, EntryError> {
        let mut c = Cursor { bytes, at: 0 };
        if c.take(8, "magic")? != ENTRY_MAGIC {
            return Err(EntryError::Magic);
        }
        let form = c.u32("form")?;
        if form != ENTRY_FORM {
            return Err(EntryError::Form { found: form });
        }
        let insts = c.u32("instructions' length")?;
        let len = c.size("record's length")?;
        let nested = c.take(len, "record")?;
        let record = match proof {
            Some(verified) if core::ptr::eq(verified.bytes(), nested) => blaze_tier::record::read_preverified(verified),
            Some(_) => Err(FormError::Digest),
            None => read_record(nested),
        }.map_err(EntryError::Record)?;
        if usize::try_from(insts).unwrap_or(usize::MAX) > record.code().len() {
            return Err(EntryError::Instructions(AddressWord::Instructions {
                insts,
                code: u32::try_from(record.code().len()).unwrap_or(u32::MAX),
            }));
        }
        let (declared, count) = c.declared_block()?;
        let statics = c.statics_block()?;
        let thread_locals = c.statics_block()?;
        let vtables_count = c.u32("count of vtables")?;
        let vtables_start = c.at;
        let mut last_vtable: Option<[u8; 32]> = None;
        for _ in 0..vtables_count {
            let (symbol, _) = c.vtable()?;
            if last_vtable.is_some_and(|before| before >= symbol.0) {
                return Err(EntryError::VtablesOrder);
            }
            last_vtable = Some(symbol.0);
        }
        let vtables = bytes.get(vtables_start..c.at).ok_or(EntryError::Truncated { what: "vtables" })?;
        let reads_count = c.u32("count of read-list rows")?;
        let reads_start = c.at;
        let mut last: Option<&[u8]> = None;
        for _ in 0..reads_count {
            let (question, _) = c.read_row()?;
            if last.is_some_and(|before| before >= question) {
                return Err(EntryError::ReadsOrder);
            }
            last = Some(question);
        }
        if c.at != bytes.len() {
            return Err(EntryError::Trailing);
        }
        let reads = bytes.get(reads_start..).ok_or(EntryError::Truncated { what: "read list" })?;
        Ok(EntryView { insts, record, declared, count, statics, thread_locals, vtables, vtables_count, reads, reads_count })
    }

    /// Each vtable the entry carries: its symbol and its datum, ascending by symbol.
    pub fn each_vtable<E>(&self, mut each: impl FnMut(Symbol, blaze_code::datum::DatumView<'b>) -> Result<(), E>, malformed: impl Fn(EntryError) -> E) -> Result<(), E> {
        let mut c = Cursor { bytes: self.vtables, at: 0 };
        for _ in 0..self.vtables_count {
            let (symbol, datum) = c.vtable().map_err(&malformed)?;
            each(symbol, datum)?;
        }
        Ok(())
    }

    /// Each static the record names, by item key, ascending.
    pub fn each_static(&self, each: impl FnMut(ItemKey)) {
        each_key(self.statics, each);
    }

    /// Each thread-local the record names, by item key, ascending.
    pub fn each_thread_local(&self, each: impl FnMut(ItemKey)) {
        each_key(self.thread_locals, each);
    }

    /// The count of read-list rows.
    pub fn reads_count(&self) -> u32 {
        self.reads_count
    }

    /// Bytes occupied by the trailing count and canonical read rows.
    pub(crate) fn read_trailer_len(&self) -> usize {
        4 + self.reads.len()
    }

    /// Each read-list row (question, answer digest), in the entry's order.
    pub fn reads(&self) -> ReadRows<'b> {
        ReadRows::new(self.reads, self.reads_count)
    }

    /// The count of declared instances.
    pub fn declared_count(&self) -> u32 {
        self.count
    }

    /// Each declared instance, in the entry's order, passed to `each`.
    pub fn each_declared<E>(&self, mut each: impl FnMut(Declared<'b>) -> Result<(), E>, malformed: impl Fn(EntryError) -> E) -> Result<(), E> {
        let mut c = Cursor { bytes: self.declared, at: 0 };
        for _ in 0..self.count {
            each(c.declared().map_err(&malformed)?)?;
        }
        Ok(())
    }

    /// The record's instructions checked to hold no address word (blaze-emit
    /// `no_address_word`); the count of its sites.
    pub fn no_address_word(&self) -> Result<usize, AddressWord> {
        no_address_word(&self.record, self.insts)
    }
}

/// Why the store refused a write or a read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StoreError {
    /// A second, different value put under `key`: the key missed an input (rule 21).
    TwoValues { key: CodeKey },
    /// The store's own failure, named by its implementation (`what`) for `key`.
    Failed { key: CodeKey, what: &'static str },
}

impl fmt::Display for StoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            StoreError::TwoValues { key } => write!(f, "a second, different code record under key {key}: two values under one key means the key missed an input (rule 21)"),
            StoreError::Failed { key, what } => write!(f, "the code store failed for key {key}: {what}"),
        }
    }
}

impl std::error::Error for StoreError {}

/// Where code records are kept by key: the run's parent implements it over the home's packs.
///
/// Two forms. A PLAIN entry is put under its key once ([`CodeStore::put`]): the thread-local
/// getter and ender, made from no text, read nothing beyond their keys and are never stale. An
/// instance's entry has a read list and may be stale after an edit its key does not cover: it
/// is put under its CONTENT key ([`content_key`]), and its code key is a POINTER naming that
/// content key ([`CodeStore::point`]), replaced when the entry is built again. Two different
/// values under one plain key stay [`StoreError::TwoValues`], the alarm that a key missed an
/// input (rule 21).
///
/// Every write says its [`CodeClass`]: which root keeps it after the command (blaze-cli
/// store/roots.rs), so std's compiled code outlives any one program's root.
pub trait CodeStore {
    /// The entry under `key`, if any.
    fn get(&self, key: CodeKey) -> Result<Option<&[u8]>, StoreError>;
    /// Decode the exact bytes returned by `get`. Stores without immutable pins
    /// always take the full untrusted reader.
    fn read_entry<'a>(&'a self, _under: CodeKey, bytes: &'a [u8]) -> Result<EntryView<'a>, EntryError> {
        EntryView::read(bytes)
    }
    /// Writes `bytes` under `key` once, as a record of `class`; equal bytes again are no write;
    /// different bytes are [`StoreError::TwoValues`].
    fn put(&mut self, class: CodeClass, key: CodeKey, bytes: &[u8]) -> Result<(), StoreError>;
    /// The content key the pointer `key` names, if any.
    fn pointed(&self, key: CodeKey) -> Result<Option<CodeKey>, StoreError>;
    /// The pointer `key` names `content` from now on, whatever it named before; both of `class`.
    fn point(&mut self, class: CodeClass, key: CodeKey, content: CodeKey) -> Result<(), StoreError>;
}

/// The lifetime class of a code record: what keeps it after the command that made it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CodeClass {
    /// Made from the toolchain alone (every item of its instance name is of a toolchain crate,
    /// or it is made from no text at all: the thread-local getter and ender): kept by the
    /// toolchain's root, whichever program reached it.
    Toolchain,
    /// Anything else: kept by the program root of the run that reached it.
    Program,
}

const CONTENT_DOMAIN: &str = "blaze-ladder code entry content 1";

/// The key an instance's entry is put under: the digest of its bytes, so two entries never
/// share one.
pub fn content_key(entry: &[u8]) -> CodeKey {
    CodeKey(ContentId::of(CONTENT_DOMAIN, entry))
}

/// The entry `key` names: through its pointer when it is one, else the plain entry under it.
/// A pointer naming no entry is the store's failure, named.
pub fn entry_of(store: &dyn CodeStore, key: CodeKey) -> Result<Option<&[u8]>, StoreError> {
    Ok(entry_under(store, key)?.map(|(_, bytes)| bytes))
}

/// Preserve the resolved key for proof lookup even when the selector moves.
pub fn entry_under(store: &dyn CodeStore, key: CodeKey) -> Result<Option<(CodeKey, &[u8])>, StoreError> {
    match store.pointed(key)? {
        Some(content) => match store.get(content)? {
            Some(bytes) => Ok(Some((content, bytes))),
            None => Err(StoreError::Failed { key, what: "a code key's pointer names a content key with no entry" }),
        },
        None => Ok(store.get(key)?.map(|bytes| (key, bytes))),
    }
}

/// The in-memory [`CodeStore`]: entries and pointers sorted by key in the caller's allocator.
pub struct MemoryStore<'a> {
    rows: Covariant<'a, CapVec<(CodeKey, Covariant<'a, CapVec<u8>>)>>,
    pointers: Covariant<'a, CapVec<(CodeKey, CodeKey)>>,
    /// Writes made (equal rewrites are not counted).
    pub puts: usize,
}

impl<'a> MemoryStore<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> MemoryStore<'a> {
        MemoryStore {
            rows: Covariant::new(CapVec::new(), alloc),
            pointers: Covariant::new(CapVec::new(), alloc),
            puts: 0,
        }
    }

    /// The count of entries.
    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }
}

impl CodeStore for MemoryStore<'_> {
    fn get(&self, key: CodeKey) -> Result<Option<&[u8]>, StoreError> {
        match self.rows.binary_search_by(|row| row.0.cmp(&key)) {
            Ok(at) => {
                let row = self.rows.as_slice().get(at).ok_or(StoreError::Failed { key, what: "invalid entry index" })?;
                Ok(Some(row.1.as_slice()))
            }
            Err(_) => Ok(None),
        }
    }

    /// The class says nothing to a store kept in memory: everything it holds goes at its drop.
    fn put(&mut self, _class: CodeClass, key: CodeKey, bytes: &[u8]) -> Result<(), StoreError> {
        match self.rows.binary_search_by(|row| row.0.cmp(&key)) {
            Ok(at) if self.rows.as_slice().get(at).is_some_and(|row| row.1.as_slice() == bytes) => Ok(()),
            Ok(_) => Err(StoreError::TwoValues { key }),
            Err(at) => {
                let alloc = self.rows.get().1;
                with alloc = alloc {
                    let value = Covariant::new(CapVec::from_slice(bytes), alloc);
                    self.rows.insert_shift(at, (key, value));
                }
                Ok(())
            }
        }
    }

    fn pointed(&self, key: CodeKey) -> Result<Option<CodeKey>, StoreError> {
        match self.pointers.binary_search_by(|row| row.0.cmp(&key)) {
            Ok(at) => {
                let row = self.pointers.as_slice().get(at).ok_or(StoreError::Failed { key, what: "invalid pointer index" })?;
                Ok(Some(row.1))
            }
            Err(_) => Ok(None),
        }
    }

    fn point(&mut self, _class: CodeClass, key: CodeKey, content: CodeKey) -> Result<(), StoreError> {
        match self.pointers.binary_search_by(|row| row.0.cmp(&key)) {
            Ok(at) => {
                let row = self.pointers.as_mut_slice().get_mut(at)
                    .ok_or(StoreError::Failed { key, what: "invalid pointer index" })?;
                if row.1 != content {
                    row.1 = content;
                    self.puts += 1;
                }
            }
            Err(at) => {
                with alloc = self.pointers.get().1 {
                    self.pointers.insert_shift(at, (key, content));
                }
                self.puts += 1;
            }
        }
        Ok(())
    }
}

/// One instance the record walk met.
#[derive(Clone, Debug)]
pub struct Met {
    pub symbol: Symbol,
    pub key: CodeKey,
    /// The instance's own parts of its key, kept to say which part moved when a key did.
    pub parts: KeyParts,
    /// The fn it is tabled as, as the program names it.
    pub function: Box<str>,
    /// Whether its entry was found in the store (else made and put).
    pub found: bool,
}

/// One instance a census walk hands over ([`LirSeen::seen`]): its LIR exactly as
/// [`make_entry`] would get it, the names of what it references, the soft-float routines bound
/// after its own references (as [`make_entry`]'s `routines`), and the declaration of every
/// target its code can name ([`instance_declares`]), so a receiver that emits the tier record
/// form (`blaze_tier::record::MAGIC`) declares its targets as the run path will (`blaze_tier::record::declare`
/// before the seal, D106). The declarations are the receiver's to keep.
pub struct SeenInstance<'s> {
    /// As the program names it.
    pub function: &'s str,
    pub symbol: Symbol,
    pub func: Verified<'s>,
    pub names: &'s InstanceNames<'s>,
    pub routines: blaze_tier::RoutinePlaces,
    pub declares: crate::declared_names::DeclaredNames<'static>,
}

/// Every target one instance's code can name, declared (D106, blaze-tier record/declared.rs):
/// the instances it reaches (`reached`, the rows [`make_entry`] gets as `declared`); its
/// statics, a foreign one excepted (a C name, declared by no row); its vtables (`vtables`, the
/// build's, each by its principal and `symbols::vtable_trees`, as `names.vtables` names them);
/// its thread-locals and the program's thread-local runtime; and every soft-float routine
/// `routines` binds. A row whose target the record does not name is never written
/// (`blaze_tier::record::declare` takes only its targets' rows), so declaring all of them is
/// exact, not a guess at what the emitter calls.
pub fn instance_declares(
    reached: &[Declared<'_>],
    names: &InstanceNames<'_>,
    vtables: &[blaze_build::vtable::VtableRef],
    ground: blaze_typeck::PTys<'_>,
    routines: &crate::front2::builtins_shim::Routines<'_>,
    alloc: Alloc<'static>,
) -> Result<crate::declared_names::DeclaredNames<'static>, CodeRecordError> {
    let large = |_| CodeRecordError::Seal(FormError::TooLarge { what: "an instance's declared names" });
    let mut d = crate::declared_names::DeclaredNames::new_in(alloc);
    for row in reached {
        d.instance(row.tabled, row.name).map_err(large)?;
    }
    for r in blaze_lir::legalize::SoftFloat::ALL {
        if routines.places().place(r).is_some() {
            let row = routines.declared(r)?;
            d.instance(row.tabled, row.name).map_err(large)?;
        }
    }
    let own = local_statics(names.statics, names.c_statics, alloc);
    for &s in own.0.iter() {
        d.static_item(s).map_err(large)?;
    }
    let mut trees = guard(CapVec::new(), alloc);
    for &table in vtables {
        trees.0.clear();
        with alloc = alloc {
            vtable_trees(table, ground, &mut trees.0).map_err(CodeRecordError::Symbol)?;
        }
        d.vtable(table.principal, &trees.0, alloc).map_err(large)?;
    }
    for &t in names.tls {
        d.thread_local(t).map_err(large)?;
    }
    d.tls_runtime().map_err(large)?;
    d.finish();
    Ok(d)
}

/// What a census walk ([`RecordRun::census`]) hands each instance it builds to, in the walk's
/// order, IN PLACE of making its record: the instance's LIR exactly as [`make_entry`] would get
/// it, and the names of what it references. The census emits it itself (examples/fast_census.rs:
/// every tier over every reached body); the walk puts nothing in the store for it.
pub trait LirSeen {
    /// One instance, as [`SeenInstance`] says.
    fn seen(&mut self, instance: SeenInstance<'_>);
}

/// A record walk's state (run.rs `build_records`): the store, what the records are built for,
/// and what was met.
pub struct RecordRun<'s> {
    pub store: &'s mut dyn CodeStore,
    pub builder: Builder,
    /// Each instance met, in the walk's order.
    pub met: std::vec::Vec<Met>,
    /// A census walk's receiver ([`LirSeen`]): `None` on the run path, which makes every record.
    pub seen: Option<&'s mut dyn LirSeen>,
    /// What the instance being built read beyond its key ([`reads::Recorded`]), cleared before
    /// each build and sealed into its entry.
    pub reads: reads::ReadLog<'static>,
    /// Entries found and then built again because a read-list row answered otherwise.
    pub stale: usize,
}

impl<'s> RecordRun<'s> {
    /// A walk over `store` for `builder`, refused when the builder names a tier whose emitter
    /// does not make entries ([`Builder::emits`]). `alloc` holds its read log
    /// ([`reads::ReadLog`]), kept across the walk's builds.
    pub fn new_in(store: &'s mut dyn CodeStore, builder: Builder, alloc: Alloc<'static>) -> Result<RecordRun<'s>, NotEmitting> {
        RecordRun::planted(store, builder, reads::ReadPlant::None, alloc)
    }

    /// [`RecordRun::new_in`] for the callers outside blaze-ladder not yet handing an allocator
    /// (tools/switches.txt: blaze-cli src/code_store_tests.rs).
    pub fn new(store: &'s mut dyn CodeStore, builder: Builder) -> Result<RecordRun<'s>, NotEmitting> {
        RecordRun::new_in(store, builder, Alloc::global())
    }

    /// [`RecordRun::new_in`] with `plant` in its recorder.
    pub fn planted(store: &'s mut dyn CodeStore, builder: Builder, plant: reads::ReadPlant, alloc: Alloc<'static>) -> Result<RecordRun<'s>, NotEmitting> {
        Ok(RecordRun { store, builder: builder.emits()?, met: std::vec::Vec::new(), seen: None, reads: reads::ReadLog::new(plant, alloc), stale: 0 })
    }

    /// A census walk: as [`RecordRun::new_in`], but each instance built is handed to `seen` and
    /// no record is made for it (the thread-local getter and ender, made from no text, still
    /// are).
    pub fn census_in(store: &'s mut dyn CodeStore, builder: Builder, seen: &'s mut dyn LirSeen, alloc: Alloc<'static>) -> Result<RecordRun<'s>, NotEmitting> {
        Ok(RecordRun { store, builder: builder.emits()?, met: std::vec::Vec::new(), seen: Some(seen), reads: reads::ReadLog::new(reads::ReadPlant::None, alloc), stale: 0 })
    }

    /// [`RecordRun::census_in`] for the callers outside blaze-ladder not yet handing an
    /// allocator (tools/switches.txt: blaze-rung-tiers tests/rung_tiers.rs).
    pub fn census(store: &'s mut dyn CodeStore, builder: Builder, seen: &'s mut dyn LirSeen) -> Result<RecordRun<'s>, NotEmitting> {
        RecordRun::census_in(store, builder, seen, Alloc::global())
    }

    /// The special record `which` (run/special.rs: the shim, the getter, the ender): found in
    /// the store, or made and put, by the one find-or-make (`special::make_special`); met under
    /// its name. `alloc` is the caller's scratch for the entry until it is put.
    pub fn special(&mut self, which: crate::run::special::Special<'_>, alloc: Alloc<'_>) -> Result<(), CodeRecordError> {
        let made = crate::run::special::make_special(which, &self.builder, &mut *self.store, alloc)?;
        self.met.push(Met { symbol: made.symbol, key: made.key, parts: made.parts, function: Box::from(which.name()), found: made.found });
        Ok(())
    }

    /// The thread-local getter's entry ([`getter_parts`]): found in the store, or made and put;
    /// met as [`GETTER_NAME`]. `alloc` is the caller's scratch for the entry until it is put.
    pub fn getter(&mut self, alloc: Alloc<'_>) -> Result<(), CodeRecordError> {
        self.special(crate::run::special::Special::Getter, alloc)
    }

    /// Instances whose entries were made by this walk.
    pub fn made(&self) -> usize {
        self.met.iter().filter(|m| !m.found).count()
    }

    /// Instances whose entries were found.
    pub fn found(&self) -> usize {
        self.met.iter().filter(|m| m.found).count()
    }

    /// `built M of N: F found`, the line a run prints for its records.
    pub fn summary(&self) -> std::string::String {
        let (made, found, all) = (self.made(), self.found(), self.met.len());
        match made {
            0 => std::format!("built 0 of {all}: all found"),
            _ => std::format!("built {made} of {all}: {found} found"),
        }
    }
}

#[cfg(test)]
mod entry_tests {
    use super::{
        DirectIselAttempt, EntryView, InstanceNames, ItemKey, RecordView, Space, emit_code_record_for_machine,
        emit_code_record_for_machine_with_profile_and_abi_tracked, export_machine, make_entry, make_getter_entry,
        read_record, statics, tls_desc_symbol, tls_getter_symbol, tls_symbol,
    };
    use crate::front2::builtins_shim::Routines;
    use crate::tls_index::make_ender_entry;
    use blaze_emit::{Arch, EmitProfile, Isa, Machine, OptRecordAbiOpts, Os};
    use blaze_lir::builder::{MemAttrs, Param, Variadic};
    use blaze_lir::func::Conv;
    use blaze_lir::{BlockKind, Builder, Flags, IntCond, Scalar, Ty};

    #[test]
    fn indexed_static_names_keep_first_binding_and_local_order() {
        use super::{ForeignStatic, ItemKey, Named, Names, Outside, Routed, local_statics, static_symbol};

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let statics = [ItemKey(4), ItemKey(3), ItemKey(2), ItemKey(1), ItemKey(3)];
        let c_statics = [
            ForeignStatic { item: ItemKey(3), name: "first", weak: true },
            ForeignStatic { item: ItemKey(1), name: "strong", weak: false },
            ForeignStatic { item: ItemKey(3), name: "late", weak: false },
        ];
        let names = InstanceNames { funcs: &[], statics: &statics, c_statics: &c_statics, vtables: &[], tls: &[] };
        let indexed = Routed { names: &names, routines: names.routines() }.indexed(alloc, super::TlsAbi::Indexed);
        assert_eq!(indexed.name(Outside::Static(0)), Some(Named::Symbol(static_symbol(ItemKey(4)))));
        assert_eq!(indexed.name(Outside::Static(1)), Some(Named::WeakC("first")));
        assert_eq!(indexed.name(Outside::Static(3)), Some(Named::C("strong")));
        assert_eq!(indexed.name(Outside::Static(4)), Some(Named::WeakC("first")));
        assert_eq!(indexed.name(Outside::Static(5)), None);
        let own = local_statics(&statics, &c_statics, alloc);
        assert_eq!(own.0.as_slice(), &[ItemKey(4), ItemKey(2)]);
    }

    #[test]
    fn windows_arm64_records_name_the_msvc_target() {
        let isa = Isa { arch: Arch::Arm64, os: Os::Windows, lse: false };
        assert_eq!(super::triple(isa), "aarch64-pc-windows-msvc");
    }

    #[test]
    fn arm64_tls_targets_match_the_runtime_in_cached_and_export_records() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut builder = Builder::new_in(64, alloc);
        let sig = builder.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::PTR)]);
        builder.set_signature(sig);
        let tls = builder.reference(blaze_lir::func::RefKind::Tls, 0);
        let entry = builder.create_block(BlockKind::Normal);
        builder.begin(entry);
        let ptr = builder.tls_addr(tls);
        builder.ret(&[ptr]);
        let func = crate::must_ok(builder.finish_verified(), "verified TLS address");
        let item = ItemKey(1);
        let names = InstanceNames { funcs: &[], statics: &[], c_statics: &[], vtables: &[], tls: &[item] };

        for os in [Os::Windows, Os::Linux] {
            let isa = Isa { arch: Arch::Arm64, os, lse: false };
            let check = |view: &RecordView<'_>| {
                let has = |space, symbol| (0..view.targets()).any(|i| {
                    let target = view.target(i);
                    target.space == space && target.symbol == symbol
                });
                assert!(has(Space::Tls, tls_symbol(item)));
                assert_eq!(has(Space::Static, blaze_code::tls::windows_descriptor()), os == Os::Windows);
                assert!(!has(Space::Static, blaze_code::tls::windows_hosted_descriptor()));
                assert_eq!(has(Space::Static, tls_desc_symbol()), os != Os::Windows);
                assert_eq!(has(Space::Func, tls_getter_symbol()), os != Os::Windows);
            };
            let mut declared = super::Covariant::new(super::CapVec::new(), alloc);
            let entry = crate::must_ok(make_entry(
                func.verified(), &names, Routines::NONE, &mut declared, isa, alloc,
            ), "cached TLS record");
            check(&crate::must_ok(EntryView::read(entry.as_slice()), "decoded TLS entry").record);
            let (code, _) = crate::must_ok(emit_code_record_for_machine(
                func.verified(), &names, Routines::NONE, &[], export_machine(isa), alloc,
            ), "export TLS record");
            check(&crate::must_ok(read_record(&code), "decoded TLS export"));
        }

        let isa = Isa { arch: Arch::Arm64, os: Os::Windows, lse: false };
        let mut declared = super::Covariant::new(super::CapVec::new(), alloc);
        let (entry, _) = crate::must_ok(super::make_body_entry_with_vtables(
            super::CodeBody::Lir(func.verified()), &names, &mut [],
            Routines::NONE, &mut declared, &super::ReadList::empty(alloc),
            &[], isa, true, alloc,
        ), "cached hosted TLS record");
        let view = crate::must_ok(EntryView::read(entry.as_slice()), "decoded hosted TLS entry").record;
        let has = |space, symbol| (0..view.targets()).any(|i| {
            let target = view.target(i);
            target.space == space && target.symbol == symbol
        });
        assert!(has(Space::Tls, tls_symbol(item)));
        assert!(has(Space::Static, blaze_code::tls::windows_hosted_descriptor()));
        assert!(!has(Space::Static, blaze_code::tls::windows_descriptor()));
        assert!(!has(Space::Func, tls_getter_symbol()));
    }

    #[test]
    fn aarch64_vector_predicate_select_uses_the_direct_selector() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut builder = Builder::new_in(64, alloc);
        let sig = builder.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
        builder.set_signature(sig);
        let entry = builder.create_block(BlockKind::Normal);
        builder.begin(entry);
        let lhs = builder.param(Ty::PTR);
        let rhs = builder.param(Ty::PTR);
        let ty = crate::must_some(Ty::vector(Scalar::I64, 2), "two i64 lanes");
        let lhs = builder.load(ty, Flags::NONE, lhs, 0, MemAttrs::aligned(0));
        let rhs = builder.load(ty, Flags::NONE, rhs, 0, MemAttrs::aligned(0));
        let lanes = builder.icmp(IntCond::Sgt, lhs, rhs);
        let selected = builder.select(Flags::NONE, lanes, lhs, rhs);
        let result = builder.extract(selected, 1);
        builder.ret(&[result]);
        let func = crate::must_ok(builder.finish_verified(), "verified vector select");

        let machine = Machine { arch: Arch::Arm64, os: blaze_tier::Os::MacOs, features: 0 };
        let names = InstanceNames { funcs: &[], statics: &[], c_statics: &[], vtables: &[], tls: &[] };
        let (record, _, _, attempt) = crate::must_ok(emit_code_record_for_machine_with_profile_and_abi_tracked(
            func.verified(), &names, Routines::NONE, &[], EmitProfile::Fast,
            OptRecordAbiOpts::for_machine_fast(machine), alloc,
        ), "direct selector emits the vector-predicate function");
        assert_eq!(attempt, Some(DirectIselAttempt::Hit));
        assert!(!crate::must_ok(read_record(&record), "sealed AArch64 record").code().is_empty());
    }

    #[test]
    fn x86_64_entries_emit_and_decode_as_bzcode10() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let x64_isa = Isa { arch: Arch::X86_64, lse: false, os: Os::Linux };

        let getter = crate::must_ok(make_getter_entry(x64_isa, alloc), "x86-64 TLS getter entry must emit");
        let getter_view = crate::must_ok(EntryView::read(getter.as_slice()), "x86-64 TLS getter entry must decode");
        let proof = getter_view.record.verified_bytes();
        let reopened = crate::must_ok(EntryView::read_pinned(getter.as_slice(), Some(proof)), "same record reopens");
        assert!(core::ptr::eq(reopened.record.bytes(), proof.bytes()));
        assert!(EntryView::read_pinned(&getter.as_slice()[..getter.len() - 1], Some(proof)).is_err(),
            "a nested proof cannot certify a truncated entry trailer");
        assert!(getter_view.record.bytes().starts_with(b"bzcode10"), "x86-64 entry must embed bzcode10");
        assert!(getter_view.record.is_x86_64(), "x86-64 bzcode10 record must set FLAG_X86_64");
        assert!(!getter_view.record.code().is_empty());
        assert_eq!(crate::must_ok(statics::entry_record(getter.as_slice()), "entry_record"), getter_view.record.bytes());

        let ender = crate::must_ok(make_ender_entry(x64_isa, alloc), "x86-64 TLS ender entry must emit");
        let ender_view = crate::must_ok(EntryView::read(ender.as_slice()), "x86-64 TLS ender entry must decode");
        assert!(matches!(
            EntryView::read_pinned(ender.as_slice(), Some(proof)),
            Err(super::EntryError::Record(super::FormError::Digest))
        ), "a verified getter cannot be rebound to an ender");
        assert!(ender_view.record.is_x86_64(), "x86-64 ender bzcode10 record must set FLAG_X86_64");
        assert!(!ender_view.record.code().is_empty());
        assert!(ender_view.no_address_word().is_ok());
    }
}
