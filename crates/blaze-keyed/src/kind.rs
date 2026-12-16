//! Record kinds as declarations: one [`Kind`] per kind of record, saying everything the driver,
//! the store and the memo need to know about it. Adding a kind, or moving where one lives, is one
//! declaration here.
//!
//! What is derived and what is written by hand: a root's schema (its layout) comes from the field
//! list `blaze_format::record!` reflects at compile time; a key's field list is hand-written in
//! each [`Kind::key`], in the order of its inputs struct, through [`KeyHasher`]. When blaze's
//! compile-time reflection can walk a struct's fields (`for const` over fields), `key` becomes
//! one generic function over `Inputs`; until then each kind's `key` is reviewed against its
//! inputs struct, field for field.

#![blaze::sans_io]

use core::{cmp::Ordering, fmt, hash, marker::PhantomData};

use blaze_ids::{ContentId, Hasher};

use crate::{
    Plant,
    exec::RecordRef,
    planted,
    record::{ChunkRoot, Headed, ManifestRoot, MarkRoot, Opaque, Sections, ShapeRoot, StableId, Traced},
};

/// A kind's number in a record's head and the store's index: a kind's ([`TAGS`], from 1) or a
/// reservation's ([`ReservedTag`], the top of the range).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Tag(pub u16);

/// Every reserved tag, once (the store's own records and the command's).
mod reserved;
pub use reserved::{RESERVED_FROM, ReservedTag, TagReach, reach_of};

/// How a record's bytes are read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Layout {
    /// A blaze-format flat record, small: read by `pread` into the reading task's frame.
    Flat,
    /// A table of plain arrays (a file image, a crate surface's fact tables): mapped from its
    /// segment and read in place.
    Plain,
}

/// The smallest thing one record is about: what changes alone.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Grain {
    /// One request (the certificate).
    Request,
    /// One source file.
    File,
    /// One crate's exported facts: a container of per-fact digests, compared per fact.
    Surface,
    /// One body: a fn, a const, a static's initializer.
    Item,
    /// One instance of a body at its type arguments.
    Instance,
    /// One macro call.
    Call,
    /// One build-script run or one test.
    Run,
    /// One unit's list of what it holds.
    Unit,
    /// One program's list of instances.
    Program,
}

/// Where a kind's records live between requests.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Keep {
    /// In the store only: every ask reads it.
    Disk,
    /// In the store, and in [`crate::memo::Resident`]'s table while a process stays alive.
    DiskAndResident,
}

/// What a record says about its own validity beyond its key.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Trace {
    /// The key is all: an equal key is the record.
    Key,
    /// Read-addressed (read-addressed.md): the record is filed at
    /// [`crate::record::address`]`(key, shape with the digests its work saw)`, never under its key
    /// alone. A lookup answers a candidate shape now and reads the address; a changed fact is a
    /// new address, an undone one the old address again. Nothing is refiled or copied.
    Read,
    /// The record carries the outside reads its run made (environment, files): a hit needs an
    /// equal key and every outside read still equal ([`crate::outside`]).
    Outside,
    /// Filed by content: its address is the hash of its parts (a unit manifest's root and
    /// chunks), so two values never share one; what names it is another record (a mark, a
    /// root).
    Content,
}

/// One kind of record. Every constant is read at compile time: a generic over `K: Kind` folds
/// each branch on them away.
///
/// The invariant: [`Kind::key`] covers every input the record's value depends on, except what a
/// [`Trace::Read`] shape or a [`Trace::Outside`] list covers (rule 21); two values under one
/// filing key are a typed refusal ([`crate::store::Put::Other`]).
pub trait Kind: Sized + 'static {
    const TAG: Tag;
    const NAME: &'static str;
    /// The hash domain of the key.
    const DOMAIN: &'static str;
    /// The version of what the key covers and of the root: a change to either bumps it.
    const VERSION: u16;
    const LAYOUT: Layout;
    const GRAIN: Grain;
    const TRACE: Trace;
    /// A default until the per-kind measurement of docs/plan/design/bottom.md section 10.
        const KEEP: Keep;
    /// The record's root: the record a buffer of this kind opens to.
    type Root: Headed;
    /// What the key is computed from, all known before the work.
    type Inputs<'a>;
    fn key(inputs: &Self::Inputs<'_>) -> Key<Self>;
}

/// The key of a record of kind `K`: the 32-byte content id its inputs hash to.
pub struct Key<K> {
    id: ContentId,
    of: PhantomData<fn() -> K>,
}

impl<K> Key<K> {
    pub const fn from_id(id: ContentId) -> Key<K> {
        Key { id, of: PhantomData }
    }

    pub const fn id(&self) -> ContentId {
        self.id
    }
}

impl<K> Clone for Key<K> {
    fn clone(&self) -> Key<K> {
        *self
    }
}

impl<K> Copy for Key<K> {}

impl<K> PartialEq for Key<K> {
    fn eq(&self, other: &Key<K>) -> bool {
        self.id == other.id
    }
}

impl<K> Eq for Key<K> {}

impl<K> PartialOrd for Key<K> {
    fn partial_cmp(&self, other: &Key<K>) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<K> Ord for Key<K> {
    fn cmp(&self, other: &Key<K>) -> Ordering {
        self.id.cmp(&other.id)
    }
}

impl<K> hash::Hash for Key<K> {
    fn hash<H: hash::Hasher>(&self, state: &mut H) {
        self.id.hash(state);
    }
}

impl<K: Kind> fmt::Debug for Key<K> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}({:?})", K::NAME, self.id)
    }
}

/// The one way a key is hashed: the kind's domain, tag and version first, then each input in
/// the order of the inputs struct, each length-prefixed or fixed-width, so two field lists never
/// hash alike.
pub struct KeyHasher(Hasher);

impl KeyHasher {
    pub fn of<K: Kind>() -> KeyHasher {
        let mut hasher = Hasher::new(K::DOMAIN);
        hasher.update(&K::TAG.0.to_le_bytes()).update(&K::VERSION.to_le_bytes());
        KeyHasher(hasher)
    }

    pub fn toolchain(&mut self, tool: &ToolId) -> &mut KeyHasher {
        self.0.update(&tool.namespace.0.to_le_bytes()).id(&tool.tool).id(&tool.target);
        self
    }

    pub fn id(&mut self, id: &ContentId) -> &mut KeyHasher {
        self.0.id(id);
        self
    }

    pub fn opt_id(&mut self, id: Option<&ContentId>) -> &mut KeyHasher {
        match id {
            None => self.0.update(&[0]),
            Some(id) => self.0.update(&[1]).id(id),
        };
        self
    }

    pub fn bytes(&mut self, bytes: &[u8]) -> &mut KeyHasher {
        self.0.part(bytes);
        self
    }

    pub fn u64(&mut self, value: u64) -> &mut KeyHasher {
        self.0.update(&value.to_le_bytes());
        self
    }

    /// A list: its length, then each id.
    pub fn ids(&mut self, ids: &[ContentId]) -> &mut KeyHasher {
        self.u64(ids.len() as u64);
        ids.iter().for_each(|id| {
            self.0.id(id);
        });
        self
    }

    pub fn keys<T>(&mut self, keys: &[Key<T>]) -> &mut KeyHasher {
        self.u64(keys.len() as u64);
        keys.iter().for_each(|key| {
            self.0.id(&key.id);
        });
        self
    }

    pub fn late(&mut self, late: &[LateRead<'_>]) -> &mut KeyHasher {
        self.u64(late.len() as u64);
        for read in late {
            self.0.update(&[read.late as u8]).part(read.name);
            self.opt_id(read.value.as_ref());
        }
        self
    }

    pub fn finish<K>(&self) -> Key<K> {
        Key::from_id(self.0.finish())
    }
}

/// Which readers a record is for: every segment, statement and wire object is of exactly one,
/// and a lookup names the namespaces it asks, no other searched. Read lists and names never
/// leave their namespace.
///
/// - [`Namespace::PUBLIC`]: std, registry packages at a version: what every reader may read.
/// - [`Namespace::LOCAL`]: what a machine built for itself; it never leaves the machine.
/// - An organisation's: [`Namespace::named`].
///
/// Eight bytes, not a content id: every wire object carries it in eight bytes and a bucket's
/// prefixes are its 16 hex digits. Trust comes from a namespace's anchors and the signed
/// namespace field of each statement, not from the id being unguessable.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Namespace(pub u64);

impl Namespace {
    pub const PUBLIC: Namespace = Namespace(0);
    pub const LOCAL: Namespace = Namespace(1);

    /// An organisation's: the first eight bytes (little-endian) of a domain-separated hash of
    /// its name, never 0 or 1.
    pub fn named(name: &str) -> Namespace {
        let mut hasher = Hasher::new("blaze plain store namespace 1");
        hasher.update(name.as_bytes());
        let id: ContentId = hasher.finish();
        let mut first = [0u8; 8];
        first.copy_from_slice(&id.0[0..8]);
        Namespace(u64::from_le_bytes(first).max(2))
    }
}

/// Where a package's source came from: what decides its namespace.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Origin {
    /// A registry package at a version, by the registry's checksum of its archive: public.
    Registry { checksum: ContentId },
    /// The toolchain's own crates (std, blaze-std): public.
    Toolchain,
    /// A path, a workspace member, a git repository or a private registry: the organisation's.
    Private,
}

/// The namespace of a package's records.
///
/// - On a machine that is not a trusted writer (every developer's machine): [`Namespace::LOCAL`]
///   for everything, so a build is fully local and private (the owner: "we need fully local
///   private builds"); what it reads of the shared cache it reads, and nothing it writes leaves.
/// - On a trusted writer (the owner's CI, later its remote workers): public only for a registry
///   archive known by its checksum or the toolchain's crates; everything else, private code
///   included, under `org`. So private code never lands in the public namespace, whatever it is
///   called. A public namespace supplied as `org` cannot opt private code into sharing.
pub fn namespace_of(origin: Origin, org: Namespace, trusted_writer: bool) -> Namespace {
    if !trusted_writer {
        return Namespace::LOCAL;
    }
    match origin {
        Origin::Registry { .. } | Origin::Toolchain => Namespace::PUBLIC,
        Origin::Private if org == Namespace::PUBLIC => Namespace::LOCAL,
        Origin::Private => org,
    }
}

/// Everything of the toolchain every key starts from, and nothing of the machine: blaze's own
/// code identity with its pinned nightly, the target (triple and target features), and the
/// namespace. No path, host name, time or address is ever an input of a key.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ToolId {
    pub tool: ContentId,
    pub target: ContentId,
    pub namespace: Namespace,
}

/// The digest of a unit's typed settings: cfg, features, edition, profile, lint levels.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Settings(pub ContentId);

/// A built-in macro whose value is read late, at expansion: its value is in the key.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Late {
    Env = 1,
    OptionEnv = 2,
    Include = 3,
    IncludeStr = 4,
    IncludeBytes = 5,
}

/// One late read: which macro, of what (a variable's name, a path), and the value's digest
/// (`None`: absent, which is a value).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LateRead<'a> {
    pub late: Late,
    pub name: &'a [u8],
    pub value: Option<ContentId>,
}

macro_rules! kind {
    (
        $(#[$meta:meta])*
        $name:ident {
            tag: $tag:literal, version: $version:literal, layout: $layout:ident,
            grain: $grain:ident, trace: $trace:ident, keep: $keep:ident, root: $root:ty,
            owned_inputs: $inputs:ident,
        }
    ) => {
        $(#[$meta])*
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub struct $name;

        impl Kind for $name {
            const TAG: Tag = Tag($tag);
            const NAME: &'static str = ::core::stringify!($name);
            const DOMAIN: &'static str = ::core::concat!("blaze-keyed ", ::core::stringify!($name), " key");
            const VERSION: u16 = $version;
            const LAYOUT: Layout = Layout::$layout;
            const GRAIN: Grain = Grain::$grain;
            const TRACE: Trace = Trace::$trace;
            const KEEP: Keep = Keep::$keep;
            type Root = $root;
            type Inputs<'a> = $inputs;
            fn key(inputs: &$inputs) -> Key<$name> {
                inputs.key()
            }
        }

        const _: () = assert!(
            listed($name::TAG, $name::NAME),
            ::core::concat!(::core::stringify!($name), " is not in `TAGS` at its tag: list it in `tags!`")
        );
    };
    (
        $(#[$meta:meta])*
        $name:ident {
            tag: $tag:literal, version: $version:literal, layout: $layout:ident,
            grain: $grain:ident, trace: $trace:ident, keep: $keep:ident, root: $root:ty,
            inputs: $inputs:ident,
        }
    ) => {
        $(#[$meta])*
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub struct $name;

        impl Kind for $name {
            const TAG: Tag = Tag($tag);
            const NAME: &'static str = ::core::stringify!($name);
            const DOMAIN: &'static str = ::core::concat!("blaze-keyed ", ::core::stringify!($name), " key");
            const VERSION: u16 = $version;
            const LAYOUT: Layout = Layout::$layout;
            const GRAIN: Grain = Grain::$grain;
            const TRACE: Trace = Trace::$trace;
            const KEEP: Keep = Keep::$keep;
            type Root = $root;
            type Inputs<'a> = $inputs<'a>;
            fn key(inputs: &$inputs<'_>) -> Key<$name> {
                inputs.key()
            }
        }

        const _: () = assert!(
            listed($name::TAG, $name::NAME),
            ::core::concat!(::core::stringify!($name), " is not in `TAGS` at its tag: list it in `tags!`")
        );
    };
}

kind! {
    /// A request's certificate: checked before anything else. An outside kind
    /// ([`crate::outside`]): its shape is what the request read (files' stamps and digests,
    /// variables), its value at the address of those answers is the unit manifests it built, so
    /// an undone edit finds its old certificate still filed.
    Certificate {
        tag: 1, version: 2, layout: Flat, grain: Request, trace: Outside, keep: Disk, root: Traced,
        inputs: CertificateInputs,
    }
}

/// The certificate's key is its base: the request's shape and the tool (blaze-certify's
/// `certificate::base`).
pub struct CertificateInputs<'a> {
    pub tool: ToolId,
    pub base: ContentId,
    pub of: PhantomData<&'a ()>,
}

impl CertificateInputs<'_> {
    fn key(&self) -> Key<Certificate> {
        KeyHasher::of::<Certificate>().toolchain(&self.tool).id(&self.base).finish()
    }
}

kind! {
    /// A file's image: tokens, the flat tree, the names, the line table, and per item its
    /// header digest, its own-text digest, the digests of the items that escape its bodies, a
    /// flag for a non-quiet macro call or derive in a body, and the token ranges of the item and
    /// its body (blaze-unitkey). Version 3: blaze-unitkey's row layout 3; an older image is not
    /// found rather than misread.
    FileImage {
        tag: 2, version: 3, layout: Plain, grain: File, trace: Key, keep: DiskAndResident,
        root: Sections, inputs: FileInputs,
    }
}

pub struct FileInputs<'a> {
    pub tool: ToolId,
    pub edition: u16,
    pub bytes: &'a [u8],
}

impl FileInputs<'_> {
    fn key(&self) -> Key<FileImage> {
        KeyHasher::of::<FileImage>()
            .toolchain(&self.tool)
            .u64(u64::from(self.edition))
            .bytes(self.bytes)
            .finish()
    }
}

kind! {
    /// A crate's surface: scopes, exports, the impl index by (trait, simplified self type),
    /// signatures, field lists, layouts and const values, each an exported fact with its own
    /// digest (its `facts`, sorted by id, with the [`crate::record::seen_id`] row), and its shape:
    /// what it read of other crates' surfaces and made tables, with the digests seen.
    Surface {
        tag: 3, version: 2, layout: Plain, grain: Surface, trace: Read, keep: DiskAndResident,
        root: Traced, inputs: SurfaceInputs,
    }
}

/// A surface's key: what it is, from text alone: the unit's identity and its own items' pieces
/// (bodies cut, except what counts as interface: docs/plan/design/bottom.md section 3). Nothing of a
/// dependency: what it reads of one is its shape ([`Trace::Read`]).
pub struct SurfaceInputs<'a> {
    pub tool: ToolId,
    pub settings: Settings,
    /// The unit's identity (package, version, target kind, crate name).
    pub unit: ContentId,
    /// One piece per active node, in stable-id order (blaze-unitkey).
    pub pieces: &'a [ContentId],
}

impl SurfaceInputs<'_> {
    fn key(&self) -> Key<Surface> {
        KeyHasher::of::<Surface>().toolchain(&self.tool).id(&self.settings.0).id(&self.unit).ids(self.pieces).finish()
    }
}

kind! {
    /// A body's check: inference, MIR, the borrow-check verdict and its item-relative
    /// diagnostics, with the shape the check asked and the facts it makes (a const's value, a
    /// hidden type, what escapes the body, its effects). Version 3: the body payload's format 2
    /// (blaze-front, sections 16-aligned); an older body is not found rather than misread.
    Body {
        tag: 4, version: 3, layout: Flat, grain: Item, trace: Read, keep: DiskAndResident,
        root: Traced, owned_inputs: BodyInputs,
    }
}

/// A body's key: what it is, from its own text: the unit, the item and the item's own tokens.
/// What it reads of anything else is its shape ([`Trace::Read`]).
pub struct BodyInputs {
    pub tool: ToolId,
    pub settings: Settings,
    /// The unit's identity.
    pub unit: ContentId,
    pub item: StableId,
    /// The digest of the item's own tokens, positions item-relative (blaze-unitkey).
    pub text: ContentId,
}

impl BodyInputs {
    fn key(&self) -> Key<Body> {
        KeyHasher::of::<Body>()
            .toolchain(&self.tool)
            .id(&self.settings.0)
            .id(&self.unit)
            .id(&self.item.0)
            .id(&self.text)
            .finish()
    }
}

/// Which steps a body task runs: its kind of work, so part of its key (rule 21), and this is its
/// one home (blaze-front's `body::Steps` and `body::settings` are the copy it replaces).
///
/// - [`Steps::Checked`]: inference, the built MIR of each owner and the borrow check's verdict.
///   The body of a unit a request asks bodies of (`check` covers it). Its key is the one its
///   unit's key task gave ([`BodyInputs`]).
/// - [`Steps::Mir`]: inference and the built MIR alone, no borrow check and no lint: a body of a
///   unit no request checks (a dependency, std), made because a plan reads its MIR or a body
///   reads a fact it makes. Its record holds no verdict, so nothing takes it as checked.
///
/// The invariant: the two records of one body never share a key, and each key covers every
/// input of its work: a Mir key is made from the Checked key, which covers the toolchain, the
/// settings, the unit, the item and its text, so it moves whenever the Checked key does. Floor:
/// one hash of two ids, made by the driver when it demands the body; the key task makes one
/// key per item, never two.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Steps {
    Checked,
    Mir,
}

impl Steps {
    /// The key of `item`'s body task running these steps, from `keyed`, the key its unit's key
    /// task gave it (the Checked key).
    pub fn key(self, keyed: Key<Body>, item: StableId) -> Key<Body> {
        match self {
            Steps::Checked => keyed,
            // The plant keys a MIR-alone body by its item alone, leaving out its text (and
            // everything else the Checked key holds): a record made before its text moved is
            // found under the key now.
            Steps::Mir if crate::planted(crate::Plant::MirKeyLeavesOutText) => {
                KeyHasher::of::<Body>().bytes(b"blaze v2 body task: MIR alone 1").id(&item.0).finish()
            }
            Steps::Mir => KeyHasher::of::<Body>().bytes(b"blaze v2 body task: MIR alone 1").id(&keyed.id()).finish(),
        }
    }
}

kind! {
    /// An instance's plan: its calls in MIR order and its own facts, made before any backend
    /// runs, so one plan serves both tiers (blaze-program's `Plan` is the payload).
    InstancePlan {
        tag: 12, version: 2, layout: Flat, grain: Instance, trace: Key, keep: DiskAndResident,
        root: Opaque, inputs: PlanInputs,
    }
}

/// A plan's key: the instance's symbol (its item and type arguments), the body's result digest
/// ([`crate::record::result_digest`] of the body's record: what its check made, not what it is
/// from text, so a body found at a new address with the same result keeps its plan), and the
/// digest of the code settings but the tier (target, target features, code generator, panic
/// strategy, debug info, overflow checks). The toolchain and target come in through `settings`.
pub struct PlanInputs<'a> {
    pub item: ContentId,
    pub args: ContentId,
    /// The body's result digest.
    pub body: ContentId,
    pub settings: ContentId,
    pub of: PhantomData<&'a ()>,
}

impl PlanInputs<'_> {
    fn key(&self) -> Key<InstancePlan> {
        KeyHasher::of::<InstancePlan>().id(&self.item).id(&self.body).id(&self.args).id(&self.settings).finish()
    }
}

kind! {
    /// One instance's code: a body at its type arguments, compiled at a tier (blaze-program's
    /// `InstanceCode` is the payload).
    Instance {
        tag: 5, version: 2, layout: Flat, grain: Instance, trace: Key, keep: Disk, root: Opaque,
        inputs: InstanceInputs,
    }
}

/// The tier code is made at. A tier never changes behaviour: both compile one body from one
/// plan; the tier is in the instance key only. Its number is its byte on the wire (a statement's
/// tier, [`crate::store::Statement`]).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Tier {
    /// No code, or code at the top tier (the release backend): what is shared publicly.
    Top = 0,
    /// Code by the fast backend (the edit loop's): a workspace's own, never public.
    Fast = 1,
}

/// One instance an instance inlines: the callee's symbol and its instance key at the same tier.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Inlinee {
    pub item: ContentId,
    pub args: ContentId,
    pub code: Key<Instance>,
}

/// An instance's key, computed before any lowering: its plan's key, the tier, and its direct
/// inlinees with their instance keys, sorted by symbol, each once (two lists of one set give one
/// key). A body reused under a moved key keeps its plan key, so its code is reused too.
pub struct InstanceInputs<'a> {
    pub plan: Key<InstancePlan>,
    pub tier: Tier,
    pub inlinees: &'a [Inlinee],
}

impl InstanceInputs<'_> {
    fn key(&self) -> Key<Instance> {
        let mut hasher = KeyHasher::of::<Instance>();
        hasher.id(&self.plan.id()).u64(self.tier as u64).u64(self.inlinees.len() as u64);
        for inlinee in self.inlinees {
            hasher.id(&inlinee.item).id(&inlinee.args).id(&inlinee.code.id());
        }
        hasher.finish()
    }
}

kind! {
    /// One macro call's expansion.
    Expansion {
        tag: 6, version: 2, layout: Flat, grain: Call, trace: Outside, keep: DiskAndResident,
        root: Traced, inputs: ExpansionInputs,
    }
}

/// A proc macro's kind of entry point.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ProcKind {
    Bang = 0,
    Attr = 1,
    Derive = 2,
}

/// What expands a call: its code identity.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Expander {
    /// A proc macro: its compiled module's digest ([`ExpanderModule`]'s content), the export it
    /// runs by index, its kind, and the digest of the host interface it is linked against.
    Proc { module: ContentId, export: u32, kind: ProcKind, host: ContentId },
    /// A declarative macro: its definition's identity.
    Declarative { definition: ContentId },
}

/// The state a call's expander starts from.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StartState {
    Fresh,
    /// Its statics as a digest.
    Statics(ContentId),
    /// The state replayed from earlier calls, as a digest.
    Replayed(ContentId),
}

/// What of the call site an expander can see. No crate name: hygiene is position-free, its
/// contexts numbered by first appearance in the tokens.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CallContext {
    /// The version of the call's layout (how input, attribute and spans are laid out).
    pub layout: u32,
    /// The call's edition, as its year.
    pub edition: u16,
    /// Whether keywords of every edition are forced.
    pub forced_keywords: bool,
    pub state: StartState,
}

/// An expansion's key. What else an expander reads goes through the host (environment
/// variables, tracked paths, a span's line and column), each an outside read of its shape.
pub struct ExpansionInputs<'a> {
    pub tool: ToolId,
    pub expander: Expander,
    pub input: ContentId,
    /// An attribute macro's own arguments.
    pub attr: Option<ContentId>,
    pub context: CallContext,
    pub of: PhantomData<&'a ()>,
}

impl ExpansionInputs<'_> {
    fn key(&self) -> Key<Expansion> {
        let mut hasher = KeyHasher::of::<Expansion>();
        hasher.toolchain(&self.tool);
        match self.expander {
            Expander::Proc { module, export, kind, host } => {
                hasher.u64(0).id(&module).u64(u64::from(export)).u64(kind as u64).id(&host);
            }
            Expander::Declarative { definition } => {
                hasher.u64(1).id(&definition);
            }
        }
        hasher.id(&self.input).opt_id(self.attr.as_ref());
        let context = &self.context;
        hasher.u64(u64::from(context.layout)).u64(u64::from(context.edition)).u64(context.forced_keywords as u64);
        match context.state {
            StartState::Fresh => hasher.u64(0),
            StartState::Statics(it) => hasher.u64(1).id(&it),
            StartState::Replayed(it) => hasher.u64(2).id(&it),
        };
        hasher.finish()
    }
}

kind! {
    /// A macro crate's compiled `wasm32-wasip1` module: its bytes and its exports.
    ExpanderModule {
        tag: 11, version: 1, layout: Flat, grain: Unit, trace: Key, keep: DiskAndResident,
        root: Opaque, inputs: ModuleInputs,
    }
}

/// A module's key: the toolchain and the macro crate's code key, made from its source closure
/// before anything compiles.
pub struct ModuleInputs<'a> {
    pub tool: ToolId,
    pub unit: CodeKey,
    pub of: PhantomData<&'a ()>,
}

impl ModuleInputs<'_> {
    fn key(&self) -> Key<ExpanderModule> {
        KeyHasher::of::<ExpanderModule>().toolchain(&self.tool).id(&self.unit.0).finish()
    }
}

/// The code identity of a unit with everything it links, by text, before anything compiles: its
/// manifest's key and each dependency's code key. Unlike a manifest key, which a dependency's
/// private body edit leaves equal (it covers dependencies' surfaces only), this moves with any
/// text below: what runs a unit's code (a script, a proc macro) is keyed by it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct CodeKey(pub ContentId);

impl CodeKey {
    pub fn of(tool: &ToolId, unit: Key<UnitManifest>, deps: &[CodeKey]) -> CodeKey {
        let mut hasher = Hasher::new("blaze-keyed code key 1");
        hasher.update(&tool.namespace.0.to_le_bytes()).id(&tool.tool).id(&tool.target).id(&unit.id());
        hasher.update(&(deps.len() as u64).to_le_bytes());
        deps.iter().for_each(|dep| {
            hasher.id(&dep.0);
        });
        CodeKey(hasher.finish())
    }
}

kind! {
    /// One build-script run: its outputs and the outside reads it made.
    ScriptRun {
        tag: 7, version: 2, layout: Flat, grain: Run, trace: Outside, keep: Disk, root: Traced,
        inputs: ScriptInputs,
    }
}

pub struct ScriptInputs<'a> {
    pub tool: ToolId,
    /// The script unit's code key, made before it compiles.
    pub script: CodeKey,
    /// The package's identity (name, version, source).
    pub package: ContentId,
    /// What no file shows: the OS build, the architecture, the sandbox's version.
    pub host: ContentId,
    /// The variables blaze gives the script, sorted by name, each once (declared, not traced).
    pub env: ContentId,
    /// The arguments, in order.
    pub args: ContentId,
    pub settings: Settings,
    pub of: PhantomData<&'a ()>,
}

impl ScriptInputs<'_> {
    fn key(&self) -> Key<ScriptRun> {
        KeyHasher::of::<ScriptRun>()
            .toolchain(&self.tool)
            .id(&self.script.0)
            .id(&self.package)
            .id(&self.host)
            .id(&self.env)
            .id(&self.args)
            .id(&self.settings.0)
            .finish()
    }
}

kind! {
    /// One test's result: an outside kind ([`crate::outside`]) whose asks are the functions the
    /// test executed and the outside reads it made (blaze-testsel's `ask`), so an edit misses
    /// only the tests that executed what it changed, and an undone edit finds its old result
    /// (docs/plan/design/test.md).
        TestRun {
        tag: 8, version: 2, layout: Flat, grain: Run, trace: Outside, keep: Disk, root: Traced,
        inputs: TestInputs,
    }
}

/// A test's base key: its identity, nothing its code is. The toolchain, the unit's settings, the
/// environment blaze declares to tests, its entry's symbol (item and type arguments), its
/// libtest attributes (name, ignore, should_panic) and its arguments. What it executes and reads
/// is in its asks, never here: a reach in the key made every reachable edit a miss.
pub struct TestInputs<'a> {
    pub tool: ToolId,
    pub settings: Settings,
    /// The variables blaze gives the test, sorted by name, each once (declared, not traced).
    pub env: ContentId,
    pub item: ContentId,
    pub entry_args: ContentId,
    /// The test's libtest name, `#[ignore]` and `#[should_panic]` (and its expected message).
    pub attrs: ContentId,
    pub args: &'a [u8],
}

impl TestInputs<'_> {
    fn key(&self) -> Key<TestRun> {
        KeyHasher::of::<TestRun>()
            .toolchain(&self.tool)
            .id(&self.settings.0)
            .id(&self.env)
            .id(&self.item)
            .id(&self.entry_args)
            .id(&self.attrs)
            .bytes(self.args)
            .finish()
    }
}

kind! {
    /// A test suite's index head (blaze-testsel's `index`): one row per kept test, the read
    /// table and the program state the rows hold at. It changes with every edit, so it is filed
    /// by content; which head is a suite's current one is a root the host keeps.
    TestIndex {
        tag: 20, version: 1, layout: Flat, grain: Unit, trace: Key, keep: Disk, root: Opaque,
        inputs: IndexInputs,
    }
}

kind! {
    /// A test suite's postings: from each ask to the tests that asked it. Rewritten only when a
    /// head's inline asks pass half of it, so filed by content like the head.
    TestPostings {
        tag: 21, version: 1, layout: Flat, grain: Unit, trace: Key, keep: Disk, root: Opaque,
        inputs: IndexInputs,
    }
}

/// An index record's key, by its content: the toolchain, what suite it is of, and the digest of
/// its payload, so its bytes are one value under one key.
#[derive(Clone, Copy, Debug)]
pub struct IndexInputs<'a> {
    pub tool: ToolId,
    pub suite: ContentId,
    pub content: ContentId,
    pub of: PhantomData<&'a ()>,
}

impl IndexInputs<'_> {
    fn key<K: Kind>(&self) -> Key<K> {
        KeyHasher::of::<K>().toolchain(&self.tool).id(&self.suite).id(&self.content).finish()
    }
}

kind! {
    /// One unit's manifest root ([`ManifestRoot`]): its surface, a chunk per file
    /// ([`UnitChunk`]), the dictionary of every fact the unit's records read with the digest
    /// seen and which chunks read it, and the facts its bodies make with their makers. Filed by
    /// content after every record it names; named by the unit's [`Mark`] and the certificate.
    /// (Instances are a program's: blaze-program files them under the program manifest.)
    UnitManifest {
        tag: 9, version: 3, layout: Flat, grain: Unit, trace: Content, keep: DiskAndResident,
        root: ManifestRoot, inputs: UnitInputs,
    }
}

/// A unit's text key (`M`): what the unit is from its text alone: its identity, its files'
/// keys in the unit's file order and every late read's answer. With the unit's view it keys the
/// unit's [`Mark`]; it is also stored in the root ([`ManifestRoot::key`]) so a manifest that
/// still stands is known without its chunks. Nothing of a dependency is in it.
pub struct UnitInputs<'a> {
    pub tool: ToolId,
    pub settings: Settings,
    pub unit: ContentId,
    pub files: &'a [Key<FileImage>],
    pub late: &'a [LateRead<'a>],
}

impl UnitInputs<'_> {
    fn key(&self) -> Key<UnitManifest> {
        let mut hasher = KeyHasher::of::<UnitManifest>();
        hasher.toolchain(&self.tool).id(&self.settings.0).id(&self.unit).keys(self.files);
        if !planted(Plant::KeyLeavesOutLateInputs) {
            hasher.late(self.late);
        }
        hasher.finish()
    }
}

kind! {
    /// One file's chunk of a unit manifest ([`ChunkRoot`]): its items' entries, their shapes as
    /// ordinals into the chunk's own dictionary, and the postings from a fact to the entries that
    /// read it. Filed by content; it holds no digest, so it moves only when one of its items'
    /// key, address or shape does, and an unchanged file's chunk is named again by address.
    UnitChunk {
        tag: 24, version: 1, layout: Flat, grain: File, trace: Content, keep: DiskAndResident,
        root: ChunkRoot, inputs: ContentInputs,
    }
}

/// The key of a record filed by content: the digest of its parts, computed by its writer
/// ([`crate::record::write_chunk`]); a key is never computed from it here but taken.
pub struct ContentInputs<'a> {
    pub content: ContentId,
    pub of: PhantomData<&'a ()>,
}

impl ContentInputs<'_> {
    fn key<K>(&self) -> Key<K> {
        Key::from_id(self.content)
    }
}

kind! {
    /// One node of a key's shape trie (read-addressed.md, "Finding the shape"): the fact ids of
    /// a shape a run of the key asked. The first run's at [`crate::record::shape_root`]`(key)`;
    /// after a missed address `A`, the shape a later run filed at
    /// [`crate::record::shape_next`]`(A)`. A node is a hint: any shape is sound to try (an
    /// address names the answers it was made with), so a node another run filed first is
    /// counted ([`crate::proof::Checks::shape_races`]), never a failure.
    Shape {
        tag: 22, version: 1, layout: Flat, grain: Item, trace: Key, keep: DiskAndResident,
        root: ShapeRoot, inputs: ContentInputs,
    }
}

kind! {
    /// A unit's mark: under its text key and its view (its direct dependencies' universe
    /// digests), the manifest that stands, its surface's address and the unit's own universe
    /// digest. One lookup settles a unit: a hit reads no manifest, no chunk and no record.
    Mark {
        tag: 23, version: 1, layout: Flat, grain: Unit, trace: Key, keep: DiskAndResident,
        root: MarkRoot, inputs: MarkInputs,
    }
}

/// A mark's key: the unit's text key and its view ([`crate::record::view`]).
pub struct MarkInputs<'a> {
    pub manifest: Key<UnitManifest>,
    pub view: ContentId,
    pub of: PhantomData<&'a ()>,
}

impl MarkInputs<'_> {
    fn key(&self) -> Key<Mark> {
        KeyHasher::of::<Mark>().id(&self.manifest.id()).id(&self.view).finish()
    }
}

kind! {
    /// A program's manifest head: its header (machine, settings, roots, section lengths, the
    /// generation) and the directory of its content-defined chunks ([`ProgramChunk`]). A
    /// manifest is patched, not relinked, and changes with every edit, so it is filed by content;
    /// which manifest is a program's current one is a root the driver keeps, never a record
    /// overwritten.
    ProgramManifest {
        tag: 10, version: 3, layout: Flat, grain: Program, trace: Key, keep: Disk,
        root: Opaque, inputs: ProgramInputs,
    }
}

/// A manifest head's key, by its content: the program's own key, its header's bytes and its
/// chunk directory, so a manifest's bytes are one value under one key.
pub struct ProgramInputs<'a> {
    pub program: ContentId,
    pub header: &'a [u8],
    pub chunks: &'a [ContentId],
}

impl ProgramInputs<'_> {
    fn key(&self) -> Key<ProgramManifest> {
        KeyHasher::of::<ProgramManifest>().id(&self.program).bytes(self.header).ids(self.chunks).finish()
    }
}

kind! {
    /// One content-defined chunk of a program's manifest. A chunk an earlier manifest filed is
    /// the same bytes again ([`crate::store::Put::Same`]).
    ProgramChunk {
        tag: 13, version: 1, layout: Flat, grain: Program, trace: Key, keep: Disk, root: Opaque,
        inputs: ChunkInputs,
    }
}

/// A chunk's key: the digest of its bytes (blaze-program's chunk domain).
pub struct ChunkInputs<'a> {
    pub content: ContentId,
    pub of: PhantomData<&'a ()>,
}

impl ChunkInputs<'_> {
    fn key(&self) -> Key<ProgramChunk> {
        KeyHasher::of::<ProgramChunk>().id(&self.content).finish()
    }
}

kind! {
    /// One mutant's final verdict (blaze-mutants): killed by which test and how, or survived
    /// with the tests that ran. An equal key is the verdict with no other check, so an unchanged
    /// function with unchanged tests is never mutated again.
    MutantVerdict {
        tag: 14, version: 1, layout: Flat, grain: Run, trace: Key, keep: Disk, root: Opaque,
        inputs: VerdictInputs,
    }
}

/// A verdict's key, all known before anything runs: the function's body key, the site's index in
/// that body, the mutation's bytes, and the keys of every test whose reach includes the function,
/// sorted, each once. The kind's version is the operators' version.
pub struct VerdictInputs<'a> {
    pub body: ContentId,
    pub site: u32,
    pub mutation: &'a [u8],
    pub tests: &'a [ContentId],
}

impl VerdictInputs<'_> {
    fn key(&self) -> Key<MutantVerdict> {
        KeyHasher::of::<MutantVerdict>()
            .id(&self.body)
            .u64(u64::from(self.site))
            .bytes(self.mutation)
            .ids(self.tests)
            .finish()
    }
}

kind! {
    /// The outcome of one remote action: its status, its log, its usage and the segments that
    /// hold what it made. The record it made is filed under that record's own kind; this is what
    /// the executor answered for it.
    ActionResult {
        tag: 15, version: 1, layout: Flat, grain: Run, trace: Key, keep: Disk, root: Opaque,
        inputs: ActionInputs,
    }
}

/// An action result's key: the toolchain, the record the action makes and every record it may
/// read, sorted ([`crate::exec::Action`]).
pub struct ActionInputs<'a> {
    pub tool: ToolId,
    pub made: RecordRef,
    pub inputs: &'a [RecordRef],
}

impl ActionInputs<'_> {
    fn key(&self) -> Key<ActionResult> {
        let mut hasher = KeyHasher::of::<ActionResult>();
        hasher.toolchain(&self.tool).u64(u64::from(self.made.tag.0)).id(&self.made.key);
        hasher.u64(self.inputs.len() as u64);
        for input in self.inputs {
            hasher.u64(u64::from(input.tag.0)).id(&input.key);
        }
        hasher.finish()
    }
}

/// A lint pass as a findings key names it (blaze-findings' `PassRef`): its name's hash and the
/// version of what it computes.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Pass {
    pub id: u64,
    pub version: u16,
}

impl KeyHasher {
    fn pass(&mut self, pass: Pass) -> &mut KeyHasher {
        self.u64(pass.id).u64(u64::from(pass.version))
    }
}

kind! {
    /// One body's findings of one lint pass (blaze-findings): the body check's sibling. Its key
    /// is the body's result digest and the keys of the summaries of other items the pass reads,
    /// so an equal key is the finding with no other check: a body found at a new address with
    /// the same result keeps its findings. The version is blaze-findings' payload format.
    BodyFindings {
        tag: 16, version: 1, layout: Flat, grain: Item, trace: Key, keep: Disk, root: Traced,
        inputs: PerBody,
    }
}

kind! {
    /// One item's rows for the folds of one pass: (subject, value) facts the item contributes,
    /// such as "this function calls `f` with argument 0 in `0..=3`".
    ItemRows {
        tag: 17, version: 1, layout: Flat, grain: Item, trace: Key, keep: Disk, root: Traced,
        inputs: PerBody,
    }
}

kind! {
    /// One body instance's effect summary (blaze-effects, docs/plan/design/effect-check.md):
        /// its row of the five words with the first site of each, and `state` reached through each
    /// parameter with the hops taken. Its key is the body's result digest and, in `beyond`, the
    /// keys of its callees' summaries, so a callee whose summary did not change moves nothing;
    /// the bodies of one cycle of calls are settled together and each keyed with the others'
    /// bodies. The version is blaze-effects' payload format.
    EffectSummary {
        tag: 29, version: 1, layout: Flat, grain: Instance, trace: Key, keep: Disk, root: Traced,
        inputs: PerBody,
    }
}

/// What a per-body findings record's key ([`BodyFindings`], [`ItemRows`]) is made of: all known
/// once the body's own check is held.
#[derive(Clone, Copy, Debug)]
pub struct PerBody<'a> {
    pub tool: ToolId,
    /// The body's result digest ([`crate::record::result_digest`]): everything the pass reads of
    /// the body's check.
    pub body: ContentId,
    pub pass: Pass,
    /// The keys of other items' records the pass reads (a callee's effect summary), sorted.
    pub beyond: &'a [ContentId],
}

impl PerBody<'_> {
    fn key<K: Kind>(&self) -> Key<K> {
        let mut hasher = KeyHasher::of::<K>();
        hasher.toolchain(&self.tool).id(&self.body);
        hasher.pass(self.pass).ids(self.beyond).finish()
    }
}

/// The leaf a fold's root record is filed at ([`FoldInputs::leaf`]).
pub const ROOT_LEAF: u32 = u32::MAX;

kind! {
    /// One leaf of a workspace fold of lint rows (its rows and findings), or its root (the leaf
    /// digests).
    FoldFindings {
        tag: 18, version: 1, layout: Flat, grain: Surface, trace: Key, keep: Disk, root: Opaque,
        inputs: FoldInputs,
    }
}

#[derive(Clone, Copy, Debug)]
pub struct FoldInputs<'a> {
    pub tool: ToolId,
    pub pass: Pass,
    /// What the fold is over (a workspace, by the digest of its member list).
    pub scope: ContentId,
    /// The leaf, or [`ROOT_LEAF`].
    pub leaf: u32,
    /// A leaf: the digest of its rows; the root: the digest of the leaf digests.
    pub digest: ContentId,
    pub of: PhantomData<&'a ()>,
}

impl FoldInputs<'_> {
    fn key(&self) -> Key<FoldFindings> {
        let mut hasher = KeyHasher::of::<FoldFindings>();
        hasher.toolchain(&self.tool);
        hasher.pass(self.pass).id(&self.scope).u64(u64::from(self.leaf)).id(&self.digest).finish()
    }
}

kind! {
    /// One expensive lint analysis of one item, keyed by everything it reads.
    DeferredFindings {
        tag: 19, version: 1, layout: Flat, grain: Item, trace: Key, keep: Disk, root: Opaque,
        inputs: DeferredInputs,
    }
}

#[derive(Clone, Copy, Debug)]
pub struct DeferredInputs<'a> {
    pub tool: ToolId,
    pub pass: Pass,
    pub item: StableId,
    /// The keys of every record the analysis reads (the item's rows, its callers' rows, a fold's
    /// leaves), sorted: known before it runs, so its key is too.
    pub reads: &'a [ContentId],
}

impl DeferredInputs<'_> {
    fn key(&self) -> Key<DeferredFindings> {
        let mut hasher = KeyHasher::of::<DeferredFindings>();
        hasher.toolchain(&self.tool);
        hasher.pass(self.pass).id(&self.item.0).ids(self.reads).finish()
    }
}

kind! {
    /// One session-memo entry of the crate being built, in its crate's own image: the entry's
    /// read list and its value's bytes, filed when the entry is computed and read back after
    /// the crate's arena is dropped by an edit. Filed by key; on a hit the memo checks the
    /// entry's read list once against its own facts now (all equal: the value is the entry,
    /// with no further check in that snapshot; else the query runs again): the read list is
    /// the memo's, not the driver's. The value is a plain record
    /// (`blaze_format::Record::PLAIN`), so the bytes are the value. Its one user, blaze-memo,
    /// was deleted (6add9be9ab); nothing files this kind now.
    MemoEntry {
        tag: 25, version: 1, layout: Flat, grain: Item, trace: Key, keep: DiskAndResident,
        root: Traced, inputs: MemoEntryInputs,
    }
}

/// A memo entry's key: the toolchain, the query (its kind's id, a hash of its path and name)
/// and the key's stable bytes (an input by its fact id, data by its bytes), which mean the
/// same item in every snapshot and process.
#[derive(Clone, Copy, Debug)]
pub struct MemoEntryInputs<'a> {
    pub tool: ToolId,
    pub query: u64,
    pub key: &'a [u8],
}

impl MemoEntryInputs<'_> {
    fn key(&self) -> Key<MemoEntry> {
        let mut hasher = KeyHasher::of::<MemoEntry>();
        hasher.toolchain(&self.tool).u64(self.query).bytes(self.key).finish()
    }
}

kind! {
    /// One instance's plan (command.md, "Code"): what the code of an item at its type arguments
    /// needs that the body's generic MIR does not give (the impls chosen, layouts, vtables, drop
    /// glue and shims, statics), and its edges. Keyed by its name ([`PlanRecordInputs`]), and
    /// read-addressed: filed at the address of what it read (the facts at those types, and the
    /// bodies it planned from, each as a [`crate::record::FactKind::Mir`] fact), so a plan is
    /// found again exactly when nothing it read moved. Its payload is the front end's
    /// (hir-ty-codegen's `bzplan01` or `bzsplan1` record): opaque to the driver, read by the
    /// walker and the front end. Replaces [`InstancePlan`], which blaze-program retires.
    PlanRecord {
        tag: 26, version: 2, layout: Flat, grain: Instance, trace: Read, keep: Disk, root: Traced,
        owned_inputs: PlanRecordInputs,
    }
}

/// A plan's key: its name, which the front end makes from text before the work
/// (hir-ty-codegen's plan module doc, "The name": the producer, the stage, and the ask: the
/// instance by its item's key and its type arguments by content, and the origin it is compiled
/// for; a static's by its item key). The key is the name itself, not a hash of it: the name is
/// already a key of its own domain covering every input of the plan that is not a read, and the
/// edges of a plan and the link name instances by it, so the driver's instance id and the front
/// end's name are one value (rule 30). Never a body: a plan reads it, so it is in the shape.
#[derive(Clone, Copy, Debug)]
pub struct PlanRecordInputs {
    pub name: ContentId,
}

impl PlanRecordInputs {
    fn key(&self) -> Key<PlanRecord> {
        Key::from_id(self.name)
    }
}

kind! {
    /// One instance's code, the record blaze-link reads in place: keyed by its template's
    /// identity, which the walker reads off its plan and its callees' plans with no database
    /// (blaze-command's `code::code_key`: the template's code, the settings with the tier, the
    /// places by kind and the toolchain; for a static `static_shape_key`), never a callee's key,
    /// so a callee's edit moves no caller's code. Opaque to the driver. Replaces
    /// blaze-codegen's `CompiledFunction` and blaze-program's `InstanceCode` as the one code
    /// record.
    CodeRecord {
        tag: 27, version: 2, layout: Flat, grain: Instance, trace: Key, keep: Disk, root: Opaque,
        owned_inputs: CodeRecordInputs,
    }
}

/// A code record's key: the front end's identity of its template.
#[derive(Clone, Copy, Debug)]
pub struct CodeRecordInputs {
    pub template: ContentId,
}

impl CodeRecordInputs {
    fn key(&self) -> Key<CodeRecord> {
        KeyHasher::of::<CodeRecord>().id(&self.template).finish()
    }
}

kind! {
    /// One span table (hir-ty-codegen's `BZSPANS2`): the places one owner's code can report (a
    /// panic's `Location`, `file!()`, a backtrace), by item-relative position over its file's
    /// bases. Keyed by its anchor under the toolchain ([`SpanTableInputs`]), never its place,
    /// and read-addressed: filed at the address of the files it read, each a
    /// [`crate::record::FactKind::SpanFile`] fact the driver answers alone, so its address is
    /// known with no answer from the host, and a comment added above its owner moves it and
    /// nothing of its owner's plan or code. Its payload is the table; it makes no fact.
    SpanTable {
        tag: 28, version: 1, layout: Plain, grain: Item, trace: Read, keep: Disk, root: Traced,
        owned_inputs: SpanTableInputs,
    }
}

/// A span table's key: the toolchain and its anchor, the hash of its owner's store key and the
/// table's index (hir-ty-codegen's `hashes::anchors`), which names the item and never its place.
#[derive(Clone, Copy, Debug)]
pub struct SpanTableInputs {
    pub tool: ToolId,
    pub anchor: ContentId,
}

impl SpanTableInputs {
    fn key(&self) -> Key<SpanTable> {
        KeyHasher::of::<SpanTable>().toolchain(&self.tool).id(&self.anchor).finish()
    }
}

/// Every kind, once: [`TAGS`] and the compile-time check that each kind declared here is listed
/// under its own tag.
macro_rules! tags {
    ($($kind:ident),* $(,)?) => {
        /// Every kind's tag and name, in tag order, tags 1 to `TAGS.len()` each once: for a host
        /// that dispatches an untyped ask to `Store::read::<K>`, and the store's index.
        pub const TAGS: [(Tag, &str); [$(::core::stringify!($kind)),*].len()] = [$(($kind::TAG, $kind::NAME)),*];
    };
}

tags![
    Certificate,
    FileImage,
    Surface,
    Body,
    Instance,
    Expansion,
    ScriptRun,
    TestRun,
    UnitManifest,
    ProgramManifest,
    ExpanderModule,
    InstancePlan,
    ProgramChunk,
    MutantVerdict,
    ActionResult,
    BodyFindings,
    ItemRows,
    FoldFindings,
    DeferredFindings,
    TestIndex,
    TestPostings,
    Shape,
    Mark,
    UnitChunk,
    MemoEntry,
    PlanRecord,
    CodeRecord,
    SpanTable,
    EffectSummary,
];

const fn same_name(a: &str, b: &str) -> bool {
    let (a, b) = (a.as_bytes(), b.as_bytes());
    if a.len() != b.len() {
        return false;
    }
    let mut at = 0;
    while at < a.len() {
        if a[at] != b[at] {
            return false;
        }
        at += 1;
    }
    true
}

/// Whether kind `name` of `tag` is listed in [`TAGS`] at its tag's place: what every `kind!`
/// asserts at compile time, so a kind declared and not listed, or two kinds of one tag, does not
/// compile.
const fn listed(tag: Tag, name: &str) -> bool {
    let at = tag.0 as usize;
    at >= 1 && at <= TAGS.len() && TAGS[at - 1].0.0 == tag.0 && same_name(TAGS[at - 1].1, name)
}
