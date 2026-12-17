//! Member selection and name resolution (NATIVE.md 3.3 and 3.5, M4): which archive members a
//! program's native image holds, and what every global name of them resolves to. Sans-IO: the
//! inputs' bytes in, a [`Plan`] out; nothing of a map's order reaches the plan (every list is
//! sorted or in pull order).
//!
//! The rules are lld's (ld64's where the platforms differ), as NATIVE.md 3.3 decides:
//! - ld(1) on macOS: "ld will only pull .o files out of a static library if needed to resolve
//!   some symbol reference." The lazy table holds each global definition of each member, the
//!   first archive in link order winning the name; a plain object is always pulled.
//! - The Rust Reference (items/external-blocks.html): "+whole-archive means that the static
//!   library is linked as a whole archive without throwing any object files away": every member
//!   of such an archive is pulled.
//! - A FIFO worklist from the roots: an undefined name that is lazy pulls its member, whose own
//!   undefined names join the list. ELF: a weak undefined reference does not pull (lld ELF);
//!   Mach-O: it does (ld64).
//! - Strong wins; ELF common beats weak, Mach-O weak beats common. Two strong: [`ResolveError::Duplicate`]; weak against weak:
//!   the first pulled; common against common: the largest size and the largest alignment. A Rust
//!   export also defined by a pulled member: [`ResolveError::RustAndNative`].
//! - A common definition does not enter the lazy table (ranlib(1) leaves commons out of the
//!   table of contents unless `-c`; lld's default `--no-fortran-common`).
//! - An undefined name of a pulled member resolves to a pulled definition, else a Rust export (a
//!   word, NATIVE.md 3.4), else a name the linker defines (synthetic.rs: `___dso_handle`, the
//!   header names, ld64's boundary names), else an import (weak when every reference is weak). A root nothing
//!   defines and no member references is not an import and is not in [`Plan::names`]: Rust binds
//!   it at run through the image handle.
//! - ELF COMDAT groups: the first group of a signature, in pull order, wins; the sections of the
//!   rest are [`Plan::dropped`], and their symbols neither define nor reference anything.
//! - Every library comes resolved ([`Linked`]: its install name read from the SDK's stub on
//!   macOS, glibc's soname on Linux); one resolved for another platform fails before any input
//!   is read.
//!
//! Iteration only: the worklist is a vector read from a cursor.

use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard};

use crate::Platform;
use crate::ar::{self, ArError};
use crate::libraries::Linked;
use crate::object::{self, Bind, Def, Object, ReadError};

/// Where an input came from: the package (`name@version`) whose build script made it, and the
/// file's name under that script's OUT_DIR.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Origin<'a> {
    pub package: &'a str,
    pub file: &'a str,
}

/// What an input is: an archive (whole when `+whole-archive`), or one plain object.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum InputKind {
    Archive { whole: bool },
    Object,
}

/// One input on the link line, in link order (NATIVE.md 3.2).
pub struct Input<'a> {
    pub from: Origin<'a>,
    pub bytes: &'a [u8],
    pub kind: InputKind,
}

/// What the program asks of its native image: the names its crates' foreign items declare
/// (`roots`), the names Rust exports (`rust`), both platform-mangled, and the libraries its
/// crates declare, resolved, in link order.
pub struct Wanted<'a> {
    pub roots: &'a [&'a [u8]],
    pub rust: &'a [&'a [u8]],
    pub libraries: &'a [Linked<'a>],
}

/// One object the image holds: input `input`'s member `member` (`u32::MAX` for a plain object).
#[blaze::linear]
pub struct Pulled<'a> {
    pub input: u32,
    pub member: u32,
    /// The member's name in its archive, or a plain object's file name: what a refusal about
    /// one of its relocations names (layout.rs [`crate::layout::Far`]).
    pub name: &'a [u8],
    pub object: Object<'a>,
}

impl<'a> DropWith<Alloc<'a>> for Pulled<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.object.drop_with(alloc);
    }
}

/// What one global name resolves to. `object` indexes [`Plan::objects`]; `symbol` that object's
/// symbols; `word` [`Plan::words`]; `index` [`Plan::imports`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Resolution {
    Defined { object: u32, symbol: u32 },
    Common { object: u32, symbol: u32, size: u64, align_log2: u8 },
    Rust { word: u32 },
    Import { index: u32, weak: bool },
    /// A name the linker defines (synthetic.rs: `___dso_handle`, a header, a boundary): no
    /// pulled member defines it and no Rust word is it; the layout gives its address from the
    /// name (layout.rs `Target::Linker`).
    Linker,
    /// A Linux glibc `libc_nonshared.a` stub synthesized into this image's `.text` so it passes
    /// this image's own `__dso_handle` and tail-calls its backing symbol (`stub.backing()`,
    /// resolved through `Plan::names` with normal object -> Rust word -> dynamic import order).
    Nonshared { stub: crate::synthetic::NonsharedStub },
}

/// The resolved link: what the layout (W3) and the record's builder (W7) take.
#[blaze::linear]
pub struct Plan<'a> {
    /// In pull order.
    pub objects: Vec<Pulled<'a>>,
    /// Every global name referenced or defined by a pulled object, sorted by name.
    pub names: Vec<(&'a [u8], Resolution)>,
    /// The Rust names C references, sorted.
    pub words: Vec<&'a [u8]>,
    /// The names the image imports, sorted.
    pub imports: Vec<&'a [u8]>,
    /// (object, section) of the losing COMDAT groups, in pull order then section order.
    pub dropped: Vec<(u32, u32)>,
    /// The libraries, in the order declared.
    pub libraries: Vec<Linked<'a>>,
}

impl<'a> DropWith<Alloc<'a>> for Plan<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.objects.drop_with_alloc_elems(alloc);
        self.names.drop_with(alloc);
        self.words.drop_with(alloc);
        self.imports.drop_with(alloc);
        self.dropped.drop_with(alloc);
        self.libraries.drop_with(alloc);
    }
}

/// Why the link was refused, naming the input, the member or the name, and the rule.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ResolveError<'a> {
    /// The input is not an archive W1's reader takes.
    Ar { from: Origin<'a>, why: ArError },
    /// A member (or a plain object, named by its file) is not an object W1's reader takes.
    Read { from: Origin<'a>, member: &'a [u8], why: ReadError },
    /// Two strong definitions of `name`, or a definition of the reserved image descriptor.
    Duplicate { name: &'a [u8], first: Origin<'a>, second: Origin<'a> },
    /// A Rust export also defined by a pulled member.
    RustAndNative { name: &'a [u8], from: Origin<'a> },
    /// A library resolved for another platform than the plan's (NATIVE.md 3.5).
    Library { name: &'a str, resolved_for: Platform },
    /// An allocation was refused.
    Alloc(AllocFailure),
    /// A length computation overflowed.
    Overflow { what: &'static str },
    /// A table index or count cannot be represented.
    Integer { what: &'static str, cause: core::num::TryFromIntError },
    /// Adding this input would exceed a 32-bit index in the plan.
    InputOverflow { from: Origin<'a>, what: &'static str, cause: core::num::TryFromIntError },
    /// An internal reference does not identify a record in the expected table.
    Inconsistent { table: &'static str },
}

/// A name that begins with this byte is the exact symbol that follows it, written with no
/// platform prefix. LLVM's rule (its `Mangler`: a global whose name starts with `\1` is emitted
/// as the rest, as is), which rustc passes through for a `#[link_name]` or `#[export_name]`
/// beginning with `\u{1}`: bindgen writes `#[link_name = "\u{1}_proc_listpids"]` for every name
/// it read from a header already mangled (on Mach-O the `_` is in the rest).
pub const VERBATIM: u8 = 0x01;

/// `name` as the platform's symbol tables write it: a leading `_` on Mach-O, as is on ELF; a
/// name that begins with [`VERBATIM`] is the rest, as is, on both.
pub fn mangle<'a>(platform: Platform, name: &str, alloc: Alloc<'a>) -> Result<Vec<u8>, ResolveError<'a>> {
    let (prefix, rest): (&[u8], &[u8]) = match name.as_bytes().split_first() {
        Some((&VERBATIM, rest)) => (b"", rest),
        Some(_) | None => match platform {
            Platform::MacosArm64 => (b"_", name.as_bytes()),
            Platform::LinuxArm64 | Platform::LinuxX86_64 => (b"", name.as_bytes()),
        },
    };
    with alloc = alloc {
        let len = prefix.len().checked_add(rest.len()).ok_or(ResolveError::Overflow { what: "mangled symbol length" })?;
        let out = Vec::try_with_capacity(len).map_err(ResolveError::Alloc)?;
        let mut out = LinearGuard::new(out, |v| v.drop_with(alloc));
        out.try_extend_from_slice(prefix).map_err(ResolveError::Alloc)?;
        out.try_extend_from_slice(rest).map_err(ResolveError::Alloc)?;
        Ok(LinearGuard::dismiss(out))
    }
}

/// The members to pull and what every name resolves to. `seed` is the hasher of the lookup
/// tables (blaze-hash has no type named `Seed`; its seed for ordinary keys is [`FixedState`],
/// zero-sized, its own value). Nothing of the tables' order reaches the plan.
pub fn plan<'a>(
    platform: Platform,
    inputs: &[Input<'a>],
    wanted: Wanted<'a>,
    seed: FixedState,
    alloc: Alloc<'a>,
) -> Result<Plan<'a>, ResolveError<'a>> {
    for &library in wanted.libraries {
        if library.platform() != platform {
            return Err(ResolveError::Library { name: library.library().name, resolved_for: library.platform() });
        }
    }
    let libraries = with alloc = alloc { Vec::try_from_slice(wanted.libraries) }.map_err(ResolveError::Alloc)?;

    // Only the plan escapes. Keep the worklist and the unpulled objects under
    // guards for every refusal as well as the successful handoff.
    let mut plan = LinearGuard::new(Plan {
        libraries,
        objects: Vec::new(),
        dropped: Vec::new(),
        names: Vec::new(),
        words: Vec::new(),
        imports: Vec::new(),
    }, |plan| plan.drop_with(alloc));
    let mut slots = LinearGuard::new(Vec::<Slot<'a>>::new(), |v| v.drop_with_alloc_elems(alloc));
    let mut queue = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
    let mut name_order = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
    let resolver = Resolver {
        platform,
        inputs,
        slots: &mut slots,
        lazy: Map::new(MapOpts { hasher: seed, alloc: alloc, capacity: None }),
        rust: Map::new(MapOpts { hasher: seed, alloc: alloc, capacity: None }),
        names: Map::new(MapOpts { hasher: seed, alloc: alloc, capacity: None }),
        name_order: &mut name_order,
        groups: Map::new(MapOpts { hasher: seed, alloc: alloc, capacity: None }),
        queue: &mut queue,
        plan: &mut plan,
    };
    with alloc = alloc { resolver.resolve(wanted) }?;
    Ok(LinearGuard::dismiss(plan))
}

/// A definition's strength, compared by `merge`.
#[derive(Clone, Copy)]
enum Strength {
    Strong,
    Weak,
    Common { size: u64, align_log2: u8 },
}

#[derive(Clone, Copy)]
struct Definition<'a> {
    object: u32,
    symbol: u32,
    strength: Strength,
    from: Origin<'a>,
}

/// What is known of one global name.
#[derive(Clone, Copy)]
struct NameState<'a> {
    def: Option<Definition<'a>>,
    /// Listed in `Wanted::roots` (an explicit runtime foreign root from the program's crates).
    root_ref: bool,
    /// A pulled object references it (roots alone do not make an import).
    member_ref: bool,
    /// Some pulled object's reference to it is strong.
    strong_ref: bool,
    /// It has been put on the worklist.
    queued: bool,
}

const UNKNOWN: NameState<'static> = NameState { def: None, root_ref: false, member_ref: false, strong_ref: false, queued: false };

/// One readable object: an archive member or a plain object, not yet pulled while `object` is
/// `Some`.
#[blaze::linear]
struct Slot<'a> {
    input: u32,
    member: u32,
    /// [`Pulled::name`].
    name: &'a [u8],
    object: Option<Object<'a>>,
}

impl<'a> DropWith<Alloc<'a>> for Slot<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        if let Some(object) = self.object {
            object.drop_with(alloc);
        }
    }
}

type Table<'a, V> = Map<&'a [u8], V, FixedState, Alloc<'a>>;

struct Resolver<'i, 'a> {
    platform: Platform,
    inputs: &'i [Input<'a>],
    slots: &'i mut Vec<Slot<'a>>,
    /// Name -> the slot whose member defines it, first archive in link order winning.
    lazy: Table<'a, u32>,
    rust: Table<'a, ()>,
    names: Table<'a, NameState<'a>>,
    /// First observation order, independent of hash buckets and queue eligibility.
    name_order: &'i mut Vec<&'a [u8]>,
    /// COMDAT signatures already taken.
    groups: Table<'a, ()>,
    queue: &'i mut Vec<&'a [u8]>,
    plan: &'i mut Plan<'a>,
}

/// Objects are appended in pull order. Sort only this object's new entries so both
/// the local run and the complete plan support binary search without a second index.
fn index_dropped(dropped: &mut [(u32, u32)], start: usize) -> Option<&[(u32, u32)]> {
    let here = dropped.get_mut(start..)?;
    here.sort_unstable();
    Some(here)
}

fn name_state<'m, 'a>(
    names: &'m mut Table<'a, NameState<'a>>,
    order: &mut Vec<&'a [u8]>,
    name: &'a [u8],
) -> Result<&'m mut NameState<'a>, ResolveError<'a>> using alloc: Alloc<'_> {
    let mut fresh = false;
    let state = names.try_get_or_insert_with(&name, |n| {
        fresh = true;
        (*n, UNKNOWN)
    }).map_err(ResolveError::Alloc)?;
    if fresh {
        order.try_push(name).map_err(|e| ResolveError::Alloc(e.why))?;
    }
    Ok(state)
}

/// Whether `bind` makes an undefined reference weak.
fn weak_bind(bind: Bind) -> bool {
    matches!(bind, Bind::Weak | Bind::WeakUndefined)
}

/// The ELF gABI gives a global tentative definition priority over a weak definition.
fn merge<'a>(platform: Platform, name: &'a [u8], old: Definition<'a>, new: Definition<'a>) -> Result<Definition<'a>, ResolveError<'a>> {
    match (old.strength, new.strength) {
        (Strength::Strong, Strength::Strong) => Err(ResolveError::Duplicate { name, first: old.from, second: new.from }),
        (Strength::Strong, Strength::Weak | Strength::Common { .. }) | (Strength::Weak, Strength::Weak) => Ok(old),
        (Strength::Weak | Strength::Common { .. }, Strength::Strong) => Ok(new),
        (Strength::Weak, Strength::Common { .. }) => Ok(if platform.is_linux() { new } else { old }),
        (Strength::Common { .. }, Strength::Weak) => Ok(if platform.is_linux() { old } else { new }),
        (Strength::Common { size: a, align_log2: x }, Strength::Common { size: b, align_log2: y }) => {
            let keep = if b > a { new } else { old };
            Ok(Definition { strength: Strength::Common { size: a.max(b), align_log2: x.max(y) }, ..keep })
        }
    }
}

impl<'i, 'a> Resolver<'i, 'a> {
    fn resolve(mut self, wanted: Wanted<'a>) -> Result<(), ResolveError<'a>> using alloc: Alloc<'a> {
        for &name in wanted.rust {
            self.rust.try_get_or_insert_with(&name, |n| (*n, ())).map_err(ResolveError::Alloc)?;
        }
        let mut eager = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
        self.read_inputs(&mut eager)?;
        for &root in wanted.roots {
            let state = name_state(&mut self.names, self.name_order, root)?;
            state.root_ref = true;
            if !state.queued {
                state.queued = true;
                self.queue.try_push(root).map_err(|e| ResolveError::Alloc(e.why))?;
            }
        }
        for &slot in eager.iter() {
            self.pull(slot)?;
        }
        self.drain_queue()?;
        self.pull_nonshared_backings()?;
        self.finish()
    }

    /// Reads every input in link order into slots; fills the lazy table from the members of the
    /// archives that are not whole; records the slots pulled whatever the roots (plain objects
    /// and whole archives' members), in link order.
    fn read_inputs(&mut self, eager: &mut Vec<u32>) -> Result<(), ResolveError<'a>> using alloc: Alloc<'a> {
        let inputs = self.inputs;
        for (index, input) in inputs.iter().enumerate() {
            let limit = |what| move |cause| ResolveError::InputOverflow { from: input.from, what, cause };
            let input_index = u32::try_from(index).map_err(limit("input index"))?;
            match input.kind {
                InputKind::Object => {
                    let object = object::read(self.platform, input.bytes).map_err(|why| ResolveError::Read {
                        from: input.from,
                        member: input.from.file.as_bytes(),
                        why,
                    })?;
                    let slot = self.add_slot(Slot { input: input_index, member: u32::MAX, name: input.from.file.as_bytes(), object: Some(object) }, input.from)?;
                    eager.try_push(slot).map_err(|e| ResolveError::Alloc(e.why))?;
                }
                InputKind::Archive { whole } => {
                    let archive = ar::read(input.bytes).map_err(|why| ResolveError::Ar { from: input.from, why })?;
                    let archive = LinearGuard::new(archive, |archive| archive.drop_with(alloc));
                    for (position, member) in archive.members.iter().enumerate() {
                        let member_index = u32::try_from(position).map_err(limit("archive member index"))?;
                        let object = object::read(self.platform, member.bytes).map_err(|why| ResolveError::Read {
                            from: input.from,
                            member: member.name,
                            why,
                        })?;
                        let object = LinearGuard::new(object, |object| object.drop_with(alloc));
                        let slot = u32::try_from(self.slots.len()).map_err(limit("slot index"))?;
                        if whole {
                            eager.try_push(slot).map_err(|e| ResolveError::Alloc(e.why))?;
                        } else {
                            for symbol in object.symbols.iter() {
                                let defines = matches!(symbol.def, Def::In { .. } | Def::Absolute(_));
                                if defines && matches!(symbol.bind, Bind::Global | Bind::Weak) {
                                    // First archive in link order wins: an existing entry is kept.
                                    self.lazy
                                        .try_get_or_insert_with(&symbol.name, |n| (*n, slot))
                                        .map_err(ResolveError::Alloc)?;
                                }
                            }
                        }
                        self.add_slot(Slot { input: input_index, member: member_index, name: member.name, object: Some(LinearGuard::dismiss(object)) }, input.from)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn add_slot(&mut self, slot: Slot<'a>, from: Origin<'a>) -> Result<u32, ResolveError<'a>> using alloc: Alloc<'_> {
        let slot = LinearGuard::new(slot, |slot| slot.drop_with(alloc));
        let index = u32::try_from(self.slots.len()).map_err(|cause| ResolveError::InputOverflow { from, what: "slot index", cause })?;
        self.slots.try_push(LinearGuard::dismiss(slot)).map_err(|refused| {
            refused.value.drop_with(alloc);
            ResolveError::Alloc(refused.why)
        })?;
        Ok(index)
    }

    /// Pops the worklist in FIFO order until it is empty; a name that is neither defined nor a
    /// Rust export and is lazy pulls its member.
    fn drain_queue(&mut self) -> Result<(), ResolveError<'a>> using alloc: Alloc<'_> {
        let mut head = 0;
        while let Some(&name) = self.queue.get(head) {
            head += 1;
            if matches!(self.names.get(&name), Some(state) if state.def.is_some()) || self.rust.contains_key(&name) {
                continue;
            }
            if let Some(&slot) = self.lazy.get(&name) {
                self.pull(slot)?;
            }
        }
        Ok(())
    }

    /// Pulls one slot (nothing when it is pulled already): its COMDAT groups first, then its
    /// global definitions, then its undefined references onto the worklist.
    fn pull(&mut self, slot: u32) -> Result<(), ResolveError<'a>> using alloc: Alloc<'_> {
        let Resolver { platform, inputs, slots, rust, names, name_order, groups, queue, plan, .. } = self;
        let Plan { objects, dropped, .. } = plan;
        // `slot` came from `add_slot` (the lazy table or the eager list): always in range.
        let slot = usize::try_from(slot).map_err(|cause| ResolveError::Integer { what: "slot index", cause })?;
        let entry = slots.get_mut(slot).ok_or(ResolveError::Inconsistent { table: "slots" })?;
        let input_index = usize::try_from(entry.input).map_err(|cause| ResolveError::Integer { what: "input index", cause })?;
        let from = inputs.get(input_index).ok_or(ResolveError::Inconsistent { table: "inputs" })?.from;
        let Some(object) = entry.object.take() else {
            return Ok(());
        };
        let (input, member, name) = (entry.input, entry.member, entry.name);
        let index = match u32::try_from(objects.len()) {
            Ok(index) => index,
            Err(cause) => {
                object.drop_with(alloc);
                return Err(ResolveError::InputOverflow { from, what: "object index", cause });
            }
        };
        objects.try_push(Pulled { input, member, name, object }).map_err(|refused| {
            refused.value.drop_with(alloc);
            ResolveError::Alloc(refused.why)
        })?;
        let object = &objects.last().ok_or(ResolveError::Inconsistent { table: "pulled objects" })?.object;

        let start = dropped.len();
        for group in object.groups.iter() {
            let mut fresh = false;
            groups
                .try_get_or_insert_with(&group.signature, |signature| {
                    fresh = true;
                    (*signature, ())
                })
                .map_err(ResolveError::Alloc)?;
            if !fresh {
                for &section in group.sections.iter() {
                    dropped.try_push((index, section)).map_err(|e| ResolveError::Alloc(e.why))?;
                }
            }
        }

        let here = index_dropped(dropped, start).ok_or(ResolveError::Read {
            from,
            member: name,
            why: ReadError::Malformed { what: "COMDAT run starts past the dropped sections", at: 0 },
        })?;
        for (position, symbol) in object.symbols.iter().enumerate() {
            if symbol.bind == Bind::Local {
                continue;
            }
            if matches!(symbol.def, Def::In { section, .. } if here.binary_search(&(index, section)).is_ok()) {
                continue;
            }
            let name = symbol.name;
            let strength = match symbol.def {
                Def::Undefined => {
                    let weak = weak_bind(symbol.bind);
                    let state = name_state(names, name_order, name)?;
                    state.member_ref = true;
                    state.strong_ref |= !weak;
                    // lld ELF: a weak undefined reference does not pull; ld64: it does.
                    let pulls = !weak || *platform == Platform::MacosArm64;
                    if pulls && !state.queued {
                        state.queued = true;
                        queue.try_push(name).map_err(|e| ResolveError::Alloc(e.why))?;
                    }
                    continue;
                }
                Def::Common { size, align_log2 } => Strength::Common { size, align_log2 },
                Def::Absolute(_) | Def::In { .. } => {
                    if weak_bind(symbol.bind) {
                        Strength::Weak
                    } else {
                        Strength::Strong
                    }
                }
            };
            if rust.contains_key(&name) {
                return Err(ResolveError::RustAndNative { name, from });
            }
            let symbol_index = u32::try_from(position).map_err(|cause| ResolveError::Read {
                from,
                member: entry.name,
                why: ReadError::Integer { what: "symbol index", at: 0, cause },
            })?;
            let new = Definition { object: index, symbol: symbol_index, strength, from };
            let state = name_state(names, name_order, name)?;
            state.def = Some(match state.def {
                None => new,
                Some(old) => merge(*platform, name, old, new)?,
            });
        }
        Ok(())
    }

    /// For every Linux glibc `libc_nonshared.a` stub that will be synthesized (strongly
    /// referenced by a pulled object or requested as a runtime root, and not defined by any
    /// pulled object or Rust export), records a strong undefined reference to `stub.backing()`
    /// and drains the archive pull queue so backing symbols resolve through the exact same
    /// pulled-object -> Rust-export -> dynamic-import precedence as a real archive member.
    fn pull_nonshared_backings(&mut self) -> Result<(), ResolveError<'a>> using alloc: Alloc<'_> {
        use crate::synthetic::NonsharedStub;

        if !self.platform.is_linux() {
            return Ok(());
        }
        let mut backings = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
        loop {
            backings.clear();
            for &name in self.name_order.iter() {
                let state = self.names.get(&name).ok_or(ResolveError::Inconsistent { table: "names" })?;
                if state.def.is_none()
                    && !self.rust.contains_key(&name)
                    && (state.strong_ref || state.root_ref)
                {
                    let Some(stub) = NonsharedStub::of(self.platform, name) else { continue };
                    let backing = stub.backing();
                    let already = matches!(self.names.get(&backing), Some(b) if b.member_ref && b.strong_ref);
                    if !already {
                        backings.try_push(backing).map_err(|e| ResolveError::Alloc(e.why))?;
                    }
                }
            }
            if backings.is_empty() {
                return Ok(());
            }
            backings.sort_unstable();
            backings.dedup();
            for &backing in backings.iter() {
                let state = name_state(&mut self.names, self.name_order, backing)?;
                state.member_ref = true;
                state.strong_ref = true;
                if !state.queued {
                    state.queued = true;
                    self.queue.try_push(backing).map_err(|e| ResolveError::Alloc(e.why))?;
                }
            }
            self.drain_queue()?;
        }
    }

    /// The plan: names sorted, words and imports sorted, each name's index into them assigned by
    /// walking the sorted lists together (both are subsequences of the sorted names).
    fn finish(self) -> Result<(), ResolveError<'a>> using alloc: Alloc<'_> {
        use crate::synthetic::NonsharedStub;

        // Layout always exports the descriptor. A second definition would give
        // one name two addresses, leaving the loader's choice to symbol order.
        let descriptor = crate::image::descriptor_name(self.platform);
        if let Some(def) = self.names.get(&descriptor).and_then(|state| state.def) {
            return Err(ResolveError::Duplicate {
                name: descriptor,
                first: Origin { package: "blaze-native", file: "<image descriptor>" },
                second: def.from,
            });
        }

        let mut active_stubs = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
        for &name in self.name_order.iter() {
            let state = self.names.get(&name).ok_or(ResolveError::Inconsistent { table: "names" })?;
            if state.def.is_none()
                && !self.rust.contains_key(&name)
                && (state.strong_ref || state.root_ref)
            {
                let Some(stub) = NonsharedStub::of(self.platform, name) else { continue };
                active_stubs.try_push(stub).map_err(|e| ResolveError::Alloc(e.why))?;
            }
        }
        active_stubs.sort_unstable();
        active_stubs.dedup();
        let Plan { names, words, imports, objects, dropped, .. } = self.plan;
        let mut sections = Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
        let mut indexed = false;
        for &name in self.name_order.iter() {
            let state = self.names.get(&name).ok_or(ResolveError::Inconsistent { table: "names" })?;
            let resolution = match state.def {
                Some(Definition { object, symbol, strength: Strength::Common { size, align_log2 }, .. }) => {
                    Resolution::Common { object, symbol, size, align_log2 }
                }
                Some(Definition { object, symbol, strength: Strength::Strong | Strength::Weak, .. }) => Resolution::Defined { object, symbol },
                None if self.rust.contains_key(&name) => {
                    let overridden_alias = matches!(NonsharedStub::of(self.platform, name), Some(s) if active_stubs.binary_search(&s).is_ok());
                    if !state.member_ref && !overridden_alias {
                        continue;
                    }
                    words.try_push(name).map_err(|e| ResolveError::Alloc(e.why))?;
                    Resolution::Rust { word: 0 }
                }
                // Linux glibc `libc_nonshared.a` stubs behave like static archive members:
                // synthesize a DSO-bound stub only when strongly referenced by a pulled member
                // or explicitly requested as a runtime root (preserving weak undefined probes
                // like `if (pthread_atfork != NULL)` as unresolved weak imports). Once a member
                // stub is active, every non-overridden alias resolves to it too.
                None if matches!(NonsharedStub::of(self.platform, name), Some(s) if active_stubs.binary_search(&s).is_ok()) => {
                    let Some(stub) = NonsharedStub::of(self.platform, name) else {
                        continue;
                    };
                    Resolution::Nonshared { stub }
                }
                // A root nothing defines and no member references: if it is a section boundary
                // symbol (`__start_<sec>`/`__stop_<sec>` or `section$start$`/`section$end$`) for
                // a section that a pulled native object defines, resolve it as `Linker` so the
                // image exports the boundary for Rust callers; otherwise bound through the image
                // handle.
                None if !state.member_ref => {
                    let Some(crate::synthetic::Synthetic::Section { segment, section, .. }) = crate::synthetic::of(self.platform, name) else {
                        continue;
                    };
                    // Build once, only if a boundary root needs it. Both indices were
                    // bounded when the object and its section headers were read.
                    if !indexed {
                        for (o, pulled) in objects.iter().enumerate() {
                            let o = u32::try_from(o).map_err(|cause| ResolveError::Integer { what: "object index", cause })?;
                            for (s, sec) in pulled.object.sections.iter().enumerate() {
                                let s = u32::try_from(s).map_err(|cause| ResolveError::Integer { what: "section index", cause })?;
                                if dropped.binary_search(&(o, s)).is_err() {
                                    let key = (sec.segment, sec.name);
                                    sections.try_get_or_insert_with(&key, |k| (*k, ())).map_err(ResolveError::Alloc)?;
                                }
                            }
                        }
                        indexed = true;
                    }
                    if !sections.contains_key(&(segment, section)) {
                        continue;
                    }
                    Resolution::Linker
                }
                // No member defines it: the linker does, when it is one of its names (lld adds a
                // synthetic symbol only where the name is still undefined).
                None if crate::synthetic::of(self.platform, name).is_some() => Resolution::Linker,
                None => {
                    imports.try_push(name).map_err(|e| ResolveError::Alloc(e.why))?;
                    Resolution::Import { index: 0, weak: !state.strong_ref }
                }
            };
            names.try_push((name, resolution)).map_err(|e| ResolveError::Alloc(e.why))?;
        }
        // Mirror pulling the full `libc_nonshared.a` archive member: record every non-overridden
        // alias of each active stub (or preserve an unreferenced Rust override so `layout::lay`
        // does not export the stub under that alias).
        for &stub in active_stubs.iter() {
            for &alias in stub.export_names() {
                if self.names.contains_key(&alias) {
                    continue;
                }
                if self.rust.contains_key(&alias) {
                    words.try_push(alias).map_err(|e| ResolveError::Alloc(e.why))?;
                    names.try_push((alias, Resolution::Rust { word: 0 })).map_err(|e| ResolveError::Alloc(e.why))?;
                } else {
                    names.try_push((alias, Resolution::Nonshared { stub })).map_err(|e| ResolveError::Alloc(e.why))?;
                }
            }
        }
        // Words and imports are disjoint subsequences of this 32-bit index space.
        u32::try_from(names.len()).map_err(|cause| ResolveError::Integer { what: "name count", cause })?;
        names.sort_unstable_by(|a, b| a.0.cmp(b.0));
        words.sort_unstable();
        imports.sort_unstable();
        let (mut next_word, mut next_import) = (0u32, 0u32);
        for (_, resolution) in names.iter_mut() {
            match resolution {
                Resolution::Rust { word } => {
                    *word = next_word;
                    next_word += 1;
                }
                Resolution::Import { index, .. } => {
                    *index = next_import;
                    next_import += 1;
                }
                Resolution::Defined { .. } | Resolution::Common { .. } | Resolution::Linker | Resolution::Nonshared { .. } => {}
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{Definition, Origin, Platform, Strength, index_dropped, merge};

    #[test]
    fn elf_common_beats_weak_in_either_order() {
        let from = Origin { package: "test", file: "defs.o" };
        let weak = Definition { object: 0, symbol: 0, strength: Strength::Weak, from };
        let common = Definition { object: 1, strength: Strength::Common { size: 8, align_log2: 3 }, ..weak };
        let strong = Definition { object: 2, strength: Strength::Strong, ..weak };
        let other = Definition { object: 3, ..weak };
        for (first, second, winner) in [(weak, common, 1), (common, weak, 1), (weak, strong, 2), (weak, other, 0)] {
            assert_eq!(merge(Platform::LinuxX86_64, b"x", first, second).expect("winner").object, winner);
        }
    }

    #[test]
    fn comdat_index_is_local_to_each_pull() {
        let mut dropped = [(0, 9), (0, 3), (2, 7), (2, 1), (2, 5)];
        let first = index_dropped(&mut dropped[..2], 0).expect("first run");
        assert_eq!(first, &[(0, 3), (0, 9)]);
        assert!(matches!(index_dropped(&mut dropped[..2], 2), Some([])));
        assert_eq!(index_dropped(&mut dropped[..2], 3), None);
        let here = index_dropped(&mut dropped, 2).expect("second run");
        assert_eq!(here, &[(2, 1), (2, 5), (2, 7)]);
        assert!(here.binary_search(&(2, 3)).is_err());
        assert_eq!(dropped.binary_search(&(0, 3)), Ok(0));
        assert_eq!(dropped.binary_search(&(2, 5)), Ok(3));
    }
}
