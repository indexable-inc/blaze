//! The world described from flecs's own reflection: what each component holds, which the host keeps, what reflection still
//! leaves out, and (with the json addon) the rows a query string matches.
//!
//! This is the schema the repl turns into types for a cell's check (docs/repl-live-types.md): it is read from the world as it
//! is now, so a component a plugin or a script registered later is in it, and nothing is written by hand on either side.
//!
//! Driver over flecs's reflection and json addon. Each reader has an `_in` form that writes its text in the allocator it is
//! handed and refuses with a typed [`ReflectError`]; the plain form (std `String`, `String` errors) is the old signature,
//! kept for callers not yet handed an allocator, and takes the process heap (`Heap::process`, counted by the ratchet)
//! until they are ported (tools/switches.txt).
use crate::WorldRef;
use blaze_own::{Alloc, Heap, OsStr, String, Vec};
#[cfg(feature = "json")]
use blaze_text::Shown;
use blaze_text::{Put, Show, Writes, text_in};
use core::ffi::{CStr, c_char};
use hyperion_ecs::component::{UNREFLECTED_NAME, mark};
use hyperion_ecs::sys;

/// The tag on a component's entity that says den-native keeps it: it writes the component itself (every frame, or from the
/// daemon's state), so the schema gives cells a read-only type for it and a cell's write to it is refused. A component is the
/// host's from its registration until [`ComponentView::writable`](crate::ComponentView::writable) says scene scripts and cells
/// may write it.
pub const HOST_OWNED: &str = "den.HostOwned";

/// Takes a string flecs allocated: a copy in `alloc` (lossy where it is not UTF-8), and the original freed on flecs's allocator.
///
/// # Safety
/// `p` is null or a NUL-terminated string from flecs's allocator that nothing else frees.
unsafe fn take<'a>(p: *mut c_char, alloc: Alloc<'a>) -> Option<String<Alloc<'a>>> {
    if p.is_null() {
        return None;
    }
    // SAFETY: the caller's contract.
    let out = text_in(alloc, |o| o.show(OsStr::from_bytes(unsafe { CStr::from_ptr(p) }.to_bytes())));
    // SAFETY: `free_` is flecs's allocator, read by value; `p` came from it and is freed once, here.
    if let Some(free) = unsafe { sys::ecs_os_api.free_ } {
        unsafe { free(p.cast()) };
    }
    Some(out)
}

/// `s` with a NUL after it, in `alloc`, for flecs; `None` when `s` holds a NUL (no C string can name it).
fn c_in<'a>(s: &str, alloc: Alloc<'a>) -> Option<Vec<u8, Alloc<'a>>> {
    if s.as_bytes().contains(&0) {
        return None;
    }
    let mut v = Vec::with_capacity_in(s.len() + 1, alloc);
    v.extend_from_slice(s.as_bytes());
    v.push(0);
    Some(v)
}

/// Root scopes whose components are not the world's own: flecs's (its builtins print without the `flecs.core.` prefix, so a
/// path cannot tell), hyperion's shared types (`types.r<key>`) and its layout hash (`mc.LayoutHash`).
const HIDDEN_SCOPES: [&str; 3] = ["flecs", "types", "mc"];

/// Whether `e` lives under one of [`HIDDEN_SCOPES`].
///
/// # Safety
/// `w` is a live world and `e` an entity alive in it.
unsafe fn hidden(w: *mut sys::ecs_world_t, e: sys::ecs_entity_t) -> bool {
    let mut root = e;
    // SAFETY: the caller's contract; parents of a live entity are alive.
    unsafe {
        loop {
            let parent = sys::ecs_get_parent(w, root);
            if parent == 0 {
                break;
            }
            root = parent;
        }
        if root == e {
            return false;
        }
        let name = sys::ecs_get_name(w, root);
        !name.is_null() && CStr::from_ptr(name).to_str().is_ok_and(|n| HIDDEN_SCOPES.contains(&n))
    }
}

/// Component `C` of entity `e`, if it has one.
///
/// # Safety
/// `w` is live, and `C` is the type of component `id`.
unsafe fn get<'w, C>(w: *mut sys::ecs_world_t, e: sys::ecs_entity_t, id: sys::ecs_id_t) -> Option<&'w C> {
    // SAFETY: the caller's contract; flecs returns null or a pointer to a live `C` of `e`.
    unsafe { sys::ecs_get_id(w, e, id).cast::<C>().as_ref() }
}

/// The entity at `path`, 0 when there is none (a path holding a NUL names none).
///
/// # Safety
/// `w` is live.
unsafe fn lookup(w: *mut sys::ecs_world_t, path: &str, alloc: Alloc<'_>) -> sys::ecs_entity_t {
    let Some(c) = c_in(path, alloc) else { return 0 };
    // SAFETY: the caller's contract; `c` is NUL-terminated.
    unsafe { sys::ecs_lookup(w, c.as_ptr().cast()) }
}

/// Reads type entities as den's schema: flecs's type info JSON (`["float"]`, `{"x": ...}`, `["enum", ...]`, `["array", T, n]`,
/// `["vector", T]`), the same text `ecs_type_info_to_json` writes but compact, plus what den's marks on an opaque type say and
/// flecs's type info cannot: `["option", T]`, `["oneof", {"Variant": T}]` and `["json"]`. A value inside a component whose
/// type is another component's (every colour member is `Rgba`: hyperion-ecs shares one type per shape) is `["ref", "Rgba"]`,
/// where flecs's own type info would repeat the struct, so the repl gives every colour one type.
///
/// Strings are written with blaze-text's JSON escaper (`\n \r \t \b \f` by name, other controls `\u00XX`); the walk's own
/// quoting it replaced wrote every control as `\u00XX`. Both are the same JSON to flecs's reader and the repl's.
struct Walk<'a> {
    w: *mut sys::ecs_world_t,
    optional: sys::ecs_entity_t,
    choice: sys::ecs_entity_t,
    json: sys::ecs_entity_t,
    /// Where reflection could not say what a type holds, as paths from the component.
    gaps: Vec<String<Alloc<'a>>, Alloc<'a>>,
    alloc: Alloc<'a>,
}

impl<'a> Walk<'a> {
    /// # Safety
    /// `w` is a live world.
    unsafe fn new(w: *mut sys::ecs_world_t, alloc: Alloc<'a>) -> Self {
        // SAFETY: the caller's contract.
        unsafe {
            Self {
                w,
                optional: lookup(w, mark::OPTIONAL, alloc),
                choice: lookup(w, mark::CHOICE, alloc),
                json: lookup(w, mark::JSON, alloc),
                gaps: Vec::new_in(alloc),
                alloc,
            }
        }
    }

    fn has(&self, e: sys::ecs_entity_t, id: sys::ecs_id_t) -> bool {
        // SAFETY: `self.w` is live; `e` is a type entity of it.
        id != 0 && unsafe { sys::ecs_has_id(self.w, e, id) }
    }

    fn gap(&mut self, at: &str, why: &str) {
        let alloc = self.alloc;
        self.gaps.push(text_in(alloc, |o| o.str(at).str(why)));
    }

    /// `at` with `suffix` after it (`a?`, `a[]`), or `.name` (`a.b`; `b` at the component itself).
    fn path(&self, at: &str, sep: &str, name: &str) -> String<Alloc<'a>> {
        text_in(self.alloc, |o| if at.is_empty() && sep == "." { o.str(name) } else { o.str(at).str(sep).str(name) })
    }

    /// The type `t`, read at `at` (for a gap's path; empty for the component itself), written into `out`.
    fn ty<P: Put + ?Sized>(&mut self, t: sys::ecs_entity_t, at: &str, out: &mut P) {
        let w = self.w;
        // SAFETY: `w` is live and `t` one of its entities; each component is read as its own type.
        unsafe {
            if !at.is_empty() && self.has(t, sys::FLECS_IDEcsStructID_) && !hidden(w, t) {
                if let Some(path) = take(sys::ecs_get_path_w_sep(w, 0, t, c".".as_ptr(), core::ptr::null()), self.alloc) {
                    out.str("[\"ref\",").json_str(path.as_str()).str("]");
                    return;
                }
            }
            if let Some(p) = get::<sys::EcsPrimitive>(w, t, sys::FLECS_IDEcsPrimitiveID_) {
                out.str("[").json_str(primitive(p.kind)).str("]");
                return;
            }
            if self.has(t, sys::FLECS_IDEcsEnumID_) {
                out.str("[\"enum\"");
                self.constants(t, out);
                out.str("]");
                return;
            }
            if self.has(t, sys::FLECS_IDEcsBitmaskID_) {
                out.str("[\"bitmask\"");
                self.constants(t, out);
                out.str("]");
                return;
            }
            if let Some(o) = get::<sys::EcsOpaque>(w, t, sys::FLECS_IDEcsOpaqueID_) {
                let o = *o;
                if o.serialize.is_none() {
                    self.gap(at, " (an opaque type with no serializer)");
                    out.str("\"opaque\"");
                    return;
                }
                if self.has(t, self.json) {
                    out.str("[\"json\"]");
                    return;
                }
                if self.has(t, self.optional) {
                    let Some(v) = get::<sys::EcsVector>(w, o.as_type, sys::FLECS_IDEcsVectorID_) else {
                        self.gap(at, " (an optional value that is not a vector)");
                        out.str("\"opaque\"");
                        return;
                    };
                    let inner = self.path(at, "?", "");
                    out.str("[\"option\",");
                    self.ty(v.type_, inner.as_str(), out);
                    out.str("]");
                    return;
                }
                if self.has(t, self.choice) {
                    out.str("[\"oneof\",");
                    self.ty(o.as_type, at, out);
                    out.str("]");
                    return;
                }
                self.ty(o.as_type, at, out);
                return;
            }
            if let Some(s) = get::<sys::EcsStruct>(w, t, sys::FLECS_IDEcsStructID_) {
                let members = core::slice::from_raw_parts(s.members.array.cast::<sys::ecs_member_t>(), usize::try_from(s.members.count).unwrap_or(0));
                out.str("{");
                for (i, m) in members.iter().enumerate() {
                    let name = if m.name.is_null() { OsStr::from_text("") } else { OsStr::from_bytes(CStr::from_ptr(m.name).to_bytes()) };
                    let name = text_in(self.alloc, |o| o.show(name));
                    let here = self.path(at, ".", name.as_str());
                    if i > 0 {
                        out.str(",");
                    }
                    out.json_str(name.as_str()).str(":");
                    if m.count > 0 {
                        out.str("[\"array\",");
                        self.ty(m.type_, here.as_str(), out);
                        out.str(",").int(m.count).str("]");
                    } else {
                        self.ty(m.type_, here.as_str(), out);
                    }
                }
                out.str("}");
                return;
            }
            if let Some(a) = get::<sys::EcsArray>(w, t, sys::FLECS_IDEcsArrayID_) {
                let (elem, count) = (a.type_, a.count);
                let inner = self.path(at, "[]", "");
                out.str("[\"array\",");
                self.ty(elem, inner.as_str(), out);
                out.str(",").int(count).str("]");
                return;
            }
            if let Some(v) = get::<sys::EcsVector>(w, t, sys::FLECS_IDEcsVectorID_) {
                let elem = v.type_;
                let inner = self.path(at, "[]", "");
                out.str("[\"vector\",");
                self.ty(elem, inner.as_str(), out);
                out.str("]");
                return;
            }
        }
        if at.is_empty() {
            self.gap("(the component itself)", "");
        } else {
            self.gap(at, "");
        }
        out.str("\"opaque\"");
    }

    /// An enum's or bitmask's constants as `,"A","B"`, in the order flecs keeps them (its children).
    fn constants<P: Put + ?Sized>(&self, t: sys::ecs_entity_t, out: &mut P) {
        // SAFETY: `self.w` is live; the iterator runs to its end, which finishes it.
        unsafe {
            let mut it = sys::ecs_each_id(self.w, hyperion_ecs::pair(sys::EcsChildOf, t));
            while sys::ecs_each_next(&mut it) {
                for i in 0..usize::try_from(it.count).unwrap_or(0) {
                    let name = sys::ecs_get_name(self.w, *it.entities.add(i));
                    if !name.is_null() {
                        let name = text_in(self.alloc, |o| o.show(OsStr::from_bytes(CStr::from_ptr(name).to_bytes())));
                        out.str(",").json_str(name.as_str());
                    }
                }
            }
        }
    }
}

/// flecs's type info name of a primitive kind (as `flecs_json_typeinfo_ser_primitive` writes it).
fn primitive(kind: sys::ecs_primitive_kind_t) -> &'static str {
    match kind {
        sys::EcsBool => "bool",
        sys::EcsChar | sys::EcsString => "text",
        sys::EcsByte => "byte",
        sys::EcsF32 | sys::EcsF64 => "float",
        sys::EcsEntity => "entity",
        sys::EcsId => "id",
        _ => "int",
    }
}

/// One component of the world: its path, its id and its size.
struct Found<'a> {
    path: String<Alloc<'a>>,
    id: sys::ecs_entity_t,
    size: i32,
}

/// Why a reader or [`WorldRef::set_json_in`] refused, naming what it was given.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ReflectError<'s> {
    /// A query string with a NUL in it.
    NulInQuery { expr: &'s str },
    /// flecs could not read the query (it logs why).
    Query { expr: &'s str },
    /// flecs could not serialize the rows of the query.
    QueryRows { expr: &'s str },
    /// No entity has that path.
    NoEntity { path: &'s str },
    /// flecs could not serialize the entity.
    Entity { path: &'s str },
    /// A value with a NUL in it.
    NulInValue { json: &'s str },
    /// The component is the host's ([`HOST_OWNED`]): it writes it itself, so a write would be lost.
    HostOwned { path: &'s str, component: &'s str },
    /// No component has that name.
    NoComponent { component: &'s str },
    /// The component is a tag: nothing to set.
    Tag { path: &'s str, component: &'s str },
    /// The value does not fit the component's type.
    DoesNotFit { component: &'s str, json: &'s str },
    /// flecs could not serialize the component's value after the write.
    Value { path: &'s str, component: &'s str },
}

impl Show for ReflectError<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            ReflectError::NulInQuery { expr } => out.str("a query cannot hold a NUL: ").escaped(expr),
            ReflectError::Query { expr } => out.str("flecs could not read the query `").str(expr).str("`"),
            ReflectError::QueryRows { expr } => out.str("flecs could not serialize the rows of `").str(expr).str("`"),
            ReflectError::NoEntity { path } => out.str("the world has no entity `").str(path).str("`"),
            ReflectError::Entity { path } => out.str("flecs could not serialize `").str(path).str("`"),
            ReflectError::NulInValue { json } => out.str("a value cannot hold a NUL: ").escaped(json),
            ReflectError::HostOwned { path, component } => out
                .str("`")
                .str(component)
                .str("` is the app's own (")
                .str(HOST_OWNED)
                .str("): it writes it itself, so a write to `")
                .str(path)
                .str("` would be lost"),
            ReflectError::NoComponent { component } => out.str("the world has no component `").str(component).str("`"),
            ReflectError::Tag { path, component } => {
                out.str("`").str(component).str("` holds no data (a tag): there is nothing to set on `").str(path).str("`")
            }
            ReflectError::DoesNotFit { component, json } => {
                out.str(json).str(" does not fit `").str(component).str("` (its type: world.schema(\"").str(component).str("\"))")
            }
            ReflectError::Value { path, component } => {
                out.str("flecs could not serialize `").str(component).str("` of `").str(path).str("`")
            }
        };
    }
}

/// The old forms' text: the error's words as a std `String`.
#[cfg(feature = "json")]
fn words(e: ReflectError<'_>) -> std::string::String {
    std::string::ToString::to_string(&Shown(e))
}

impl WorldRef<'_> {
    /// Every component of the world but flecs's and hyperion's own, by path (`.` between parents), sorted, in `alloc`.
    fn components<'a>(self, alloc: Alloc<'a>) -> Vec<Found<'a>, Alloc<'a>> {
        let w = self.raw().as_ptr();
        let mut found = Vec::new_in(alloc);
        // SAFETY: `w` is a live world; the iterator is run to its end, which finishes it; each path is taken (freed) once.
        unsafe {
            let mut it = sys::ecs_each_id(w, sys::FLECS_IDEcsComponentID_);
            while sys::ecs_each_next(&mut it) {
                for i in 0..usize::try_from(it.count).unwrap_or(0) {
                    let e = *it.entities.add(i);
                    if hidden(w, e) {
                        continue;
                    }
                    let Some(path) = take(sys::ecs_get_path_w_sep(w, 0, e, c".".as_ptr(), core::ptr::null()), alloc) else { continue };
                    let size = get::<sys::EcsComponent>(w, e, sys::FLECS_IDEcsComponentID_).map_or(0, |c| c.size);
                    found.push(Found { path, id: e, size });
                }
            }
        }
        found.sort_unstable_by(|a, b| a.path.as_str().cmp(b.path.as_str()));
        found
    }

    /// The world's components as den's schema: `{"components":{"Pos":{"x":["float"],"y":["float"]},"Mode":null},"host":["Rect"]}`,
    /// written into `out`, with `alloc` for the walk's scratch. A component's value is its type as [`Walk`] reads it (`null` for a
    /// tag, `"opaque"` for data reflection cannot describe); `host` names the components den-native keeps ([`HOST_OWNED`] on their
    /// entity).
    pub fn schema_json_into<P: Put + ?Sized>(self, out: &mut P, alloc: Alloc<'_>) {
        let w = self.raw().as_ptr();
        // SAFETY: `w` is a live world.
        let (mut walk, host) = unsafe { (Walk::new(w, alloc), lookup(w, HOST_OWNED, alloc)) };
        let components = self.components(alloc);
        out.str("{\"components\":{");
        for (i, c) in components.iter().enumerate() {
            if i > 0 {
                out.str(",");
            }
            out.json_str(c.path.as_str()).str(":");
            if c.size == 0 {
                out.str("null");
            } else {
                walk.ty(c.id, "", out);
            }
        }
        out.str("},\"host\":[");
        let mut first = true;
        for c in components.iter().filter(|c| walk.has(c.id, host)) {
            if !first {
                out.str(",");
            }
            first = false;
            out.json_str(c.path.as_str());
        }
        out.str("]}");
    }

    /// [`schema_json_into`](Self::schema_json_into) as a string in `alloc`.
    #[must_use]
    pub fn schema_json_in<'a>(self, alloc: Alloc<'a>) -> String<Alloc<'a>> {
        let mut out = String::new_in(alloc);
        self.schema_json_into(&mut out, alloc);
        out
    }

    /// Old form of [`schema_json_in`](Self::schema_json_in), for callers not yet handed an allocator.
    #[must_use]
    pub fn schema_json(self) -> std::string::String {
        self.schema_json_in(Heap::process().alloc()).as_str().into()
    }

    /// Whether component `name` is den-native's own ([`HOST_OWNED`]): what a cell's write to it is refused by.
    #[must_use]
    pub fn host_owned_in(self, name: &str, alloc: Alloc<'_>) -> bool {
        let w = self.raw().as_ptr();
        // SAFETY: `w` is a live world.
        unsafe {
            let (c, host) = (lookup(w, name, alloc), lookup(w, HOST_OWNED, alloc));
            c != 0 && host != 0 && sys::ecs_has_id(w, c, host)
        }
    }

    /// Old form of [`host_owned_in`](Self::host_owned_in).
    #[must_use]
    pub fn host_owned(self, name: &str) -> bool {
        self.host_owned_in(name, Heap::process().alloc())
    }

    /// Every component whose type the schema cannot give in full, with what is missing, in `alloc`: data reflection cannot
    /// describe, an opaque type without a serializer, or members registration left out (`mc.Unreflected`). Empty when every
    /// generated type is complete.
    #[must_use]
    pub fn reflection_gaps_in<'a>(self, alloc: Alloc<'a>) -> Vec<String<Alloc<'a>>, Alloc<'a>> {
        let w = self.raw().as_ptr();
        // SAFETY: `w` is a live world.
        let (mut walk, unreflected) = unsafe { (Walk::new(w, alloc), lookup(w, UNREFLECTED_NAME, alloc)) };
        let mut gaps = Vec::new_in(alloc);
        let mut sink = blaze_text::Count::new();
        for c in self.components(alloc).iter() {
            if c.size == 0 {
                continue;
            }
            walk.gaps.clear();
            walk.ty(c.id, "", &mut sink);
            for g in walk.gaps.iter() {
                gaps.push(text_in(alloc, |o| o.str(c.path.as_str()).str(": ").str(g.as_str())));
            }
            // SAFETY: `mc.Unreflected` is `{ members: string }`, a `char*` on flecs's allocator.
            if let Some(m) = (unreflected != 0).then(|| unsafe { get::<*const c_char>(w, c.id, unreflected) }).flatten() {
                // SAFETY: a non-null string flecs keeps for the component.
                let text = if m.is_null() { OsStr::from_text("") } else { OsStr::from_bytes(unsafe { CStr::from_ptr(*m) }.to_bytes()) };
                gaps.push(text_in(alloc, |o| o.str(c.path.as_str()).str(": hidden members ").show(text)));
            }
        }
        gaps
    }

    /// Old form of [`reflection_gaps_in`](Self::reflection_gaps_in).
    #[must_use]
    pub fn reflection_gaps(self) -> std::vec::Vec<std::string::String> {
        self.reflection_gaps_in(Heap::process().alloc()).iter().map(|g| g.as_str().into()).collect()
    }

    /// The entities `expr` (flecs's query language: `Pos, ?Vel, !Frozen`) matches, as flecs's `ecs_iter_to_json` writes them
    /// with values: `{"results":[{"name":"ship","fields":{"values":[{"x":1,"y":2},0]}}]}`, in `alloc`. A query flecs cannot read
    /// is an error naming it; flecs logs the reason.
    #[cfg(feature = "json")]
    pub fn query_json_in<'s, 'a>(self, expr: &'s str, alloc: Alloc<'a>) -> Result<String<Alloc<'a>>, ReflectError<'s>> {
        let text = c_in(expr, alloc).ok_or(ReflectError::NulInQuery { expr })?;
        let w = self.raw().as_ptr();
        // SAFETY: zeroed descs are flecs's "unset"; `text` outlives the init (flecs parses it there); the iterator is run to
        // its end by the serializer, the query is finished after, and the string is taken once.
        unsafe {
            let mut d: sys::ecs_query_desc_t = core::mem::zeroed();
            d.expr = text.as_ptr().cast();
            let q = sys::ecs_query_init(w, &d);
            if q.is_null() {
                return Err(ReflectError::Query { expr });
            }
            let mut it = sys::ecs_query_iter(w, q);
            let mut desc: sys::ecs_iter_to_json_desc_t = core::mem::zeroed();
            desc.serialize_values = true;
            desc.serialize_fields = true;
            let out = take(sys::ecs_iter_to_json(&mut it, &desc), alloc);
            sys::ecs_query_fini(q);
            out.ok_or(ReflectError::QueryRows { expr })
        }
    }

    /// Old form of [`query_json_in`](Self::query_json_in).
    #[cfg(feature = "json")]
    pub fn query_json(self, expr: &str) -> Result<std::string::String, std::string::String> {
        self.query_json_in(expr, Heap::process().alloc()).map(|s| s.as_str().into()).map_err(words)
    }

    /// Entity `path` (`hn.Theme.card`) as flecs's `ecs_entity_to_json` writes it, in `alloc`: its parent and name, its tags and
    /// pairs, and every component with its value, those it inherits from a prefab too. An error names a path nothing has.
    #[cfg(feature = "json")]
    pub fn entity_json_in<'s, 'a>(self, path: &'s str, alloc: Alloc<'a>) -> Result<String<Alloc<'a>>, ReflectError<'s>> {
        let w = self.raw().as_ptr();
        // SAFETY: a live world; a zeroed desc is flecs's "unset"; the string is taken once.
        unsafe {
            let e = lookup(w, path, alloc);
            if e == 0 {
                return Err(ReflectError::NoEntity { path });
            }
            let mut d: sys::ecs_entity_to_json_desc_t = core::mem::zeroed();
            d.serialize_values = true;
            d.serialize_full_paths = true;
            d.serialize_inherited = true;
            take(sys::ecs_entity_to_json(w, e, &d), alloc).ok_or(ReflectError::Entity { path })
        }
    }

    /// Old form of [`entity_json_in`](Self::entity_json_in).
    #[cfg(feature = "json")]
    pub fn entity_json(self, path: &str) -> Result<std::string::String, std::string::String> {
        self.entity_json_in(path, Heap::process().alloc()).map(|s| s.as_str().into()).map_err(words)
    }

    /// Write `json` into component `component` of entity `path` and tell what observes it: the members `json` names
    /// change, the rest stay (a component the entity only inherited becomes its own first, with the inherited value). The
    /// component's value after, as JSON in `alloc`.
    ///
    /// # Errors
    /// Naming what refused: no such entity or component, a component with no data, one the host keeps
    /// ([`HOST_OWNED`]: it writes it itself, so a write would be lost), or a value that does not fit its type.
    #[cfg(feature = "json")]
    pub fn set_json_in<'s, 'a>(self, path: &'s str, component: &'s str, json: &'s str, alloc: Alloc<'a>) -> Result<String<Alloc<'a>>, ReflectError<'s>> {
        let w = self.raw().as_ptr();
        let text = c_in(json, alloc).ok_or(ReflectError::NulInValue { json })?;
        if self.host_owned_in(component, alloc) {
            return Err(ReflectError::HostOwned { path, component });
        }
        // SAFETY: a live world, outside a frame (not deferred); `ensure` gives the entity's own value of the component's
        // size, live until the next structural change, which nothing here makes before it is read back.
        unsafe {
            let e = lookup(w, path, alloc);
            if e == 0 {
                return Err(ReflectError::NoEntity { path });
            }
            let c = lookup(w, component, alloc);
            if c == 0 {
                return Err(ReflectError::NoComponent { component });
            }
            let info = sys::ecs_get_type_info(w, c);
            if info.is_null() || (*info).size <= 0 {
                return Err(ReflectError::Tag { path, component });
            }
            let p = sys::ecs_ensure_id(w, e, c, (*info).size as usize);
            if p.is_null() || sys::ecs_ptr_from_json(w, c, p, text.as_ptr().cast(), core::ptr::null()).is_null() {
                return Err(ReflectError::DoesNotFit { component, json });
            }
            sys::ecs_modified_id(w, e, c);
            take(sys::ecs_ptr_to_json(w, c, p), alloc).ok_or(ReflectError::Value { path, component })
        }
    }

    /// Old form of [`set_json_in`](Self::set_json_in).
    #[cfg(feature = "json")]
    pub fn set_json(self, path: &str, component: &str, json: &str) -> Result<std::string::String, std::string::String> {
        self.set_json_in(path, component, json, Heap::process().alloc()).map(|s| s.as_str().into()).map_err(words)
    }

    /// flecs's own `ecs_type_info_to_json` of component `name` (the json addon), in `alloc`, which
    /// [`schema_json_in`](Self::schema_json_in)'s text for a type without den's marks equals but for spacing.
    #[cfg(feature = "json")]
    #[must_use]
    pub fn type_info_json_in<'a>(self, name: &str, alloc: Alloc<'a>) -> Option<String<Alloc<'a>>> {
        let w = self.raw().as_ptr();
        // SAFETY: `w` is live; the string is taken once.
        unsafe {
            let c = lookup(w, name, alloc);
            if c == 0 || !sys::ecs_has_id(w, c, sys::FLECS_IDEcsTypeSerializerID_) {
                return None;
            }
            take(sys::ecs_type_info_to_json(w, c), alloc)
        }
    }

    /// Old form of [`type_info_json_in`](Self::type_info_json_in).
    #[cfg(feature = "json")]
    #[must_use]
    pub fn type_info_json(self, name: &str) -> Option<std::string::String> {
        self.type_info_json_in(name, Heap::process().alloc()).map(|s| s.as_str().into())
    }
}
