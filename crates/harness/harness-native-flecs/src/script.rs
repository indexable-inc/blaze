//! flecs script entities: a named entity holding a script (`EcsScript`), run once when made and updated in place
//! (`ecs_script_update`: what the old source made is deleted, the new source runs). A failure leaves its message in the script's
//! `error` field (read it with `get::<&flecs::Script>`).
use crate::string::{CText, CTextOpts, OnNul};
use crate::world::NAME;
use crate::{Entity, EntityView, IntoId, World, WorldRef};
use blaze_text::{Put, Show, Shown, Writes};
use core::fmt;
use hyperion_ecs::sys;
use std::sync::{Mutex, MutexGuard, PoisonError};

/// flecs reads a script's error through its log capture (`ecs_log_start_capture`), which swaps the process-wide log hook and
/// counts depth in a global: two scripts parsed at once on different threads lose each other's errors. One script runs at a
/// time in the process, whatever world it is in.
///
/// A std `Mutex` still: bstd's `Lock` waits only through a `Cx`, and none of these calls is handed one (the gap in the report).
static CAPTURE: Mutex<()> = Mutex::new(());

fn one_at_a_time() -> MutexGuard<'static, ()> {
    CAPTURE.lock().unwrap_or_else(PoisonError::into_inner)
}

/// Script source and file names: a NUL becomes a space, so flecs's error positions stay where the author sees them.
const SOURCE: CTextOpts = CTextOpts { nul: OnNul::Space, dots_as_scopes: false };

/// A script variable's path (`a.b` is flecs's `a::b`).
#[cfg(feature = "json")]
const VARIABLE: CTextOpts = CTextOpts { nul: OnNul::Refuse, dots_as_scopes: true };

pub struct ScriptBuilder<'a> {
    world: WorldRef<'a>,
    path: CText,
}

impl<'a> ScriptBuilder<'a> {
    pub(crate) fn new(world: WorldRef<'a>, path: &str) -> Self {
        Self { world, path: CText::new(path, NAME).expect("a script path without NUL") }
    }

    /// Make the script entity and run `code` in it.
    pub fn build_from_code(self, code: &str) -> ScriptEntityView<'a> {
        let e = self.world.entity_named_c(&self.path);
        let code = CText::new(code, SOURCE).expect("flecs's allocator for the script's source");
        let _one = one_at_a_time();
        // SAFETY: zeroed desc; the entity is live; flecs copies the code before returning.
        unsafe {
            let mut d: sys::ecs_script_desc_t = core::mem::zeroed();
            d.entity = e.id;
            d.code = code.as_ptr();
            sys::ecs_script_init(e.w.as_ptr(), &d);
        }
        ScriptEntityView(e)
    }

    /// Make the script entity and run the file at `filename` in it (one `harness_native_ecs::embed_files` serves, or one on
    /// disk). Its `include`s resolve next to that name and load as managed scripts of their own.
    pub fn build_from_file(self, filename: &str) -> ScriptEntityView<'a> {
        let e = self.world.entity_named_c(&self.path);
        let file = CText::new(filename, SOURCE).expect("flecs's allocator for the script's file name");
        let _one = one_at_a_time();
        // SAFETY: zeroed desc; the entity is live; flecs copies the filename and reads the file before returning.
        unsafe {
            let mut d: sys::ecs_script_desc_t = core::mem::zeroed();
            d.entity = e.id;
            d.filename = file.as_ptr();
            sys::ecs_script_init(e.w.as_ptr(), &d);
        }
        ScriptEntityView(e)
    }
}

/// A value for one prop of a script template (`prop name: string`), set from the host by the prop's name.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Prop<'s> {
    Str(&'s str),
    Int(i64),
    Uint(u64),
    Float(f64),
    Bool(bool),
}

impl core::hash::Hash for Prop<'_> {
    fn hash<H: core::hash::Hasher>(&self, h: &mut H) {
        match *self {
            Prop::Str(s) => (0u8, s).hash(h),
            Prop::Int(v) => (1u8, v).hash(h),
            Prop::Uint(v) => (2u8, v).hash(h),
            Prop::Float(v) => (3u8, v.to_bits()).hash(h),
            Prop::Bool(v) => (4u8, v).hash(h),
        }
    }
}

/// Write `v` at the cursor's member; false when the member's type refuses it (or a string could not be handed to flecs).
///
/// # Safety
/// `c` is a cursor positioned on a member.
unsafe fn put(c: &mut sys::ecs_meta_cursor_t, v: Prop<'_>) -> bool {
    // SAFETY: the caller's contract; flecs copies a string it is handed.
    unsafe {
        match v {
            Prop::Str(s) => {
                let Ok(s) = CText::new(s, CTextOpts { nul: OnNul::Drop, dots_as_scopes: false }) else { return false };
                sys::ecs_meta_set_string(c, s.as_ptr()) == 0
            }
            Prop::Int(i) => sys::ecs_meta_set_int(c, i) == 0,
            Prop::Uint(u) => sys::ecs_meta_set_uint(c, u) == 0,
            Prop::Float(f) => sys::ecs_meta_set_float(c, f) == 0,
            Prop::Bool(b) => sys::ecs_meta_set_bool(c, b) == 0,
        }
    }
}

/// Why [`EntityView::set_props`] refused some or all of the props.
#[derive(Clone, Copy)]
pub enum SetPropsError<'p> {
    /// The template entity has no type: it is not a template.
    NotTemplate,
    /// Props the template does not have, or whose type refused the value: the rest were set. Each prop of `props` that
    /// `refused` marks (bit `i` for prop `i`; props past the 64th are refused together in `more`).
    Refused { props: &'p [(&'p str, Prop<'p>)], refused: u64, more: bool },
}

impl Show for SetPropsError<'_> {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            SetPropsError::NotTemplate => {
                out.str("not a template");
            }
            SetPropsError::Refused { props, refused, more } => {
                out.str("no prop [");
                let mut first = true;
                for (i, (name, _)) in props.iter().enumerate().take(64) {
                    if refused & (1 << i) != 0 {
                        if !first {
                            out.str(", ");
                        }
                        first = false;
                        out.escaped(name);
                    }
                }
                if more {
                    out.str(", and more past the 64th");
                }
                out.str("]");
            }
        }
    }
}

/// For `{:?}`, `unwrap` and `expect`: the text is `Show`'s.
impl fmt::Debug for SetPropsError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&Shown(self), f)
    }
}

/// The bridge `{e}` and `core::error::Error` need: the text is `Show`'s.
impl fmt::Display for SetPropsError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&Shown(self), f)
    }
}

impl core::error::Error for SetPropsError<'_> {}

impl<'a> EntityView<'a> {
    /// Set props of `template` (a script's `template Name { prop ... }`) on this entity, by name, keeping the ones not named:
    /// the first set instantiates the template on it, a later one re-runs only what reads a prop that changed (flecs compares
    /// the old and new values member by member). A name the template does not have is skipped and named in the error.
    ///
    /// # Errors
    /// [`SetPropsError`], naming every prop skipped.
    pub fn set_props<'p>(self, template: Entity, props: &'p [(&'p str, Prop<'p>)]) -> Result<(), SetPropsError<'p>> {
        let (w, t) = (self.w.as_ptr(), template.0);
        let _one = one_at_a_time();
        // SAFETY: a live world and entity; `t` is a component with a reflected struct type (a template is), so a value of it can
        // be made, copied, walked with a cursor and handed to set (which copies it) before it is dropped.
        unsafe {
            let ti = sys::ecs_get_type_info(w, t);
            if ti.is_null() {
                return Err(SetPropsError::NotTemplate);
            }
            let cur = sys::ecs_get_id(w, self.id, t);
            let mut v = if cur.is_null() { sys::ecs_value_new(w, t) } else { sys::ecs_value_init(w, t, cur) };
            let mut c = sys::ecs_meta_cursor(w, t, v.ptr);
            let (mut refused, mut more) = (0u64, false);
            sys::ecs_meta_push(&mut c);
            for (i, (name, val)) in props.iter().enumerate() {
                // An unknown member leaves the cursor where it was: writing then would land on the previous member.
                let set = match CText::new(name, NAME) {
                    Ok(n) => sys::ecs_meta_member(&mut c, n.as_ptr()) == 0 && put(&mut c, *val),
                    Err(_) => false,
                };
                if !set {
                    if i < 64 {
                        refused |= 1 << i;
                    } else {
                        more = true;
                    }
                }
            }
            sys::ecs_meta_pop(&mut c);
            sys::ecs_set_id(w, self.id, t, (*ti).size as usize, v.ptr);
            sys::ecs_value_fini(w, &mut v);
            if refused == 0 && !more { Ok(()) } else { Err(SetPropsError::Refused { props, refused, more }) }
        }
    }
}

#[cfg(feature = "json")]
impl<'a> WorldRef<'a> {
    /// Set the script variable at `path` (`export mut tone_term_ground` is `tone_term_ground`) from `json` (its value as flecs
    /// reads JSON, `{"dark": {"r": 1, ...}}`), and tell every script that reads it. False when there is no such variable or the
    /// value does not fit its type.
    pub fn set_mut_var(self, path: &str, json: &str) -> bool {
        let w = self.raw().as_ptr();
        let (Ok(p), Ok(j)) = (CText::new(path, VARIABLE), CText::new(json, NAME)) else { return false };
        let _one = one_at_a_time();
        // SAFETY: a live world; the variable's value is a live value of its type, which ptr_from_json writes in place.
        unsafe {
            let e = sys::ecs_lookup_path_w_sep(w, 0, p.as_ptr(), c"::".as_ptr(), c"::".as_ptr(), true);
            if e == 0 {
                return false;
            }
            let v = sys::ecs_mut_var_get(w, e);
            if v.ptr.is_null() || sys::ecs_ptr_from_json(w, v.type_, v.ptr, j.as_ptr(), core::ptr::null()).is_null() {
                return false;
            }
            sys::ecs_mut_var_modified(w, e);
        }
        true
    }

    /// The script variable at `path` as JSON (an `export const` or `export mut`) in `alloc`, None when there is none.
    #[must_use]
    pub fn var_json_in<'s>(self, path: &str, alloc: blaze_own::Alloc<'s>) -> Option<blaze_own::String<blaze_own::Alloc<'s>>> {
        let w = self.raw().as_ptr();
        let p = CText::new(path, VARIABLE).ok()?;
        // SAFETY: a live world; the JSON string is flecs's, copied and freed.
        unsafe {
            let e = sys::ecs_lookup_path_w_sep(w, 0, p.as_ptr(), c"::".as_ptr(), c"::".as_ptr(), true);
            if e == 0 {
                return None;
            }
            let v = sys::ecs_const_var_get(w, e);
            let v = if v.ptr.is_null() { sys::ecs_mut_var_get(w, e) } else { v };
            if v.ptr.is_null() {
                return None;
            }
            let s = sys::ecs_ptr_to_json(w, v.type_, v.ptr);
            if s.is_null() {
                return None;
            }
            let out = blaze_text::text_in(alloc, |o| o.show(blaze_own::OsStr::from_bytes(core::ffi::CStr::from_ptr(s).to_bytes())));
            if let Some(free) = sys::ecs_os_api.free_ {
                free(s.cast());
            }
            Some(out)
        }
    }

    /// Old form of [`var_json_in`](Self::var_json_in), for callers not yet handed an allocator (none in the harness today).
    #[must_use]
    pub fn var_json(self, path: &str) -> Option<std::string::String> {
        self.var_json_in(path, blaze_own::Heap::process().alloc()).map(|s| s.as_str().into())
    }
}

/// A script entity.
#[derive(Clone, Copy, Debug)]
pub struct ScriptEntityView<'a>(EntityView<'a>);

impl<'a> core::ops::Deref for ScriptEntityView<'a> {
    type Target = EntityView<'a>;
    fn deref(&self) -> &EntityView<'a> {
        &self.0
    }
}

impl<'a> ScriptEntityView<'a> {
    #[must_use]
    pub fn new_from(_world: &'a World, e: EntityView<'a>) -> Self {
        Self(e)
    }

    /// Replace the script's source with `code` and run it (in `instance` for a template, else the script itself). False on a parse
    /// or evaluation error, or source holding a NUL; what the old source made is gone either way.
    #[must_use]
    pub fn update(&self, _world: &World, instance: Option<impl IntoId>, code: &str) -> bool {
        let e = self.0;
        let instance = instance.map_or(0, |i| i.into_id(e.w));
        let Ok(code) = CText::new(code, NAME) else { return false };
        let _one = one_at_a_time();
        // SAFETY: live world and script entity; flecs copies the code.
        unsafe { sys::ecs_script_update(e.w.as_ptr(), e.id, instance, code.as_ptr()) == 0 }
    }
}
