//! A component member that holds words a flecs script can write (`text: "Ask anything"`).
//!
//! flecs reflects a `char*` on its own allocator as its `string` type, and every script write frees the old words and copies the
//! new. [`ScriptString`] is that `char*`: its clone copies, its drop frees, both on flecs's allocator, which is the one the
//! lifecycle hooks flecs derives for a struct holding one use too, so a value is as safe in a component as out of it. Read it with
//! [`ScriptString::as_str`], and keep a copy (a `blaze_own::String` in the caller's allocator) to hold the words past a change to
//! the world.
use core::ffi::{CStr, c_char};
use core::fmt;
use hyperion_ecs::sys;
use hyperion_layout::layout::{Layout, Prim, Recipe};

/// Words on flecs's allocator, empty when nothing was written.
#[repr(transparent)]
pub struct ScriptString(*mut c_char);

/// A copy of the NUL-terminated `p` on flecs's allocator (null for null, or before a world has set the allocator up).
fn dup(p: *const c_char) -> *mut c_char {
    if p.is_null() {
        return core::ptr::null_mut();
    }
    // SAFETY: `strdup_` is flecs's allocator, set when the first world starts, and is read by value.
    let strdup = unsafe { sys::ecs_os_api.strdup_ };
    // SAFETY: `p` is NUL-terminated, and `strdup` copies it without keeping it.
    strdup.map_or(core::ptr::null_mut(), |strdup| unsafe { strdup(p) })
}

impl ScriptString {
    /// The words, empty when none were written or they are not UTF-8.
    #[must_use]
    pub fn as_str(&self) -> &str {
        if self.0.is_null() {
            return "";
        }
        // SAFETY: a non-null pointer is a NUL-terminated string that lives as long as `self` (flecs writes it, or `dup` made it).
        unsafe { CStr::from_ptr(self.0) }.to_str().unwrap_or("")
    }
}

impl Default for ScriptString {
    fn default() -> Self {
        Self(core::ptr::null_mut())
    }
}

impl Clone for ScriptString {
    fn clone(&self) -> Self {
        Self(dup(self.0))
    }
}

impl Drop for ScriptString {
    fn drop(&mut self) {
        if self.0.is_null() {
            return;
        }
        // SAFETY: `free_` is flecs's allocator, read by value.
        let free = unsafe { sys::ecs_os_api.free_ };
        if let Some(free) = free {
            // SAFETY: a non-null pointer was allocated by flecs's allocator (a script write or `dup`) and is freed once, here.
            unsafe { free(self.0.cast()) };
        }
    }
}

/// The words copied straight onto flecs's allocator with a NUL after them; a NUL inside the words is left out (a C string
/// cannot hold one). Null, as for [`dup`], before a world has set the allocator up or when it refuses.
impl From<&str> for ScriptString {
    fn from(words: &str) -> Self {
        let kept = words.bytes().filter(|b| *b != 0).count();
        let Ok(size) = i32::try_from(kept + 1) else { return Self::default() };
        // SAFETY: `malloc_` is flecs's allocator, set when the first world starts, and is read by value.
        let Some(malloc) = (unsafe { sys::ecs_os_api.malloc_ }) else { return Self::default() };
        // SAFETY: a request of `kept + 1` bytes, which fits flecs's size type (checked above).
        let p = unsafe { malloc(size) }.cast::<u8>();
        if p.is_null() {
            return Self::default();
        }
        let mut at = 0;
        for b in words.bytes().filter(|b| *b != 0) {
            // SAFETY: `at < kept`, inside the `kept + 1` bytes just allocated.
            unsafe { p.add(at).write(b) };
            at += 1;
        }
        // SAFETY: `at == kept`, the last of the allocated bytes.
        unsafe { p.add(at).write(0) };
        Self(p.cast())
    }
}

/// What [`CText::new`] does with a NUL inside the words, which a C string cannot hold.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum OnNul {
    /// Write a space in its place (script source and file names: flecs's error positions stay right).
    Space,
    /// Leave it out (a prop's words).
    Drop,
    /// Refuse the words: [`CTextError::Nul`] (a name or a path: a NUL would name something else).
    Refuse,
}

/// How [`CText::new`] writes the words.
#[derive(Clone, Copy)]
pub(crate) struct CTextOpts {
    pub nul: OnNul,
    /// Write each `.` as `::`, flecs's scope separator for script variables (`a.b` is `a::b`).
    pub dots_as_scopes: bool,
}

/// Why [`CText::new`] made no C string.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum CTextError {
    /// The words hold a NUL at byte `at` and [`OnNul::Refuse`] was asked.
    Nul { at: usize },
    /// No world has set flecs's allocator up yet.
    NoAllocator,
    /// More bytes than flecs's allocator's size type holds.
    TooLong { bytes: usize },
    /// flecs's allocator refused `bytes` bytes.
    Refused { bytes: usize },
}

impl blaze_text::Show for CTextError {
    fn show<P: blaze_text::Put + ?Sized>(&self, out: &mut P) {
        use blaze_text::Writes;
        match *self {
            CTextError::Nul { at } => out.str("the words hold a NUL at byte ").int(at),
            CTextError::NoAllocator => out.str("no flecs world has set flecs's allocator up yet"),
            CTextError::TooLong { bytes } => out.str("a C string of ").int(bytes).str(" bytes is more than flecs's allocator takes"),
            CTextError::Refused { bytes } => out.str("flecs's allocator refused ").int(bytes).str(" bytes"),
        };
    }
}

/// For the `expect`s on a path the caller promised has no NUL: the text is `Show`'s.
impl fmt::Debug for CTextError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

/// The bridge `Debug` above goes through: the text is `Show`'s.
impl fmt::Display for CTextError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&blaze_text::Shown(self), f)
    }
}

/// Words handed to a flecs call as a C string: on flecs's own allocator (every call that takes one has a world, so it is set
/// up), freed when dropped. The crate's one way to make a C string; no Rust allocator is needed, so a `WorldRef` (one pointer)
/// can make one.
pub(crate) struct CText(*mut c_char);

impl CText {
    /// `words` as a C string, as `opts` says.
    ///
    /// # Errors
    /// [`CTextError`], naming the NUL's place or the size.
    pub(crate) fn new(words: &str, opts: CTextOpts) -> Result<CText, CTextError> {
        let mut bytes = 1;
        for (at, b) in words.bytes().enumerate() {
            bytes += match b {
                0 if opts.nul == OnNul::Refuse => return Err(CTextError::Nul { at }),
                0 if opts.nul == OnNul::Drop => 0,
                b'.' if opts.dots_as_scopes => 2,
                _ => 1,
            };
        }
        let size = i32::try_from(bytes).map_err(|_| CTextError::TooLong { bytes })?;
        // SAFETY: `malloc_` is flecs's allocator, set when the first world starts, and is read by value.
        let malloc = (unsafe { sys::ecs_os_api.malloc_ }).ok_or(CTextError::NoAllocator)?;
        // SAFETY: a request of `bytes` bytes, which fits flecs's size type (checked above).
        let p = unsafe { malloc(size) }.cast::<u8>();
        if p.is_null() {
            return Err(CTextError::Refused { bytes });
        }
        let mut at = 0;
        let mut put = |b: u8| {
            // SAFETY: the walk above counted every byte written here, so `at < bytes - 1`.
            unsafe { p.add(at).write(b) };
            at += 1;
        };
        for b in words.bytes() {
            match b {
                0 if opts.nul == OnNul::Drop => {}
                0 => put(b' '),
                b'.' if opts.dots_as_scopes => {
                    put(b':');
                    put(b':');
                }
                b => put(b),
            }
        }
        // SAFETY: `at == bytes - 1`, the last of the allocated bytes.
        unsafe { p.add(at).write(0) };
        Ok(CText(p.cast()))
    }

    /// A copy of `words` (a name flecs keeps, to hand back to flecs after a change that may move it).
    ///
    /// # Errors
    /// [`CTextError::NoAllocator`] or [`CTextError::Refused`].
    pub(crate) fn copy_of(words: &CStr) -> Result<CText, CTextError> {
        let bytes = words.to_bytes_with_nul().len();
        let p = dup(words.as_ptr());
        if p.is_null() {
            // SAFETY: `strdup_` is read by value.
            return Err(if unsafe { sys::ecs_os_api.strdup_ }.is_none() { CTextError::NoAllocator } else { CTextError::Refused { bytes } });
        }
        Ok(CText(p))
    }

    /// For the flecs call; lives as long as `self`.
    pub(crate) fn as_ptr(&self) -> *const c_char {
        self.0
    }
}

impl Drop for CText {
    fn drop(&mut self) {
        // SAFETY: `free_` is flecs's allocator, read by value; it was set when `new` allocated from it.
        if let Some(free) = unsafe { sys::ecs_os_api.free_ } {
            // SAFETY: `new` allocated the pointer from flecs's allocator; freed once, here.
            unsafe { free(self.0.cast()) };
        }
    }
}

/// The words, as [`ScriptString::as_str`] reads them.
impl blaze_text::Show for ScriptString {
    fn show<P: blaze_text::Put + ?Sized>(&self, out: &mut P) {
        out.put_str(self.as_str());
    }
}

impl PartialEq for ScriptString {
    fn eq(&self, other: &Self) -> bool {
        self.as_str() == other.as_str()
    }
}

/// Kept: every component holding words derives `Debug` outside this crate (harness-native, the ui crates), which needs it.
impl fmt::Debug for ScriptString {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

impl Layout for ScriptString {
    const RECIPE: &'static Recipe = &Recipe::Prim { name: "string", kind: Prim::Str, size: size_of::<Self>(), align: align_of::<Self>() };
}
