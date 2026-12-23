//! The one file with unsafe code: opens a module, gives it what it needs from this program, and calls its entry.
//!
//! What every block below relies on, and who keeps it:
//! 1. The file is a module that this compiler wrote for a function of type `F`. `open` compares the two descriptions
//!    before it hands out the entry. They hold the compiler, the library and every byte of layout that both sides share.
//! 2. Nothing outside the module points into it when it goes. The compiler refuses types that could hold such a
//!    pointer, and modules that start threads, register callbacks or keep state (`compiler/src/rust/mono/module.zig`).
//! 3. Nobody runs its code when it goes. A call borrows the `Code`, and only its owner can drop it.

use crate::{LoadError, Panicked};
use core::panic::PanicInfo;
use std::alloc::Layout;
use std::ffi::{CStr, CString, c_char, c_int, c_void};
use std::marker::Tuple;
use std::mem::Alignment;
use std::panic::AssertUnwindSafe;
use std::path::Path;
use std::ptr::NonNull;

/// The description of `F` as the entry of a module. The compiler refuses the program where `F` cannot be one.
#[rustc_intrinsic]
const fn blaze_module_type<F>() -> &'static str;

unsafe extern "C" {
    fn dlopen(path: *const c_char, mode: c_int) -> *mut c_void;
    fn dlsym(handle: *mut c_void, name: *const c_char) -> *mut c_void;
    fn dlclose(handle: *mut c_void) -> c_int;
    fn dlerror() -> *const c_char;
}

/// Machine code with the type `F`, which stays in memory as long as this value.
pub struct Code<F> {
    entry: F,
    // Last, so that it goes last.
    _library: Library,
}

impl<F: Copy> Code<F> {
    /// Loads the module in `file`. Two loads of one path give the same code, so a new version needs a new name.
    ///
    /// # Safety
    /// `file` is what `blaze build` wrote for a `#[blaze::module]` function. Its text is compared with `F`, but a file
    /// that only looks like a module can do anything.
    pub unsafe fn open(file: &Path) -> Result<Code<F>, LoadError> {
        let library = Library::open(file)?;
        let about = library.find(c"blaze_module_type")?;
        // SAFETY: the compiler writes this symbol as a function without arguments that returns an address.
        let about: extern "C" fn() -> *const u8 = unsafe { std::mem::transmute(about) };
        let at = about();
        // SAFETY: at that address are eight bytes with a length and then so many bytes of text, constants of the module.
        // `theirs` ends before `library` does.
        let theirs = unsafe {
            let length = u64::from_le_bytes(at.cast::<[u8; 8]>().read()) as usize;
            std::slice::from_raw_parts(at.add(8), length)
        };
        let theirs = std::str::from_utf8(theirs).map_err(|_| LoadError::NoModule("its description is not text".into()))?;
        crate::compare::same(theirs, const { blaze_module_type::<F>() }).map_err(LoadError::Type)?;
        library.supply()?;
        let entry = library.find(c"blaze_module_entry")?;
        // The intrinsic accepts no `F` but a function pointer.
        assert!(size_of::<F>() == size_of::<NonNull<c_void>>());
        // SAFETY: both are one address, and the equal descriptions say that the function there has the type `F`.
        let entry = unsafe { std::mem::transmute_copy::<NonNull<c_void>, F>(&entry) };
        Ok(Code { entry, _library: library })
    }

    /// Calls the entry. A panic in it comes back as an error, and the code stays usable. What the arguments borrow may
    /// be half changed then.
    pub fn call<A: Tuple, R>(&self, args: A) -> Result<R, Panicked>
    where
        F: Fn<A, Output = R>,
    {
        std::panic::catch_unwind(AssertUnwindSafe(|| self.entry.call(args))).map_err(Panicked::from_payload)
    }
}

struct Library(NonNull<c_void>);

// SAFETY: a handle is a number for the loader, which locks. The code behind it has no state (2 above).
unsafe impl Send for Library {}
// SAFETY: as above. Nothing here writes after `open`.
unsafe impl Sync for Library {}

impl Library {
    fn open(file: &Path) -> Result<Library, LoadError> {
        const NOW: c_int = 2;
        const LOCAL: c_int = 4;
        let name = CString::new(file.as_os_str().as_encoded_bytes()).map_err(|_| LoadError::NoModule("its path has a zero byte".into()))?;
        // SAFETY: the name ends with a zero. The initializers of the image are none: the compiler refuses a module that has some.
        let handle = unsafe { dlopen(name.as_ptr(), NOW | LOCAL) };
        NonNull::new(handle).map(Library).ok_or_else(|| LoadError::NoModule(reason()))
    }

    fn find(&self, name: &CStr) -> Result<NonNull<c_void>, LoadError> {
        self.look(name).ok_or_else(|| LoadError::NoModule(format!("it has no `{}`", name.to_string_lossy())))
    }

    fn look(&self, name: &CStr) -> Option<NonNull<c_void>> {
        // SAFETY: the handle is open as long as `self`, and the name ends with a zero.
        NonNull::new(unsafe { dlsym(self.0.as_ptr(), name.as_ptr()) })
    }

    /// Writes the addresses of this program's allocator and panic into the slots that the module has for them. So a
    /// `Vec` can grow on one side and be freed on the other, and a panic is one of this program, which `call` catches.
    fn supply(&self) -> Result<(), LoadError> {
        let functions: [(&CStr, *const ()); 6] = [
            (c"blaze_module_needs___rust_alloc", allocate as unsafe fn(usize, Alignment) -> *mut u8 as *const ()),
            (c"blaze_module_needs___rust_alloc_zeroed", allocate_zeroed as unsafe fn(usize, Alignment) -> *mut u8 as *const ()),
            (c"blaze_module_needs___rust_dealloc", free as unsafe fn(NonNull<u8>, usize, Alignment) as *const ()),
            (c"blaze_module_needs___rust_realloc", resize as unsafe fn(NonNull<u8>, usize, Alignment, usize) -> *mut u8 as *const ()),
            (c"blaze_module_needs___rust_alloc_error_handler", exhausted as fn(usize, usize) -> ! as *const ()),
            (c"blaze_module_needs_panic_impl", panicked as fn(&PanicInfo<'_>) -> ! as *const ()),
        ];
        for (name, function) in functions {
            // One that the module never calls has no slot.
            let Some(slot) = self.look(name) else { continue };
            // SAFETY: the slot is an aligned word of writable memory in the image, and no code of the module ran yet that
            // could read it. Each function has the signature of the symbol in `library/alloc/src/alloc.rs` or
            // `library/core/src/panicking.rs` that the slot is named after, so also its convention.
            unsafe { slot.cast::<*const ()>().write(function) };
        }
        Ok(())
    }
}

impl Drop for Library {
    fn drop(&mut self) {
        // SAFETY: opened once and closed once. By 2 and 3 above nobody needs the code after this.
        let failed = unsafe { dlclose(self.0.as_ptr()) };
        assert!(failed == 0, "{}", reason());
    }
}

/// Why the last call to the loader failed on this thread.
fn reason() -> String {
    // SAFETY: the text belongs to the loader and stays until this thread calls it again. It is copied here.
    unsafe {
        let text = dlerror();
        if text.is_null() { "the loader gave no reason".into() } else { CStr::from_ptr(text).to_string_lossy().into_owned() }
    }
}

// SAFETY: for each of these, the module calls it as its own `__rust_*` function, whose rules are those of the function
// of `std::alloc` that it leads to: a size and alignment that `Layout` accepts, and a block from this allocator.
unsafe fn allocate(size: usize, align: Alignment) -> *mut u8 {
    // SAFETY: see above.
    unsafe { std::alloc::alloc(Layout::from_size_align_unchecked(size, align.as_usize())) }
}
unsafe fn allocate_zeroed(size: usize, align: Alignment) -> *mut u8 {
    // SAFETY: see `allocate`.
    unsafe { std::alloc::alloc_zeroed(Layout::from_size_align_unchecked(size, align.as_usize())) }
}
unsafe fn free(block: NonNull<u8>, size: usize, align: Alignment) {
    // SAFETY: see `allocate`.
    unsafe { std::alloc::dealloc(block.as_ptr(), Layout::from_size_align_unchecked(size, align.as_usize())) }
}
unsafe fn resize(block: NonNull<u8>, old: usize, align: Alignment, size: usize) -> *mut u8 {
    // SAFETY: see `allocate`.
    unsafe { std::alloc::realloc(block.as_ptr(), Layout::from_size_align_unchecked(old, align.as_usize()), size) }
}

fn exhausted(size: usize, align: usize) -> ! {
    match Layout::from_size_align(size, align) {
        Ok(layout) => std::alloc::handle_alloc_error(layout),
        Err(_) => std::process::abort(),
    }
}

/// A panic of the module. Its text is copied, since the message and the place are constants of the module.
fn panicked(info: &PanicInfo<'_>) -> ! {
    let place = info.location().map_or_else(String::new, |at| format!("{}:{}:{}", at.file(), at.line(), at.column()));
    let panicked = Panicked { message: info.message().to_string(), place };
    if !info.can_unwind() {
        eprintln!("{panicked}\nThis panic cannot come back to the program, so it ends here.");
        std::process::abort();
    }
    std::panic::resume_unwind(Box::new(panicked))
}
