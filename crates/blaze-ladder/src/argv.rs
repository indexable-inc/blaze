//! The program's argument vector: the one source of what a started program is told about its
//! command line (docs/plan/design/run.md, "What a program is given": the run spec holds "its
//! arguments"; bstd's `Args`: "the program's own name first").
//!
//! Every start reads this one value (rule 30):
//! - bstd's hosted entry (`bstd_hosted_start(table)`): the host's `arg` call answers
//!   [`Argv::get`], so the program's `args: Args` grant sees [`Argv::strings`];
//! - a plain C entry, `extern "C" fn main(argc: i32, argv: *const *const c_char) -> i32`: called
//!   with [`Argv::c`], the same strings as C wants them (each ended by a NUL, the array ended by a
//!   null pointer);
//! - a Rust program's start, `lang_start::<T>(main, argc, argv, 0)` through the C entry shim
//!   (front2/start.rs, LADDER.md L1b): the shim takes the same two words as a C `main`.
//!
//! `argv[0]` is the program's name: the package's, as the run parent names the child
//! (blaze-cli own_process.rs `arg0: package`), then the words after `blaze run --`.
//!
//! Sequential calls reuse the C buffers. Overlapping calls get independent writable copies.

use core::cell::{RefCell, RefMut};
use core::fmt;
use core::ops::Deref;
use core::ptr::NonNull;

use blaze_own::{Alloc, AllocFailure};
use blaze_own::cap::Vec;

use crate::guarded::Covariant;

/// The program's command line: its name, then its arguments, and the same as C's `argc` and
/// `argv`.
///
/// # Invariants
///
/// 1. On entry to C, `text` holds `name` and each of `rest`, each followed by one NUL byte, and none
///    holds a NUL of its own ([`Argv::new_in`] refuses one).
/// 2. On entry, `pointers` holds `1 + rest.len()` pointers, the `i`th to the first byte of argument `i`
///    in `text`, then one null pointer: C's `argv` with `argv[argc] == NULL` (C17 5.1.2.2.1:
///    "argv[argc] shall be a null pointer").
/// 3. The guard prevents either buffer from being reused while C has access.
/// 4. `1 + rest.len() <= i32::MAX`: `argc` is a C `int`.
pub struct Argv<'a> {
    name: &'a str,
    rest: &'a [&'a str],
    /// `1 + rest.len()`, checked to fit (invariant 4).
    argc: i32,
    alloc: Alloc<'a>,
    buffers: RefCell<Buffers<'a>>,
}

struct Buffers<'a> {
    text: Covariant<'a, Vec<u8>>,
    pointers: Covariant<'a, Vec<*const u8>>,
}

/// C's `argc` and `argv` of an [`Argv`]: two machine words, as an entry is called with them.
///
/// Keep the originating [`CArgsGuard`] alive across every use of the raw pointers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CArgs {
    /// The count of arguments, the program's name included: never negative.
    pub argc: i32,
    /// `argc + 1` pointers, each to a NUL-ended string, the last null.
    pub argv: NonNull<*const u8>,
}

/// Exclusive access to the writable C buffers for one invocation.
pub struct CArgsGuard<'a> {
    args: CArgs,
    _storage: CStorage<'a>,
}

enum CStorage<'a> {
    // Mapping the borrow to the pointer vector keeps the entire RefCell locked.
    Reused(RefMut<'a, Vec<*const u8>>),
    Independent(Buffers<'a>),
}

impl Deref for CArgsGuard<'_> {
    type Target = CArgs;

    fn deref(&self) -> &CArgs {
        &self.args
    }
}

impl fmt::Debug for CArgsGuard<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.args, f)
    }
}

/// Why a command line cannot be given to a program.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ArgvError {
    /// Argument `index` (0 is the program's name) holds a NUL byte: a C string ends at its
    /// first NUL, so the program would be told a shorter argument than was given.
    Nul { index: usize },
    /// More arguments than a C `int` counts.
    TooMany { count: usize },
    /// The vector's memory could not be had from the allocator handed in.
    Alloc(AllocFailure),
}

impl fmt::Display for ArgvError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ArgvError::Nul { index: 0 } => write!(f, "the program's name holds a NUL byte, which no C string can carry"),
            ArgvError::Nul { index } => write!(f, "the program's argument {index} holds a NUL byte, which no C string can carry"),
            ArgvError::TooMany { count } => write!(f, "{count} arguments are more than a C `int` (`argc`) counts"),
            ArgvError::Alloc(failure) => write!(f, "the program's argument vector: {failure}"),
        }
    }
}

impl<'a> Argv<'a> {
    /// The command line `name`, then `rest`, in both forms, its C form in `alloc`.
    pub fn new_in(name: &'a str, rest: &'a [&'a str], alloc: Alloc<'a>) -> Result<Argv<'a>, ArgvError> {
        let count = rest.len().checked_add(1).ok_or(ArgvError::TooMany { count: usize::MAX })?;
        let argc = i32::try_from(count).map_err(|_| ArgvError::TooMany { count })?;
        // Each argument's bytes and its NUL; refused before anything is allocated.
        let mut bytes = 0usize;
        let mut index = 0usize;
        for arg in core::iter::once(name).chain(rest.iter().copied()) {
            if arg.as_bytes().contains(&0) {
                return Err(ArgvError::Nul { index });
            }
            bytes = bytes.checked_add(arg.len()).and_then(|b| b.checked_add(1)).ok_or(ArgvError::Alloc(AllocFailure::CapacityOverflow {
                what: "u8",
                len: bytes,
                additional: arg.len(),
            }))?;
            index += 1;
        }
        // Reserve both buffers up front so sequential invocations never grow them.
        with alloc = alloc {
            let text = Covariant::new(Vec::try_with_capacity(bytes).map_err(ArgvError::Alloc)?, alloc);
            let pointers = Covariant::new(Vec::try_with_capacity(count + 1).map_err(ArgvError::Alloc)?, alloc);
            Ok(Argv { name, rest, argc, alloc, buffers: RefCell::new(Buffers { text, pointers }) })
        }
    }

    /// The count of arguments, the program's name included.
    pub fn len(&self) -> usize {
        self.rest.len() + 1
    }

    /// Never: the program's name is always there.
    pub fn is_empty(&self) -> bool {
        false
    }

    /// Argument `at`, 0 being the program's name.
    pub fn get(&self, at: usize) -> Option<&'a str> {
        match at {
            0 => Some(self.name),
            _ => self.rest.get(at - 1).copied(),
        }
    }

    /// Every argument in order, the program's name first: what a hosted program's `Args` reads.
    pub fn strings(&self) -> impl Iterator<Item = &'a str> + '_ {
        core::iter::once(self.name).chain(self.rest.iter().copied())
    }

    /// Restore the arguments after possible C writes. A reentrant invocation owns
    /// its buffers until its guard drops, even if the first invocation ends sooner.
    pub fn c(&self) -> CArgsGuard<'_> {
        let mut storage = match self.buffers.try_borrow_mut() {
            Ok(mut buffers) => {
                self.refill(&mut buffers);
                CStorage::Reused(RefMut::map(buffers, |b| &mut *b.pointers))
            }
            Err(_) => {
                let mut buffers = Buffers {
                    text: Covariant::new(Vec::new(), self.alloc),
                    pointers: Covariant::new(Vec::new(), self.alloc),
                };
                self.refill(&mut buffers);
                CStorage::Independent(buffers)
            }
        };
        let pointers = match &mut storage {
            CStorage::Reused(pointers) => pointers.as_mut_slice(),
            CStorage::Independent(buffers) => buffers.pointers.as_mut_slice(),
        };
        let argv = NonNull::from(pointers).cast::<*const u8>();
        let args = CArgs { argc: self.argc, argv };
        CArgsGuard { args, _storage: storage }
    }

    fn refill(&self, buffers: &mut Buffers<'_>) {
        let Buffers { text, pointers } = buffers;
        with alloc = self.alloc {
            text.clear();
            pointers.clear();
            for arg in self.strings() {
                text.extend_from_slice(arg.as_bytes());
                text.push(0u8);
            }
            let base = text.as_mut_ptr();
            let mut start = 0;
            for arg in self.strings() {
                pointers.push(base.wrapping_add(start).cast_const());
                start += arg.len() + 1;
            }
            pointers.push(core::ptr::null());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Argv, ArgvError};

    /// The C form holds the strings the hosted form gives, each ended by a NUL, the array ended
    /// by a null: C17 5.1.2.2.1 ("argv[argc] shall be a null pointer").
    #[test]
    fn the_c_form_holds_the_same_strings_and_ends_in_null() {
        // The test's one allocator, made at its top: a frame, its memory from the OS.
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "the test's frame");
        let erased = blaze_own::Erased::new(&frame);
        let rest = ["one", "", "three"];
        let argv = Argv::new_in("ladder", &rest, erased.handle()).unwrap_or_else(|e| panic!("ARGV: {e}"));
        let c = argv.c();
        assert_eq!(c.argc, 4);
        let expected = ["ladder", "one", "", "three"];
        assert!(argv.strings().eq(expected));
        for i in 0..=4usize {
            // SAFETY: `argv` holds `argc + 1` pointers (invariant 2), alive while `argv` is.
            let p = unsafe { *c.argv.as_ptr().add(i) };
            if i == 4 {
                assert!(p.is_null(), "argv[argc] is not null");
                break;
            }
            // SAFETY: each non-null pointer is to a NUL-ended string in `text` (invariant 1),
            // alive while `argv` is, and nothing writes it here.
            let s = unsafe { core::ffi::CStr::from_ptr(p.cast()) };
            assert_eq!(s.to_str().unwrap_or_else(|e| panic!("ARGV: {e}")), expected[i]);
        }
        // SAFETY: the guard exclusively holds the writable name and pointer array.
        unsafe {
            (*c.argv.as_ptr()).cast_mut().write(b'X');
            c.argv.as_ptr().write(core::ptr::null());
        }
        drop(c);
        let restored = argv.c();
        // SAFETY: the new guard restores the name and its pointer (invariants 1 and 2).
        let name = unsafe { *restored.argv.as_ptr() };
        assert!(!name.is_null());
        // SAFETY: the program name is nonempty and the guard remains live.
        assert_eq!(unsafe { *name }, b'l');
        println!("ARGV: argc 4, the C strings equal the hosted ones, argv[4] null");
    }

    /// A NUL inside an argument is refused by its index, never cut short.
    #[test]
    fn a_nul_in_an_argument_is_refused_by_index() {
        // The test's one allocator, made at its top: a frame, its memory from the OS.
        let frame = crate::must_ok(blaze_mem::Frame::new(blaze_mem::tag::Tag::Infer), "the test's frame");
        let erased = blaze_own::Erased::new(&frame);
        let rest = ["fine", "cut\0short"];
        match Argv::new_in("ladder", &rest, erased.handle()) {
            Err(error) => {
                assert_eq!(error, ArgvError::Nul { index: 2 });
                println!("ARGV NUL: {error}");
            }
            Ok(_) => panic!("ARGV NUL: an argument holding a NUL was taken"),
        }
    }
}
