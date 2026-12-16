use core::ptr::NonNull;

const EMPTY_WORDS: NonNull<[u16]> = NonNull::<[u16]>::dangling();
const ERASED_WORD: NonNull<()> = NonNull::<u16>::dangling().cast();
const WORDS_DATA: NonNull<u8> = NonNull::<[u16]>::dangling().cast();

fn mut_slice(ptr: *mut [u16]) -> *mut [u16] { ptr }
fn const_slice(ptr: *const [u8]) -> *const [u8] { ptr }
fn raw_str(ptr: *mut str) -> *mut str { ptr }

fn main() {
    let byte = NonNull::<u8>::dangling();
    assert_eq!(byte.as_ptr() as usize, 1usize);
    let word = NonNull::<u16>::dangling();
    assert_eq!(word.as_ptr() as usize, 2usize);
    assert_eq!(ERASED_WORD.as_ptr() as usize, 2usize);
    assert_eq!(WORDS_DATA.as_ptr() as usize, 2usize);

    let words = mut_slice(EMPTY_WORDS.as_ptr());
    assert_eq!(unsafe { (*words).len() }, 0usize);
    assert_eq!(words as *mut u16 as usize, 2usize);
    assert!(!words.is_null());
    assert_eq!(words.addr(), 2usize);
    let words = NonNull::new(words).unwrap();
    assert_eq!(unsafe { words.as_ref() }.len(), 0usize);
    let words = unsafe { NonNull::new_unchecked(words.as_ptr()) };
    assert_eq!(words.as_ptr() as *mut u16 as usize, 2usize);

    let bytes = NonNull::<[u8]>::dangling();
    let bytes = const_slice(bytes.as_ptr() as *const [u8]);
    assert_eq!(unsafe { (*bytes).len() }, 0usize);
    assert_eq!(bytes as *const u8 as usize, 1usize);

    let text = NonNull::<str>::dangling();
    let text = raw_str(text.as_ptr());
    assert_eq!(unsafe { (&*text).len() }, 0usize);
    assert!(!text.is_null());
    assert_eq!(text.addr(), 1usize);
    let text = NonNull::new(text).unwrap();
    assert_eq!(unsafe { text.as_ref() }.len(), 0usize);
}
