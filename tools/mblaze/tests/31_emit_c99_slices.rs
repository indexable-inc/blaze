const PREFIX: &[u8; 2] = b"ab";
const SUFFIX: &[u8; 2] = b"yz";

unsafe extern "C" {
    fn free(ptr: *mut ());
}

fn main() {
    let bytes: &[u8] = b"abyz";
    assert!(bytes.starts_with(PREFIX));
    assert!(bytes.ends_with(SUFFIX));
    assert!(!bytes.starts_with(SUFFIX));
    assert!(!bytes.ends_with(PREFIX));
    let remainder = bytes.strip_prefix(PREFIX).unwrap();
    assert_eq!(remainder.len(), 2usize);
    assert_eq!(remainder[0], b'y');
    let remainder = bytes.strip_suffix(SUFFIX).unwrap();
    assert_eq!(remainder.len(), 2usize);
    assert_eq!(remainder[0], b'a');
    let mut values: Vec<u8> = Vec::new();
    values.push(42u8);
    let boxed = values.into_boxed_slice();
    let raw = Box::into_raw(boxed);
    assert_eq!(unsafe { (*raw).len() }, 1usize);
    assert_eq!(unsafe { (*raw)[0] }, 42u8);
    let slice: &[u8] = unsafe { &*raw };
    assert_eq!(slice[0], 42u8);
    let boxed = unsafe { Box::from_raw(raw) };
    let raw = Box::into_raw(boxed);
    unsafe { free((&mut *raw).as_mut_ptr() as *mut ()); }
}
