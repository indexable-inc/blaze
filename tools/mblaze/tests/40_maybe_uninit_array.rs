use core::mem::MaybeUninit;
use core::ptr::NonNull;

struct Record {
    count: *mut usize,
}

impl Drop for Record {
    fn drop(&mut self) {
        unsafe { *self.count += 1; }
    }
}

fn as_word(ptr: *mut u8) -> NonNull<u32> {
    unsafe { NonNull::new_unchecked(ptr.cast()) }
}

fn main() -> i32 {
    let mut word = 42u32;
    let bytes = core::ptr::addr_of_mut!(word).cast::<u8>();
    assert_eq!(as_word(bytes).as_ptr().addr(), core::ptr::addr_of!(word).addr());
    let mut count = 0usize;
    let mut slots = [MaybeUninit::new(Record { count: &raw mut count }),
                     MaybeUninit::new(Record { count: &raw mut count })];
    let prefix = slots.as_mut_slice();
    unsafe {
        assert_eq!(prefix.assume_init_ref().len(), 2usize);
        assert_eq!(prefix.assume_init_mut().len(), 2usize);
        prefix.assume_init_drop();
    }
    assert_eq!(count, 2usize);
    let mut slot = MaybeUninit::<[u8; 3]>::uninit();
    let value = slot.write([4u8, 8, 15]);
    if value[0] == 4 && value[2] == 15 { 0 } else { 1 }
}
