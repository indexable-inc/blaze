/// Linux UIO_MAXIOV and Darwin IOV_MAX both cap a single vector call at
/// 1024 entries. Check the full slice length before lowering to an ABI count.
#[must_use]
pub(super) struct IovecCount(u16);

impl IovecCount {
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub(super) fn checked(len: usize) -> Result<Self, crate::Errno> {
        match u16::try_from(len) {
            Ok(n) if n <= 1024 => Ok(Self(n)),
            Ok(_) | Err(_) => Err(crate::Errno::Inval),
        }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub(super) fn get(self) -> u16 {
        self.0
    }
}

/// `struct iovec` over bytes to send or write (sys/_types/_iovec_t.h on macOS). replaces libc::iovec.
#[derive(Clone, Copy)]
#[repr(C)]
pub struct IoSlice<'a> {
    base: *const u8,
    len: usize,
    bytes: core::marker::PhantomData<&'a [u8]>,
}

impl<'a> IoSlice<'a> {
    /// `bytes`, lent for a send or write.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn new(bytes: &'a [u8]) -> IoSlice<'a> {
        IoSlice { base: bytes.as_ptr(), len: bytes.len(), bytes: core::marker::PhantomData }
    }
}

/// `struct iovec` over room to receive or read into. replaces libc::iovec.
#[repr(C)]
pub struct IoSliceMut<'a> {
    base: *mut u8,
    len: usize,
    bytes: core::marker::PhantomData<&'a mut [u8]>,
}

impl<'a> IoSliceMut<'a> {
    /// `into`, lent for a receive or read.
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn new(into: &'a mut [u8]) -> IoSliceMut<'a> {
        IoSliceMut { base: into.as_mut_ptr(), len: into.len(), bytes: core::marker::PhantomData }
    }

    /// Lend uninitialized room for a receive or read. The kernel only writes it.
    /// When reading into the spare capacity of a `Vec`, extend it only by the bytes
    /// initialized in this slice, as in the datagram slots in blaze-core.
    /// replaces libc::iovec (over uninitialized room)
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn uninit(room: &'a mut [core::mem::MaybeUninit<u8>]) -> IoSliceMut<'a> {
        IoSliceMut { base: room.as_mut_ptr().cast::<u8>(), len: room.len(), bytes: core::marker::PhantomData }
    }
}
