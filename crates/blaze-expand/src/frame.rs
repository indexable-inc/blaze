//! Storage for one expansion's temporary matcher state.

#[cfg(feature = "mem")]
pub(crate) use blaze_mem::{
    Tag,
    frame::{Frame, task},
};

#[cfg(not(feature = "mem"))]
pub(crate) type Frame = blaze_own::HeapArena;

#[cfg(not(feature = "mem"))]
pub(crate) enum Tag {
    Expand,
}

#[cfg(not(feature = "mem"))]
pub(crate) fn task<R>(_tag: Tag, f: impl FnOnce(&Frame) -> R) -> R {
    let frame = Frame::new();
    f(&frame)
}
