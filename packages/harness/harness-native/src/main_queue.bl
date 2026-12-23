//! The AppKit and UIKit shells deliver callbacks on the main queue.
pub fn post(work: impl FnOnce() + Send + 'static) {
    if let Err(error) = schedule(core::time::Duration::ZERO, work) {
        eprintln!("harness-native: could not post main queue callback: {error:?}");
    }
}

pub fn schedule(
    delay: core::time::Duration,
    work: impl FnOnce() + Send + 'static,
) -> Result<(), blaze_dispatch::DelayOutOfRange> {
    let pending = core::cell::Cell::new(Some(work));
    let block = block2::RcBlock::new(move || {
        if let Some(work) = pending.take() {
            work();
        }
    });
    // SAFETY: the live void block owns Send + 'static work. Only the main
    // queue invokes it, once. Dispatch retains it before this reference drops.
    unsafe { blaze_dispatch::enqueue_main(block2::RcBlock::as_ptr(&block).cast(), delay) }
}
