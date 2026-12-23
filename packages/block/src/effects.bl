use blaze_core::Effect;
use blaze_runtime::{Io, Path, mem::TASK_FRAME};
use core::time::Duration;

#[test]
fn over_file_preallocates_and_discards_holes() {
    use blaze_core::planted::NoPlant;
    use crate::{Aligned, AlignedMut, Block, BlockSize, Blocks, Lba, OverFile};
    use blaze_runtime::fs::Durable;

    let io = Io::sim(39);
    let cx = io.cx(Duration::from_secs(3600), TASK_FRAME).expect("a root context");
    let dir = io.need_fs().expect("fs").open_dir(&cx, &Path::new("blk").expect("a relative path")).expect("dir");
    io.record();
    io.asked();
    let device = match OverFile::create(&cx, &dir, &Path::new("dev.img").expect("a relative path"), Blocks(16)) {
        Ok(device) => device,
        Err(error) => panic!("OverFile::create: {error}"),
    };
    let create_asked = io.asked();
    assert!(
        create_asked.iter().any(|e| matches!(e, Effect::Allocate { len: 8192, .. })),
        "OverFile::create must preallocate via Effect::Allocate: {create_asked:?}"
    );
    let mut blk = Block::new(device, NoPlant);
    let mut page = AlignedMut::in_frame(cx.frame(), Blocks(1), BlockSize::PAGE, "block page").expect("aligned");
    page.bytes_mut().fill(0xCD);
    blk.write(&cx, Lba(0), page.as_aligned(), Durable::Barrier).expect("barrier write");
    blk.write(&cx, Lba(8), page.as_aligned(), Durable::Yes).expect("synced write");

    // Discard first 4 KiB (8 logical sectors) via Effect::Discard (`OverFile::discard`).
    io.asked();
    blk.discard(&cx, Lba(0), Blocks(8)).expect("OverFile::discard");
    let discard_asked = io.asked();
    assert!(
        matches!(discard_asked.as_slice(), [Effect::Discard { offset: 0, len: 4096, .. }]),
        "OverFile::discard must emit Effect::Discard: {discard_asked:?}"
    );
    let mut read_back = AlignedMut::in_frame(cx.frame(), Blocks(2), BlockSize::PAGE, "read back").expect("aligned");
    blk.read(&cx, Lba(0), read_back.as_aligned_mut_reborrow()).expect("read back");
    assert!(read_back.bytes()[..4096].iter().all(|&b| b == 0), "discarded page reads as zeros");
    assert!(read_back.bytes()[4096..].iter().all(|&b| b == 0xCD), "untouched page keeps data");
    blk.into_device().close(&cx).expect("close");
    let _ = Aligned::new(read_back.bytes(), BlockSize::PAGE).expect("aligned");
}
