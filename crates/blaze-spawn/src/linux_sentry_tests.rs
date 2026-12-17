//! Comprehensive unit & deterministic simulation tests (DST) for [`crate::linux_sentry`],
//! [`crate::elf64`], [`crate::el1_stub`], and [`crate::linux_abi`] using the pure-software
//! [`crate::linux_sentry::SimGuest`] harness (zero hypervisor required!).

use blaze_ids::ContentId;
use blaze_own::Alloc;
use blaze_sim::{Config, Tape, check};

use crate::el1_stub::{
    EL1_BOOT_TRAMPOLINE_OFFSET, EL1_STUB_GPA, EL1_VECTOR_STRIDE, El1BootRegisters, GuestTrapCause,
    INSN_ERET, INSN_SVC_0, VEC_EL0_64_SYNC, build_el1_stub_page, decode_esr_el1, insn_hvc,
};
use crate::elf64::{
    DEFAULT_INTERP_BASE, DEFAULT_PIE_BASE, ELF_MAGIC, ELF64_EHDR_SIZE, ELF64_PHDR_SIZE,
    ELFCLASS64, ELFDATA2LSB, EM_AARCH64, ET_DYN, ET_EXEC, EV_CURRENT, LINUX_PAGE_SIZE, PF_R, PF_W,
    PF_X, PT_INTERP, PT_LOAD, build_process_image,
};
use crate::guarded::GuardedVec;
use crate::linux_abi::{
    AT_ENTRY, AT_FDCWD, AT_PAGESZ, AT_RANDOM, Aarch64Syscall, CLONE_SETTLS, CLONE_THREAD,
    CLONE_VM, EAGAIN, EPOLL_CTL_ADD, EPOLLIN, EPERM, FUTEX_WAIT, FUTEX_WAKE, LinuxEpollEvent,
    LinuxSigAction, LinuxStat, LinuxTimespec, LinuxWinsize, MADV_DONTNEED, MAP_ANONYMOUS,
    MAP_PRIVATE, O_CREAT, O_RDONLY, O_RDWR, O_WRONLY, PROT_EXEC, PROT_NONE, PROT_READ, PROT_WRITE,
    SUPPORTED_SYSCALL_COUNT, SYS_BRK, SYS_CLOCK_GETTIME, SYS_CLONE, SYS_CLOSE, SYS_CONNECT,
    SYS_EPOLL_CREATE1, SYS_EPOLL_CTL, SYS_EPOLL_PWAIT, SYS_EVENTFD2, SYS_EXECVE, SYS_EXIT,
    SYS_EXIT_GROUP, SYS_FSTAT, SYS_FUTEX, SYS_GETCWD, SYS_GETDENTS64, SYS_GETPID, SYS_GETRANDOM,
    SYS_GETTID, SYS_IOCTL, SYS_LSEEK, SYS_MADVISE, SYS_MKDIRAT, SYS_MMAP, SYS_MPROTECT,
    SYS_MUNMAP, SYS_OPENAT, SYS_PIPE2, SYS_READ, SYS_READLINKAT, SYS_RECVFROM, SYS_RENAMEAT2,
    SYS_RSEQ, SYS_RT_SIGACTION, SYS_RT_SIGRETURN, SYS_SENDTO, SYS_SOCKET, SYS_TGKILL,
    SYS_TIMERFD_CREATE, SYS_TIMERFD_SETTIME, SYS_UNAME, SYS_UNLINKAT, SYS_WAIT4, SYS_WRITE,
    TIOCGWINSZ, i64_to_u64, u64_to_i64,
};
use crate::linux_sentry::{
    LinuxSentry, LinuxSentryOpts, SentryEffect, SimGuest, TrapInput,
};
use crate::linux_vm::{NetOp, NetPolicy, NetReply, SocketId};
use crate::request::MACHINE_V1;

fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

fn cid(tag: u64) -> ContentId {
    ContentId::of("blaze-spawn linux sentry test", &tag.to_le_bytes())
}

/// Constructs a minimal valid AArch64 ELF64 binary (`ET_EXEC` or `ET_DYN` with optional `PT_INTERP`).
fn build_test_elf64<'a>(
    elf_type: u16,
    entry: u64,
    code_vaddr: u64,
    interp: Option<&str>,
) -> GuardedVec<'a, u8> using alloc: Alloc<'a> {
    let phnum: u16 = if interp.is_some() { 2 } else { 1 };
    let phoff = u64::try_from(ELF64_EHDR_SIZE).unwrap_or(64);
    let interp_bytes = interp.map(|s| s.as_bytes());
    let interp_off = ELF64_EHDR_SIZE + usize::from(phnum) * ELF64_PHDR_SIZE;
    let interp_len = interp_bytes.map_or(0, |b| b.len().checked_add(1).expect("ELF interpreter length"));
    let page_mask = usize::try_from(LINUX_PAGE_SIZE - 1).expect("page mask");
    let code_off = interp_off.checked_add(interp_len)
        .and_then(|n| n.checked_add(page_mask))
        .expect("aligned ELF code offset") & !page_mask;
    let code = INSN_SVC_0.to_le_bytes();
    let total_len = code_off.checked_add(code.len()).expect("ELF fixture length");

    let mut image = GuardedVec::from_elem(0u8, total_len).expect("ELF image");
    let out = image.as_mut_slice();
    out[0..4].copy_from_slice(&ELF_MAGIC);
    out[4] = ELFCLASS64;
    out[5] = ELFDATA2LSB;
    out[6] = EV_CURRENT;
    out[16..18].copy_from_slice(&elf_type.to_le_bytes());
    out[18..20].copy_from_slice(&EM_AARCH64.to_le_bytes());
    out[20..24].copy_from_slice(&1u32.to_le_bytes());
    out[24..32].copy_from_slice(&entry.to_le_bytes());
    out[32..40].copy_from_slice(&phoff.to_le_bytes());
    out[52..54].copy_from_slice(&u16::try_from(ELF64_EHDR_SIZE).unwrap_or(64).to_le_bytes());
    out[54..56].copy_from_slice(&u16::try_from(ELF64_PHDR_SIZE).unwrap_or(56).to_le_bytes());
    out[56..58].copy_from_slice(&phnum.to_le_bytes());

    // PT_LOAD covering code follows any PT_INTERP.
    let p0 = interp_off - ELF64_PHDR_SIZE;
    let code_off_u64 = u64::try_from(code_off).unwrap_or(0);
    out[p0..p0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
    out[p0 + 4..p0 + 8].copy_from_slice(&(PF_R | PF_W | PF_X).to_le_bytes());
    out[p0 + 8..p0 + 16].copy_from_slice(&code_off_u64.to_le_bytes());
    out[p0 + 16..p0 + 24].copy_from_slice(&code_vaddr.to_le_bytes());
    out[p0 + 24..p0 + 32].copy_from_slice(&code_vaddr.to_le_bytes());
    out[p0 + 32..p0 + 40].copy_from_slice(&4u64.to_le_bytes());
    out[p0 + 40..p0 + 48].copy_from_slice(&4096u64.to_le_bytes());
    out[p0 + 48..p0 + 56].copy_from_slice(&LINUX_PAGE_SIZE.to_le_bytes());

    // Optional first PHDR: PT_INTERP.
    if let Some(ib) = interp_bytes {
        let p1 = ELF64_EHDR_SIZE;
        let ioff = u64::try_from(interp_off).unwrap_or(0);
        let ilen = u64::try_from(interp_len).unwrap_or(0);
        out[p1..p1 + 4].copy_from_slice(&PT_INTERP.to_le_bytes());
        out[p1 + 4..p1 + 8].copy_from_slice(&PF_R.to_le_bytes());
        out[p1 + 8..p1 + 16].copy_from_slice(&ioff.to_le_bytes());
        out[p1 + 32..p1 + 40].copy_from_slice(&ilen.to_le_bytes());
        out[p1 + 40..p1 + 48].copy_from_slice(&ilen.to_le_bytes());
        out[p1 + 48..p1 + 56].copy_from_slice(&1u64.to_le_bytes());
        out[interp_off..interp_off + ib.len()].copy_from_slice(ib);
        out[interp_off + ib.len()] = 0;
    }

    out[code_off..code_off + 4].copy_from_slice(&code);
    image
}

fn write_str(guest: &mut SimGuest<'static>, va: u64, s: &str) {
    let mut bytes = with alloc = heap() { GuardedVec::from_slice(s.as_bytes()) };
    bytes.push(0);
    guest
        .sentry
        .active_address_space_mut()
        .expect("active address space")
        .write_bytes(va, bytes.as_slice(), true)
        .expect("write guest string");
}

#[test]
fn aarch64_syscall_table_roundtrips_without_duplicates() {
    assert_eq!(Aarch64Syscall::ALL.len(), SUPPORTED_SYSCALL_COUNT);
    for (i, &sc) in Aarch64Syscall::ALL.iter().enumerate() {
        let nr = sc.nr();
        assert_eq!(Aarch64Syscall::from_nr(nr), Some(sc));
        assert!(!sc.name().is_empty());
        for &other in &Aarch64Syscall::ALL[i + 1..] {
            assert_ne!(nr, other.nr(), "duplicate AArch64 syscall nr");
        }
    }
}

#[test]
fn elf64_refuses_incongruent_load_even_at_page_boundary() {
    use crate::elf64::{ElfError, load_elf64};
    let mut elf = with alloc = heap() { build_test_elf64(ET_EXEC, 0x40_1000, 0x40_1000, None) };
    let off = ELF64_EHDR_SIZE + 8;
    elf.as_mut_slice()[off..off + 8].copy_from_slice(&(LINUX_PAGE_SIZE - 4).to_le_bytes());
    let result = with alloc = heap() { load_elf64(elf.as_slice(), 0, LINUX_PAGE_SIZE) };
    assert_eq!(result.expect_err("misaligned file offset"), ElfError::BadPhdrTable);
}

#[test]
fn elf64_dynamic_and_static_stack_auxv_alignment_and_determinism() {
    let alloc = heap();
    let main_elf = with alloc = alloc {
        build_test_elf64(ET_DYN, 0x1000, 0x1000, Some("/lib/ld-linux-aarch64.so.1"))
    };
    let ld_elf = with alloc = alloc { build_test_elf64(ET_DYN, 0x2000, 0x2000, None) };
    let build = || with alloc = alloc {
        build_process_image(
            main_elf.as_slice(),
            Some(ld_elf.as_slice()),
            "/usr/bin/node",
            &["node", "-e", "1+1"],
            &["LANG=C", "TZ=UTC0"],
            [0x5Au8; 16],
            1000,
            1000,
        )
    };
    let img_a = build().expect("build dynamic image");
    let img_b = build().expect("build dynamic image 2");

    assert_eq!(img_a, img_b);
    assert_eq!(img_a.start_sp & 0xF, 0, "SP_EL0 must be 16-byte aligned");
    assert_eq!(img_a.start_pc, DEFAULT_INTERP_BASE + 0x2000);
    assert_eq!(img_a.main.entry_va, DEFAULT_PIE_BASE + 0x1000);

    // Verify argc == 3 and auxv contains AT_PAGESZ=4096, AT_ENTRY, and AT_RANDOM pointing to [0x5A; 16].
    let stack = img_a.stack_bytes.as_slice();
    let argc = u64::from_le_bytes(stack[0..8].try_into().expect("argc"));
    assert_eq!(argc, 3);

    // Scan auxv after argc (1) + argv (3+1) + envp (2+1) = 8 u64s = byte 64.
    let mut off = 64usize;
    let mut saw_pagesz = false;
    let mut saw_entry = false;
    let mut random_va = 0u64;
    while off + 16 <= stack.len() {
        let tag = u64::from_le_bytes(stack[off..off + 8].try_into().expect("tag"));
        let val = u64::from_le_bytes(stack[off + 8..off + 16].try_into().expect("val"));
        off += 16;
        if tag == 0 {
            break;
        }
        if tag == AT_PAGESZ {
            assert_eq!(val, 4096);
            saw_pagesz = true;
        } else if tag == AT_ENTRY {
            assert_eq!(val, DEFAULT_PIE_BASE + 0x1000);
            saw_entry = true;
        } else if tag == AT_RANDOM {
            random_va = val;
        }
    }
    assert!(saw_pagesz && saw_entry && random_va >= img_a.start_sp);
    let rand_off = usize::try_from(random_va - img_a.start_sp).expect("rand offset");
    assert_eq!(&stack[rand_off..rand_off + 16], &[0x5Au8; 16]);
}

#[test]
fn el1_stub_page_and_esr_decoding_match_armv8_isa() {
    let page = build_el1_stub_page();
    let el0_sync_off = usize::from(VEC_EL0_64_SYNC) * EL1_VECTOR_STRIDE;
    let w0 = u32::from_le_bytes(page[el0_sync_off..el0_sync_off + 4].try_into().expect("w0"));
    let w1 = u32::from_le_bytes(page[el0_sync_off + 4..el0_sync_off + 8].try_into().expect("w1"));
    assert_eq!(w0, insn_hvc(VEC_EL0_64_SYNC));
    assert_eq!(w1, INSN_ERET);

    let boot = El1BootRegisters::for_el0_entry(EL1_STUB_GPA, 0, 0x40_1000, 0x7FFF_FFF0);
    assert_eq!(boot.pc, EL1_STUB_GPA + u64::try_from(EL1_BOOT_TRAMPOLINE_OFFSET).expect("off"));
    assert_eq!(boot.elr_el1, 0x40_1000);
    assert_eq!(boot.sp_el0, 0x7FFF_FFF0);
    use crate::el1_stub::El1BootError;
    for (stub, root, pc, sp, error) in [
        (u64::MAX, 0, boot.elr_el1, boot.sp_el0, El1BootError::StubPage),
        (EL1_STUB_GPA, EL1_STUB_GPA, boot.elr_el1, boot.sp_el0, El1BootError::TableRoot),
        (EL1_STUB_GPA, 1 << 48, boot.elr_el1, boot.sp_el0, El1BootError::TableRoot),
        (EL1_STUB_GPA, 0, EL1_STUB_GPA, boot.sp_el0, El1BootError::EntryPoint),
        (EL1_STUB_GPA, 0, boot.elr_el1, 1, El1BootError::StackPointer),
    ] {
        assert_eq!(El1BootRegisters::try_for_el0_entry(stub, root, pc, sp), Err(error));
        assert_eq!(El1BootRegisters::for_el0_entry(stub, root, pc, sp).pc, u64::MAX);
    }

    // Decode EL0 SVC #0 (EC=0x15) and EL0 Data Abort write fault (EC=0x24, WnR=1).
    let svc_esr = 0x15u64 << 26;
    assert_eq!(decode_esr_el1(svc_esr, 0), GuestTrapCause::Syscall { imm16: 0 });
    let dabort_esr = (0x24u64 << 26) | (1 << 6) | 0x07;
    assert_eq!(
        decode_esr_el1(dabort_esr, 0x1234_5000),
        GuestTrapCause::DataAbort { far: 0x1234_5000, is_write: true, dfsc: 0x07 }
    );
}

#[test]
fn v8_mmap_mprotect_madvise_lazy_fault_and_vfs_pseudo_fs() {
    let alloc = heap();
    let elf = with alloc = alloc { build_test_elf64(ET_EXEC, 0x40_1000, 0x40_1000, None) };
    let mut sentry = LinuxSentry::hermetic(cid(42), "/tmp", alloc);
    sentry.vfs_mut().seed_base_file("/bin/app", elf.as_slice(), 0o755, true);
    sentry.vfs_mut().seed_base_file("/tmp/hello.txt", b"hello-v8", 0o644, false);

    let mut guest = SimGuest::new(sentry);
    let _ = guest.load_root("/bin/app", elf.as_slice(), &["/bin/app", "--v8"], &["LANG=C"], "/tmp")
        .expect("load root");

    // 1. V8-style 256 MiB PROT_NONE virtual reservation: allocates ZERO physical pages!
    let _ = guest.syscall(SYS_MMAP, [0, 256 * 1024 * 1024, u64::from(PROT_NONE), u64::from(MAP_PRIVATE | MAP_ANONYMOUS), u64::MAX, 0]);
    let cage = guest.regs.x[0];
    assert!(u64_to_i64(cage) > 0);
    let pages_before = guest.sentry.active_address_space().expect("space").resident_pages();

    // Commit one 4 KiB JIT page RW, fault it lazily, write code, then flip W^X to RX!
    let _ = guest.syscall(SYS_MPROTECT, [cage + 4096, 4096, u64::from(PROT_READ | PROT_WRITE), 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let fault = guest.data_abort(cage + 4096, true);
    assert!(matches!(fault, SentryEffect::PageFaultResolved { lazy_alloc: true, cow_split: false, .. }));
    let pages_after = guest.sentry.active_address_space().expect("space").resident_pages();
    assert_eq!(pages_after, pages_before + 1);

    let _ = guest.syscall(SYS_MPROTECT, [cage + 4096, 4096, u64::from(PROT_READ | PROT_EXEC), 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    // Writing to RX page must now trigger SIGSEGV!
    let wx_fault = guest.data_abort(cage + 4096, true);
    assert!(matches!(wx_fault, SentryEffect::Fault { signal: 11, .. }));

    // MADV_DONTNEED drops backing frame cleanly.
    let _ = guest.syscall(SYS_MADVISE, [cage + 4096, 4096, u64::from(MADV_DONTNEED), 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    assert_eq!(guest.sentry.active_address_space().expect("space").resident_pages(), pages_before);
    let _ = guest.syscall(SYS_MUNMAP, [cage, 256 * 1024 * 1024, 0, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);

    // 2. Scratch buffer via brk, test COW VFS + pseudo-FS (/proc/self/exe, /proc/self/maps, /dev/urandom, rseq=ENOSYS).
    let _ = guest.syscall(SYS_BRK, [0, 0, 0, 0, 0, 0]);
    let brk0 = guest.regs.x[0];
    let _ = guest.syscall(SYS_BRK, [brk0 + 8192, 0, 0, 0, 0, 0]);
    assert_eq!(guest.regs.x[0], brk0 + 8192);

    // rseq returns clean -ENOSYS.
    let _ = guest.syscall(SYS_RSEQ, [0; 6]);
    assert_eq!(guest.ret_i64(), -38);

    // openat + read + write + renameat2 + mkdirat + unlinkat + getdents64 + stat + ioctl(TIOCGWINSZ).
    write_str(&mut guest, brk0, "/tmp/created.txt");
    let _ = guest.syscall(
        SYS_OPENAT,
        [i64_to_u64(i64::from(AT_FDCWD)), brk0, u64::from(O_RDWR | O_CREAT), 0o644, 0, 0],
    );
    let fd = guest.ret_i64();
    assert!(fd >= 3);
    write_str(&mut guest, brk0 + 256, "blaze-kernelless");
    let _ = guest.syscall(SYS_WRITE, [u64::try_from(fd).expect("fd"), brk0 + 256, 16, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 16);
    let _ = guest.syscall(SYS_LSEEK, [u64::try_from(fd).expect("fd"), 0, 0, 0, 0, 0]);
    let _ = guest.syscall(SYS_READ, [u64::try_from(fd).expect("fd"), brk0 + 512, 16, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 16);
    let mut read_back = [0u8; 16];
    guest.sentry.active_address_space().expect("space").read_bytes(brk0 + 512, &mut read_back).expect("readback");
    assert_eq!(&read_back, b"blaze-kernelless");
    let _ = guest.syscall(SYS_FSTAT, [u64::try_from(fd).expect("fd"), brk0 + 1024, 0, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let mut st_raw = [0u8; 128];
    guest.sentry.active_address_space().expect("space").read_bytes(brk0 + 1024, &mut st_raw).expect("stat");
    assert_eq!(i64::from_le_bytes(st_raw[48..56].try_into().expect("size")), 16);
    assert_eq!(core::mem::size_of::<LinuxStat>(), 128);
    let _ = guest.syscall(SYS_CLOSE, [u64::try_from(fd).expect("fd"), 0, 0, 0, 0, 0]);

    // Rename + mkdir + unlink + getcwd + readlinkat(/proc/self/exe).
    write_str(&mut guest, brk0 + 128, "/tmp/renamed.txt");
    let _ = guest.syscall(SYS_RENAMEAT2, [i64_to_u64(i64::from(AT_FDCWD)), brk0, i64_to_u64(i64::from(AT_FDCWD)), brk0 + 128, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    write_str(&mut guest, brk0 + 160, "/tmp/sub");
    let _ = guest.syscall(SYS_MKDIRAT, [i64_to_u64(i64::from(AT_FDCWD)), brk0 + 160, 0o755, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let _ = guest.syscall(SYS_UNLINKAT, [i64_to_u64(i64::from(AT_FDCWD)), brk0 + 128, 0, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let _ = guest.syscall(SYS_GETCWD, [brk0 + 2048, 128, 0, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 5); // "/tmp\0"

    write_str(&mut guest, brk0 + 2200, "/proc/self/exe");
    let _ = guest.syscall(SYS_READLINKAT, [i64_to_u64(i64::from(AT_FDCWD)), brk0 + 2200, brk0 + 2300, 64, 0, 0]);
    assert_eq!(guest.ret_i64(), 8); // "/bin/app"

    // Open /tmp and list via getdents64.
    write_str(&mut guest, brk0 + 2400, "/tmp");
    let _ = guest.syscall(SYS_OPENAT, [i64_to_u64(i64::from(AT_FDCWD)), brk0 + 2400, u64::from(O_RDONLY), 0, 0, 0]);
    let dfd = u64::try_from(guest.ret_i64()).expect("dir fd");
    let _ = guest.syscall(SYS_GETDENTS64, [dfd, brk0 + 2500, 512, 0, 0, 0]);
    assert!(guest.ret_i64() > 0);
    let _ = guest.syscall(SYS_CLOSE, [dfd, 0, 0, 0, 0, 0]);

    // ioctl TIOCGWINSZ on stdout (fd 1) returns deterministic 80x24 winsize.
    let _ = guest.syscall(SYS_IOCTL, [1, TIOCGWINSZ, brk0 + 3072, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let mut ws_raw = [0u8; 8];
    guest.sentry.active_address_space().expect("space").read_bytes(brk0 + 3072, &mut ws_raw).expect("ws");
    assert_eq!(LinuxWinsize::from_le_bytes(&ws_raw), LinuxWinsize::DEFAULT_80X24);

    // uname + clock_gettime + getrandom + exit_group.
    let _ = guest.syscall(SYS_UNAME, [brk0 + 3200, 0, 0, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let _ = guest.syscall(SYS_CLOCK_GETTIME, [1, brk0 + 3600, 0, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let _ = guest.syscall(SYS_GETRANDOM, [brk0 + 3650, 32, 0, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 32);

    let exit_eff = guest.syscall(SYS_EXIT_GROUP, [7, 0, 0, 0, 0, 0]);
    assert_eq!(exit_eff, SentryEffect::Exited { pid: 1000, exit_code: 7, signal: None });
}

#[test]
fn cow_fork_execve_wait4_futex_and_epoll_pipe_eventfd_timerfd() {
    let alloc = heap();
    let parent_elf = with alloc = alloc { build_test_elf64(ET_EXEC, 0x40_1000, 0x40_1000, None) };
    let child_elf = with alloc = alloc { build_test_elf64(ET_EXEC, 0x50_2000, 0x50_2000, None) };

    let mut sentry = LinuxSentry::hermetic(cid(99), "/tmp", alloc);
    sentry.vfs_mut().seed_base_file("/bin/sh", parent_elf.as_slice(), 0o755, true);
    sentry.vfs_mut().seed_base_file("/bin/child", child_elf.as_slice(), 0o755, true);

    let mut guest = SimGuest::new(sentry);
    let _ = guest.load_root("/bin/sh", parent_elf.as_slice(), &["/bin/sh"], &["LANG=C"], "/tmp")
        .expect("load sh");

    let _ = guest.syscall(SYS_BRK, [0, 0, 0, 0, 0, 0]);
    let buf = guest.regs.x[0];
    let _ = guest.syscall(SYS_BRK, [buf + 8192, 0, 0, 0, 0, 0]);

    // 1. Pipe + eventfd + timerfd + epoll_pwait (16-byte AArch64 epoll_event!).
    let _ = guest.syscall(SYS_PIPE2, [buf, 0, 0, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let rfd = guest.sentry.active_address_space().expect("sp").read_u32(buf).expect("rfd");
    let wfd = guest.sentry.active_address_space().expect("sp").read_u32(buf + 4).expect("wfd");

    let _ = guest.syscall(SYS_EVENTFD2, [1, 0, 0, 0, 0, 0]);
    let efd = u32::try_from(guest.ret_i64()).expect("efd");
    let _ = guest.syscall(SYS_TIMERFD_CREATE, [1, 0, 0, 0, 0, 0]);
    let tfd = u32::try_from(guest.ret_i64()).expect("tfd");
    let mut its = [0u8; 32];
    its[16..32].copy_from_slice(&LinuxTimespec { tv_sec: 0, tv_nsec: 1_000_000 }.to_le_bytes());
    guest.sentry.active_address_space_mut().expect("sp").write_bytes(buf + 64, &its, true).expect("its");
    let _ = guest.syscall(SYS_TIMERFD_SETTIME, [u64::from(tfd), 0, buf + 64, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);

    let _ = guest.syscall(SYS_EPOLL_CREATE1, [0, 0, 0, 0, 0, 0]);
    let epfd = u64::try_from(guest.ret_i64()).expect("epfd");
    let ev_pipe = LinuxEpollEvent { events: EPOLLIN, _pad: 0, data: 0xAA01 };
    guest.sentry.active_address_space_mut().expect("sp").write_bytes(buf + 128, &ev_pipe.to_le_bytes(), true).expect("ev");
    let _ = guest.syscall(SYS_EPOLL_CTL, [epfd, u64::from(EPOLL_CTL_ADD), u64::from(rfd), buf + 128, 0, 0]);
    let ev_efd = LinuxEpollEvent { events: EPOLLIN, _pad: 0, data: 0xBB02 };
    guest.sentry.active_address_space_mut().expect("sp").write_bytes(buf + 144, &ev_efd.to_le_bytes(), true).expect("ev");
    let _ = guest.syscall(SYS_EPOLL_CTL, [epfd, u64::from(EPOLL_CTL_ADD), u64::from(efd), buf + 144, 0, 0]);

    write_str(&mut guest, buf + 256, "ping");
    let _ = guest.syscall(SYS_WRITE, [u64::from(wfd), buf + 256, 4, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 4);

    let _ = guest.syscall(SYS_EPOLL_PWAIT, [epfd, buf + 512, 4, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 2);
    let mut raw_ev0 = [0u8; 16];
    guest.sentry.active_address_space().expect("sp").read_bytes(buf + 512, &mut raw_ev0).expect("ev0");
    assert_eq!(LinuxEpollEvent::from_le_bytes(&raw_ev0).data, 0xAA01);

    // 2. COW fork (`clone(SIGCHLD)`) + write in parent + wait4 -> switch to child -> execve -> exit -> parent reaps!
    guest.sentry.active_address_space_mut().expect("sp").write_u32(buf + 1024, 0x1111_2222).expect("seed");
    let _ = guest.syscall(SYS_CLONE, [17, 0, 0, 0, 0, 0]);
    let child_pid = guest.ret_i64();
    assert_eq!(child_pid, 1001);

    // Parent modifies page -> triggers COW split so child still sees 0x1111_2222!
    guest.sentry.active_address_space_mut().expect("sp").write_u32(buf + 1024, 0x9999_8888).expect("parent write");
    assert!(guest.sentry.active_address_space().expect("sp").cow_splits >= 1);

    // Parent blocks in wait4 -> Sentry switches to child TID 1001!
    let wait_eff = guest.syscall(SYS_WAIT4, [u64::try_from(child_pid).expect("cpid"), buf + 2048, 0, 0, 0, 0]);
    assert!(matches!(wait_eff, SentryEffect::SwitchThread { from_tid: 1000, to_tid: 1001, .. }));
    assert_eq!(guest.ret_i64(), 0, "child fork return must be 0");
    let child_seen = guest.sentry.active_address_space().expect("child sp").read_u32(buf + 1024).expect("child read");
    assert_eq!(child_seen, 0x1111_2222, "COW isolated child page from parent mutation");

    // Child calls execve("/bin/child") -> entry PC switches to 0x50_2000!
    write_str(&mut guest, buf + 3000, "/bin/child");
    let _ = guest.syscall(SYS_EXECVE, [buf + 3000, 0, 0, 0, 0, 0]);
    assert_eq!(guest.regs.pc, 0x50_2000);
    let _ = guest.syscall(SYS_GETPID, [0; 6]);
    assert_eq!(guest.ret_i64(), 1001);

    // Child exits with code 42 -> switches back to parent TID 1000 with reaped child_pid & status 42<<8!
    let child_exit = guest.syscall(SYS_EXIT_GROUP, [42, 0, 0, 0, 0, 0]);
    assert!(matches!(child_exit, SentryEffect::SwitchThread { from_tid: 1001, to_tid: 1000, .. }));
    assert_eq!(guest.ret_i64(), 1001);
    let wstatus = guest.sentry.active_address_space().expect("parent sp").read_u32(buf + 2048).expect("wstatus");
    assert_eq!(wstatus, 42 << 8);

    // 3. Thread clone (CLONE_VM | CLONE_THREAD | CLONE_SETTLS) + Futex WAIT/WAKE!
    let _ = guest.syscall(SYS_CLONE, [CLONE_VM | CLONE_THREAD | CLONE_SETTLS, buf + 7000, 0, 0xCAFE_0000, 0, 0]);
    let worker_tid = guest.ret_i64();
    assert_eq!(worker_tid, 1002);
    for query in [crate::linux_abi::SYS_GETPGID, crate::linux_abi::SYS_GETSID] {
        let _ = guest.syscall(query, [1002, 0, 0, 0, 0, 0]);
        assert_eq!(guest.ret_i64(), 1000);
    }
    guest.sentry.active_address_space_mut().expect("sp").write_u32(buf + 4000, 1).expect("futex word");
    // Main thread parks on FUTEX_WAIT(addr, 1) -> switches to worker TID 1002!
    let futex_wait = guest.syscall(SYS_FUTEX, [buf + 4000, u64::from(FUTEX_WAIT), 1, 0, 0, 0]);
    assert!(matches!(futex_wait, SentryEffect::SwitchThread { from_tid: 1000, to_tid: 1002, .. }));
    assert_eq!(guest.regs.tpidr_el0, 0xCAFE_0000);
    let _ = guest.syscall(SYS_GETTID, [0; 6]);
    assert_eq!(guest.ret_i64(), 1002);
    // Worker wakes main thread via FUTEX_WAKE(addr, 1) -> returns 1!
    let _ = guest.syscall(SYS_FUTEX, [buf + 4000, u64::from(FUTEX_WAKE), 1, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 1);
    // Worker exits -> switches back to woken main thread TID 1000!
    let worker_exit = guest.syscall(SYS_EXIT, [0, 0, 0, 0, 0, 0]);
    assert!(matches!(worker_exit, SentryEffect::SwitchThread { from_tid: 1002, to_tid: 1000, .. }));
    assert_eq!(guest.ret_i64(), 0);

    // 4. Signal handler registration + tgkill + rt_sigreturn!
    let act = LinuxSigAction { sa_handler: 0x40_1200, sa_flags: 0, sa_restorer: 0x40_1300, sa_mask: 0 };
    guest.sentry.active_address_space_mut().expect("sp").write_bytes(buf + 4200, &act.to_le_bytes(), true).expect("act");
    let _ = guest.syscall(SYS_RT_SIGACTION, [10, buf + 4200, 0, 8, 0, 0]); // SIGUSR1
    assert_eq!(guest.ret_i64(), 0);
    let saved_pc = guest.regs.pc;
    let _ = guest.syscall(SYS_TGKILL, [1000, 1000, 10, 0, 0, 0]);
    assert_eq!(guest.regs.pc, 0x40_1200);
    assert_eq!(guest.regs.x[0], 10);
    let _ = guest.syscall(SYS_RT_SIGRETURN, [0; 6]);
    assert_eq!(guest.regs.pc, saved_pc);
}

#[test]
fn worker_execve_assumes_the_leader_tid() {
    let alloc = heap();
    let elf = with alloc = alloc { build_test_elf64(ET_EXEC, 0x40_1000, 0x40_1000, None) };
    let mut sentry = LinuxSentry::hermetic(cid(95), "/tmp", alloc);
    sentry.vfs_mut().seed_base_file("/bin/app", elf.as_slice(), 0o755, true);
    let mut guest = SimGuest::new(sentry);
    let _ = guest.load_root("/bin/app", elf.as_slice(), &["/bin/app"], &[], "/tmp").expect("load");
    let _ = guest.syscall(SYS_BRK, [0; 6]);
    let buf = guest.regs.x[0];
    let _ = guest.syscall(SYS_BRK, [buf + 4096, 0, 0, 0, 0, 0]);
    write_str(&mut guest, buf, "/bin/app");
    guest.sentry.active_address_space_mut().expect("space").write_u32(buf + 64, 1).expect("word");
    let _ = guest.syscall(SYS_CLONE, [CLONE_VM | CLONE_THREAD, buf + 4096, 0, 0, 0, 0]);
    let wait = guest.syscall(SYS_FUTEX, [buf + 64, u64::from(FUTEX_WAIT), 1, 0, 0, 0]);
    assert!(matches!(wait, SentryEffect::SwitchThread { to_tid: 1001, .. }));
    let _ = guest.syscall(SYS_EXECVE, [buf, 0, 0, 0, 0, 0]);
    assert_eq!(guest.sentry.active_tid(), 1000);
    let _ = guest.syscall(SYS_GETTID, [0; 6]);
    assert_eq!(guest.ret_i64(), 1000);
    let _ = guest.syscall(SYS_GETPID, [0; 6]);
    assert_eq!(guest.ret_i64(), 1000);
}

#[test]
fn last_worker_exit_preserves_leader_status() {
    let alloc = heap();
    let elf = with alloc = alloc { build_test_elf64(ET_EXEC, 0x40_1000, 0x40_1000, None) };
    let mut guest = SimGuest::new(LinuxSentry::hermetic(cid(96), "/tmp", alloc));
    let _ = guest.load_root("/bin/app", elf.as_slice(), &["/bin/app"], &[], "/tmp").expect("load");
    let _ = guest.syscall(SYS_CLONE, [CLONE_VM | CLONE_THREAD, 0, 0, 0, 0, 0]);
    let leader = guest.syscall(SYS_EXIT, [23, 0, 0, 0, 0, 0]);
    assert!(matches!(leader, SentryEffect::SwitchThread { to_tid: 1001, .. }));
    let worker = guest.syscall(SYS_EXIT, [0; 6]);
    assert_eq!(worker, SentryEffect::Exited { pid: 1000, exit_code: 23, signal: None });
}

fn unix_stream_pair(flags: u32) -> (SimGuest<'static>, u64, u64, u64) {
    use crate::linux_abi::{AF_UNIX, SOCK_STREAM, SYS_SOCKETPAIR};
    let alloc = heap();
    let elf = with alloc = alloc { build_test_elf64(ET_EXEC, 0x40_1000, 0x40_1000, None) };
    let mut sentry = LinuxSentry::hermetic(cid(96), "/tmp", alloc);
    sentry.vfs_mut().seed_base_file("/bin/app", elf.as_slice(), 0o755, true);
    let mut guest = SimGuest::new(sentry);
    let _ = guest.load_root("/bin/app", elf.as_slice(), &["/bin/app"], &[], "/tmp").expect("load");
    let _ = guest.syscall(SYS_BRK, [0; 6]);
    let buf = guest.regs.x[0];
    let _ = guest.syscall(SYS_BRK, [buf + 4096, 0, 0, 0, 0, 0]);
    let _ = guest.syscall(SYS_SOCKETPAIR, [u64::from(AF_UNIX), u64::from(SOCK_STREAM | flags), 0, buf, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let space = guest.sentry.active_address_space().expect("space");
    let a = u64::from(space.read_u32(buf).expect("left"));
    let b = u64::from(space.read_u32(buf + 4).expect("right"));
    (guest, buf, a, b)
}

#[test]
fn unix_stream_pair_is_duplex_until_the_last_peer_reference_closes() {
    use crate::linux_abi::{
        EPIPE, F_GETFD, FD_CLOEXEC, SHUT_WR, SIGPIPE, SOCK_CLOEXEC, SOCK_NONBLOCK,
        SOCK_STREAM, SYS_DUP, SYS_FCNTL, SYS_GETSOCKOPT, SYS_SHUTDOWN,
    };
    let (mut guest, buf, a, b) = unix_stream_pair(SOCK_CLOEXEC | SOCK_NONBLOCK);
    assert_eq!((a, b), (3, 4));
    for fd in [a, b] {
        let _ = guest.syscall(SYS_FCNTL, [fd, u64::from(F_GETFD), 0, 0, 0, 0]);
        assert_eq!(guest.regs.x[0], u64::from(FD_CLOEXEC));
    }
    guest.sentry.active_address_space_mut().expect("space").write_u32(buf + 8, 4).expect("optlen");
    let _ = guest.syscall(SYS_GETSOCKOPT, [a, 1, 3, buf + 12, buf + 8, 0]);
    assert_eq!(guest.ret_i64(), 0);
    assert_eq!(guest.sentry.active_address_space().expect("space").read_u32(buf + 12).expect("type"), SOCK_STREAM);
    let _ = guest.syscall(SYS_WRITE, [a, buf, 4, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 4);
    let _ = guest.syscall(SYS_READ, [a, buf + 8, 4, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), -i64::from(EAGAIN));
    let _ = guest.syscall(SYS_SHUTDOWN, [a, u64::from(SHUT_WR), 0, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let _ = guest.syscall(SYS_READ, [b, buf + 8, 4, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 4);
    assert_eq!(guest.sentry.active_address_space().expect("space").read_u32(buf + 8).expect("request"), 3);
    let _ = guest.syscall(SYS_READ, [b, buf + 8, 4, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let _ = guest.syscall(SYS_DUP, [a, 0, 0, 0, 0, 0]);
    let duplicate = u64::try_from(guest.ret_i64()).expect("duplicate");
    let _ = guest.syscall(SYS_CLOSE, [a, 0, 0, 0, 0, 0]);
    let _ = guest.syscall(SYS_SENDTO, [b, buf + 4, 4, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 4);
    let _ = guest.syscall(SYS_RECVFROM, [duplicate, buf + 8, 4, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 4);
    assert_eq!(guest.sentry.active_address_space().expect("space").read_u32(buf + 8).expect("reply"), 4);
    let _ = guest.syscall(SYS_CLOSE, [duplicate, 0, 0, 0, 0, 0]);
    let no_signal = guest.syscall(SYS_SENDTO, [b, buf, 4, 0x4000, 0, 0]); // MSG_NOSIGNAL
    assert!(matches!(no_signal, SentryEffect::Resume { .. }));
    assert_eq!(guest.ret_i64(), -i64::from(EPIPE));
    let broken = guest.syscall(SYS_WRITE, [b, buf, 4, 0, 0, 0]);
    assert_eq!(broken, SentryEffect::Exited { pid: 1000, exit_code: 141, signal: Some(SIGPIPE) });
}

#[test]
fn unblocking_pending_sigpipe_terminates_immediately() {
    use crate::linux_abi::{EPIPE, SIG_BLOCK, SIG_UNBLOCK, SIGPIPE, SYS_RT_SIGPENDING, SYS_RT_SIGPROCMASK};
    let (mut guest, buf, a, b) = unix_stream_pair(0);
    let bit = 1u64 << (SIGPIPE - 1);
    guest.sentry.active_address_space_mut().expect("space").write_u64(buf + 8, bit).expect("mask");
    let _ = guest.syscall(SYS_RT_SIGPROCMASK, [u64::from(SIG_BLOCK), buf + 8, 0, 8, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let _ = guest.syscall(SYS_CLOSE, [a, 0, 0, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let _ = guest.syscall(SYS_WRITE, [b, buf, 1, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), -i64::from(EPIPE));
    let _ = guest.syscall(SYS_RT_SIGPENDING, [buf + 16, 8, 0, 0, 0, 0]);
    assert_eq!(guest.sentry.active_address_space().expect("space").read_u64(buf + 16).expect("pending"), bit);
    let unblock = guest.syscall(SYS_RT_SIGPROCMASK, [u64::from(SIG_UNBLOCK), buf + 8, 0, 8, 0, 0]);
    assert_eq!(unblock, SentryEffect::Exited { pid: 1000, exit_code: 141, signal: Some(SIGPIPE) });
}

#[test]
fn sigreturn_delivers_pending_sigpipe_once_and_preserves_write_result() {
    use crate::linux_abi::{EPIPE, SIGPIPE, SYS_RT_SIGPENDING};
    let (mut guest, buf, a, b) = unix_stream_pair(0);
    let act = LinuxSigAction { sa_handler: 0x40_1200, sa_flags: 0, sa_restorer: 0x40_1300, sa_mask: 0 };
    guest.sentry.active_address_space_mut().expect("space").write_bytes(buf + 8, &act.to_le_bytes(), true).expect("action");
    let _ = guest.syscall(SYS_RT_SIGACTION, [u64::from(SIGPIPE), buf + 8, 0, 8, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let _ = guest.syscall(SYS_CLOSE, [a, 0, 0, 0, 0, 0]);
    let saved_pc = guest.regs.pc;
    let _ = guest.syscall(SYS_WRITE, [b, buf, 1, 0, 0, 0]);
    assert_eq!(guest.regs.pc, act.sa_handler);
    // The handler's own broken write queues SIGPIPE while it is masked.
    let _ = guest.syscall(SYS_WRITE, [b, buf, 1, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), -i64::from(EPIPE));
    let _ = guest.syscall(SYS_RT_SIGRETURN, [0; 6]);
    assert_eq!(guest.regs.pc, act.sa_handler);
    assert_eq!(guest.regs.x[0], u64::from(SIGPIPE));
    let _ = guest.syscall(SYS_RT_SIGPENDING, [buf + 8, 8, 0, 0, 0, 0]);
    assert_eq!(guest.sentry.active_address_space().expect("space").read_u64(buf + 8).expect("pending"), 0);
    let _ = guest.syscall(SYS_RT_SIGRETURN, [0; 6]);
    assert_eq!(guest.regs.pc, saved_pc);
    assert_eq!(guest.ret_i64(), -i64::from(EPIPE));
}

#[test]
fn unix_receive_parks_until_data_shutdown_or_final_close() {
    use crate::linux_abi::{CLONE_FILES, SHUT_WR, SYS_SHUTDOWN};
    const MSG_DONTWAIT: u64 = 0x40;
    for operation in [SYS_WRITE, SYS_SHUTDOWN, SYS_CLOSE] {
        let (mut guest, buf, a, b) = unix_stream_pair(0);
        let _ = guest.syscall(SYS_CLONE, [CLONE_FILES | 17, 0, 0, 0, 0, 0]);
        let _ = guest.syscall(SYS_RECVFROM, [b, buf + 8, 4, MSG_DONTWAIT, 0, 0]);
        assert_eq!(guest.ret_i64(), -i64::from(EAGAIN));
        let wait = guest.syscall(SYS_RECVFROM, [b, buf + 8, 4, 0, 0, 0]);
        assert!(matches!(wait, SentryEffect::SwitchThread { to_tid: 1001, .. }));
        let arg = if operation == SYS_WRITE { buf } else { u64::from(SHUT_WR) };
        let _ = guest.syscall(operation, [a, arg, 4, 0, 0, 0]);
        let expected = if operation == SYS_WRITE { 4 } else { 0 };
        assert_eq!(guest.ret_i64(), expected);
        let exit = guest.syscall(SYS_EXIT_GROUP, [0; 6]);
        assert!(matches!(exit, SentryEffect::SwitchThread { to_tid: 1000, .. }));
        assert_eq!(guest.ret_i64(), expected);
        if operation == SYS_WRITE {
            let space = guest.sentry.active_address_space().expect("parent");
            assert_eq!(u64::from(space.read_u32(buf + 8).expect("received")), a);
        }
    }
}

#[test]
fn unix_full_queue_waits_for_space() {
    use crate::linux_abi::CLONE_FILES;
    let (mut guest, buf, a, b) = unix_stream_pair(0);
    let capacity = u64::try_from(crate::linux_vm::MAX_PIPE_BYTES).expect("capacity");
    let _ = guest.syscall(SYS_BRK, [buf + capacity, 0, 0, 0, 0, 0]);
    let _ = guest.syscall(SYS_WRITE, [a, buf, capacity, 0, 0, 0]);
    assert_eq!(guest.regs.x[0], capacity);
    let _ = guest.syscall(SYS_CLONE, [CLONE_FILES | 17, 0, 0, 0, 0, 0]);
    let _ = guest.syscall(SYS_SENDTO, [a, buf, 1, 0x40, 0, 0]); // MSG_DONTWAIT
    assert_eq!(guest.ret_i64(), -i64::from(EAGAIN));
    let wait = guest.syscall(SYS_WRITE, [a, buf, 1, 0, 0, 0]);
    assert!(matches!(wait, SentryEffect::SwitchThread { to_tid: 1001, .. }));
    let _ = guest.syscall(SYS_READ, [b, buf, 1, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 1);
    let exit = guest.syscall(SYS_EXIT_GROUP, [0; 6]);
    assert!(matches!(exit, SentryEffect::SwitchThread { to_tid: 1000, .. }));
    assert_eq!(guest.ret_i64(), 1);
}

#[test]
fn clone_files_controls_close_visibility_and_exec_detaches() {
    use crate::linux_abi::{CLONE_FILES, EBADF, F_GETFD, SYS_FCNTL, SYS_SCHED_YIELD};
    for flags in [CLONE_FILES | 17, CLONE_VM | CLONE_THREAD] {
        let (mut guest, buf, a, b) = unix_stream_pair(0);
        let _ = guest.syscall(SYS_CLONE, [flags, 0, 0, 0, 0, 0]);
        let switch = guest.syscall(SYS_SCHED_YIELD, [0; 6]);
        assert!(matches!(switch, SentryEffect::SwitchThread { to_tid: 1001, .. }));
        let _ = guest.syscall(SYS_CLOSE, [a, 0, 0, 0, 0, 0]);
        assert_eq!(guest.ret_i64(), 0);
        let shared = flags & CLONE_FILES != 0;
        if shared {
            write_str(&mut guest, buf, "/bin/app");
            let _ = guest.syscall(SYS_EXECVE, [buf, 0, 0, 0, 0, 0]);
            assert_eq!(guest.regs.pc, 0x40_1000);
            let _ = guest.syscall(SYS_CLOSE, [b, 0, 0, 0, 0, 0]);
            assert_eq!(guest.ret_i64(), 0);
        }
        let exit = guest.syscall(SYS_EXIT, [0; 6]);
        assert!(matches!(exit, SentryEffect::SwitchThread { to_tid: 1000, .. }));
        let _ = guest.syscall(SYS_FCNTL, [a, u64::from(F_GETFD), 0, 0, 0, 0]);
        assert_eq!(guest.ret_i64(), if shared { -i64::from(EBADF) } else { 0 });
        let _ = guest.syscall(SYS_FCNTL, [b, u64::from(F_GETFD), 0, 0, 0, 0]);
        assert_eq!(guest.ret_i64(), 0);
    }
}

#[test]
fn unix_messages_scatter_gather_and_peek_without_consuming() {
    use crate::linux_abi::{EOPNOTSUPP, SOCK_NONBLOCK, SYS_RECVMSG, SYS_SENDMSG};
    const MSG_PEEK: u64 = 2;
    let (mut guest, buf, a, b) = unix_stream_pair(SOCK_NONBLOCK);
    let hdr = buf + 64;
    let iov = buf + 128;
    let space = guest.sentry.active_address_space_mut().expect("space");
    space.write_u64(hdr + 16, iov).expect("iov");
    space.write_u64(hdr + 24, 2).expect("iovlen");
    space.write_u64(hdr + 32, buf + 256).expect("control");
    space.write_u64(hdr + 40, 16).expect("controllen");
    space.write_u64(iov, buf + 4).expect("first base");
    space.write_u64(iov + 8, 4).expect("first length");
    space.write_u64(iov + 16, buf).expect("second base");
    space.write_u64(iov + 24, 4).expect("second length");
    for (nr, fd) in [(SYS_SENDMSG, a), (SYS_RECVMSG, b)] {
        let _ = guest.syscall(nr, [fd, hdr, 0, 0, 0, 0]);
        assert_eq!(guest.ret_i64(), -i64::from(EOPNOTSUPP));
    }
    guest.sentry.active_address_space_mut().expect("space").write_u64(hdr + 40, 0).expect("no control");
    let _ = guest.syscall(SYS_SENDMSG, [a, hdr, 0, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 8);
    guest.sentry.active_address_space_mut().expect("space").write_u32(buf + 16, 32).expect("addrlen");
    let _ = guest.syscall(SYS_RECVFROM, [b, buf + 24, 8, MSG_PEEK, buf + 256, buf + 16]);
    assert_eq!(guest.ret_i64(), 8);
    let space = guest.sentry.active_address_space_mut().expect("space");
    assert_eq!(space.read_u32(buf + 16).expect("unnamed"), 0);
    assert_eq!(u64::from(space.read_u32(buf + 24).expect("first")), b);
    assert_eq!(u64::from(space.read_u32(buf + 28).expect("second")), a);
    space.write_u64(iov, buf + 32).expect("first output");
    space.write_u64(iov + 16, buf + 48).expect("second output");
    let _ = guest.syscall(SYS_RECVMSG, [b, hdr, 0, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 8);
    let space = guest.sentry.active_address_space().expect("space");
    assert_eq!(u64::from(space.read_u32(buf + 32).expect("first")), b);
    assert_eq!(u64::from(space.read_u32(buf + 48).expect("second")), a);
    let _ = guest.syscall(SYS_READ, [b, buf, 1, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), -i64::from(EAGAIN));
}

#[test]
fn poll_waits_yield_to_writer_and_rescan_before_timeout() {
    use crate::linux_abi::{LinuxPollfd, POLLIN, SYS_PPOLL, SYS_SCHED_YIELD};
    for syscall in [SYS_PPOLL, SYS_EPOLL_PWAIT] {
        for timed in [false, true] {
            let (mut guest, buf, a, b) = unix_stream_pair(0);
            let out = buf + 32;
            let args = if syscall == SYS_PPOLL {
                let poll = LinuxPollfd { fd: i32::try_from(b).expect("fd"), events: POLLIN, revents: 0 };
                let timeout = LinuxTimespec { tv_sec: 1, tv_nsec: 0 };
                let space = guest.sentry.active_address_space_mut().expect("space");
                space.write_bytes(out, &poll.to_le_bytes(), true).expect("pollfd");
                space.write_bytes(buf + 8, &timeout.to_le_bytes(), true).expect("timeout");
                [out, 1, if timed { buf + 8 } else { 0 }, 0, 0, 0]
            } else {
                let _ = guest.syscall(SYS_EPOLL_CREATE1, [0; 6]);
                let ep = u64::try_from(guest.ret_i64()).expect("epoll");
                let event = LinuxEpollEvent { events: EPOLLIN, _pad: 0, data: 77 };
                let space = guest.sentry.active_address_space_mut().expect("space");
                space.write_bytes(buf + 8, &event.to_le_bytes(), true).expect("event");
                let _ = guest.syscall(SYS_EPOLL_CTL, [ep, u64::from(EPOLL_CTL_ADD), b, buf + 8, 0, 0]);
                assert_eq!(guest.ret_i64(), 0);
                [ep, out, 1, if timed { 1000 } else { u64::MAX }, 0, 0]
            };
            let _ = guest.syscall(SYS_CLONE, [17, 0, 0, 0, 0, 0]);
            assert_eq!(guest.ret_i64(), 1001);
            let start = guest.sentry.virtual_ns();
            let wait = guest.syscall(syscall, args);
            assert!(matches!(wait, SentryEffect::SwitchThread { from_tid: 1000, to_tid: 1001, .. }));
            let _ = guest.syscall(SYS_WRITE, [a, buf, 1, 0, 0, 0]);
            assert_eq!(guest.ret_i64(), 1);
            let wake = guest.syscall(SYS_SCHED_YIELD, [0; 6]);
            assert!(matches!(wake, SentryEffect::SwitchThread { from_tid: 1001, to_tid: 1000, .. }));
            assert_eq!(guest.ret_i64(), 1);
            assert!(guest.sentry.virtual_ns() - start < 1_000_000_000);
            let space = guest.sentry.active_address_space().expect("parent");
            if syscall == SYS_PPOLL {
                let mut raw = [0u8; 8];
                space.read_bytes(out, &mut raw).expect("pollfd");
                assert_eq!(LinuxPollfd::from_le_bytes(&raw).revents, POLLIN);
            } else {
                assert_eq!(space.read_u32(out).expect("events"), EPOLLIN);
                assert_eq!(space.read_u64(out + 8).expect("data"), 77);
            }
        }
    }
}

#[test]
fn idle_poll_waits_expire_at_their_virtual_deadlines() {
    use crate::linux_abi::SYS_PPOLL;
    let (mut guest, buf, _, _) = unix_stream_pair(0);
    let timeout = LinuxTimespec { tv_sec: 0, tv_nsec: 2_345_678 };
    let space = guest.sentry.active_address_space_mut().expect("space");
    space.write_bytes(buf + 8, &timeout.to_le_bytes(), true).expect("timeout");
    let start = guest.sentry.virtual_ns();
    let poll = guest.syscall(SYS_PPOLL, [0, 0, buf + 8, 0, 0, 0]);
    assert!(matches!(poll, SentryEffect::Resume { tid: 1000, .. }));
    assert_eq!(guest.ret_i64(), 0);
    assert_eq!(guest.sentry.virtual_ns() - start, 2_345_678);

    let _ = guest.syscall(SYS_EPOLL_CREATE1, [0; 6]);
    let ep = u64::try_from(guest.ret_i64()).expect("epoll");
    let start = guest.sentry.virtual_ns();
    let wait = guest.syscall(SYS_EPOLL_PWAIT, [ep, buf + 32, 1, 7, 0, 0]);
    assert!(matches!(wait, SentryEffect::Resume { tid: 1000, .. }));
    assert_eq!(guest.ret_i64(), 0);
    assert_eq!(guest.sentry.virtual_ns() - start, 7_000_000);
}

#[test]
fn poll_masks_unblock_pending_signal_and_sigreturn_restores_original_mask() {
    use crate::linux_abi::{EINTR, SIG_BLOCK, SIGKILL, SIGSTOP, SYS_EPOLL_PWAIT2, SYS_PPOLL, SYS_RT_SIGPROCMASK};
    let (mut guest, buf, _, _) = unix_stream_pair(0);
    let act = LinuxSigAction { sa_handler: 0x40_1200, sa_flags: 0, sa_restorer: 0x40_1300, sa_mask: 0 };
    let original = (1u64 << 9) | (1u64 << 11);
    let temporary = buf + 48;
    let space = guest.sentry.active_address_space_mut().expect("space");
    space.write_bytes(buf + 8, &act.to_le_bytes(), true).expect("action");
    space.write_u64(buf + 40, original).expect("original mask");
    space.write_u64(temporary, (1u64 << (SIGKILL - 1)) | (1u64 << (SIGSTOP - 1))).expect("temporary mask");
    let _ = guest.syscall(SYS_RT_SIGACTION, [10, buf + 8, 0, 8, 0, 0]);
    let _ = guest.syscall(SYS_RT_SIGPROCMASK, [u64::from(SIG_BLOCK), buf + 40, 0, 8, 0, 0]);
    let _ = guest.syscall(SYS_EPOLL_CREATE1, [0; 6]);
    let ep = u64::try_from(guest.ret_i64()).expect("epoll");
    for (nr, args) in [
        (SYS_PPOLL, [0, 0, 0, temporary, 8, 0]),
        (SYS_EPOLL_PWAIT, [ep, buf + 64, 1, u64::MAX, temporary, 8]),
        (SYS_EPOLL_PWAIT2, [ep, buf + 64, 1, 0, temporary, 8]),
    ] {
        let _ = guest.syscall(SYS_TGKILL, [1000, 1000, 10, 0, 0, 0]);
        assert_eq!(guest.ret_i64(), 0);
        let _ = guest.syscall(nr, args);
        assert_eq!(guest.regs.pc, act.sa_handler);
        assert_eq!(guest.regs.x[0], 10);
        let _ = guest.syscall(SYS_RT_SIGPROCMASK, [0, 0, buf + 56, 8, 0, 0]);
        assert_eq!(guest.sentry.active_address_space().expect("space").read_u64(buf + 56).expect("handler mask"), 1 << 9);
        let _ = guest.syscall(SYS_RT_SIGRETURN, [0; 6]);
        assert_eq!(guest.ret_i64(), -i64::from(EINTR));
        let _ = guest.syscall(SYS_RT_SIGPROCMASK, [0, 0, buf + 56, 8, 0, 0]);
        assert_eq!(guest.sentry.active_address_space().expect("space").read_u64(buf + 56).expect("saved mask"), original);
    }
}

#[test]
fn peer_signal_runs_before_resume_and_interrupts_blocking_socket_read() {
    use crate::linux_abi::{EINTR, SYS_SCHED_YIELD};
    let (mut guest, buf, a, _) = unix_stream_pair(0);
    let act = LinuxSigAction { sa_handler: 0x40_1200, sa_flags: 0, sa_restorer: 0x40_1300, sa_mask: 0 };
    let space = guest.sentry.active_address_space_mut().expect("space");
    space.write_bytes(buf + 8, &act.to_le_bytes(), true).expect("action");
    let _ = guest.syscall(SYS_RT_SIGACTION, [10, buf + 8, 0, 8, 0, 0]);
    let _ = guest.syscall(SYS_CLONE, [CLONE_THREAD | CLONE_VM, buf + 4096, 0, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 1001);
    for (nr, args, expected) in [
        (SYS_SCHED_YIELD, [0; 6], 0),
        (SYS_READ, [a, buf, 1, 0, 0, 0], -i64::from(EINTR)),
    ] {
        let saved_pc = guest.regs.pc;
        let wait = guest.syscall(nr, args);
        assert!(matches!(wait, SentryEffect::SwitchThread { to_tid: 1001, .. }));
        let _ = guest.syscall(SYS_TGKILL, [1000, 1000, 10, 0, 0, 0]);
        assert_eq!(guest.ret_i64(), 0);
        let wake = guest.syscall(SYS_SCHED_YIELD, [0; 6]);
        assert!(matches!(wake, SentryEffect::SwitchThread { to_tid: 1000, .. }));
        assert_eq!(guest.regs.pc, act.sa_handler);
        assert_eq!(guest.regs.x[0], 10);
        let _ = guest.syscall(SYS_RT_SIGRETURN, [0; 6]);
        assert_eq!(guest.regs.pc, saved_pc);
        assert_eq!(guest.ret_i64(), expected);
    }
}

#[test]
fn peer_signal_interrupts_parked_ppoll_and_sigreturn_restores_eintr() {
    use crate::linux_abi::{EINTR, SYS_PPOLL, SYS_SCHED_YIELD};
    let (mut guest, buf, _, _) = unix_stream_pair(0);
    let act = LinuxSigAction { sa_handler: 0x40_1200, sa_flags: 0, sa_restorer: 0x40_1300, sa_mask: 0 };
    let space = guest.sentry.active_address_space_mut().expect("space");
    space.write_bytes(buf + 8, &act.to_le_bytes(), true).expect("action");
    let _ = guest.syscall(SYS_RT_SIGACTION, [10, buf + 8, 0, 8, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let _ = guest.syscall(SYS_CLONE, [CLONE_THREAD | CLONE_VM, buf + 4096, 0, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 1001);
    let saved_pc = guest.regs.pc;
    let wait = guest.syscall(SYS_PPOLL, [0; 6]);
    assert!(matches!(wait, SentryEffect::SwitchThread { from_tid: 1000, to_tid: 1001, .. }));
    let _ = guest.syscall(SYS_TGKILL, [1000, 1000, 10, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let wake = guest.syscall(SYS_SCHED_YIELD, [0; 6]);
    assert!(matches!(wake, SentryEffect::SwitchThread { from_tid: 1001, to_tid: 1000, .. }));
    assert_eq!(guest.regs.pc, act.sa_handler);
    assert_eq!(guest.regs.x[0], 10);
    let _ = guest.syscall(SYS_RT_SIGRETURN, [0; 6]);
    assert_eq!(guest.regs.pc, saved_pc);
    assert_eq!(guest.ret_i64(), -i64::from(EINTR));
}

#[test]
fn epoll_rotates_continuously_writable_descriptors_with_one_event_slot() {
    use crate::linux_abi::EPOLLOUT;
    let (mut guest, buf, a, b) = unix_stream_pair(0);
    let _ = guest.syscall(SYS_EPOLL_CREATE1, [0; 6]);
    let ep = u64::try_from(guest.ret_i64()).expect("epoll");
    for fd in [a, b] {
        let event = LinuxEpollEvent { events: EPOLLOUT, _pad: 0, data: fd };
        let space = guest.sentry.active_address_space_mut().expect("space");
        space.write_bytes(buf + 8, &event.to_le_bytes(), true).expect("event");
        let _ = guest.syscall(SYS_EPOLL_CTL, [ep, u64::from(EPOLL_CTL_ADD), fd, buf + 8, 0, 0]);
        assert_eq!(guest.ret_i64(), 0);
    }
    for expected in [a, b, a, b] {
        let _ = guest.syscall(SYS_EPOLL_PWAIT, [ep, buf + 32, 1, 0, 0, 0]);
        assert_eq!(guest.ret_i64(), 1);
        let space = guest.sentry.active_address_space().expect("space");
        assert_eq!(space.read_u64(buf + 40).expect("data"), expected);
    }
}

#[test]
fn unix_epoll_edges_follow_transitions_and_descriptor_identity() {
    use crate::linux_abi::{EPOLLET, SYS_DUP, SYS_DUP3};
    let (mut guest, buf, a, b) = unix_stream_pair(0);
    let _ = guest.syscall(SYS_EPOLL_CREATE1, [0; 6]);
    let ep = u64::try_from(guest.ret_i64()).expect("epoll");
    let event = LinuxEpollEvent { events: EPOLLIN | EPOLLET, _pad: 0, data: 77 };
    guest.sentry.active_address_space_mut().expect("space").write_bytes(buf + 8, &event.to_le_bytes(), true).expect("event");
    let add = [ep, u64::from(EPOLL_CTL_ADD), b, buf + 8, 0, 0];
    let wait = [ep, buf + 32, 1, 0, 0, 0];
    let _ = guest.syscall(SYS_EPOLL_CTL, add);
    assert_eq!(guest.ret_i64(), 0);
    for _ in 0..2 {
        let _ = guest.syscall(SYS_WRITE, [a, buf, 1, 0, 0, 0]);
        assert_eq!(guest.ret_i64(), 1);
        let _ = guest.syscall(SYS_EPOLL_PWAIT, wait);
        assert_eq!(guest.ret_i64(), 1);
        let _ = guest.syscall(SYS_EPOLL_PWAIT, wait);
        assert_eq!(guest.ret_i64(), 0);
        let _ = guest.syscall(SYS_READ, [b, buf, 1, 0, 0, 0]);
        assert_eq!(guest.ret_i64(), 1);
        // No intervening wait may be required to observe a drain and refill.
    }
    let _ = guest.syscall(SYS_DUP, [b, 0, 0, 0, 0, 0]);
    let alias = u64::try_from(guest.ret_i64()).expect("alias");
    let _ = guest.syscall(SYS_EVENTFD2, [1, 0, 0, 0, 0, 0]);
    let ready = u64::try_from(guest.ret_i64()).expect("eventfd");
    let _ = guest.syscall(SYS_DUP3, [ready, b, 0, 0, 0, 0]);
    assert_eq!(guest.regs.x[0], b);
    let _ = guest.syscall(SYS_EPOLL_PWAIT, wait);
    assert_eq!(guest.ret_i64(), 0, "replacement cannot inherit interest");
    let replacement = LinuxEpollEvent { data: 88, ..event };
    guest.sentry.active_address_space_mut().expect("space").write_bytes(buf + 8, &replacement.to_le_bytes(), true).expect("event");
    let _ = guest.syscall(SYS_EPOLL_CTL, add);
    assert_eq!(guest.ret_i64(), 0);
    let _ = guest.syscall(SYS_EPOLL_PWAIT, wait);
    assert_eq!(guest.ret_i64(), 1);
    assert_eq!(guest.sentry.active_address_space().expect("space").read_u64(buf + 40).expect("new data"), 88);
    let _ = guest.syscall(SYS_WRITE, [a, buf, 1, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 1);
    let _ = guest.syscall(SYS_EPOLL_PWAIT, wait);
    assert_eq!(guest.ret_i64(), 1);
    assert_eq!(guest.sentry.active_address_space().expect("space").read_u64(buf + 40).expect("old data"), 77);
    let _ = guest.syscall(SYS_CLOSE, [alias, 0, 0, 0, 0, 0]);
    let _ = guest.syscall(SYS_EPOLL_PWAIT, wait);
    assert_eq!(guest.ret_i64(), 0);
}

#[test]
fn unix_shutdown_reports_half_and_full_hangup_while_peer_is_open() {
    use crate::linux_abi::{
        EPOLLHUP, EPOLLRDHUP, LinuxPollfd, POLLHUP, SHUT_RD, SHUT_WR, SYS_PPOLL, SYS_SHUTDOWN,
    };
    let (mut guest, buf, a, b) = unix_stream_pair(0);
    let _ = guest.syscall(SYS_EPOLL_CREATE1, [0; 6]);
    let ep = u64::try_from(guest.ret_i64()).expect("epoll");
    let event = LinuxEpollEvent { events: EPOLLRDHUP, _pad: 0, data: 88 };
    let poll = LinuxPollfd {
        fd: i32::try_from(b).expect("fd"),
        events: i16::try_from(EPOLLRDHUP).expect("POLLRDHUP"),
        revents: 0,
    };
    let space = guest.sentry.active_address_space_mut().expect("space");
    space.write_bytes(buf + 8, &event.to_le_bytes(), true).expect("event");
    space.write_bytes(buf + 24, &poll.to_le_bytes(), true).expect("pollfd");
    let _ = guest.syscall(SYS_EPOLL_CTL, [ep, u64::from(EPOLL_CTL_ADD), b, buf + 8, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    for how in [SHUT_WR, SHUT_RD] {
        let _ = guest.syscall(SYS_SHUTDOWN, [a, u64::from(how), 0, 0, 0, 0]);
        assert_eq!(guest.ret_i64(), 0);
        let _ = guest.syscall(SYS_PPOLL, [buf + 24, 1, 0, 0, 0, 0]);
        assert_eq!(guest.ret_i64(), 1);
        let _ = guest.syscall(SYS_EPOLL_PWAIT, [ep, buf + 32, 1, 0, 0, 0]);
        assert_eq!(guest.ret_i64(), 1);
        let space = guest.sentry.active_address_space().expect("space");
        let mut raw = [0u8; 8];
        space.read_bytes(buf + 24, &mut raw).expect("pollfd");
        let rev = LinuxPollfd::from_le_bytes(&raw).revents;
        let mask = space.read_u32(buf + 32).expect("events");
        assert_ne!(rev & poll.events, 0);
        assert_ne!(mask & EPOLLRDHUP, 0);
        assert_eq!(rev & POLLHUP != 0, how == SHUT_RD);
        assert_eq!(mask & EPOLLHUP != 0, how == SHUT_RD);
    }
}

#[test]
fn pipe_copyout_rolls_back_and_dup3_cloexec_is_descriptor_local() {
    use crate::linux_abi::{EBADF, EFAULT, FD_CLOEXEC, F_GETFD, F_GETFL, O_CLOEXEC, O_NONBLOCK, SYS_DUP3, SYS_FCNTL};
    let (mut guest, buf, target, last) = unix_stream_pair(0);
    let _ = guest.syscall(SYS_PIPE2, [0; 6]);
    assert_eq!(guest.ret_i64(), -i64::from(EFAULT));
    let _ = guest.syscall(SYS_PIPE2, [buf, u64::from(O_NONBLOCK), 0, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let space = guest.sentry.active_address_space().expect("space");
    let reader = u64::from(space.read_u32(buf).expect("reader"));
    let writer = u64::from(space.read_u32(buf + 4).expect("writer"));
    assert_eq!((reader, writer), (last + 1, last + 2));

    let _ = guest.syscall(SYS_DUP3, [reader, target, u64::from(O_CLOEXEC), 0, 0, 0]);
    assert_eq!(guest.regs.x[0], target);
    for (fd, flags) in [(reader, 0), (target, FD_CLOEXEC)] {
        let _ = guest.syscall(SYS_FCNTL, [fd, u64::from(F_GETFD), 0, 0, 0, 0]);
        assert_eq!(guest.regs.x[0], u64::from(flags));
        let _ = guest.syscall(SYS_FCNTL, [fd, u64::from(F_GETFL), 0, 0, 0, 0]);
        assert_eq!(guest.regs.x[0], u64::from(O_RDONLY | O_NONBLOCK));
    }
    write_str(&mut guest, buf, "/bin/app");
    let _ = guest.syscall(SYS_EXECVE, [buf, 0, 0, 0, 0, 0]);
    assert_eq!(guest.regs.pc, 0x40_1000);
    let _ = guest.syscall(SYS_FCNTL, [target, u64::from(F_GETFD), 0, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), -i64::from(EBADF));
    let _ = guest.syscall(SYS_FCNTL, [reader, u64::from(F_GETFL), 0, 0, 0, 0]);
    assert_eq!(guest.regs.x[0], u64::from(O_RDONLY | O_NONBLOCK));
}

#[test]
fn failed_pipe_read_preserves_bytes_and_close_range_can_defer_close() {
    let alloc = heap();
    let elf = with alloc = alloc { build_test_elf64(ET_EXEC, 0x40_1000, 0x40_1000, None) };
    let mut guest = SimGuest::new(LinuxSentry::hermetic(cid(97), "/tmp", alloc));
    let _ = guest.load_root("/bin/app", elf.as_slice(), &["/bin/app"], &[], "/tmp").expect("load");
    let _ = guest.syscall(SYS_BRK, [0; 6]);
    let buf = guest.regs.x[0];
    let _ = guest.syscall(SYS_BRK, [buf + 4096, 0, 0, 0, 0, 0]);
    let _ = guest.syscall(SYS_PIPE2, [buf, 0, 0, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let space = guest.sentry.active_address_space().expect("space");
    let reader = u64::from(space.read_u32(buf).expect("reader"));
    let writer = u64::from(space.read_u32(buf + 4).expect("writer"));
    let _ = guest.syscall(crate::linux_abi::SYS_CLOSE_RANGE, [reader, writer, 4, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let _ = guest.syscall(crate::linux_abi::SYS_FCNTL, [reader, u64::from(crate::linux_abi::F_GETFD), 0, 0, 0, 0]);
    assert_eq!(guest.regs.x[0], u64::from(crate::linux_abi::FD_CLOEXEC));
    let _ = guest.syscall(SYS_WRITE, [writer, buf, 4, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 4);
    let _ = guest.syscall(SYS_READ, [reader, 0, 4, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), -i64::from(crate::linux_abi::EFAULT));
    let _ = guest.syscall(SYS_READ, [reader, buf + 8, 4, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 4);
    assert_eq!(u64::from(guest.sentry.active_address_space().expect("space").read_u32(buf + 8).expect("data")), reader);
}

#[test]
fn sigchld_no_cldwait_wakes_parent_without_wait_status() {
    use crate::linux_abi::{ECHILD, SIG_DFL, SIGCHLD};

    let alloc = heap();
    let elf = with alloc = alloc { build_test_elf64(ET_EXEC, 0x40_1000, 0x40_1000, None) };
    let mut guest = SimGuest::new(LinuxSentry::hermetic(cid(99), "/tmp", alloc));
    let _ = guest.load_root("/bin/app", elf.as_slice(), &["/bin/app"], &[], "/tmp").expect("load");
    let _ = guest.syscall(SYS_BRK, [0; 6]);
    let buf = guest.regs.x[0];
    let _ = guest.syscall(SYS_BRK, [buf + 4096, 0, 0, 0, 0, 0]);
    let act = LinuxSigAction { sa_handler: SIG_DFL, sa_flags: 2, sa_restorer: 0, sa_mask: 0 };
    guest.sentry.active_address_space_mut().expect("parent").write_bytes(buf, &act.to_le_bytes(), true).expect("action");
    let _ = guest.syscall(SYS_RT_SIGACTION, [u64::from(SIGCHLD), buf, 0, 8, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let _ = guest.syscall(SYS_CLONE, [u64::from(SIGCHLD), 0, 0, 0, 0, 0]);
    let child = u64::try_from(guest.ret_i64()).expect("child pid");
    let wait = guest.syscall(SYS_WAIT4, [child, 0, 0, 0, 0, 0]);
    assert!(matches!(wait, SentryEffect::SwitchThread { to_tid: 1001, .. }));
    let exit = guest.syscall(SYS_EXIT_GROUP, [23, 0, 0, 0, 0, 0]);
    assert!(matches!(exit, SentryEffect::SwitchThread { to_tid: 1000, .. }));
    assert_eq!(guest.ret_i64(), -i64::from(ECHILD));
    let _ = guest.syscall(SYS_WAIT4, [child, 0, 0, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), -i64::from(ECHILD));
}

#[test]
fn child_exit_closes_pipe_before_wait_status_retry() {
    let alloc = heap();
    let elf = with alloc = alloc { build_test_elf64(ET_EXEC, 0x40_1000, 0x40_1000, None) };
    let mut guest = SimGuest::new(LinuxSentry::hermetic(cid(98), "/tmp", alloc));
    let _ = guest.load_root("/bin/app", elf.as_slice(), &["/bin/app"], &[], "/tmp").expect("load");
    let _ = guest.syscall(SYS_BRK, [0; 6]);
    let buf = guest.regs.x[0];
    let _ = guest.syscall(SYS_BRK, [buf + 4096, 0, 0, 0, 0, 0]);
    let _ = guest.syscall(SYS_PIPE2, [buf, 0, 0, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let space = guest.sentry.active_address_space().expect("parent");
    let reader = u64::from(space.read_u32(buf).expect("reader"));
    let writer = u64::from(space.read_u32(buf + 4).expect("writer"));
    let _ = guest.syscall(SYS_CLONE, [17, 0, 0, 0, 0, 0]);
    let child = u64::try_from(guest.ret_i64()).expect("child pid");
    let _ = guest.syscall(SYS_CLOSE, [writer, 0, 0, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);

    // Page zero is unmapped. The failed status copy must leave the child waitable.
    let wait = guest.syscall(SYS_WAIT4, [child, 4, 0, 0, 0, 0]);
    assert!(matches!(wait, SentryEffect::SwitchThread { to_tid: 1001, .. }));
    // Only the low byte (23) survives exit and the subsequent wait retry.
    let exit = guest.syscall(SYS_EXIT_GROUP, [0x117, 0, 0, 0, 0, 0]);
    assert!(matches!(exit, SentryEffect::SwitchThread { to_tid: 1000, .. }));
    assert_eq!(guest.ret_i64(), -i64::from(crate::linux_abi::EFAULT));

    // The last writer closed at exit even though the parent has not reaped yet.
    let _ = guest.syscall(SYS_READ, [reader, buf, 1, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let _ = guest.syscall(SYS_WAIT4, [child, buf, 0, 0, 0, 0]);
    assert_eq!(guest.regs.x[0], child);
    assert_eq!(guest.sentry.active_address_space().expect("parent").read_u32(buf).expect("status"), 23 << 8);
    let _ = guest.syscall(SYS_WAIT4, [child, 0, 0, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), -i64::from(crate::linux_abi::ECHILD));
}

#[test]
fn zero_trust_virtual_sockets_emit_typed_net_effects_and_hermetic_refuses() {
    let alloc = heap();
    let elf = with alloc = alloc { build_test_elf64(ET_EXEC, 0x40_1000, 0x40_1000, None) };

    // 1. Hermetic mode refuses socket with -EPERM.
    let mut hermetic = SimGuest::new(LinuxSentry::hermetic(cid(7), "/tmp", alloc));
    let _ = hermetic.load_root("/bin/app", elf.as_slice(), &["/bin/app"], &[], "/tmp").expect("load");
    let _ = hermetic.syscall(SYS_SOCKET, [2, 1, 0, 0, 0, 0]);
    assert_eq!(hermetic.ret_i64(), -i64::from(EPERM));

    // 2. Zero-trust EmitEffects mode emits typed NetOp::Socket / Connect / SendTo / RecvFrom!
    let mut net_guest = SimGuest::new(LinuxSentry::new(LinuxSentryOpts {
        step_key: cid(8),
        machine: MACHINE_V1,
        net_policy: NetPolicy::EmitEffects,
        cwd: "/tmp",
        alloc,
    }));
    let _ = net_guest.load_root("/bin/app", elf.as_slice(), &["/bin/app"], &[], "/tmp").expect("load");
    let _ = net_guest.syscall(SYS_BRK, [0, 0, 0, 0, 0, 0]);
    let buf = net_guest.regs.x[0];
    let _ = net_guest.syscall(SYS_BRK, [buf + 4096, 0, 0, 0, 0, 0]);

    // Neither failed installation nor live local sockets spend proxy IDs.
    use crate::linux_abi::{AF_UNIX, EFAULT, SOCK_STREAM, SYS_SOCKETPAIR};
    let pair = |at| [u64::from(AF_UNIX), u64::from(SOCK_STREAM), 0, at, 0, 0];
    let _ = net_guest.syscall(SYS_SOCKETPAIR, pair(0));
    assert_eq!(net_guest.ret_i64(), -i64::from(EFAULT));
    let _ = net_guest.syscall(SYS_SOCKETPAIR, pair(buf));
    assert_eq!(net_guest.ret_i64(), 0);
    let space = net_guest.sentry.active_address_space().expect("space");
    assert_eq!(space.read_u32(buf).expect("left"), 3);
    assert_eq!(space.read_u32(buf + 4).expect("right"), 4);
    let eff = net_guest.syscall(SYS_SOCKET, [2, 1, 6, 0, 0, 0]);
    assert!(matches!(eff, SentryEffect::Net { tid: 1000, op: NetOp::Socket { sock_id: SocketId(1), domain: 2, sock_type: 1, protocol: 6 } }));
    let _ = net_guest.complete_net(1000, NetReply::Ok);
    let sfd = u64::try_from(net_guest.ret_i64()).expect("sfd");

    // A proxy may create a peer before returning an invalid address.
    let mut listener = SimGuest::new(net_guest.sentry.fork_snapshot());
    let listen = listener.syscall(crate::linux_abi::SYS_LISTEN, [sfd, 1, 0, 0, 0, 0]);
    assert!(matches!(listen, SentryEffect::Net { op: NetOp::Listen { .. }, .. }));
    assert!(matches!(listener.complete_net(1000, NetReply::Ok), SentryEffect::Resume { .. }));
    let accept = listener.syscall(crate::linux_abi::SYS_ACCEPT4, [sfd, 0, 0, 0, 0, 0]);
    assert!(matches!(accept, SentryEffect::Net { op: NetOp::Accept { .. }, .. }));
    let cleanup = listener.complete_net(1000, NetReply::Accepted {
        peer_sock_id: SocketId(2),
        peer_addr: GuardedVec::from_slice_in(&[0; 129], alloc),
    });
    assert!(matches!(cleanup, SentryEffect::Net { op: NetOp::Close { sock_id: SocketId(2) }, .. }));
    assert!(matches!(listener.complete_net(1000, NetReply::Ok), SentryEffect::Resume { .. }));
    assert_eq!(listener.ret_i64(), -i64::from(crate::linux_abi::EIO));

    let fake_addr = [2u8, 0, 0x01, 0xBB, 127, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0];
    // Only the actual address must fit. Proxy IDs are independent of arrival order.
    for peer in [SocketId(10), SocketId(3)] {
        listener.sentry.active_address_space_mut().expect("space")
            .write_u32(buf, 128).expect("capacity");
        let accept = listener.syscall(crate::linux_abi::SYS_ACCEPT4, [sfd, buf + 4080, buf, 0, 0, 0]);
        assert!(matches!(accept, SentryEffect::Net { op: NetOp::Accept { .. }, .. }));
        let effect = listener.complete_net(1000, NetReply::Accepted {
            peer_sock_id: peer,
            peer_addr: GuardedVec::from_slice_in(&fake_addr, alloc),
        });
        assert!(matches!(effect, SentryEffect::Resume { .. }));
        assert!(listener.ret_i64() >= 0);
        assert_eq!(listener.sentry.active_address_space().expect("space").read_u32(buf), Ok(16));
    }
    net_guest.sentry.active_address_space_mut().expect("sp").write_bytes(buf, &fake_addr, true).expect("addr");
    let eff = net_guest.syscall(SYS_CONNECT, [sfd, buf, 16, 0, 0, 0]);
    assert!(matches!(eff, SentryEffect::Net { tid: 1000, op: NetOp::Connect { sock_id: SocketId(1), .. } }));
    let _ = net_guest.complete_net(1000, NetReply::Ok);
    assert_eq!(net_guest.ret_i64(), 0);

    write_str(&mut net_guest, buf + 64, "GET / HTTP/1.1\r\n\r\n");
    let eff = net_guest.syscall(SYS_SENDTO, [sfd, buf + 64, 18, 0, 0, 0]);
    assert!(matches!(eff, SentryEffect::Net { tid: 1000, op: NetOp::SendTo { sock_id: SocketId(1), .. } }));
    let _ = net_guest.complete_net(1000, NetReply::Sent { bytes: 18 });
    assert_eq!(net_guest.ret_i64(), 18);

    let eff = net_guest.syscall(SYS_RECVFROM, [sfd, buf + 128, 64, 0, 0, 0]);
    assert!(matches!(eff, SentryEffect::Net { tid: 1000, op: NetOp::RecvFrom { sock_id: SocketId(1), max_len: 64, .. } }));
    let _ = net_guest.complete_net(
        1000,
        NetReply::Received { data: GuardedVec::from_slice_in(b"HTTP/1.1 200 OK", alloc), src_addr: None },
    );
    assert_eq!(net_guest.ret_i64(), 15);
    let mut resp = [0u8; 15];
    net_guest.sentry.active_address_space().expect("sp").read_bytes(buf + 128, &mut resp).expect("resp");
    assert_eq!(&resp, b"HTTP/1.1 200 OK");

    // Hold the pair open while filling every external slot. Only the final
    // alias close releases a slot, and a rejected request returns it too.
    let _ = net_guest.syscall(crate::linux_abi::SYS_DUP, [sfd, 0, 0, 0, 0, 0]);
    let alias = u64::try_from(net_guest.ret_i64()).expect("alias");
    let socket = [2, 1, 6, 0, 0, 0];
    for _ in 1..crate::linux_vm::MAX_SOCKETS {
        let request = net_guest.syscall(SYS_SOCKET, socket);
        assert!(matches!(request, SentryEffect::Net { op: NetOp::Socket { .. }, .. }));
        let _ = net_guest.complete_net(1000, NetReply::Ok);
        assert!(net_guest.ret_i64() >= 0);
    }
    let first_close = net_guest.syscall(SYS_CLOSE, [sfd, 0, 0, 0, 0, 0]);
    assert!(matches!(first_close, SentryEffect::Resume { .. }));
    let _ = net_guest.syscall(SYS_SOCKET, socket);
    assert_eq!(net_guest.ret_i64(), -i64::from(crate::linux_abi::EMFILE));
    let last_close = net_guest.syscall(SYS_CLOSE, [alias, 0, 0, 0, 0, 0]);
    assert!(matches!(last_close, SentryEffect::Net { tid: 1000, op: NetOp::Close { sock_id: SocketId(1) } }));
    let mut copy = net_guest.sentry.fork_snapshot();
    assert!(matches!(copy.complete_net_op(1000, NetReply::Errno(EPERM)), SentryEffect::Fault { .. }));
    assert!(matches!(net_guest.syscall(SYS_GETPID, [0; 6]), SentryEffect::Fault { .. }));
    assert!(matches!(net_guest.complete_net(1000, NetReply::Ok), SentryEffect::Resume { .. }));
    for reply in [NetReply::Errno(EPERM), NetReply::Ok] {
        let request = net_guest.syscall(SYS_SOCKET, socket);
        assert!(matches!(request, SentryEffect::Net { op: NetOp::Socket { .. }, .. }));
        assert!(matches!(net_guest.complete_net(1000, reply), SentryEffect::Resume { .. }));
    }
    assert_eq!(net_guest.regs.x[0], sfd);

    // Guest teardown must drain every confirmed socket even after removing the task.
    let mut exit = net_guest.syscall(SYS_EXIT_GROUP, [0; 6]);
    let mut failed = net_guest.sentry.fork_snapshot();
    for i in 0..crate::linux_vm::MAX_SOCKETS {
        assert!(matches!(exit, SentryEffect::Net { tid: 1000, op: NetOp::Close { .. } }));
        exit = net_guest.complete_net(1000, NetReply::Ok);
        let reply = if i == 0 { NetReply::Errno(EPERM) } else { NetReply::Ok };
        let next = failed.complete_net_op(1000, reply);
        if i + 1 == crate::linux_vm::MAX_SOCKETS {
            assert!(matches!(next, SentryEffect::Fault { .. }));
        } else {
            assert!(matches!(next, SentryEffect::Net { op: NetOp::Close { .. }, .. }));
        }
    }
    assert!(matches!(exit, SentryEffect::Exited { exit_code: 0, .. }));
}

#[test]
fn cow_snapshot_restore_and_warm_fork_determinism_dst() {
    let config = Config::cases(32).must_reach(&["snapshot-fork-diverged"]);
    check(config, |tape: &Tape| {
        let alloc = heap();
        let step_key = cid(tape.int::<u64>("step_key"));
        let elf = with alloc = alloc { build_test_elf64(ET_EXEC, 0x40_1000, 0x40_1000, None) };

        let mut base_guest = SimGuest::new(LinuxSentry::hermetic(step_key, "/tmp", alloc));
        let _ = base_guest.load_root("/bin/app", elf.as_slice(), &["/bin/app"], &[], "/tmp").expect("load");
        let _ = base_guest.syscall(SYS_BRK, [0, 0, 0, 0, 0, 0]);
        let buf = base_guest.regs.x[0];
        let _ = base_guest.syscall(SYS_BRK, [buf + 4096, 0, 0, 0, 0, 0]);
        let seed_word = tape.int::<u32>("seed_word");
        base_guest.sentry.active_address_space_mut().expect("sp").write_u32(buf, seed_word).expect("seed");

        // O(1) COW snapshot + warm fork!
        let snap = base_guest.sentry.snapshot();
        let mut fork_a = SimGuest::new(base_guest.sentry.fork_snapshot());
        let mut fork_b = SimGuest::new(base_guest.sentry.fork_snapshot());

        // Mutate fork_a guest RAM + VFS; verify fork_b and snapshot stay 100% isolated!
        fork_a.sentry.active_address_space_mut().expect("sp").write_u32(buf, seed_word.wrapping_add(1)).expect("mut a");
        write_str(&mut fork_a, buf + 64, "/tmp/only_a.txt");
        let _ = fork_a.syscall(SYS_OPENAT, [i64_to_u64(i64::from(AT_FDCWD)), buf + 64, u64::from(O_WRONLY | O_CREAT), 0o644, 0, 0]);
        assert!(fork_a.ret_i64() >= 3);

        let b_word = fork_b.sentry.active_address_space().expect("sp").read_u32(buf).expect("read b");
        assert_eq!(b_word, seed_word);
        assert!(fork_b.sentry.vfs().lookup_raw("/tmp/only_a.txt").is_none());
        tape.reached("snapshot-fork-diverged");

        // Restore fork_a from snapshot -> bit-for-bit identical random stream & memory as fork_b!
        fork_a.sentry.restore_from(&snap);
        let _ = fork_a.syscall(SYS_GETRANDOM, [buf + 256, 32, 0, 0, 0, 0]);
        let _ = fork_b.syscall(SYS_GETRANDOM, [buf + 256, 32, 0, 0, 0, 0]);
        let mut ra = [0u8; 32];
        let mut rb = [0u8; 32];
        fork_a.sentry.active_address_space().expect("sp").read_bytes(buf + 256, &mut ra).expect("ra");
        fork_b.sentry.active_address_space().expect("sp").read_bytes(buf + 256, &mut rb).expect("rb");
        assert_eq!(ra, rb);

        // Also test El1Exception trap decoding path end-to-end.
        let mut trap_regs = fork_a.regs;
        trap_regs.x[8] = SYS_GETPID;
        let trap_eff = fork_a.sentry.step(&TrapInput::El1Exception {
            regs: trap_regs,
            esr_el1: 0x15u64 << 26,
            far_el1: 0,
        });
        assert_eq!(trap_eff.regs().expect("regs").x[0], 1000);
        let _ = EAGAIN;
    });
}

#[test]
fn sparse_mremap_preserves_protected_pages_and_rejects_invalid_moves_atomically() {
    use crate::linux_abi::{EINVAL, ENOMEM, MAP_FIXED_NOREPLACE, SYS_MREMAP};

    let (mut guest, _, _, _) = unix_stream_pair(0);
    let base = 1u64 << 36;
    let len = 1u64 << 33;
    let grown = len + LINUX_PAGE_SIZE;
    let offset = len - LINUX_PAGE_SIZE;
    let flags = u64::from(MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE);
    let pages = guest.sentry.active_address_space().expect("space").resident_pages();
    // Keep a guard immediately above the reservation to force a move on growth.
    for (start, size) in [(base, len), (base + len, LINUX_PAGE_SIZE)] {
        let _ = guest.syscall(SYS_MMAP, [start, size, u64::from(PROT_NONE), flags, u64::MAX, 0]);
        assert_eq!(guest.regs.x[0], start);
    }
    let marker = 0x1234_5678u32;
    guest.sentry.active_address_space_mut().expect("space")
        .write_bytes(base + offset, &marker.to_le_bytes(), false).expect("seed protected page");
    for (mode, errno) in [(2, EINVAL), (0, ENOMEM)] {
        let _ = guest.syscall(SYS_MREMAP, [base, len, grown, mode, 0, 0]);
        assert_eq!(guest.ret_i64(), -i64::from(errno));
        let space = guest.sentry.active_address_space().expect("space");
        assert_eq!(space.find_vma(base).expect("reservation").end, base + len);
        assert_eq!(space.find_vma(base + len).expect("guard").start, base + len);
        assert_eq!(space.resident_pages(), pages + 1);
    }
    let _ = guest.syscall(SYS_MREMAP, [base, len, grown, 1, 0, 0]); // MREMAP_MAYMOVE
    let moved = u64::try_from(guest.ret_i64()).expect("relocate");
    let space = guest.sentry.active_address_space().expect("space");
    assert!(space.find_vma(base).is_none());
    assert_eq!(space.find_vma(base + len).expect("guard").start, base + len);
    let vma = space.find_vma(moved).expect("new reservation");
    assert_eq!(vma.prot, PROT_NONE);
    assert_eq!(vma.end, moved + grown);
    let _ = guest.syscall(SYS_MPROTECT, [moved, grown, u64::from(PROT_READ), 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let space = guest.sentry.active_address_space().expect("space");
    assert_eq!(space.read_u32(moved + offset), Ok(marker));
    assert_eq!(space.read_u32(moved + len), Ok(0));
    assert_eq!(space.resident_pages(), pages + 1);
}

#[test]
fn absolute_at_syscalls_ignore_invalid_dirfd_while_relative_refuse() {
    use crate::linux_abi::{AT_REMOVEDIR, EBADF, SYS_MKDIRAT, SYS_NEWFSTATAT, SYS_UNLINKAT};

    let alloc = heap();
    let elf = with alloc = alloc { build_test_elf64(ET_EXEC, 0x40_1000, 0x40_1000, None) };
    let mut guest = SimGuest::new(LinuxSentry::hermetic(cid(101), "/tmp", alloc));
    let _ = guest.load_root("/bin/app", elf.as_slice(), &["/bin/app"], &[], "/tmp").expect("load");
    let _ = guest.syscall(SYS_BRK, [0; 6]);
    let buf = guest.regs.x[0];
    let _ = guest.syscall(SYS_BRK, [buf + 4096, 0, 0, 0, 0, 0]);
    let abs = b"/tmp/absdir\0";
    let rel = b"reldir\0";
    let space = guest.sentry.active_address_space_mut().expect("space");
    space.write_bytes(buf, abs, true).expect("abs");
    space.write_bytes(buf + 64, rel, true).expect("rel");
    let bad_fd = u64::from(99u32);
    let _ = guest.syscall(SYS_MKDIRAT, [bad_fd, buf, 0o755, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let _ = guest.syscall(SYS_NEWFSTATAT, [bad_fd, buf, buf + 128, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let _ = guest.syscall(SYS_UNLINKAT, [bad_fd, buf, u64::from(AT_REMOVEDIR), 0, 0, 0]);
    assert_eq!(guest.ret_i64(), 0);
    let _ = guest.syscall(SYS_MKDIRAT, [bad_fd, buf + 64, 0o755, 0, 0, 0]);
    assert_eq!(guest.ret_i64(), -i64::from(EBADF));
}
