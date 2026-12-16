//! Host side of the lazy bootstrap compiler. All mutations occur under the
//! resolver lock. Published bodies and address-taking thunks never move.
use blaze_bootstrap::cache::FnCodeCache;
use blaze_bootstrap::codegen;
use blaze_bootstrap::error::{BootstrapError, fmt_msg};
use blaze_bootstrap::front::{CompiledStatic, EntryKind, LazyFront};
use blaze_bootstrap::guarded::Text;
use blaze_bootstrap::target::TargetSpec;
use blaze_code::image::ImageError;
use blaze_code::place::{At, Words};
use blaze_code::record::{Space, Symbol, Target};
use blaze_code::tls;
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::{Alloc, HeapArena};
use blaze_tier::record::{RelocKind, place, read};
use core::sync::atomic::{AtomicUsize, Ordering};

type Result<T> = core::result::Result<T, String>;

#[cfg(mblaze)]
unsafe extern "C" {
    fn mb_std_jit_map(len: usize, code: bool) -> *mut u8;
    fn mb_std_jit_unmap(p: *mut u8, len: usize) -> i32;
    fn mb_std_jit_begin();
    fn mb_std_jit_publish(p: *mut u8, len: usize) -> i32;
    fn mb_std_jit_lock();
    fn mb_std_jit_unlock();
    fn mb_std_exit(code: i32);
    fn mb_std_dlsym(name: *const u8) -> *mut u8;
    fn mb_std_jit_key(key: *mut usize, ender: usize) -> i32;
    fn mb_std_jit_delete(key: usize) -> i32;
    #[cfg(target_os = "linux")]
    fn mb_std_jit_root() -> usize;
    #[cfg(target_os = "linux")]
    fn mb_std_jit_page_size() -> usize;
}

#[cfg(not(mblaze))]
unsafe extern "C" {
    fn mmap(addr: *mut u8, len: usize, prot: i32, flags: i32, fd: i32, offset: i64) -> *mut u8;
    fn munmap(p: *mut u8, len: usize) -> i32;
    fn dlsym(handle: *mut u8, name: *const u8) -> *mut u8;
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    fn pthread_jit_write_protect_np(enable: i32);
    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    fn sys_icache_invalidate(start: *mut u8, len: usize);
    #[cfg(target_os = "linux")]
    fn mprotect(p: *mut u8, len: usize, prot: i32) -> i32;
    #[cfg(target_os = "linux")]
    fn getpagesize() -> i32;
    fn pthread_key_create(key: *mut NativeKey, ender: unsafe extern "C" fn(*mut u8)) -> i32;
    fn pthread_key_delete(key: NativeKey) -> i32;
}

#[cfg(all(not(mblaze), target_os = "macos"))]
type NativeKey = usize;
#[cfg(all(not(mblaze), target_os = "linux"))]
type NativeKey = u32;

fn lookup(name: &str) -> usize {
    let mut bytes = name.as_bytes().to_vec();
    bytes.push(0);
    // SAFETY: bytes remains NUL terminated and live throughout dlsym.
    unsafe {
        #[cfg(mblaze)]
        { mb_std_dlsym(bytes.as_ptr()) as usize }
        #[cfg(not(mblaze))]
        {
            let handle = if cfg!(target_os = "macos") { -2isize } else { 0 };
            dlsym(handle as *mut u8, bytes.as_ptr()) as usize
        }
    }
}

// On Apple Silicon one branch span makes every hot patch a single aligned
// instruction. Linux needs fresh pages for each publication batch.
#[cfg(target_os = "macos")]
const CODE_BYTES: usize = 128 << 20;
#[cfg(target_os = "linux")]
const CODE_BYTES: usize = 512 << 20;
const DATA_BYTES: usize = 256 << 20;

struct Slab {
    code: bool,
    base: usize,
    next: usize,
    end: usize,
}

impl Slab {
    fn new(len: usize, code: bool) -> Result<Self> {
        // SAFETY: anonymous private mapping, no existing address replaced.
        let base = unsafe {
            #[cfg(mblaze)]
            { mb_std_jit_map(len, code) as usize }
            #[cfg(not(mblaze))]
            {
                let mac = cfg!(target_os = "macos");
                let flags = if mac { 0x1002 } else { 0x22 };
                let jit = mac && code;
                mmap(core::ptr::null_mut(), len, if jit { 7 } else { 3 },
                    flags | if jit { 0x800 } else { 0 }, -1, 0) as usize
            }
        };
        if base == 0 || base == usize::MAX {
            return Err(format!("JIT mmap failed (code={code}, bytes={len})"));
        }
        Ok(Self { code, base, next: base, end: base + len })
    }

    fn reserve(&mut self, len: usize, align: usize) -> Result<usize> {
        if !align.is_power_of_two() {
            return Err(format!("invalid JIT alignment {align}"));
        }
        let at = (self.next + align - 1) & !(align - 1);
        if at > self.end || len > self.end - at {
            return Err(format!("JIT slab exhausted at {} bytes (need {len})", self.next - self.base));
        }
        self.next = at + len;
        Ok(at)
    }

    fn write(&self, at: usize, bytes: &[u8]) {
        assert!(at >= self.base && at <= self.next && bytes.len() <= self.next - at);
        // SAFETY: the caller exclusively owns the reserved, unpublished range.
        // No fallible operation runs with thread write protection disabled.
        unsafe {
            if !self.code {
                core::ptr::copy_nonoverlapping(bytes.as_ptr(), at as *mut u8, bytes.len());
                return;
            }
            #[cfg(mblaze)]
            mb_std_jit_begin();
            #[cfg(all(not(mblaze), target_os = "macos", target_arch = "aarch64"))]
            pthread_jit_write_protect_np(0);
            core::ptr::copy_nonoverlapping(bytes.as_ptr(), at as *mut u8, bytes.len());
            #[cfg(all(not(mblaze), target_os = "macos", target_arch = "aarch64"))]
            {
                pthread_jit_write_protect_np(1);
                sys_icache_invalidate(at as *mut u8, bytes.len());
            }
            #[cfg(all(mblaze, target_os = "macos"))]
            assert_eq!(mb_std_jit_publish(at as *mut u8, bytes.len()), 0);
        }
    }

    fn store(&self, at: usize, value: usize) {
        assert!(at >= self.base && at + 8 <= self.next && at % 8 == 0);
        // SAFETY: reserved aligned word, only ever updated atomically.
        unsafe { (*(at as *const AtomicUsize)).store(value, Ordering::Release) }
    }

    // Linux: a batch starts on a fresh page. Never remove execute permission
    // from a page another guest thread might be running on.
    fn publish(&mut self, start: usize) -> Result<()> {
        #[cfg(target_os = "linux")]
        if self.next > start {
            // SAFETY: queries only the native page size.
            let page = unsafe {
                #[cfg(mblaze)]
                { mb_std_jit_page_size() }
                #[cfg(not(mblaze))]
                { getpagesize() as usize }
            };
            let end = self.reserve(0, page)?;
            // SAFETY: fresh whole pages of the code mapping, fully initialized.
            let rc = unsafe {
                #[cfg(mblaze)]
                { mb_std_jit_publish(start as *mut u8, end - start) }
                #[cfg(not(mblaze))]
                { mprotect(start as *mut u8, end - start, 5) }
            };
            if rc != 0 {
                return Err(format!("JIT mprotect RX failed at {start:#x}"));
            }
        }
        #[cfg(not(target_os = "linux"))]
        let _ = start;
        Ok(())
    }
}

impl Drop for Slab {
    fn drop(&mut self) {
        // SAFETY: the session owns this entire mapping until guest shutdown.
        unsafe {
            #[cfg(mblaze)]
            let rc = mb_std_jit_unmap(self.base as *mut u8, self.end - self.base);
            #[cfg(not(mblaze))]
            let rc = munmap(self.base as *mut u8, self.end - self.base);
            assert_eq!(rc, 0);
        }
    }
}

#[cfg(target_arch = "aarch64")]
fn words(insns: &[u32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(insns.len() * 4);
    for word in insns {
        out.extend_from_slice(&word.to_le_bytes());
    }
    out
}

#[cfg(target_arch = "aarch64")]
fn branch(from: usize, to: usize) -> u32 {
    let delta = to as i64 - from as i64;
    assert!(delta % 4 == 0 && delta >= -(1 << 27) && delta < 1 << 27);
    0x14000000 | (((delta >> 2) as u32) & 0x03ffffff)
}

#[cfg(target_arch = "aarch64")]
fn dispatch(ctx: usize, resolver: usize) -> Vec<u8> {
    // [sp, +80) x0..x9 (including indirect result x8), +80 fp/lr,
    // [+96, +224) q0..q7. Pair immediates are in register-sized units.
    let mut out = words(&[
        0xd10383ff, // sub sp, sp, #224
        0xa90007e0, 0xa9010fe2, 0xa90217e4, 0xa9031fe6, 0xa90427e8, 0xa9057bfd,
        0xad0307e0, 0xad040fe2, 0xad0517e4, 0xad061fe6,
        0x58000260, // 11: ldr x0, [pc + (30-11)*4]
        0x2a1003e1, // mov w1, w16
        0x58000271, // 13: ldr x17, [pc + (32-13)*4]
        0xd63f0220, // blr x17
        0xaa0003f0, // mov x16, x0
        0xad4307e0, 0xad440fe2, 0xad4517e4, 0xad461fe6,
        0xa94007e0, 0xa9410fe2, 0xa94217e4, 0xa9431fe6, 0xa94427e8, 0xa9457bfd,
        0x910383ff, 0xd61f0200, // add sp, sp, #224; br x16
        0xd503201f, 0xd503201f,
    ]);
    out.extend_from_slice(&ctx.to_le_bytes());
    out.extend_from_slice(&resolver.to_le_bytes());
    out
}

#[cfg(target_arch = "aarch64")]
fn stub(at: usize, slot: usize, common: usize, id: u32) -> Result<Vec<u8>> {
    let page = blaze_code::a64::adrp(0x90000011, at as u64, slot as u64, Symbol([0; 32]))
        .map_err(|err| format!("stub GOT: {err}"))?;
    Ok(words(&[
        page, 0x91000231 | (((slot & 4095) as u32) << 10), // adrp/add x17
        0xc8dffe31, 0xd61f0220, // ldar x17,[x17]; br x17
        0x52800010 | ((id & 0xffff) << 5), 0x72a00010 | ((id >> 16) << 5),
        branch(at + 24, common), 0xd503201f,
    ]))
}

#[cfg(target_arch = "x86_64")]
fn dispatch(ctx: usize, resolver: usize) -> Vec<u8> {
    // SysV: seven pushes align rsp before call, including variadic AL.
    let mut out = vec![0x50,0x57,0x56,0x52,0x51,0x41,0x50,0x41,0x51,
        0x48,0x81,0xec,128,0,0,0];
    for i in 0..8u8 {
        out.extend_from_slice(&[0xf3,0x0f,0x7f,0x44 | (i << 3),0x24,i * 16]);
    }
    out.extend_from_slice(&[0x44,0x89,0xde,0x48,0xbf]); // esi=r11d, rdi=ctx
    out.extend_from_slice(&ctx.to_le_bytes());
    out.extend_from_slice(&[0x48,0xb8]);
    out.extend_from_slice(&resolver.to_le_bytes());
    out.extend_from_slice(&[0xff,0xd0,0x49,0x89,0xc3]); // call rax; r11=rax
    for i in 0..8u8 {
        out.extend_from_slice(&[0xf3,0x0f,0x6f,0x44 | (i << 3),0x24,i * 16]);
    }
    out.extend_from_slice(&[0x48,0x81,0xc4,128,0,0,0,
        0x41,0x59,0x41,0x58,0x59,0x5a,0x5e,0x5f,0x58,0x41,0xff,0xe3]);
    out
}

#[cfg(target_arch = "x86_64")]
fn stub(at: usize, slot: usize, common: usize, id: u32) -> Result<Vec<u8>> {
    let disp = i32::try_from(slot as i64 - (at + 6) as i64)
        .map_err(|_| "JIT GOT beyond RIP-relative range".to_owned())?;
    let mut out = vec![0x90; 32];
    out[..2].copy_from_slice(&[0xff,0x25]); // jmp [rip+disp32]
    out[2..6].copy_from_slice(&disp.to_le_bytes());
    out[16..18].copy_from_slice(&[0x41,0xbb]); // mov r11d,id
    out[18..22].copy_from_slice(&id.to_le_bytes());
    out[22] = 0xe9;
    out[23..27].copy_from_slice(&((common as i64 - (at + 27) as i64) as i32).to_le_bytes());
    Ok(out)
}

fn veneer(target: usize) -> Vec<u8> {
    #[cfg(target_arch = "aarch64")]
    let mut out = words(&[0x58000050, 0xd61f0200]);
    #[cfg(target_arch = "x86_64")]
    let mut out = vec![0xff,0x25,2,0,0,0,0x90,0x90];
    out.extend_from_slice(&target.to_le_bytes());
    out
}

#[derive(Clone, Copy, Default, Debug)]
pub(super) struct Stats {
    pub(super) compiled_fns: usize,
    pub(super) stub_allocs: usize,
    pub(super) resolutions: usize,
    pub(super) cache_hits: usize,
    pub(super) cache_misses: usize,
    external_syms: usize,
}

#[cfg(all(test, not(mblaze)))]
static LAST: std::sync::Mutex<Option<Stats>> = std::sync::Mutex::new(None);

#[cfg(all(test, not(mblaze)))]
pub(super) fn last_stats() -> Stats {
    LAST.lock().unwrap().unwrap()
}

#[derive(Clone, Copy)]
struct Binding {
    value: usize,
    word: usize,
    call: usize,
}

struct Imports<'a> {
    bindings: Map<Target, Binding, FixedState, Alloc<'a>>,
    // Tier requests one value per non-local direct relocation in record
    // order, followed by relro words. A target can be both called and taken
    // by address, so never substitute a veneer for every use of a symbol.
    branches: Vec<(usize, Target, usize)>,
    ordinal: usize,
}

impl Words for Imports<'_> {
    fn word(&mut self, target: Target, call: bool) -> core::result::Result<u64, ImageError> {
        let b = self.bindings.get(&target).ok_or(ImageError::Unbound { target })?;
        Ok(if call { b.call } else { b.word } as u64)
    }

    fn value(&mut self, target: Target) -> core::result::Result<u64, ImageError> {
        let b = self.bindings.get(&target).ok_or(ImageError::Unbound { target })?;
        let current = self.ordinal;
        self.ordinal += 1;
        if let Some(&(index, expected, addr)) = self.branches.last() {
            if current == index {
                if target != expected { return Err(ImageError::Unbound { target }); }
                self.branches.pop();
                return Ok(addr as u64);
            }
        }
        Ok(b.value as u64)
    }
}

struct Function {
    symbol: Symbol,
    stub: usize,
    slot: usize,
    body: usize,
}

struct JitSession<'s, 'a> {
    entry: EntryKind,
    front: &'s mut dyn LazyFront<'a>,
    cache: Option<&'s dyn FnCodeCache>,
    code: Slab,
    data: Slab,
    common: usize,
    functions: Vec<Function>,
    imports: Imports<'a>,
    stats: Stats,
    tls: Option<Tls>,
}

impl JitSession<'_, '_> {
    fn bind(&mut self, target: Target, value: usize, lazy: Option<usize>) -> Result<()> {
        let word = self.data.reserve(8, 8)?;
        self.data.store(word, value);
        let binding = Binding { value, word, call: lazy.unwrap_or(word) };
        if self.imports.bindings.insert(target, binding).is_some() {
            return Err(format!("duplicate JIT definition {target:?}"));
        }
        Ok(())
    }

    fn address(&mut self, target: Target, name: Option<&str>) -> Result<usize> {
        if let Some(binding) = self.imports.bindings.get(&target) {
            return Ok(binding.value);
        }
        let symbol = target.symbol;
        match target.space {
            Space::Func => {
                let id = u32::try_from(self.functions.len()).map_err(|_| "JIT id overflow".to_owned())?;
                #[cfg(all(target_arch = "aarch64", target_os = "linux"))]
                if self.code.next - self.common >= (120 << 20) {
                    let near = self.code.reserve(16, 16)?;
                    // Preserve w16 (id) across the jump to the shared dispatcher.
                    self.code.write(near, &words(&[0x58000051, 0xd61f0220]));
                    self.code.write(near + 8, &self.common.to_le_bytes());
                    self.common = near;
                }
                let at = self.code.reserve(32, 16)?;
                let slot = self.data.reserve(8, 8)?;
                self.data.store(slot, at + 16);
                self.code.write(at, &stub(at, slot, self.common, id)?);
                self.functions.push(Function { symbol, stub: at, slot, body: 0 });
                self.bind(target, at, Some(slot))?;
                self.stats.stub_allocs += 1;
                Ok(at)
            }
            Space::Outside | Space::WeakOutside => {
                let name = name.ok_or_else(|| format!("missing external name for {symbol}"))?;
                if name.as_bytes().contains(&0) || Symbol::of_name(name) != symbol {
                    return Err(format!("invalid external symbol {name:?}"));
                }
                let mut addr = lookup(name);
                if addr == 0 && cfg!(target_os = "macos") {
                    if let Some(bare) = name.strip_prefix('_') {
                        addr = lookup(bare);
                    }
                }
                if addr == 0 && target.space == Space::Outside {
                    return Err(format!("dlsym could not resolve {name}"));
                }
                self.bind(target, addr, None)?;
                self.stats.external_syms += 1;
                Ok(addr)
            }
            Space::Static | Space::Vtable | Space::Tls => Err(format!("missing JIT data {target:?}")),
        }
    }

    fn install(&mut self, symbol: Symbol, bytes: &[u8]) -> Result<usize> {
        let view = read(bytes).map_err(|err| format!("JIT record {symbol}: {err:?}"))?;
        if view.code().is_empty() || view.is_x86_64() != cfg!(target_arch = "x86_64") {
            return Err(format!("empty or wrong-architecture JIT body {symbol}"));
        }
        let code = self.code.reserve(view.code().len(), 1usize << view.code_align())?;
        let relro = self.data.reserve(view.relro().len(), 1usize << view.relro_align())?;
        for i in 0..view.targets() {
            let target = view.target(i);
            self.address(target, view.name(target.symbol))?;
        }
        // Only out-of-range branches need extension. All other
        // relocation arithmetic and instruction validation belongs to tier.
        self.imports.ordinal = 0;
        let mut ordinal = 0;
        for i in 0..view.relocs() {
            let r = view.reloc(i);
            if r.target as usize >= view.targets() { continue; }
            let direct = match r.kind {
                RelocKind::Branch26 => true,
                RelocKind::Pc32 => r.at > 0 && matches!(view.code()[r.at as usize - 1], 0xe8 | 0xe9),
                RelocKind::GotPage21 | RelocKind::GotPageOff12 | RelocKind::GotPc32 => continue,
                RelocKind::Page21 | RelocKind::PageOff12 { .. } | RelocKind::Abs64 => false,
            };
            let target = view.target(r.target as usize);
            if direct {
                let addr = self.imports.bindings[&target].value;
                if addr == 0 { return Err(format!("call to missing weak symbol {}", target.symbol)); }
                let delta = addr as i128 + i128::from(r.addend) - (code + r.at as usize) as i128;
                let limit = if r.kind == RelocKind::Branch26 { 1i128 << 27 } else { 1i128 << 31 };
                if delta < -limit || delta >= limit {
                    let near = self.code.reserve(16, 16)?;
                    self.code.write(near, &veneer(addr));
                    self.imports.branches.push((ordinal, target, near));
                }
            }
            ordinal += 1;
        }
        self.imports.branches.reverse();
        let mut text = vec![0u8; view.code().len()];
        let mut data = vec![0u8; view.relro().len()];
        place(&view, symbol, At { code: code as u64, relro: relro as u64 },
            &mut self.imports, &mut text, &mut data).map_err(|err| format!("{err}"))?;
        if !self.imports.branches.is_empty() {
            return Err(format!("unapplied branch veneer in {symbol}"));
        }
        self.data.write(relro, &data);
        self.code.write(code, &text);
        Ok(code)
    }

    fn materialize(&mut self, rows: &[CompiledStatic<'_>]) -> Result<()> {
        let mut addresses = Vec::with_capacity(rows.len());
        // Assign every address first, including cyclic static initializers.
        for row in rows {
            let at = self.data.reserve(row.bytes.len().max(1), row.align as usize)?;
            addresses.push(at);
            let value = if row.space == Space::Tls {
                self.ensure_tls()?;
                let t = self.tls.as_mut().expect("descriptor allocated");
                if t.count >= tls::CAP as usize { return Err("JIT TLS table full".to_owned()); }
                let index = t.count;
                t.count += 1;
                let len = row.bytes.len() as u64;
                self.data.write(t.desc + tls::DESC_BYTES + index * tls::ROW_BYTES,
                    &tls::var_row(len, u64::from(row.align), at as u64, len));
                index
            } else { at };
            self.bind(Target { space: row.space, symbol: row.symbol }, value, None)?;
        }
        for i in 0..rows.len() {
            let row = &rows[i];
            let at = addresses[i];
            self.data.write(at, row.bytes.as_slice());
            for word in row.words.iter() {
                let base = if let Some(target) = word.target {
                    if target.space == Space::Tls {
                        return Err(format!("static {} holds a thread-local address", row.symbol));
                    }
                    let name = row.outside.iter().find(|pair| pair.0 == target.symbol).map(|pair| pair.1);
                    self.address(target, name)?
                } else { at };
                let off = word.at as usize;
                if off + 8 > row.bytes.len() {
                    return Err(format!("bad relocation at {off} in {}", row.symbol));
                }
                self.data.write(at + off, &(base as u64).wrapping_add_signed(word.addend).to_le_bytes());
            }
        }
        if let Some(t) = &self.tls {
            self.data.store(t.desc + tls::DESC_COUNT as usize, t.count);
        }
        Ok(())
    }

    fn resolve(&mut self, id: usize) -> Result<usize> {
        self.stats.resolutions += 1;
        let f = self.functions.get(id).ok_or_else(|| format!("unknown JIT function {id}"))?;
        if f.body != 0 { return Ok(f.body); }
        let symbol = f.symbol;
        let start = self.code.next;
        let body = self.front.lower_one(symbol).map_err(|err| format!("{err}"))?;
        if body.function.symbol != symbol {
            return Err(format!("wrong instance lowered for {symbol}"));
        }
        if id == 0 {
            use blaze_lir::Ty;
            use blaze_lir::func::{ParamKind, SigId};
            let view = body.function.func.view();
            let sig = view.sig(SigId(view.head.sig));
            let valid = match self.entry {
                EntryKind::CMain => sig.params.len() == 2 && sig.rets.len() == 1
                    && sig.params[0].ty == Ty::I32.0 && sig.params[1].ty == Ty::PTR.0
                    && sig.rets[0].ty == Ty::I32.0,
                EntryKind::RustMain => sig.params.is_empty() && sig.rets.is_empty(),
            };
            if !valid || sig.bits != 0 || sig.params.iter().chain(sig.rets).any(|p| p.kind != ParamKind::Value as u8) {
                return Err("run requires fn main() or C main(i32, argv) -> i32".to_owned());
            }
        }
        self.materialize(&body.statics)?;
        let scratch = HeapArena::new();
        let bytes = codegen::emit_one_record(&body, TargetSpec::host_default(), self.cache, scratch.alloc())
            .map_err(|err| format!("{err}"))?;
        let addr = self.install(symbol, bytes.as_slice())?;
        self.code.publish(start)?;
        let f = &mut self.functions[id];
        f.body = addr;
        self.data.store(f.slot, addr);
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let jump = branch(f.stub, addr);
            // SAFETY: one naturally aligned instruction. A racing core may
            // execute either the old slot load or the new direct branch.
            unsafe {
                #[cfg(mblaze)]
                mb_std_jit_begin();
                #[cfg(not(mblaze))]
                pthread_jit_write_protect_np(0);
                (*(f.stub as *const core::sync::atomic::AtomicU32)).store(jump, Ordering::Release);
                #[cfg(mblaze)]
                assert_eq!(mb_std_jit_publish(f.stub as *mut u8, 4), 0);
                #[cfg(not(mblaze))]
                {
                    pthread_jit_write_protect_np(1);
                    sys_icache_invalidate(f.stub as *mut u8, 4);
                }
            }
        }
        self.stats.compiled_fns += 1;
        if let Some(cache) = self.cache {
            let stats = cache.stats();
            self.stats.cache_hits = stats.hits;
            self.stats.cache_misses = stats.misses;
        }
        Ok(addr)
    }
}

struct Tls {
    key: usize,
    desc: usize,
    count: usize,
}

impl Drop for Tls {
    fn drop(&mut self) {
        // SAFETY: key created once below, never shared with another session.
        unsafe {
            #[cfg(mblaze)]
            let rc = mb_std_jit_delete(self.key);
            #[cfg(not(mblaze))]
            let rc = pthread_key_delete(self.key as NativeKey);
            assert_eq!(rc, 0);
        }
    }
}

#[cfg(all(target_os = "linux", not(mblaze)))]
fn hosted_root() -> Result<u64> {
    // Self-hosted ELF binaries reserve the second of two trailing PT_TLS
    // words for an embedded runtime. Never use the host's own root.
    unsafe extern "C" { fn getauxval(tag: usize) -> usize; }
    // SAFETY: AT_PHDR, AT_PHENT, AT_PHNUM delimit the kernel's immutable
    // program headers for this ELF64 executable.
    unsafe {
        let base = getauxval(3) as *const u64;
        if !base.is_null() && getauxval(4) == 56 && !cfg!(blaze_stage0_rustc) {
            for i in 0..getauxval(5) {
                let ph = base.add(i * 7);
                if *ph as u32 != 7 { continue; }
                let size = *ph.add(5);
                let align = *ph.add(6);
                if size < tls::ELF_TLS_ROOT_MEMSZ || size % 8 != 0 || !align.is_power_of_two() {
                    break;
                }
                #[cfg(target_arch = "aarch64")]
                if let Some(offset) = tls::aarch64_hosted_root_offset_from_pt_tls(size, align) {
                    return Ok(offset);
                }
                #[cfg(target_arch = "x86_64")]
                if let Some(total) = size.checked_next_multiple_of(align.max(16)) {
                    return Ok((size - 8).wrapping_sub(total));
                }
            }
        }
    }
    Err("host lacks Blaze's reserved ELF TLS slot".to_owned())
}

impl JitSession<'_, '_> {
    fn ensure_tls(&mut self) -> Result<()> {
        if self.tls.is_some() { return Ok(()); }
        let desc = self.data.reserve(tls::DESC_BYTES + tls::ROW_BYTES * tls::CAP as usize, 16)?;
        self.bind(Target { space: Space::Static, symbol: codegen::tls_descriptor() }, desc, None)?;
        let arena = HeapArena::new();
        let (getter, ender) = codegen::tls_records(TargetSpec::host_default(), arena.alloc())
            .map_err(|err| format!("{err}"))?;
        let destructor = self.install(codegen::tls_ender(), &ender)?;
        let get = self.install(codegen::tls_getter(), &getter)?;
        self.bind(Target { space: Space::Func, symbol: codegen::tls_getter() }, get, None)?;
        #[cfg(all(target_os = "linux", not(mblaze)))]
        let root = hosted_root()? | tls::ROOT_OWN;
        #[cfg(all(target_os = "linux", mblaze))]
        // SAFETY: offset of the shim's private static TLS word.
        let root = unsafe { mb_std_jit_root() as u64 } | tls::ROOT_OWN;
        #[cfg(mblaze)]
        let mut key = 0usize;
        #[cfg(not(mblaze))]
        let mut key: NativeKey = 0;
        // SAFETY: the generated ender has pthread's void(void*) ABI. It
        // cannot run before the first body using the key is published.
        let rc = unsafe {
            #[cfg(mblaze)]
            { mb_std_jit_key(&mut key, destructor) }
            #[cfg(not(mblaze))]
            { pthread_key_create(&mut key, core::mem::transmute::<usize, unsafe extern "C" fn(*mut u8)>(destructor)) }
        };
        if rc != 0 { return Err(format!("pthread_key_create failed ({rc})")); }
        #[cfg(target_os = "macos")]
        let root = key as u64 * 8;
        self.data.write(desc, &tls::descriptor(key as u64, root, 0, tls::CAP, (desc + tls::DESC_BYTES) as u64));
        self.tls = Some(Tls { key: key as usize, desc, count: 0 });
        Ok(())
    }
}

#[cfg(not(mblaze))]
static RESOLVER: std::sync::Mutex<()> = std::sync::Mutex::new(());

extern "C" fn resolve(ctx: *mut u8, id: u32) -> usize {
    #[cfg(not(mblaze))]
    let _guard = RESOLVER.lock().expect("poisoned bootstrap JIT resolver");
    #[cfg(mblaze)]
    // SAFETY: the shim provides the same mutual exclusion as RESOLVER.
    unsafe { mb_std_jit_lock() };
    // SAFETY: ctx is embedded by run in the dispatcher. Guest execution
    // owns the session exclusively until shutdown. The lock serializes
    // callbacks, including simultaneous first calls for the same function.
    let result = unsafe { (&mut *(ctx as *mut JitSession<'_, '_>)).resolve(id as usize) };
    #[cfg(mblaze)]
    // SAFETY: the sole mutable borrow has ended.
    unsafe { mb_std_jit_unlock() };
    match result {
        Ok(addr) => addr,
        Err(err) => {
            drop(super::write_err(&format!("blaze-bootstrap: JIT function {id}: {err}\n")));
            finish(1)
        }
    }
}

fn finish(code: i32) -> ! {
    #[cfg(mblaze)]
    {
        // SAFETY: the shim exits the process and consumes no borrowed data.
        unsafe { mb_std_exit(code) };
        panic!("mb_std_exit returned")
    }
    #[cfg(not(mblaze))]
    std::process::exit(code)
}

pub(super) fn run<'a>(
    front: &mut dyn LazyFront<'a>, entry: Symbol, kind: EntryKind, bin: &str,
    args: &[Text<'_>], cache: Option<&dyn FnCodeCache>, alloc: Alloc<'a>,
) -> core::result::Result<i32, BootstrapError<'a>> {
    let start = move || -> Result<i32> {
        let mut session = JitSession {
            entry: kind,
            front, cache, code: Slab::new(CODE_BYTES, true)?, data: Slab::new(DATA_BYTES, false)?,
            common: 0, functions: Vec::new(), stats: Stats::default(), tls: None,
            imports: Imports {
                bindings: Map::new(MapOpts { hasher: FixedState, alloc, capacity: None }),
                branches: Vec::new(), ordinal: 0,
            },
        };
        #[cfg(mblaze)]
        // SAFETY: Stage-0 stores a C function pointer in one machine word.
        let resolver = unsafe {
            core::mem::transmute::<extern "C" fn(*mut u8, u32) -> usize, usize>(resolve)
        };
        #[cfg(not(mblaze))]
        let resolver = resolve as *const () as usize;
        session.common = session.code.reserve(160, 16)?;
        let main = session.address(Target { space: Space::Func, symbol: entry }, None)?;
        let common = dispatch(&raw mut session as usize, resolver);
        assert!(common.len() <= 160);
        session.code.write(session.common, &common);
        session.code.publish(session.common)?;
        let mut strings = Vec::with_capacity(args.len() + 1);
        for arg in core::iter::once(bin).chain(args.iter().map(|arg| arg.as_str())) {
            if arg.as_bytes().contains(&0) { return Err("NUL in guest argument".to_owned()); }
            let mut bytes = arg.as_bytes().to_vec();
            bytes.push(0);
            strings.push(bytes);
        }
        let argc = i32::try_from(strings.len()).map_err(|_| "too many guest arguments".to_owned())?;
        let mut argv: Vec<*const u8> = strings.iter().map(|s| s.as_ptr()).collect();
        argv.push(core::ptr::null());
        // SAFETY: the resolver checks the entry ABI before tail transfer.
        // All pointers and the locked session outlive guest execution.
        let code = unsafe {
            match kind {
                EntryKind::CMain => {
                    let call = core::mem::transmute::<usize, extern "C" fn(i32, *const *const u8) -> i32>(main);
                    call(argc, argv.as_ptr())
                }
                EntryKind::RustMain => {
                    let call = core::mem::transmute::<usize, extern "C" fn()>(main);
                    call();
                    0
                }
            }
        };
        // A detached guest thread or atexit callback may still enter a stub.
        // Keep the process-owned compiler world and mappings alive through exit.
        #[cfg(not(test))]
        finish(code);
        #[cfg(test)]
        {
            #[cfg(not(mblaze))]
            { *LAST.lock().unwrap() = Some(session.stats); }
            Ok(code)
        }
    };
    start().map_err(|err| BootstrapError::Emit(fmt_msg(format_args!("JIT: {err}"), alloc)))
}

#[cfg(all(test, not(mblaze)))]
mod tests {
    use super::*;

    #[repr(C)]
    #[derive(Debug, PartialEq, Eq)]
    struct Answer(u64, u64, u64);

    type Mixed = extern "C" fn(u64, u64, u64, u64, u64, u64, u64, u64,
        f64, f64, f64, f64, f64, f64, f64, f64) -> Answer;

    extern "C" fn mixed(
        a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, g: u64, h: u64,
        i: f64, j: f64, k: f64, l: f64, m: f64, n: f64, o: f64, p: f64,
    ) -> Answer {
        Answer(a + b + c + d + e + f + g + h, (i + j + k + l + m + n + o + p) as u64, h)
    }

    struct Probe {
        slot: usize,
        calls: AtomicUsize,
        id: AtomicUsize,
    }

    extern "C" fn probe(ctx: *const Probe, id: u32) -> usize {
        let body = mixed as *const () as usize;
        // SAFETY: the test owns the live context and its aligned slot.
        unsafe {
            let p = &*ctx;
            p.calls.fetch_add(1, Ordering::Relaxed);
            p.id.store(id as usize, Ordering::Relaxed);
            (*(p.slot as *const AtomicUsize)).store(body, Ordering::Release);
        }
        body
    }

    #[test]
    fn native_dispatch_preserves_arguments_hidden_result_and_return_address() {
        let mut code = Slab::new(1 << 20, true).unwrap();
        let mut data = Slab::new(1 << 20, false).unwrap();
        let slot = data.reserve(8, 8).unwrap();
        let state = Probe { slot, calls: AtomicUsize::new(0), id: AtomicUsize::new(0) };
        let bytes = dispatch(&state as *const Probe as usize, probe as *const () as usize);
        let start = code.reserve(bytes.len(), 16).unwrap();
        code.write(start, &bytes);
        let entry = code.reserve(32, 16).unwrap();
        data.store(slot, entry + 16);
        code.write(entry, &stub(entry, slot, start, 0xfedc1234).unwrap());
        let strlen = lookup("strlen");
        assert_ne!(strlen, 0);
        let external = code.reserve(16, 16).unwrap();
        code.write(external, &veneer(strlen));
        code.publish(start).unwrap();
        // SAFETY: probe returns mixed with exactly this ABI, and the veneer
        // tail-jumps to libc strlen. Mappings are live until both calls finish.
        unsafe {
            let call = core::mem::transmute::<usize, Mixed>(entry);
            for _ in 0..2 {
                assert_eq!(call(1,2,3,4,5,6,7,8, 2.,3.,4.,5.,6.,7.,8.,9.), Answer(36,44,8));
            }
            let len = core::mem::transmute::<usize, extern "C" fn(*const u8) -> usize>(external);
            assert_eq!(len(b"native\0".as_ptr()), 6);
        }
        assert_eq!(state.id.load(Ordering::Relaxed), 0xfedc1234);
        assert_eq!(state.calls.load(Ordering::Relaxed), 1);
    }

    #[cfg(target_arch = "aarch64")]
    #[test]
    fn arm64_branch_limits_and_literal_offsets() {
        assert_eq!(branch(1 << 27, 0), 0x16000000);
        assert_eq!(branch(0, (1 << 27) - 4), 0x15ffffff);
        let bytes = dispatch(17, 29);
        assert_eq!(&bytes[120..128], &17usize.to_le_bytes());
        assert_eq!(&bytes[128..136], &29usize.to_le_bytes());
    }
}
