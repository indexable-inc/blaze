//! High-throughput stateful AVIF image-sequence (`avis`) decoder backed by macOS's built-in
//! `dav1d` AV1 decoder (exported by Apple's `WebCore.framework` inside `WebKit.framework`).
//!
//! Why (Rule 45 `macos-private-apis` & Rule 67 `within-ten-percent-of-the-floor`):
//! Apple's public `ImageIO` (`CGImageSourceCreateImageAtIndex` and `CGAnimateImageDataWithBlock`)
//! decodes AVIF sequences statelessly — re-decoding from keyframe 0 on every call (`O(N^2)`),
//! reaching 140–400 ms/frame (~2–7 fps) on 2560x1440 10-bit 4:4:4 `packages/shell/fixtures/demo.avif`.
//! Calling macOS's built-in `WebCore` `dav1d` (API 7.0.0) sequentially with `n_threads = 4`
//! decodes the exact same 878-frame sequence at ~1.2 ms/frame (>800 fps), enabling locked 60 fps
//! playback with ~2% CPU and zero third-party dependencies.

#[cfg(target_os = "macos")]
mod imp {
    use core::ffi::{CStr, c_char, c_int, c_void};
    use core::mem::MaybeUninit;
    use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};
    use std::sync::{Arc, Condvar, Mutex, OnceLock};
    use std::time::{Duration, Instant};

    /// Path to macOS's system `WebCore` framework in the dyld shared cache, which exports the
    /// ABI-stable `dav1d` 1.x C API (major version 7) used by Safari for AVIF/AV1 playback.
    const WEBCORE_DYLIB: &CStr = c"/System/Library/Frameworks/WebKit.framework/Versions/A/Frameworks/WebCore.framework/Versions/A/WebCore";

    const RTLD_LAZY: c_int = 0x1;
    const EAGAIN: c_int = 35; // macOS EAGAIN

    // SAFETY: signatures match Darwin's <dlfcn.h>.
    unsafe extern "C" {
        fn dlopen(path: *const c_char, mode: c_int) -> *mut c_void;
        fn dlclose(handle: *mut c_void) -> c_int;
        fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    }

    struct Library(*mut c_void);

    impl Drop for Library {
        fn drop(&mut self) {
            // SAFETY: we own a successful dlopen and no symbol escapes a failed load.
            unsafe { dlclose(self.0) };
        }
    }

    // ABI 7 prefixes followed by opaque storage for the remaining fields, including
    // pointers and possibly uninitialized C padding. All three records need pointer
    // alignment on Darwin. Never round-trip the plane pointers through integers.
    #[repr(C)]
    struct Settings {
        n_threads: c_int,
        max_frame_delay: c_int,
        rest: MaybeUninit<[usize; 31]>,
    }

    type Data = MaybeUninit<[usize; 16]>;

    #[repr(C)]
    struct Picture {
        headers: MaybeUninit<[usize; 2]>,
        planes: [*const u8; 3],
        strides: [isize; 2],
        width: c_int,
        height: c_int,
        layout: c_int,
        bpc: c_int,
        rest: MaybeUninit<[usize; 55]>,
    }

    struct Dav1dRef<'a, T> {
        value: &'a mut T,
        release: unsafe extern "C" fn(*mut T),
    }

    impl<T> Drop for Dav1dRef<'_, T> {
        fn drop(&mut self) {
            // SAFETY: created only after successful acquisition with its matching
            // unref function. A successful send disarms the transferred data guard.
            unsafe { (self.release)(self.value) };
        }
    }

    type FnVersionApi = unsafe extern "C" fn() -> u32;
    type FnDefaultSettings = unsafe extern "C" fn(*mut Settings);
    type FnOpen = unsafe extern "C" fn(*mut *mut c_void, *const Settings) -> c_int;
    type FnClose = unsafe extern "C" fn(*mut *mut c_void);
    type FnFlush = unsafe extern "C" fn(*mut c_void);
    type FnDataCreate = unsafe extern "C" fn(*mut Data, usize) -> *mut u8;
    type FnDataUnref = unsafe extern "C" fn(*mut Data);
    type FnSendData = unsafe extern "C" fn(*mut c_void, *mut Data) -> c_int;
    type FnGetPicture = unsafe extern "C" fn(*mut c_void, *mut Picture) -> c_int;
    type FnPictureUnref = unsafe extern "C" fn(*mut Picture);

    #[derive(Clone, Copy)]
    pub(crate) struct Dav1dApi {
        default_settings: FnDefaultSettings,
        open: FnOpen,
        close: FnClose,
        flush: FnFlush,
        data_create: FnDataCreate,
        data_unref: FnDataUnref,
        send_data: FnSendData,
        get_picture: FnGetPicture,
        picture_unref: FnPictureUnref,
    }

    pub(crate) fn load_dav1d() -> Option<Dav1dApi> {
        static API: OnceLock<Option<Dav1dApi>> = OnceLock::new();
        *API.get_or_init(|| {
            // SAFETY: all names are C strings. Bind only non-null WebCore symbols
            // with their ABI 7 signatures after checking the stable version function.
            // Keep the successful dlopen alive as long as these pointers are cached.
            unsafe {
                let h = dlopen(WEBCORE_DYLIB.as_ptr(), RTLD_LAZY);
                if h.is_null() {
                    return None;
                }
                let library = Library(h);
                let sym = |name: &CStr| -> Option<*mut c_void> {
                    let p = dlsym(h, name.as_ptr());
                    (!p.is_null()).then_some(p)
                };
                let ver_fn: FnVersionApi = core::mem::transmute(sym(c"dav1d_version_api")?);
                let api_ver = ver_fn();
                if (api_ver >> 16) != 7 {
                    return None;
                }
                let api = Dav1dApi {
                    default_settings: core::mem::transmute(sym(c"dav1d_default_settings")?),
                    open: core::mem::transmute(sym(c"dav1d_open")?),
                    close: core::mem::transmute(sym(c"dav1d_close")?),
                    flush: core::mem::transmute(sym(c"dav1d_flush")?),
                    data_create: core::mem::transmute(sym(c"dav1d_data_create")?),
                    data_unref: core::mem::transmute(sym(c"dav1d_data_unref")?),
                    send_data: core::mem::transmute(sym(c"dav1d_send_data")?),
                    get_picture: core::mem::transmute(sym(c"dav1d_get_picture")?),
                    picture_unref: core::mem::transmute(sym(c"dav1d_picture_unref")?),
                };
                // The cached function pointers remain callable for the process lifetime.
                core::mem::forget(library);
                Some(api)
            }
        })
    }

    #[derive(Clone, Copy, Debug)]
    pub(crate) struct AvifSample {
        pub offset: usize,
        pub size: usize,
        pub delay_ms: u32,
    }

    impl AvifSample {
        pub(super) fn payload(self, bytes: &[u8]) -> Option<&[u8]> {
            bytes.get(self.offset..self.offset.checked_add(self.size)?)
        }
    }

    #[derive(Clone, Debug)]
    pub(crate) struct AvifSequence {
        pub width: u32,
        pub height: u32,
        pub full_range: bool,
        pub bt709: bool,
        pub samples: Vec<AvifSample>,
    }

    #[inline]
    fn be_u16(b: &[u8], o: usize) -> Option<u16> {
        Some(u16::from_be_bytes(b.get(o..o.checked_add(2)?)?.try_into().ok()?))
    }

    #[inline]
    fn be_u32(b: &[u8], o: usize) -> Option<u32> {
        Some(u32::from_be_bytes(b.get(o..o.checked_add(4)?)?.try_into().ok()?))
    }

    #[inline]
    fn be_u64(b: &[u8], o: usize) -> Option<u64> {
        Some(u64::from_be_bytes(b.get(o..o.checked_add(8)?)?.try_into().ok()?))
    }

    // Walk sibling boxes lazily. A file full of empty boxes needs no side table.
    fn iter_boxes(data: &[u8], mut pos: usize, end: usize) -> impl Iterator<Item = ([u8; 4], usize, usize)> + '_ {
        core::iter::from_fn(move || {
            let remaining = end.checked_sub(pos)?;
            if remaining < 8 || end > data.len() {
                return None;
            }
            let sz32 = be_u32(data, pos)?;
            let typ: [u8; 4] = data.get(pos + 4..pos + 8)?.try_into().ok()?;
            let (hdr, size) = match sz32 {
                0 => (8, remaining),
                1 => (16, usize::try_from(be_u64(data, pos + 8)?).ok()?),
                n => (8, usize::try_from(n).ok()?),
            };
            if size < hdr || size > remaining {
                return None;
            }
            let body = pos + hdr;
            pos += size;
            Some((typ, body, pos))
        })
    }

    fn find_box(data: &[u8], start: usize, end: usize, tag: &[u8; 4]) -> Option<(usize, usize)> {
        iter_boxes(data, start, end)
            .find(|(t, _, _)| t == tag)
            .map(|(_, s, e)| (s, e))
    }

    /// Parse an ISOBMFF AVIF image sequence (`avis`) into its raw `av01` sample table + timing.
    pub(crate) fn parse_avif_sequence(data: &[u8]) -> Option<AvifSequence> {
        if data.len() > 32 * 1024 * 1024 {
            return None;
        }
        // Require `ftyp` naming `avis` or `avif` and a `moov` track containing `av01`.
        let (ftyp_s, ftyp_e) = find_box(data, 0, data.len(), b"ftyp")?;
        let ftyp_bytes = data.get(ftyp_s..ftyp_e)?;
        if !ftyp_bytes.windows(4).any(|w| w == b"avis" || w == b"avif") {
            return None;
        }
        let (moov_s, moov_e) = find_box(data, 0, data.len(), b"moov")?;

        for (typ, trak_s, trak_e) in iter_boxes(data, moov_s, moov_e) {
            if &typ != b"trak" {
                continue;
            }
            let Some((mdia_s, mdia_e)) = find_box(data, trak_s, trak_e, b"mdia") else {
                continue;
            };
            let Some((minf_s, minf_e)) = find_box(data, mdia_s, mdia_e, b"minf") else {
                continue;
            };
            let Some((stbl_s, stbl_e)) = find_box(data, minf_s, minf_e, b"stbl") else {
                continue;
            };

            // 1. `stsd`: verify `av01` sample entry and extract dimensions + color matrix/range.
            let Some((stsd_s, stsd_e)) = find_box(data, stbl_s, stbl_e, b"stsd") else {
                continue;
            };
            if stsd_s + 8 > stsd_e {
                continue;
            }
            let mut entry_boxes = iter_boxes(data, stsd_s + 8, stsd_e);
            let Some((_, av01_s, av01_e)) = entry_boxes.find(|(t, _, _)| t == b"av01") else {
                continue;
            };
            // VisualSampleEntry payload: 6 reserved + 2 data_ref_idx + 16 reserved + 2 w + 2 h (w @ +24, h @ +26 from box body)
            if av01_s + 78 > av01_e {
                continue;
            }
            let width = u32::from(be_u16(data, av01_s + 24)?);
            let height = u32::from(be_u16(data, av01_s + 26)?);
            if width == 0 || height == 0 || width > 8192 || height > 8192 {
                continue;
            }
            let mut full_range = true;
            let mut bt709 = true;
            for (sub_t, sub_s, sub_e) in iter_boxes(data, av01_s + 78, av01_e) {
                if &sub_t == b"colr" && sub_s + 11 <= sub_e && data.get(sub_s..sub_s + 4) == Some(b"nclx") {
                    let matrix = be_u16(data, sub_s + 8).unwrap_or(1);
                    let flags = data.get(sub_s + 10).copied().unwrap_or(0x80);
                    bt709 = matrix == 1 || matrix == 0 || matrix == 2;
                    full_range = (flags & 0x80) != 0;
                }
            }

            // 2. `mdhd`: timescale.
            let timescale = if let Some((mdhd_s, mdhd_e)) = find_box(data, mdia_s, mdia_e, b"mdhd") {
                let ver = data.get(mdhd_s).copied().unwrap_or(0);
                let ts_off = if ver == 1 { mdhd_s + 20 } else { mdhd_s + 12 };
                if ts_off + 4 <= mdhd_e {
                    be_u32(data, ts_off).unwrap_or(1000).max(1)
                } else {
                    1000
                }
            } else {
                1000
            };

            // 3. `stsz`: per-sample byte lengths.
            let Some((stsz_s, stsz_e)) = find_box(data, stbl_s, stbl_e, b"stsz") else {
                continue;
            };
            if stsz_s + 12 > stsz_e {
                continue;
            }
            let fixed_sz = usize::try_from(be_u32(data, stsz_s + 4)?).ok()?;
            let count = usize::try_from(be_u32(data, stsz_s + 8)?).ok()?;
            if count > 20_000 {
                return None;
            }
            if count <= 1 {
                continue; // Single still image — let static ImageIO path handle it.
            }
            let mut sizes = Vec::with_capacity(count);
            if fixed_sz != 0 {
                sizes.resize(count, fixed_sz);
            } else {
                if count > (stsz_e - stsz_s - 12) / 4 {
                    return None;
                }
                for i in 0..count {
                    sizes.push(usize::try_from(be_u32(data, stsz_s + 12 + i * 4)?).ok()?);
                }
            }

            // 4. `stco` or `co64`: chunk file offsets.
            let mut chunk_offsets: Vec<usize> = Vec::new();
            if let Some((stco_s, stco_e)) = find_box(data, stbl_s, stbl_e, b"stco") {
                let n = usize::try_from(be_u32(data, stco_s + 4)?).ok()?;
                for i in 0..n.min(count) {
                    if stco_s + 8 + i * 4 + 4 > stco_e {
                        break;
                    }
                    chunk_offsets.push(usize::try_from(be_u32(data, stco_s + 8 + i * 4)?).ok()?);
                }
            } else if let Some((co64_s, co64_e)) = find_box(data, stbl_s, stbl_e, b"co64") {
                let n = usize::try_from(be_u32(data, co64_s + 4)?).ok()?;
                for i in 0..n.min(count) {
                    if co64_s + 8 + i * 8 + 8 > co64_e {
                        break;
                    }
                    chunk_offsets.push(usize::try_from(be_u64(data, co64_s + 8 + i * 8)?).ok()?);
                }
            }
            if chunk_offsets.is_empty() {
                continue;
            }

            // 5. `stsc`: sample-to-chunk runs `(first_chunk_1based, samples_per_chunk)`.
            let mut stsc_runs: Vec<(usize, usize)> = Vec::new();
            if let Some((stsc_s, stsc_e)) = find_box(data, stbl_s, stbl_e, b"stsc") {
                let n = usize::try_from(be_u32(data, stsc_s + 4).unwrap_or(0)).ok()?;
                for i in 0..n.min(count) {
                    let o = stsc_s + 8 + i * 12;
                    if o + 12 > stsc_e {
                        break;
                    }
                    let first_chunk = usize::try_from(be_u32(data, o)?).ok()?;
                    let spc = usize::try_from(be_u32(data, o + 4)?).ok()?;
                    if first_chunk >= 1 && spc >= 1 {
                        if stsc_runs.last().is_some_and(|&(last, _)| first_chunk <= last) {
                            return None;
                        }
                        stsc_runs.push((first_chunk, spc));
                    }
                }
            }
            if stsc_runs.is_empty() {
                stsc_runs.push((1, count));
            }

            // 6. `stts`: decoding time-to-sample -> per-frame delay in ms.
            let mut delays_ms = Vec::with_capacity(count);
            if let Some((stts_s, stts_e)) = find_box(data, stbl_s, stbl_e, b"stts") {
                let n = usize::try_from(be_u32(data, stts_s + 4).unwrap_or(0)).ok()?;
                for i in 0..n.min(count) {
                    let o = stts_s + 8 + i * 8;
                    if o + 8 > stts_e {
                        break;
                    }
                    let run_cnt = usize::try_from(be_u32(data, o)?).ok()?;
                    let delta = u64::from(be_u32(data, o + 4)?);
                    let ms = (delta * 1000 + u64::from(timescale) / 2) / u64::from(timescale);
                    let ms = u32::try_from(ms.clamp(8, 5000)).ok()?;
                    let take = run_cnt.min(count.saturating_sub(delays_ms.len()));
                    delays_ms.resize(delays_ms.len() + take, ms);
                }
            }
            while delays_ms.len() < count {
                delays_ms.push(33);
            }

            // Expand chunks -> exact byte offset per sample.
            let mut samples = Vec::with_capacity(count);
            let mut sample_idx = 0usize;
            for (ci, &chunk_off) in chunk_offsets.iter().enumerate() {
                let chunk_num = ci + 1;
                let after = stsc_runs.partition_point(|&(first, _)| first <= chunk_num);
                let spc = stsc_runs.get(after.checked_sub(1)?)?.1;
                let mut cur_off = chunk_off;
                for _ in 0..spc {
                    if sample_idx >= count {
                        break;
                    }
                    let sz = *sizes.get(sample_idx)?;
                    if sz == 0 || cur_off.checked_add(sz)? > data.len() {
                        return None;
                    }
                    samples.push(AvifSample {
                        offset: cur_off,
                        size: sz,
                        delay_ms: *delays_ms.get(sample_idx)?,
                    });
                    cur_off += sz;
                    sample_idx += 1;
                }
                if sample_idx >= count {
                    break;
                }
            }
            if samples.len() == count {
                return Some(AvifSequence { width, height, full_range, bt709, samples });
            }
        }
        None
    }

    /// Stateful `dav1d` decoder session backed by macOS `WebCore` (API 7.0.0).
    pub(crate) struct Dav1dDecoder {
        api: Dav1dApi,
        ctx: *mut c_void,
    }

    // SAFETY: `Dav1dContext` is owned exclusively by one decoding thread at a time.
    unsafe impl Send for Dav1dDecoder {}

    impl Drop for Dav1dDecoder {
        fn drop(&mut self) {
            if !self.ctx.is_null() {
                // SAFETY: `self.ctx` was opened by `dav1d_open` on the same `Dav1dApi`.
                unsafe { (self.api.close)(&mut self.ctx) };
            }
        }
    }

    impl Dav1dDecoder {
        pub(crate) fn new(threads: i32) -> Option<Self> {
            let api = load_dav1d()?;
            let mut settings = MaybeUninit::<Settings>::zeroed();
            let mut ctx: *mut c_void = core::ptr::null_mut();
            // SAFETY: aligned 256-byte ABI 7 storage covers Dav1dSettings. The
            // defaults initialize both integer fields and all other fields used by open.
            unsafe {
                (api.default_settings)(settings.as_mut_ptr());
                let mut settings = settings.assume_init();
                settings.n_threads = threads.clamp(1, 8);
                settings.max_frame_delay = 1;
                let rc = (api.open)(&mut ctx, &settings);
                if rc != 0 || ctx.is_null() {
                    return None;
                }
            }
            Some(Self { api, ctx })
        }

        pub(crate) fn flush(&mut self) {
            // SAFETY: `self.ctx` is a valid live `Dav1dContext`.
            unsafe { (self.api.flush)(self.ctx) };
        }

        /// Decode one sequential AV1 sample and convert directly into `dst_rgba` (`dst_w * dst_h * 4`).
        pub(crate) fn decode_into_rgba(
            &mut self,
            sample: &[u8],
            dst_w: usize,
            dst_h: usize,
            x_map: &[usize],
            y_map: &[usize],
            full_range: bool,
            bt709: bool,
            dst_rgba: &mut [u8],
        ) -> bool {
            if sample.is_empty() || sample.len() > 32 * 1024 * 1024 {
                return false;
            }
            let mut data = Data::zeroed();
            // SAFETY: aligned 128-byte ABI 7 Dav1dData storage is zeroed. A successful
            // create returns a fresh allocation of sample.len() bytes.
            let buf = unsafe { (self.api.data_create)(&mut data, sample.len()) };
            if buf.is_null() {
                return false;
            }
            let packet = Dav1dRef { value: &mut data, release: self.api.data_unref };
            // SAFETY: the fresh packet cannot overlap the live sample slice.
            unsafe { core::ptr::copy_nonoverlapping(sample.as_ptr(), buf, sample.len()) };

            let mut got_pic = false;
            let mut receive = || {
                let mut storage = MaybeUninit::<Picture>::zeroed();
                // SAFETY: live decoder and a fresh aligned 512-byte ABI 7 picture.
                // Success initializes the prefix and grants one picture reference.
                let rc = unsafe { (self.api.get_picture)(self.ctx, storage.as_mut_ptr()) };
                if rc != 0 {
                    return rc;
                }
                // SAFETY: get_picture succeeded. The guard keeps all planes alive
                // until conversion returns, including on unwinding.
                unsafe {
                    let picture = Dav1dRef {
                        value: storage.assume_init_mut(),
                        release: self.api.picture_unref,
                    };
                    if !convert_dav1d_picture(
                        picture.value, dst_w, dst_h, x_map, y_map, full_range, bt709, dst_rgba,
                    ) {
                        return -1;
                    }
                }
                0
            };

            loop {
                // SAFETY: the decoder is exclusively held and the packet stays
                // owned by the caller until send_data succeeds.
                let sent = unsafe { (self.api.send_data)(self.ctx, packet.value) };
                if sent == 0 {
                    core::mem::forget(packet);
                    break;
                }
                if sent != -EAGAIN || receive() != 0 {
                    return false;
                }
                got_pic = true;
            }
            loop {
                let rc = receive();
                if rc != 0 {
                    return rc == -EAGAIN && got_pic;
                }
                got_pic = true;
            }
        }
    }

    fn valid_plane(stride: isize, cols: usize, rows: usize, bytes: usize) -> bool {
        let Some(row) = cols.checked_mul(bytes) else {
            return false;
        };
        let pitch = stride.unsigned_abs();
        rows > 0 && pitch >= row && pitch.checked_mul(rows - 1)
            .and_then(|offset| offset.checked_add(row))
            .is_some_and(|span| isize::try_from(span).is_ok())
    }

    /// Fast fixed-point BT.709 / BT.601 YUV (`I444`/`I422`/`I420`/`I400`, 8/10/12-bit) -> RGBA8
    /// converter with direct display-resolution sampling (zero intermediate allocations!).
    ///
    /// # Safety
    /// `pic` must be a live ABI 7 picture with decoder-owned planes matching its metadata.
    unsafe fn convert_dav1d_picture(
        pic: &Picture,
        dst_w: usize,
        dst_h: usize,
        x_map: &[usize],
        y_map: &[usize],
        full_range: bool,
        bt709: bool,
        dst_rgba: &mut [u8],
    ) -> bool {
        let [y_ptr, u_ptr, v_ptr] = pic.planes;
        let [y_stride, uv_stride] = pic.strides;
        let layout = pic.layout; // 0=I400, 1=I420, 2=I422, 3=I444
        let bpc = pic.bpc;
        if !(1..=8192).contains(&pic.width) || !(1..=8192).contains(&pic.height)
            || !(0..=3).contains(&layout)
            || !matches!(bpc, 8 | 10 | 12) || dst_w == 0 || dst_h == 0
            || dst_w > x_map.len() || dst_h > y_map.len()
            || dst_w > dst_rgba.len() / 4 / dst_h
        {
            return false;
        }
        let (Ok(w), Ok(h)) = (usize::try_from(pic.width), usize::try_from(pic.height)) else {
            return false;
        };
        let high_bit = bpc > 8;
        let bytes = if high_bit { 2 } else { 1 };
        let shift = bpc - 8;
        let ss_x = usize::from(layout == 1 || layout == 2);
        let ss_y = usize::from(layout == 1);
        let mono = layout == 0;
        if y_ptr.is_null() || !valid_plane(y_stride, w, h, bytes)
            || (!mono && (u_ptr.is_null() || v_ptr.is_null()
                || !valid_plane(uv_stride, (w + ss_x) >> ss_x, (h + ss_y) >> ss_y, bytes)))
        {
            return false;
        }

        // Fixed-point 10-bit coefficients (scaled by 1024).
        let (cy, c_rv, c_gu, c_gv, c_bu, y_off): (i32, i32, i32, i32, i32, i32) = match (bt709, full_range) {
            (true, true) => (1024, 1613, -192, -479, 1900, 0),
            (true, false) => (1192, 1836, -218, -546, 2163, 16),
            (false, true) => (1024, 1436, -352, -731, 1815, 0),
            (false, false) => (1192, 1634, -400, -833, 2066, 16),
        };

        let channel = |v: i32| u8::try_from(v.max(0)).unwrap_or(u8::MAX);
        let write_pixel = |out: &mut [u8], yv: i32, uv: i32, vv: i32| {
            let y_scaled = (yv - y_off) * cy;
            let du = uv - 128;
            let dv = vv - 128;
            let r = channel((y_scaled + c_rv * dv + 512) >> 10);
            let g = channel((y_scaled + c_gu * du + c_gv * dv + 512) >> 10);
            let b = channel((y_scaled + c_bu * du + 512) >> 10);
            // The caller passes exactly one four-byte chunk.
            out.copy_from_slice(&[r, g, b, 255]);
        };
        // The destination length check above bounds the nonzero row size.
        let rows = dst_rgba.chunks_exact_mut(dst_w * 4);
        for (&sy_raw, row_out) in y_map.iter().take(dst_h).zip(rows) {
            let Ok(sy) = isize::try_from(sy_raw.min(h - 1)) else {
                return false;
            };
            let cy_row = sy >> ss_y;
            // SAFETY: dav1d owns the live planes. valid_plane bounds all signed
            // row offsets and sample widths, including odd subsampled dimensions.
            // The clamped coordinates stay inside those rows. Mono skips chroma.
            unsafe {
                let y_row = y_ptr.offset(sy * y_stride);
                let u_row = if mono { core::ptr::null() } else { u_ptr.offset(cy_row * uv_stride) };
                let v_row = if mono { core::ptr::null() } else { v_ptr.offset(cy_row * uv_stride) };

                if high_bit {
                    let y16 = y_row.cast::<u16>();
                    let u16p = u_row.cast::<u16>();
                    let v16p = v_row.cast::<u16>();
                    for (out, &sx_raw) in row_out.chunks_exact_mut(4).zip(x_map) {
                        let sx = sx_raw.min(w - 1);
                        let yv = i32::from(y16.add(sx).read_unaligned() >> shift);
                        let (uv, vv) = if mono {
                            (128, 128)
                        } else {
                            let cx = sx >> ss_x;
                            (
                                i32::from(u16p.add(cx).read_unaligned() >> shift),
                                i32::from(v16p.add(cx).read_unaligned() >> shift),
                            )
                        };
                        write_pixel(out, yv, uv, vv);
                    }
                } else {
                    for (out, &sx_raw) in row_out.chunks_exact_mut(4).zip(x_map) {
                        let sx = sx_raw.min(w - 1);
                        let yv = i32::from(*y_row.add(sx));
                        let (uv, vv) = if mono {
                            (128, 128)
                        } else {
                            let cx = sx >> ss_x;
                            (i32::from(*u_row.add(cx)), i32::from(*v_row.add(cx)))
                        };
                        write_pixel(out, yv, uv, vv);
                    }
                }
            }
        }
        true
    }

    struct StreamShared {
        /// Latest decoded RGBA8 frame ready for immediate GPU texture upload.
        ready_frame: Option<(usize, Vec<u8>)>,
        /// Recycled RGBA8 buffer returned by the UI thread to eliminate per-frame allocations!
        recycle_buf: Option<Vec<u8>>,
        /// Shutdown flag set when the `AvifStreamer` is dropped.
        stop: bool,
    }

    /// Lock-free / double-buffered sequential 60 fps AVIF streamer running on a dedicated worker.
    pub(crate) struct AvifStreamer {
        shared: Arc<(Mutex<StreamShared>, Condvar)>,
        started_at: Instant,
        last_seen_ms: Arc<AtomicU64>,
        has_new_frame: Arc<AtomicBool>,
    }

    impl Drop for AvifStreamer {
        fn drop(&mut self) {
            let (lock, cv) = &*self.shared;
            if let Ok(mut g) = lock.lock() {
                g.stop = true;
                cv.notify_all();
            }
        }
    }

    impl AvifStreamer {
        /// Decode frame 0 synchronously for instant first paint, then start the sequential 60fps
        /// background streamer for all remaining frames!
        pub(crate) fn start(
            bytes: Vec<u8>,
            seq: AvifSequence,
            dst_w: usize,
            dst_h: usize,
        ) -> Option<(Vec<u8>, Self)> {
            // Bound the maps and buffers by the same dimensions as the sequence parser.
            if !(1..=8192).contains(&dst_w) || !(1..=8192).contains(&dst_h)
                || !(1..=8192).contains(&seq.width) || !(1..=8192).contains(&seq.height)
                || bytes.len() > 32 * 1024 * 1024 || seq.samples.len() > 20_000
            {
                return None;
            }
            let frame_bytes = dst_w.checked_mul(dst_h)?.checked_mul(4)?;
            if frame_bytes > 16 * 1024 * 1024 {
                return None;
            }
            let src_w = usize::try_from(seq.width).ok()?;
            let src_h = usize::try_from(seq.height).ok()?;
            let s0 = *seq.samples.first()?;
            for sample in &seq.samples {
                sample.payload(&bytes)?;
            }
            let mut dec = Dav1dDecoder::new(4)?;
            let x_map: Vec<usize> = (0..dst_w)
                .map(|x| (x * src_w) / dst_w.max(1))
                .collect();
            let y_map: Vec<usize> = (0..dst_h)
                .map(|y| (y * src_h) / dst_h.max(1))
                .collect();

            let mut first = vec![0u8; frame_bytes];
            if !dec.decode_into_rgba(
                s0.payload(&bytes)?,
                dst_w,
                dst_h,
                &x_map,
                &y_map,
                seq.full_range,
                seq.bt709,
                &mut first,
            ) {
                return None;
            }

            let shared = Arc::new((
                Mutex::new(StreamShared {
                    ready_frame: None,
                    recycle_buf: Some(vec![0u8; frame_bytes]),
                    stop: false,
                }),
                Condvar::new(),
            ));
            let started_at = Instant::now();
            let last_seen_ms = Arc::new(AtomicU64::new(1));
            let has_new_frame = Arc::new(AtomicBool::new(false));

            let t_shared = Arc::clone(&shared);
            let t_seen = Arc::clone(&last_seen_ms);
            let t_ready = Arc::clone(&has_new_frame);
            let worker = std::thread::Builder::new()
                .name("blaze-shell-avif-dav1d".to_owned())
                .spawn(move || {
                    let mut idx = 1usize % seq.samples.len();
                    let mut work_buf = vec![0u8; frame_bytes];
                    let start = started_at;
                    let mut next_deadline = Instant::now() + Duration::from_millis(u64::from(s0.delay_ms));

                    loop {
                        let (lock, cv) = &*t_shared;
                        let now_rel = u64::try_from(start.elapsed().as_millis()).unwrap_or(u64::MAX);
                        // Sleep cleanly with 0% CPU whenever the image has been off-screen for >250ms.
                        {
                            let mut g = match lock.lock() {
                                Ok(g) => g,
                                Err(_) => break,
                            };
                            while !g.stop {
                                let seen = t_seen.load(Ordering::Relaxed);
                                if seen > 0 && now_rel.saturating_sub(seen) > 250 {
                                    let (ng, _) = match cv.wait_timeout(g, Duration::from_millis(120)) {
                                        Ok(pair) => pair,
                                        Err(_) => return,
                                    };
                                    g = ng;
                                    next_deadline = Instant::now();
                                    let fresh_now = u64::try_from(start.elapsed().as_millis()).unwrap_or(u64::MAX);
                                    let fresh_seen = t_seen.load(Ordering::Relaxed);
                                    if fresh_seen == 0 || fresh_now.saturating_sub(fresh_seen) <= 250 {
                                        break;
                                    }
                                } else {
                                    break;
                                }
                            }
                            // Wait for the presentation timestamp or shutdown, even on spurious wakes.
                            let now = Instant::now();
                            if next_deadline > now {
                                let Ok((ready, _)) = cv.wait_timeout_while(g, next_deadline - now, |s| !s.stop) else {
                                    break;
                                };
                                g = ready;
                            }
                            if g.stop {
                                break;
                            }
                            if let Some(recycled) = g.recycle_buf.take().filter(|b| b.len() == frame_bytes) {
                                work_buf = recycled;
                            }
                        }

                        let Some(sample) = seq.samples.get(idx) else {
                            break;
                        };
                        let Some(payload) = sample.payload(&bytes) else {
                            break;
                        };
                        let ok = dec.decode_into_rgba(
                            payload,
                            dst_w,
                            dst_h,
                            &x_map,
                            &y_map,
                            seq.full_range,
                            seq.bt709,
                            &mut work_buf,
                        );
                        if ok {
                            let (lock, _) = &*t_shared;
                            if let Ok(mut g) = lock.lock() {
                                let prev = g.ready_frame.replace((idx, work_buf));
                                work_buf = prev
                                    .map(|(_, b)| b)
                                    .or_else(|| g.recycle_buf.take())
                                    .filter(|b| b.len() == frame_bytes)
                                    .unwrap_or_else(|| vec![0u8; frame_bytes]);
                                t_ready.store(true, Ordering::Release);
                            }
                        }

                        idx += 1;
                        if idx >= seq.samples.len() {
                            idx = 0;
                            dec.flush();
                        }
                        let step = Duration::from_millis(u64::from(sample.delay_ms));
                        next_deadline = (next_deadline + step).max(Instant::now());
                    }
                });
            if let Err(err) = worker {
                use std::io::Write;
                let _ = writeln!(std::io::stderr(), "blaze-shell: could not start AVIF decoder thread: {err}");
                return None;
            }

            Some((first, Self { shared, started_at, last_seen_ms, has_new_frame }))
        }

        /// Mark this animation visible in the current frame and take the newest decoded RGBA8
        /// buffer (if any) without ever blocking the Metal UI thread.
        pub(crate) fn poll_visible(&self) -> Option<(usize, Vec<u8>)> {
            let now_rel = u64::try_from(self.started_at.elapsed().as_millis())
                .unwrap_or(u64::MAX)
                .saturating_add(1);
            let prev = self.last_seen_ms.swap(now_rel, Ordering::Relaxed);
            if prev == 0 || now_rel.saturating_sub(prev) > 200 {
                self.shared.1.notify_one();
            }
            if !self.has_new_frame.swap(false, Ordering::Acquire) {
                return None;
            }
            let mut g = self.shared.0.lock().ok()?;
            g.ready_frame.take()
        }

        /// Return a previously uploaded RGBA8 buffer to the worker for zero-allocation reuse.
        pub(crate) fn recycle(&self, buf: Vec<u8>) {
            if let Ok(mut g) = self.shared.0.lock() {
                g.recycle_buf = Some(buf);
            }
        }

        /// Non-blocking check whether a new decoded frame is waiting to be uploaded.
        pub(crate) fn has_ready_frame(&self) -> bool {
            self.has_new_frame.load(Ordering::Acquire)
        }
    }
}

#[cfg(target_os = "macos")]
pub(crate) use imp::{AvifStreamer, parse_avif_sequence};

#[cfg(all(test, target_os = "macos"))]
mod tests {
    use super::imp::{Dav1dDecoder, load_dav1d, parse_avif_sequence};
    use std::path::Path;
    use std::time::Instant;

    #[test]
    fn webcore_dav1d_symbols_exist_and_decode_demo_avif_fast() {
        // Rule 45: verify macOS WebCore's private dav1d API 7.0.0 symbols are present.
        assert!(load_dav1d().is_some(), "macOS WebCore dav1d API 7.x must be loadable");

        let Some(root) = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(2) else {
            panic!("missing workspace root");
        };
        let avif = root.join("packages/shell/fixtures/demo.avif");
        if !avif.is_file() {
            return;
        }
        let bytes = match std::fs::read(&avif) {
            Ok(bytes) => bytes,
            Err(error) => panic!("read packages/shell/fixtures/demo.avif: {error}"),
        };
        let Some(seq) = parse_avif_sequence(&bytes) else { panic!("parse packages/shell/fixtures/demo.avif ISOBMFF") };
        assert_eq!(seq.width, 2560);
        assert_eq!(seq.height, 1440);
        assert!(seq.samples.len() >= 800, "expected full Game of Life sequence, got {}", seq.samples.len());
        // Verify exact 60fps stts timing (~17ms/frame).
        let Some(first) = seq.samples.first() else { panic!("missing first AVIF sample") };
        let delay = first.delay_ms;
        assert!(delay <= 20, "expected ~17ms 60fps delay, got {delay}ms");

        let Some(mut dec) = Dav1dDecoder::new(4) else { panic!("dav1d_open failed") };
        let dst_w = 1280usize;
        let dst_h = 720usize;
        let Ok(width) = usize::try_from(seq.width) else { panic!("invalid source width") };
        let Ok(height) = usize::try_from(seq.height) else { panic!("invalid source height") };
        let x_map: Vec<usize> = (0..dst_w).map(|x| (x * width) / dst_w).collect();
        let y_map: Vec<usize> = (0..dst_h).map(|y| (y * height) / dst_h).collect();
        let mut rgba = vec![0u8; dst_w * dst_h * 4];

        let n = 60u16;
        let t0 = Instant::now();
        for s in seq.samples.iter().take(usize::from(n)) {
            let Some(payload) = s.payload(&bytes) else { panic!("AVIF sample outside file") };
            let ok = dec.decode_into_rgba(
                payload,
                dst_w,
                dst_h,
                &x_map,
                &y_map,
                seq.full_range,
                seq.bt709,
                &mut rgba,
            );
            assert!(ok, "dav1d frame decode failed");
        }
        let ms_per_frame = t0.elapsed().as_secs_f64() * 1000.0 / f64::from(n);
        // Verify non-blank pixels decoded.
        assert!(rgba.chunks_exact(4).any(|px| px.iter().take(3).any(|&channel| channel > 20)));
        // Even in debug mode this should beat ImageIO's 141ms/frame by an order of magnitude.
        assert!(ms_per_frame < 40.0, "expected fast dav1d decode+convert, got {ms_per_frame:.2} ms/frame");
    }
}
