//! Hardware-accelerated native macOS image decoder & RGBA8 Metal texture atlas for rendered
//! Markdown/HTML `<picture>` and `<img>` elements:
//! - Static & **live multi-frame animated** raster images (`webp`, `avif`, `gif`, `png`, `jpg`,
//!   `heic`) via macOS `ImageIO.framework` (`CGImageSourceGetCount` + per-frame delay timing),
//!   updating the same Metal texture slot in place with zero atlas bloat.
//! - Native Retina **SVG chart & vector** rendering (`.svg` `<style>` CSS rules, `<path>`,
//!   `<line>`, `<rect>`, `<circle>`, `<text>`) via `CoreGraphics` + `CoreText` + `blaze-html`.

#[cfg(target_os = "macos")]
use std::collections::HashMap;
#[cfg(target_os = "macos")]
use std::path::Path;

#[cfg(target_os = "macos")]
use blaze_ui::shaders::GlyphInst;

#[cfg(target_os = "macos")]
use crate::view::ImageQuad;

#[cfg(target_os = "macos")]
pub(crate) use mac_imageio::{with_gray_bitmap, with_rgba_bitmap};

/// Side length of the RGBA8 Metal image atlas texture in device pixels (`4096×4096` holds 20+
/// simultaneous full-width Retina images without shelf wraparound).
pub const IMAGE_ATLAS_SIZE: usize = 4096;

/// Packed rectangle inside the Metal image atlas texture, in device pixels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ImageSlot {
    pub x: usize,
    pub y: usize,
    pub w: usize,
    pub h: usize,
}

/// Probe the natural pixel dimensions `(width, height)` of a local image file (`webp`, `avif`,
/// `png`, `jpg`, `gif`, `svg`, etc.), cached in memory so layout never re-reads disk per frame.
#[cfg(target_os = "macos")]
pub fn probe_image_size(path: &Path) -> Option<(u32, u32)> {
    use std::path::PathBuf;
    use std::sync::{Mutex, OnceLock};

    static DIM_CACHE: OnceLock<Mutex<HashMap<PathBuf, Option<(u32, u32)>>>> = OnceLock::new();
    let cache = DIM_CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Ok(guard) = cache.lock() {
        if let Some(&cached) = guard.get(path) {
            return cached;
        }
    }
    let probed = probe_image_size_uncached(path);
    if let Ok(mut guard) = cache.lock() {
        if guard.len() > 512 {
            guard.clear();
        }
        guard.insert(path.to_path_buf(), probed);
    }
    probed
}

#[cfg(target_os = "macos")]
fn read_image(path: &Path) -> Option<Vec<u8>> {
    let limit = if is_svg_path(path) { 2 * 1024 * 1024 } else { 32 * 1024 * 1024 };
    crate::prompt::read_limited(path, limit).ok().filter(|bytes| !bytes.is_empty())
}

#[cfg(target_os = "macos")]
fn probe_image_size_uncached(path: &Path) -> Option<(u32, u32)> {
    let bytes = read_image(path)?;
    if is_svg_path(path) {
        let text = core::str::from_utf8(&bytes).ok()?;
        return parse_svg_dims(text);
    }
    if let Some(seq) = crate::avif_dav1d::parse_avif_sequence(&bytes) {
        return Some((seq.width, seq.height));
    }
    decode_cg_image_dims(&bytes)
}

#[cfg(not(target_os = "macos"))]
pub fn probe_image_size(_path: &std::path::Path) -> Option<(u32, u32)> {
    None
}

#[cfg(target_os = "macos")]
fn is_svg_path(path: &Path) -> bool {
    path.extension()
        .and_then(|e| e.to_str())
        .is_some_and(|e| e.eq_ignore_ascii_case("svg"))
}

#[cfg(target_os = "macos")]
fn parse_svg_dims(svg: &str) -> Option<(u32, u32)> {
    let (_, tag) = svg.split_once("<svg")?;
    let (header, _) = tag.split_once('>')?;
    let attr = |name: &str| -> Option<&str> {
        let pat = format!("{name}=\"");
        let (_, rest) = header.split_once(pat.as_str())?;
        Some(rest.split_once('"')?.0)
    };
    if let (Some(w), Some(h)) = (attr("width"), attr("height")) {
        let wp = w.trim().trim_end_matches("px").split('.').next()?.parse::<u32>().ok()?;
        let hp = h.trim().trim_end_matches("px").split('.').next()?.parse::<u32>().ok()?;
        if wp > 0 && hp > 0 {
            return Some((wp, hp));
        }
    }
    if let Some(vb) = attr("viewBox") {
        let nums: Vec<f32> = vb
            .split(|c: char| c.is_ascii_whitespace() || c == ',')
            .filter(|s| !s.is_empty())
            .take(5)
            .map(|s| s.parse::<f32>().ok())
            .collect::<Option<Vec<_>>>()?;
        if let &[_, _, width, height] = nums.as_slice() {
            let dimension = |n: f32| {
                if n > 0.0 && n <= 16_777_216.0 {
                    u32::try_from(crate::pixel_count(n.round().max(1.0))).ok()
                } else {
                    None
                }
            };
            return Some((dimension(width)?, dimension(height)?));
        }
    }
    None
}

#[cfg(target_os = "macos")]
mod mac_imageio {
    use super::IMAGE_ATLAS_SIZE;
    use core::ffi::c_void;
    use core::ptr::NonNull;

    pub(super) use objc2_core_foundation::{
        CFAttributedString, CFBoolean, CFData, CFDictionary, CFNumber, CFRange, CFRetained,
        CFString, CFType, CGPoint, CGRect, CGSize,
    };
    pub(super) use objc2_core_graphics::{
        CGBitmapContextCreate, CGBitmapContextGetBytesPerRow, CGBitmapContextGetData, CGColor,
        CGColorSpace, CGContext, CGDataProvider, CGFont, CGImage, CGInterpolationQuality,
        CGLineCap, CGLineJoin,
    };
    pub(super) use objc2_core_text::{
        CTFont, CTFontUIFontType, CTLine, CTRun, kCTFontAttributeName,
        kCTForegroundColorAttributeName, kCTForegroundColorFromContextAttributeName,
        kCTLigatureAttributeName,
    };

    // SAFETY: ImageIO uses borrowed CF pointers, size_t indices and nullable +1
    // Create/Copy results. Option<NonNull<T>> has the ABI of a nullable pointer.
    #[link(name = "ImageIO", kind = "framework")]
    unsafe extern "C" {
        fn CGImageSourceCreateWithData(
            data: &CFData,
            options: *const c_void,
        ) -> Option<NonNull<CFType>>;
        fn CGImageSourceGetCount(isrc: &CFType) -> usize;
        fn CGImageSourceCopyPropertiesAtIndex(
            isrc: &CFType,
            index: usize,
            options: *const c_void,
        ) -> Option<NonNull<CFDictionary>>;
        fn CGImageSourceCreateImageAtIndex(
            isrc: &CFType,
            index: usize,
            options: *const c_void,
        ) -> Option<NonNull<CGImage>>;
    }

    /// `kCGImageAlphaPremultipliedLast` (1) | `kCGBitmapByteOrder32Big` (4 << 12).
    pub(super) const RGBA8_PREMUL_LAST: u32 = 1 | (4 << 12);
    /// `kCGImageAlphaOnly` (7).
    pub(super) const ALPHA_ONLY: u32 = 7;

    /// Owned RAII handle to an ImageIO `CGImageSourceRef` (a `CFType`), automatically released
    /// via `CFRetained` on drop.
    pub(super) struct ImageSource(CFRetained<CFType>);

    // SAFETY: `CGImageSourceRef` is exclusively owned by one thread at a time (either the UI
    // thread in `AnimBackend::Cached` or the single background decoder thread in
    // `AnimBackend::Streamed`) until `CFRetained` releases it on drop.
    unsafe impl Send for ImageSource {}

    impl ImageSource {
        pub(super) fn from_bytes(bytes: &[u8]) -> Option<Self> {
            if bytes.is_empty() || bytes.len() > 32 * 1024 * 1024 {
                return None;
            }
            let cf_data = CFData::from_bytes(bytes);
            // SAFETY: `cf_data` is a live `CFData`; `CGImageSourceCreateWithData` returns either
            // NULL or a +1 retained `CGImageSourceRef` (a `CFTypeRef`).
            unsafe {
                let raw = CGImageSourceCreateWithData(&cf_data, core::ptr::null())?;
                Some(Self(CFRetained::from_raw(raw)))
            }
        }

        pub(super) fn count(&self) -> usize {
            // SAFETY: `self.0` is a live `CGImageSourceRef` owned by `self`.
            unsafe { CGImageSourceGetCount(&self.0) }
        }

        // Check the source before ImageIO allocates a decoded frame, even for tiny thumbnails.
        pub(super) fn frame_dims(&self, index: usize) -> Option<(u32, u32)> {
            let props = self.frame_properties(index)?;
            let dimension = |key: &str| -> Option<u32> {
                let value = cf_dict_get(&props, key)?.downcast::<CFNumber>().ok()?.as_f64()?;
                if !(1.0..=16_384.0).contains(&value) || value.fract() != 0.0 {
                    return None;
                }
                u32::try_from(crate::pixel_count(value)).ok()
            };
            let w = dimension("PixelWidth")?;
            let h = dimension("PixelHeight")?;
            (w.checked_mul(h)? <= 32 * 1024 * 1024).then_some((w, h))
        }

        pub(super) fn frame_image(&self, index: usize) -> Option<CFRetained<CGImage>> {
            let (w, h) = self.frame_dims(index)?;
            // SAFETY: `self.0` is a live `CGImageSourceRef`; `CGImageSourceCreateImageAtIndex`
            // returns either NULL or a +1 retained `CGImageRef`.
            unsafe {
                let raw = CGImageSourceCreateImageAtIndex(&self.0, index, core::ptr::null())?;
                let image = CFRetained::from_raw(raw);
                if CGImage::width(Some(&image)) != usize::try_from(w).ok()?
                    || CGImage::height(Some(&image)) != usize::try_from(h).ok()?
                {
                    return None;
                }
                Some(image)
            }
        }

        pub(super) fn frame_properties(&self, index: usize) -> Option<CFRetained<CFDictionary>> {
            if index >= self.count() {
                return None;
            }
            // SAFETY: `self.0` is a live `CGImageSourceRef`; `CGImageSourceCopyPropertiesAtIndex`
            // returns either NULL or a +1 retained `CFDictionaryRef`.
            unsafe {
                let raw = CGImageSourceCopyPropertiesAtIndex(&self.0, index, core::ptr::null())?;
                Some(CFRetained::from_raw(raw))
            }
        }
    }

    pub(super) fn cf_dict_get(dict: &CFDictionary, key: &str) -> Option<CFRetained<CFType>> {
        let cf_key = CFString::from_str(key);
        // SAFETY: ImageIO property dictionaries store `CFString` keys and `CFType` values;
        // `CFDictionary::get` retains the looked-up object before returning it.
        unsafe { dict.cast_unchecked::<CFString, CFType>() }.get(&cf_key)
    }

    /// CoreGraphics coordinates are exact for all supported image dimensions.
    pub(super) fn cg_size(w: usize, h: usize) -> Option<(f64, f64)> {
        Some((f64::from(u32::try_from(w).ok()?), f64::from(u32::try_from(h).ok()?)))
    }

    #[inline]
    pub(super) fn cg_rect(x: f64, y: f64, w: f64, h: f64) -> CGRect {
        CGRect { origin: CGPoint { x, y }, size: CGSize { width: w, height: h } }
    }

    fn with_bitmap(
        w: usize,
        h: usize,
        bpp: usize,
        space: &CGColorSpace,
        bitmap_info: u32,
        draw: impl FnOnce(&CGContext),
    ) -> Option<Vec<u8>> {
        let row_bytes = w.checked_mul(bpp)?;
        let total_bytes = row_bytes.checked_mul(h)?;
        if total_bytes == 0 || w > IMAGE_ATLAS_SIZE || h > IMAGE_ATLAS_SIZE {
            return None;
        }
        // SAFETY: Passing null lets CoreGraphics allocate, zero-initialize, and own
        // the backing buffer for the entire lifetime of `ctx`, even if `draw` retains `ctx`.
        let ctx = unsafe {
            CGBitmapContextCreate(
                core::ptr::null_mut(),
                w,
                h,
                8,
                row_bytes,
                Some(space),
                bitmap_info,
            )
        }?;
        draw(&ctx);
        let data = CGBitmapContextGetData(Some(&ctx)).cast::<u8>();
        let stride = CGBitmapContextGetBytesPerRow(Some(&ctx));
        if data.is_null() || stride < row_bytes {
            return None;
        }
        let src_len = stride.checked_mul(h)?;
        if isize::try_from(src_len).is_err() {
            return None;
        }
        let mut buf = Vec::<u8>::new();
        buf.try_reserve_exact(total_bytes).ok()?;
        // SAFETY: `ctx` is still live, `data` is CoreGraphics's non-null backing
        // buffer of `h` rows with `stride >= row_bytes` bytes per row, and `src_len`
        // was checked against `usize` overflow.
        let src = unsafe { core::slice::from_raw_parts(data, src_len) };
        if stride == row_bytes {
            buf.extend_from_slice(src);
        } else {
            for row in src.chunks_exact(stride) {
                buf.extend_from_slice(row.get(..row_bytes)?);
            }
        }
        drop(ctx);
        Some(buf)
    }

    pub(crate) fn with_rgba_bitmap(
        w: usize,
        h: usize,
        draw: impl FnOnce(&CGContext),
    ) -> Option<Vec<u8>> {
        let space = CGColorSpace::new_device_rgb()?;
        let mut rgba = with_bitmap(w, h, 4, &space, RGBA8_PREMUL_LAST, draw)?;
        unpremultiply_rgba(&mut rgba);
        Some(rgba)
    }

    pub(crate) fn with_gray_bitmap(
        w: usize,
        h: usize,
        draw: impl FnOnce(&CGContext),
    ) -> Option<Vec<u8>> {
        let space = CGColorSpace::new_device_gray()?;
        with_bitmap(w, h, 1, &space, ALPHA_ONLY, draw)
    }

    #[derive(Clone, Copy)]
    pub(super) enum FontSpec<'a> {
        Ui { bold: bool },
        Named(&'a str),
        Bytes(&'a [u8]),
    }

    pub(super) fn make_ct_font(spec: FontSpec<'_>, size: f64) -> Option<CFRetained<CTFont>> {
        if !size.is_finite() || size <= 0.0 {
            return None;
        }
        match spec {
            FontSpec::Bytes(bytes) => {
                let cf_data = CFData::from_bytes(bytes);
                let provider = CGDataProvider::with_cf_data(Some(&cf_data))?;
                let cg_font = CGFont::with_data_provider(&provider)?;
                // SAFETY: `cg_font` is a valid `CGFont`; null transform and descriptor are valid.
                Some(unsafe { CTFont::with_graphics_font(&cg_font, size, core::ptr::null(), None) })
            }
            FontSpec::Named(name) => {
                let cf_name = CFString::from_str(name);
                // SAFETY: `cf_name` is a valid `CFString`; null transform is valid.
                Some(unsafe { CTFont::with_name(&cf_name, size, core::ptr::null()) })
            }
            FontSpec::Ui { bold } => {
                let ui_type = if bold {
                    CTFontUIFontType::EmphasizedSystem
                } else {
                    CTFontUIFontType::System
                };
                // SAFETY: `ui_type` is a valid `CTFontUIFontType`; `None` selects default language.
                unsafe { CTFont::new_ui_font_for_language(ui_type, size, None) }
            }
        }
    }

    pub(super) struct MeasuredLine {
        pub line: CFRetained<CTLine>,
        pub width: f64,
        pub ascent: f64,
        pub descent: f64,
    }

    pub(super) enum LineStyle<'a> {
        Colored(&'a CGColor),
        LigatureFromContext(i32),
    }

    pub(super) fn make_ct_line(
        text: &str,
        font: &CTFont,
        style: LineStyle<'_>,
    ) -> Option<MeasuredLine> {
        let cf_text = CFString::from_str(text);
        // SAFETY: CoreText attribute key statics are immutable framework constants; `cf_text`,
        // `attrs`, `attr_s`, and `line` are valid CF/CT objects for the duration of each call.
        unsafe {
            let attrs = match style {
                LineStyle::Colored(color) => CFDictionary::<CFString, CFType>::from_slices(
                    &[kCTFontAttributeName, kCTForegroundColorAttributeName],
                    &[AsRef::<CFType>::as_ref(font), AsRef::<CFType>::as_ref(color)],
                ),
                LineStyle::LigatureFromContext(lig) => {
                    let lig_num = CFNumber::new_i32(lig);
                    let cf_true = CFBoolean::new(true);
                    CFDictionary::<CFString, CFType>::from_slices(
                        &[
                            kCTFontAttributeName,
                            kCTLigatureAttributeName,
                            kCTForegroundColorFromContextAttributeName,
                        ],
                        &[
                            AsRef::<CFType>::as_ref(font),
                            AsRef::<CFType>::as_ref(&*lig_num),
                            AsRef::<CFType>::as_ref(cf_true),
                        ],
                    )
                }
            };
            let attr_s = CFAttributedString::new(None, Some(&cf_text), Some(attrs.as_opaque()))?;
            let line = CTLine::with_attributed_string(&attr_s);
            let (mut ascent, mut descent, mut leading) = (0.0f64, 0.0f64, 0.0f64);
            let width = line.typographic_bounds(&mut ascent, &mut descent, &mut leading);
            Some(MeasuredLine { line, width, ascent, descent })
        }
    }

    pub(super) fn draw_ct_line(line: &CTLine, ctx: &CGContext) {
        // SAFETY: `line` and `ctx` are live, valid CoreText/CoreGraphics objects.
        unsafe { line.draw(ctx) };
    }

    pub(super) fn ct_line_glyph_ids(line: &CTLine, cap: usize) -> Vec<u16> {
        let mut shaped_gids: Vec<u16> = Vec::with_capacity(cap.min(64));
        // SAFETY: `CTLine::glyph_runs` returns a `CFArray` of `CTRun` objects; each run's glyph
        // count is checked to be `1..=8`, matching the 8-element stack buffer `gbuf`.
        unsafe {
            let runs = line.glyph_runs();
            let typed_runs = runs.cast_unchecked::<CTRun>();
            for run in typed_runs.iter() {
                let gc = run.glyph_count();
                if (1..=8).contains(&gc) {
                    let mut gbuf = [0u16; 8];
                    if let Some(dst) = NonNull::new(gbuf.as_mut_ptr()) {
                        run.glyphs(CFRange { location: 0, length: gc }, dst);
                        if let Ok(count) = usize::try_from(gc) {
                            shaped_gids.extend(gbuf.iter().take(count).copied());
                        }
                    }
                }
            }
        }
        shaped_gids
    }

    pub(super) fn unpremultiply_rgba(rgba: &mut [u8]) {
        for px in rgba.chunks_exact_mut(4) {
            let [red, green, blue, alpha] = px else { break };
            let a = u32::from(*alpha);
            if a < 255 {
                for channel in [red, green, blue] {
                    *channel = if a == 0 {
                        0
                    } else {
                        u8::try_from((u32::from(*channel) * 255 + a / 2) / a).unwrap_or(u8::MAX)
                    };
                }
            }
        }
    }
}

#[cfg(target_os = "macos")]
fn decode_cg_image_dims(bytes: &[u8]) -> Option<(u32, u32)> {
    use mac_imageio::ImageSource;
    let src = ImageSource::from_bytes(bytes)?;
    src.frame_dims(0)
}

#[cfg(target_os = "macos")]
fn read_frame_delay_ms(src: &mac_imageio::ImageSource, idx: usize) -> u64 {
    use mac_imageio::{CFDictionary, CFNumber, cf_dict_get};
    let Some(dict) = src.frame_properties(idx) else {
        return 83;
    };
    let containers = ["{AVIS}", "{WebP}", "{GIF}", "{HEICS}", "{PNG}"];
    let delay_keys = ["UnclampedDelayTime", "DelayTime"];

    for cname in containers {
        let Some(sub_val) = cf_dict_get(&dict, cname) else { continue };
        let Ok(sub) = sub_val.downcast::<CFDictionary>() else { continue };
        for dname in delay_keys {
            let Some(num_val) = cf_dict_get(&sub, dname) else { continue };
            let Ok(num) = num_val.downcast::<CFNumber>() else { continue };
            if let Some(secs) = num.as_f64().filter(|s| s.is_finite()).filter(|s| *s > 0.005) {
                let delay = crate::pixel_count((secs * 1000.0).round().clamp(12.0, 5000.0));
                return u64::try_from(delay).unwrap_or(5000);
            }
        }
    }
    83
}

#[cfg(target_os = "macos")]
fn decode_frame_rgba(
    src: &mac_imageio::ImageSource,
    frame_idx: usize,
    dst_w: usize,
    dst_h: usize,
) -> Option<Vec<u8>> {
    use mac_imageio::{CGContext, CGInterpolationQuality, cg_rect, cg_size};
    let img = src.frame_image(frame_idx)?;
    let (width, height) = cg_size(dst_w, dst_h)?;
    with_rgba_bitmap(dst_w, dst_h, |ctx| {
        CGContext::set_interpolation_quality(Some(ctx), CGInterpolationQuality::High);
        CGContext::draw_image(Some(ctx), cg_rect(0.0, 0.0, width, height), Some(&img));
    })
}

/// Apply an antialiased SDF circular alpha mask to a straight-RGBA8 square bitmap so GitHub
/// user avatars render as crisp Retina circles in Metal without extra shader permutations.
#[cfg(target_os = "macos")]
fn apply_circle_mask_rgba(rgba: &mut [u8], w: usize, h: usize) {
    let Some(row_bytes) = w.checked_mul(4) else { return };
    if row_bytes == 0 || h == 0 || row_bytes.checked_mul(h) != Some(rgba.len()) {
        return;
    }
    let cx = crate::count_f32(w) * 0.5;
    let cy = crate::count_f32(h) * 0.5;
    let r = cx.min(cy) - 0.5;
    for (y, row) in rgba.chunks_exact_mut(row_bytes).enumerate() {
        let dy = (crate::count_f32(y) + 0.5) - cy;
        for (x, px) in row.chunks_exact_mut(4).enumerate() {
            let dx = (crate::count_f32(x) + 0.5) - cx;
            let dist = (dx * dx + dy * dy).sqrt();
            let cov = (r + 0.75 - dist).clamp(0.0, 1.0);
            if let Some(alpha) = px.last_mut() {
                let masked = crate::pixel_count((f32::from(*alpha) * cov).round());
                *alpha = u8::try_from(masked).unwrap_or(u8::MAX);
            }
        }
    }
}

/// Render an SVG file (`<style>` CSS classes, `<rect>`, `<line>`, `<circle>`, `<path>`, `<text>`)
/// natively via CoreGraphics + CoreText at Retina resolution (`dst_w x dst_h`).
#[cfg(target_os = "macos")]
fn decode_svg_rgba(path: &Path, dst_w: usize, dst_h: usize) -> Option<Vec<u8>> {
    use mac_imageio::{CGContext, CGLineCap, CGLineJoin, cg_rect, cg_size};
    let svg = String::from_utf8(read_image(path)?).ok()?;
    if dst_w == 0 || dst_h == 0 {
        return None;
    }
    let (width, height) = cg_size(dst_w, dst_h)?;
    let (vb_w, vb_h) = parse_svg_dims(&svg)
        .map(|(w, h)| (f64::from(w), f64::from(h)))
        .unwrap_or((width, height));
    let sx = width / vb_w.max(1.0);
    let sy = height / vb_h.max(1.0);

    // 1. Parse `<style>` CSS rules (e.g. `.s0{stroke:#3987e5}`, `text{fill:#f0f6fc}`, `.b{font-weight:600}`).
    let mut css: HashMap<String, HashMap<String, String>> = HashMap::new();
    if let Some((body, _)) = svg.split_once("<style")
        .and_then(|(_, tail)| tail.split_once('>'))
        .and_then(|(_, tail)| tail.split_once("</style>"))
    {
        // A comma-separated selector list replicates the declarations for every selector.
        let mut css_budget = 4usize * 1024 * 1024;
        for rule in body.split('}') {
            if let Some((sel_raw, decls)) = rule.split_once('{') {
                let mut map = HashMap::new();
                for decl in decls.split(';') {
                    if let Some((k, v)) = decl.split_once(':') {
                        map.insert(k.trim().to_ascii_lowercase(), v.trim().to_owned());
                    }
                }
                for sel in sel_raw.split(',') {
                    let s = sel.trim();
                    if !s.is_empty() {
                        css_budget = css_budget.checked_sub(decls.len().saturating_add(64))?;
                        css.entry(s.to_owned()).or_default().extend(map.clone());
                    }
                }
            }
        }
    }

    with_rgba_bitmap(dst_w, dst_h, |ctx| {
        // Subtle dark chart backdrop for transparent benchmark SVGs.
        CGContext::set_should_antialias(Some(ctx), true);
        CGContext::set_rgb_fill_color(
            Some(ctx),
            f64::from(0x13u8) / 255.0,
            f64::from(0x14u8) / 255.0,
            f64::from(0x18u8) / 255.0,
            1.0,
        );
        CGContext::add_rect(Some(ctx), cg_rect(0.0, 0.0, width, height));
        CGContext::fill_path(Some(ctx));

        let resolve_prop = |tag: &str, attrs: &HashMap<String, String>, prop: &str| -> Option<String> {
            if let Some(v) = attrs.get(prop) {
                return Some(v.clone());
            }
            if let Some(style) = attrs.get("style") {
                for decl in style.split(';') {
                    if let Some((k, v)) = decl.split_once(':') {
                        if k.trim().eq_ignore_ascii_case(prop) {
                            return Some(v.trim().to_owned());
                        }
                    }
                }
            }
            let mut found = css.get(tag).and_then(|m| m.get(prop)).cloned();
            if let Some(classes) = attrs.get("class") {
                for cls in classes.split_whitespace() {
                    let key = format!(".{cls}");
                    if let Some(v) = css.get(&key).and_then(|m| m.get(prop)) {
                        found = Some(v.clone());
                    }
                }
            }
            found
        };

        let parse_color = |raw: &str| -> Option<[f64; 4]> {
            let s = raw.trim();
            if s.eq_ignore_ascii_case("none") || s.eq_ignore_ascii_case("transparent") {
                return None;
            }
            let hex = s.strip_prefix('#')?;
            match hex.len() {
                3 => {
                    let digit = |at: usize| blaze_hex::nibble(*hex.as_bytes().get(at)?).map(|d| d * 17);
                    let (r, g, b) = (digit(0)?, digit(1)?, digit(2)?);
                    Some([f64::from(r) / 255.0, f64::from(g) / 255.0, f64::from(b) / 255.0, 1.0])
                }
                6 => {
                    let [r, g, b] = blaze_hex::decode_array::<3>(hex.as_bytes()).ok()?;
                    Some([f64::from(r) / 255.0, f64::from(g) / 255.0, f64::from(b) / 255.0, 1.0])
                }
                8 => {
                    let [r, g, b, a] = blaze_hex::decode_array::<4>(hex.as_bytes()).ok()?;
                    Some([
                        f64::from(r) / 255.0,
                        f64::from(g) / 255.0,
                        f64::from(b) / 255.0,
                        f64::from(a) / 255.0,
                    ])
                }
                _ => None,
            }
        };

        let mut tok = blaze_html::Tokenizer::new(&svg);
        let alloc = blaze_own::Alloc::global();
        let mut in_text: Option<HashMap<String, String>> = None;
        let mut text_buf = blaze_sh::Scoped::new(blaze_own::cap::String::new(), alloc);
        let mut skip_style = false;

        while let Some(token) = (with alloc = alloc { tok.next_token(24) }) {
            match token {
                blaze_html::Token::StartTag { name, attrs, self_closing } => {
                    let attrs = blaze_sh::Scoped::new(attrs, alloc);
                    let tag = name.to_ascii_lowercase();
                    if tag == "style" || tag == "title" || tag == "defs" {
                        if !self_closing {
                            skip_style = true;
                        }
                        continue;
                    }
                    if skip_style {
                        continue;
                    }
                    let mut amap = HashMap::new();
                    for a in &attrs {
                        amap.insert(a.name.to_ascii_lowercase(), a.value.to_owned());
                    }
                    match tag.as_str() {
                        "text" => {
                            in_text = Some(amap);
                            text_buf.inner_mut().clear();
                        }
                        "rect" => {
                            let rx = amap.get("x").and_then(|v| v.parse::<f64>().ok()).unwrap_or(0.0);
                            let ry = amap.get("y").and_then(|v| v.parse::<f64>().ok()).unwrap_or(0.0);
                            let rw = amap.get("width").and_then(|v| v.parse::<f64>().ok()).unwrap_or(0.0);
                            let rh = amap.get("height").and_then(|v| v.parse::<f64>().ok()).unwrap_or(0.0);
                            if rw > 0.0 && rh > 0.0 {
                                let y_cg = height - (ry + rh) * sy;
                                let r = cg_rect(rx * sx, y_cg, rw * sx, rh * sy);
                                if let Some([red, green, blue, alpha]) = resolve_prop("rect", &amap, "fill").as_deref().and_then(parse_color) {
                                    CGContext::set_rgb_fill_color(Some(ctx), red, green, blue, alpha);
                                    CGContext::add_rect(Some(ctx), r);
                                    CGContext::fill_path(Some(ctx));
                                }
                                if let Some([red, green, blue, alpha]) = resolve_prop("rect", &amap, "stroke").as_deref().and_then(parse_color) {
                                    let sw = resolve_prop("rect", &amap, "stroke-width")
                                        .and_then(|v| v.parse::<f64>().ok())
                                        .unwrap_or(1.0);
                                    CGContext::set_rgb_stroke_color(Some(ctx), red, green, blue, alpha);
                                    CGContext::set_line_width(Some(ctx), sw * sx);
                                    CGContext::add_rect(Some(ctx), r);
                                    CGContext::stroke_path(Some(ctx));
                                }
                            }
                        }
                        "line" => {
                            let x1 = amap.get("x1").and_then(|v| v.parse::<f64>().ok()).unwrap_or(0.0);
                            let y1 = amap.get("y1").and_then(|v| v.parse::<f64>().ok()).unwrap_or(0.0);
                            let x2 = amap.get("x2").and_then(|v| v.parse::<f64>().ok()).unwrap_or(0.0);
                            let y2 = amap.get("y2").and_then(|v| v.parse::<f64>().ok()).unwrap_or(0.0);
                            if let Some([red, green, blue, alpha]) = resolve_prop("line", &amap, "stroke").as_deref().and_then(parse_color) {
                                let sw = resolve_prop("line", &amap, "stroke-width")
                                    .and_then(|v| v.parse::<f64>().ok())
                                    .unwrap_or(1.0);
                                CGContext::set_rgb_stroke_color(Some(ctx), red, green, blue, alpha);
                                CGContext::set_line_width(Some(ctx), (sw * sx).max(1.0));
                                CGContext::begin_path(Some(ctx));
                                CGContext::move_to_point(Some(ctx), x1 * sx, height - y1 * sy);
                                CGContext::add_line_to_point(Some(ctx), x2 * sx, height - y2 * sy);
                                CGContext::stroke_path(Some(ctx));
                            }
                        }
                        "circle" => {
                            let cx = amap.get("cx").and_then(|v| v.parse::<f64>().ok()).unwrap_or(0.0);
                            let cy = amap.get("cy").and_then(|v| v.parse::<f64>().ok()).unwrap_or(0.0);
                            let rad = amap.get("r").and_then(|v| v.parse::<f64>().ok()).unwrap_or(0.0);
                            if rad > 0.0 {
                                let rect = cg_rect(
                                    (cx - rad) * sx,
                                    height - (cy + rad) * sy,
                                    rad * 2.0 * sx,
                                    rad * 2.0 * sy,
                                );
                                if let Some([red, green, blue, alpha]) = resolve_prop("circle", &amap, "fill").as_deref().and_then(parse_color) {
                                    CGContext::set_rgb_fill_color(Some(ctx), red, green, blue, alpha);
                                    CGContext::add_ellipse_in_rect(Some(ctx), rect);
                                    CGContext::fill_path(Some(ctx));
                                }
                                if let Some([red, green, blue, alpha]) = resolve_prop("circle", &amap, "stroke").as_deref().and_then(parse_color) {
                                    let sw = resolve_prop("circle", &amap, "stroke-width")
                                        .and_then(|v| v.parse::<f64>().ok())
                                        .unwrap_or(1.0);
                                    CGContext::set_rgb_stroke_color(Some(ctx), red, green, blue, alpha);
                                    CGContext::set_line_width(Some(ctx), sw * sx);
                                    CGContext::add_ellipse_in_rect(Some(ctx), rect);
                                    CGContext::stroke_path(Some(ctx));
                                }
                            }
                        }
                        "path" => {
                            if let Some(d) = amap.get("d") {
                                let fill_c = resolve_prop("path", &amap, "fill")
                                    .as_deref()
                                    .and_then(parse_color);
                                let stroke_c = resolve_prop("path", &amap, "stroke")
                                    .as_deref()
                                    .and_then(parse_color);
                                let sw = resolve_prop("path", &amap, "stroke-width")
                                    .and_then(|v| v.parse::<f64>().ok())
                                    .unwrap_or(1.5);
                                if let Some([red, green, blue, alpha]) = fill_c {
                                    CGContext::set_rgb_fill_color(Some(ctx), red, green, blue, alpha);
                                    trace_svg_path(ctx, d, sx, sy, height);
                                    CGContext::fill_path(Some(ctx));
                                }
                                if let Some([red, green, blue, alpha]) = stroke_c {
                                    CGContext::set_rgb_stroke_color(Some(ctx), red, green, blue, alpha);
                                    CGContext::set_line_width(Some(ctx), (sw * sx).max(1.0));
                                    CGContext::set_line_cap(Some(ctx), CGLineCap::Round);
                                    CGContext::set_line_join(Some(ctx), CGLineJoin::Round);
                                    trace_svg_path(ctx, d, sx, sy, height);
                                    CGContext::stroke_path(Some(ctx));
                                }
                            }
                        }
                        _ => {}
                    }
                }
                blaze_html::Token::Text(t) => {
                    if in_text.is_some() && !skip_style {
                        with alloc = alloc {
                            blaze_html::entities::decode_entities_into(t, text_buf.inner_mut());
                        }
                    }
                }
                blaze_html::Token::EndTag { name } => {
                    let tag = name.to_ascii_lowercase();
                    if tag == "style" || tag == "title" || tag == "defs" {
                        skip_style = false;
                        continue;
                    }
                    if tag == "text" {
                        let Some(amap) = in_text.take() else { continue };
                        let label = text_buf.as_str().trim();
                        if !label.is_empty() {
                            let tx = amap.get("x").and_then(|v| v.parse::<f64>().ok()).unwrap_or(0.0);
                            let ty = amap.get("y").and_then(|v| v.parse::<f64>().ok()).unwrap_or(0.0);
                            let fs = resolve_prop("text", &amap, "font-size")
                                .and_then(|v| v.trim_end_matches("px").parse::<f64>().ok())
                                .unwrap_or(12.0);
                            let bold = resolve_prop("text", &amap, "font-weight")
                                .is_some_and(|v| v == "bold" || v.parse::<u32>().is_ok_and(|w| w >= 600));
                            let col = resolve_prop("text", &amap, "fill")
                                .as_deref()
                                .and_then(parse_color)
                                .unwrap_or([0.94, 0.96, 0.99, 1.0]);
                            let anchor = resolve_prop("text", &amap, "text-anchor")
                                .unwrap_or_default();
                            draw_svg_text(
                                ctx,
                                label,
                                tx * sx,
                                height - ty * sy,
                                (fs * sy).clamp(8.0, 1024.0),
                                bold,
                                col,
                                &anchor,
                            );
                        }
                        text_buf.inner_mut().clear();
                    }
                }
                blaze_html::Token::Comment(_) | blaze_html::Token::Doctype(_) => {}
            }
        }
    })
}

#[cfg(target_os = "macos")]
fn draw_svg_text(
    ctx: &mac_imageio::CGContext,
    text: &str,
    x: f64,
    y_baseline: f64,
    px_size: f64,
    bold: bool,
    col: [f64; 4],
    anchor: &str,
) {
    use mac_imageio::{CGColor, CGContext, FontSpec, LineStyle, draw_ct_line, make_ct_font, make_ct_line};
    let Some(font) = make_ct_font(FontSpec::Ui { bold }, px_size) else {
        return;
    };
    let [red, green, blue, alpha] = col;
    let cg_col = CGColor::new_generic_rgb(red, green, blue, alpha);
    let Some(measured) = make_ct_line(text, &font, LineStyle::Colored(&cg_col)) else {
        return;
    };
    let draw_x = if anchor.eq_ignore_ascii_case("end") {
        x - measured.width
    } else if anchor.eq_ignore_ascii_case("middle") {
        x - measured.width * 0.5
    } else {
        x
    };
    CGContext::save_g_state(Some(ctx));
    CGContext::set_text_position(Some(ctx), draw_x, y_baseline);
    draw_ct_line(&measured.line, ctx);
    CGContext::restore_g_state(Some(ctx));
}

#[cfg(target_os = "macos")]
fn trace_svg_path(
    ctx: &mac_imageio::CGContext,
    d: &str,
    sx: f64,
    sy: f64,
    dst_h: f64,
) {
    use mac_imageio::CGContext;
    CGContext::begin_path(Some(ctx));
    let bytes = d.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut cmd = b' ';
    let mut cx = 0.0f64;
    let mut cy = 0.0f64;
    let mut start_x = 0.0f64;
    let mut start_y = 0.0f64;

    let skip_sep = |idx: &mut usize| {
        while bytes.get(*idx).is_some_and(|&b| b.is_ascii_whitespace() || b == b',') {
            *idx += 1;
        }
    };
    let read_num = |idx: &mut usize| -> Option<f64> {
        skip_sep(idx);
        let s0 = *idx;
        if matches!(bytes.get(*idx).copied(), Some(b'+' | b'-')) {
            *idx += 1;
        }
        let mut saw_dot = false;
        while let Some(&b) = bytes.get(*idx) {
            if b.is_ascii_digit() {
                *idx += 1;
            } else if b == b'.' && !saw_dot {
                saw_dot = true;
                *idx += 1;
            } else if matches!(b, b'e' | b'E') && *idx > s0 {
                *idx += 1;
                if matches!(bytes.get(*idx).copied(), Some(b'+' | b'-')) {
                    *idx += 1;
                }
            } else {
                break;
            }
        }
        d.get(s0..*idx)?.parse::<f64>().ok().filter(|value| value.is_finite())
    };

    while i < len {
        skip_sep(&mut i);
        let Some(&byte) = bytes.get(i) else { break };
        if byte.is_ascii_alphabetic() {
            cmd = byte;
            i += 1;
        }
        match cmd {
            b'M' | b'm' => {
                let Some(nx) = read_num(&mut i) else { break };
                let Some(ny) = read_num(&mut i) else { break };
                if cmd == b'm' {
                    cx += nx;
                    cy += ny;
                } else {
                    cx = nx;
                    cy = ny;
                }
                start_x = cx;
                start_y = cy;
                CGContext::move_to_point(Some(ctx), cx * sx, dst_h - cy * sy);
                cmd = if cmd == b'm' { b'l' } else { b'L' };
            }
            b'L' | b'l' => {
                let Some(nx) = read_num(&mut i) else { break };
                let Some(ny) = read_num(&mut i) else { break };
                if cmd == b'l' {
                    cx += nx;
                    cy += ny;
                } else {
                    cx = nx;
                    cy = ny;
                }
                CGContext::add_line_to_point(Some(ctx), cx * sx, dst_h - cy * sy);
            }
            b'H' | b'h' => {
                let Some(nx) = read_num(&mut i) else { break };
                if cmd == b'h' { cx += nx; } else { cx = nx; }
                CGContext::add_line_to_point(Some(ctx), cx * sx, dst_h - cy * sy);
            }
            b'V' | b'v' => {
                let Some(ny) = read_num(&mut i) else { break };
                if cmd == b'v' { cy += ny; } else { cy = ny; }
                CGContext::add_line_to_point(Some(ctx), cx * sx, dst_h - cy * sy);
            }
            b'C' | b'c' => {
                let (Some(x1), Some(y1), Some(x2), Some(y2), Some(x), Some(y)) = (
                    read_num(&mut i),
                    read_num(&mut i),
                    read_num(&mut i),
                    read_num(&mut i),
                    read_num(&mut i),
                    read_num(&mut i),
                ) else {
                    break;
                };
                let (ax1, ay1, ax2, ay2, ax, ay) = if cmd == b'c' {
                    (cx + x1, cy + y1, cx + x2, cy + y2, cx + x, cy + y)
                } else {
                    (x1, y1, x2, y2, x, y)
                };
                cx = ax;
                cy = ay;
                CGContext::add_curve_to_point(
                    Some(ctx),
                    ax1 * sx,
                    dst_h - ay1 * sy,
                    ax2 * sx,
                    dst_h - ay2 * sy,
                    ax * sx,
                    dst_h - ay * sy,
                );
            }
            b'Q' | b'q' => {
                let (Some(x1), Some(y1), Some(x), Some(y)) = (
                    read_num(&mut i),
                    read_num(&mut i),
                    read_num(&mut i),
                    read_num(&mut i),
                ) else {
                    break;
                };
                let (ax1, ay1, ax, ay) = if cmd == b'q' {
                    (cx + x1, cy + y1, cx + x, cy + y)
                } else {
                    (x1, y1, x, y)
                };
                cx = ax;
                cy = ay;
                CGContext::add_quad_curve_to_point(
                    Some(ctx),
                    ax1 * sx,
                    dst_h - ay1 * sy,
                    ax * sx,
                    dst_h - ay * sy,
                );
            }
            b'Z' | b'z' => {
                cx = start_x;
                cy = start_y;
                CGContext::close_path(Some(ctx));
                // Z takes no arguments. A stray number must not repeat Z forever.
                cmd = b' ';
            }
            _ => break,
        }
    }
}

#[cfg(target_os = "macos")]
enum AnimBackend {
    /// Stateful 60fps AVIF sequence (`avis`) decoded sequentially via macOS WebCore `dav1d`
    /// on a dedicated background thread with recycled zero-allocation RGBA8 buffers!
    AvifDav1d(crate::avif_dav1d::AvifStreamer),
    /// Compact animations (e.g. 32-frame Blaze fire WebP): lazily decoded once into RAM cache.
    Cached {
        src: mac_imageio::ImageSource,
        frames: Vec<Option<Vec<u8>>>,
    },
    /// Fallback background streamer for large non-AVIF multi-frame animations (e.g. huge GIFs).
    Streamed {
        req_tx: std::sync::mpsc::SyncSender<usize>,
        frame_rx: std::sync::mpsc::Receiver<(usize, Vec<u8>)>,
        in_flight: Option<usize>,
    },
}

#[cfg(target_os = "macos")]
struct AnimatedSource {
    frame_ends_ms: Vec<u64>,
    total_ms: u64,
    last_frame: usize,
    backend: AnimBackend,
}

#[cfg(target_os = "macos")]
struct AtlasEntry {
    slot: ImageSlot,
    anim: Option<AnimatedSource>,
}

#[cfg(target_os = "macos")]
impl AnimatedSource {
    fn frame_at(&self, now_ms: u64) -> Option<usize> {
        if self.total_ms == 0 || self.frame_ends_ms.is_empty() {
            return None;
        }
        let t = now_ms % self.total_ms;
        Some(self.frame_ends_ms.partition_point(|&end| end <= t).min(self.frame_ends_ms.len() - 1))
    }
}

/// Shelf-packed GPU RGBA8 image atlas supporting static & live animated (`webp`, `avif`, `gif`,
/// `png`, `jpg`, `svg`) Markdown/HTML images.
///
/// Keyed strictly by file path (not pixel size!) so live window resizes NEVER re-read files,
/// re-decode images, or restart animation workers — Metal's bilinear sampler scales quads at 120fps.
#[cfg(target_os = "macos")]
pub struct ImageAtlas {
    scale: f64,
    entries: HashMap<String, Option<AtlasEntry>>,
    next_x: usize,
    next_y: usize,
    row_h: usize,
    pub pending: Vec<(ImageSlot, Vec<u8>)>,
    pending_recycle: Vec<(String, ImageSlot, Vec<u8>)>,
}

#[cfg(target_os = "macos")]
impl ImageAtlas {
    pub fn new(scale: f64) -> Self {
        Self {
            scale: scale.max(1.0),
            entries: HashMap::new(),
            next_x: 0,
            next_y: 0,
            row_h: 0,
            pending: Vec::new(),
            pending_recycle: Vec::new(),
        }
    }

    pub fn set_scale(&mut self, scale: f64) {
        let s = scale.max(1.0);
        if (s - self.scale).abs() > f64::EPSILON {
            self.scale = s;
            self.entries.clear();
            self.next_x = 0;
            self.next_y = 0;
            self.row_h = 0;
            self.pending.clear();
            self.pending_recycle.clear();
        }
    }

    /// Upload all pending frames via `upload` and recycle streamed RGBA8 buffers back to their
    /// background decoders (zero per-frame heap allocation!).
    pub fn drain_pending_into(&mut self, mut upload: impl FnMut(ImageSlot, &[u8])) {
        for (slot, bytes) in self.pending.drain(..) {
            upload(slot, &bytes);
        }
        for (path, slot, bytes) in self.pending_recycle.drain(..) {
            upload(slot, &bytes);
            let Some(Some(entry)) = self.entries.get(&path) else { continue };
            let Some(anim) = entry.anim.as_ref() else { continue };
            if let AnimBackend::AvifDav1d(streamer) = &anim.backend {
                streamer.recycle(bytes);
            }
        }
    }

    /// Fast O(N_loaded) check whether ANY loaded animated image actually has a new frame ready
    /// to present at `now_ms` (avoids needless full-scene redraws between animation frames!).
    pub fn has_ready_animation_frame(&self, now_ms: u64) -> bool {
        for entry in self.entries.values().flatten() {
            let Some(anim) = entry.anim.as_ref() else {
                continue;
            };
            match &anim.backend {
                AnimBackend::AvifDav1d(streamer) => {
                    if streamer.has_ready_frame() {
                        return true;
                    }
                }
                AnimBackend::Cached { .. } | AnimBackend::Streamed { .. } => {
                    if anim.frame_at(now_ms).is_some_and(|idx| idx != anim.last_frame) {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn alloc_slot(&mut self, w_px: usize, h_px: usize) -> Option<ImageSlot> {
        let pad = 2usize;
        if w_px == 0 || h_px == 0 || w_px > IMAGE_ATLAS_SIZE - pad || h_px > IMAGE_ATLAS_SIZE - pad {
            return None;
        }
        if self.next_x + w_px + pad > IMAGE_ATLAS_SIZE {
            self.next_x = 0;
            self.next_y += self.row_h + pad;
            self.row_h = 0;
        }
        if self.next_y + h_px + pad > IMAGE_ATLAS_SIZE {
            self.entries.clear();
            self.next_x = 0;
            self.next_y = 0;
            self.row_h = 0;
        }
        let slot = ImageSlot { x: self.next_x, y: self.next_y, w: w_px, h: h_px };
        self.next_x += w_px + pad;
        self.row_h = self.row_h.max(h_px);
        Some(slot)
    }

    fn choose_decode_dims(&self, path: &Path, req_w: usize, req_h: usize, max_w: usize, max_h: usize) -> (usize, usize) {
        if let Some((nw, nh)) = probe_image_size(path).filter(|&(w, h)| w.min(h) > 0) {
            let (mut w, mut h) = (f64::from(nw), f64::from(nh));
            let limit_w = f64::from(crate::count_f32(max_w));
            let limit_h = f64::from(crate::count_f32(max_h));
            // SVGs scale cleanly to crisp Retina resolution.
            if is_svg_path(path) {
                w = (w * self.scale).min(limit_w);
                h = (h * self.scale).min(limit_h);
            }
            if w > limit_w {
                h *= limit_w / w;
                w = limit_w;
            }
            if h > limit_h {
                w *= limit_h / h;
                h = limit_h;
            }
            return (crate::pixel_count(w.round()).clamp(1, max_w), crate::pixel_count(h.round()).clamp(1, max_h));
        }
        (req_w.clamp(1, max_w), req_h.clamp(1, max_h))
    }

    fn ensure_entry(
        &mut self,
        path: &str,
        w_px: usize,
        h_px: usize,
        circle: bool,
        now_ms: u64,
    ) -> Option<(ImageSlot, bool)> {
        let cache_key = if circle {
            format!("circle:{path}")
        } else {
            path.to_owned()
        };
        if !self.entries.contains_key(&cache_key) {
            let loaded = self.load_new_entry(Path::new(path), w_px, h_px, circle);
            self.entries.insert(cache_key.clone(), loaded);
        }
        let entry = self.entries.get_mut(&cache_key)?.as_mut()?;
        let slot = entry.slot;
        let mut is_animated = false;

        if let Some(anim) = entry.anim.as_mut() {
            is_animated = true;
            let target_frame = anim.frame_at(now_ms);
            match &mut anim.backend {
                AnimBackend::AvifDav1d(streamer) => {
                    if let Some((got_idx, bytes)) = streamer.poll_visible() {
                        self.pending_recycle.push((cache_key.clone(), slot, bytes));
                        anim.last_frame = got_idx;
                    }
                }
                AnimBackend::Cached { src, frames } => {
                    if let Some(frame_idx) = target_frame {
                        if frame_idx != anim.last_frame {
                            let frame = frames.get_mut(frame_idx)?;
                            if frame.is_none() {
                                *frame = decode_frame_rgba(src, frame_idx, slot.w, slot.h);
                            }
                            if let Some(bytes) = frame.as_ref() {
                                self.pending.push((slot, bytes.clone()));
                                anim.last_frame = frame_idx;
                            }
                        }
                    }
                }
                AnimBackend::Streamed { req_tx, frame_rx, in_flight } => {
                    if let Some(frame_idx) = target_frame {
                        let mut newest: Option<(usize, Vec<u8>)> = None;
                        while let Ok(done) = frame_rx.try_recv() {
                            if *in_flight == Some(done.0) {
                                *in_flight = None;
                            }
                            newest = Some(done);
                        }
                        if let Some((got_idx, bytes)) = newest {
                            self.pending.push((slot, bytes));
                            anim.last_frame = got_idx;
                        }
                        if frame_idx != anim.last_frame && *in_flight != Some(frame_idx) {
                            if req_tx.try_send(frame_idx).is_ok() {
                                *in_flight = Some(frame_idx);
                            }
                        }
                    }
                }
            }
        }
        Some((slot, is_animated))
    }

    fn load_new_entry(
        &mut self,
        path: &Path,
        req_w: usize,
        req_h: usize,
        circle: bool,
    ) -> Option<AtlasEntry> {
        if is_svg_path(path) {
            let (dw, dh) = self.choose_decode_dims(path, req_w, req_h, 1600, 1100);
            let rgba = decode_svg_rgba(path, dw, dh)?;
            let slot = self.alloc_slot(dw, dh)?;
            self.pending.push((slot, rgba));
            return Some(AtlasEntry { slot, anim: None });
        }

        let bytes = read_image(path)?;

        // Fast-path: multi-frame AVIF image sequences (`avis`) decoded sequentially at 60fps via
        // macOS WebCore's built-in `dav1d` (~1.2 ms/frame vs ImageIO's O(N^2) 140-400 ms/frame!).
        if let Some(seq) = crate::avif_dav1d::parse_avif_sequence(&bytes) {
            let (mut dw, mut dh) = (f64::from(seq.width), f64::from(seq.height));
            let max_w = 1280.0f64;
            let max_h = 720.0f64;
            if dw > max_w {
                dh *= max_w / dw;
                dw = max_w;
            }
            if dh > max_h {
                dw *= max_h / dh;
                dh = max_h;
            }
            let w_px = crate::pixel_count(dw.round().clamp(1.0, max_w));
            let h_px = crate::pixel_count(dh.round().clamp(1.0, max_h));
            if let Some((first_rgba, streamer)) =
                crate::avif_dav1d::AvifStreamer::start(bytes.clone(), seq, w_px, h_px)
            {
                let slot = self.alloc_slot(w_px, h_px)?;
                self.pending.push((slot, first_rgba));
                return Some(AtlasEntry {
                    slot,
                    anim: Some(AnimatedSource {
                        frame_ends_ms: Vec::new(),
                        total_ms: 0,
                        last_frame: 0,
                        backend: AnimBackend::AvifDav1d(streamer),
                    }),
                });
            }
        }

        let (w_px, h_px) = if circle {
            let side = req_w.max(req_h).clamp(16, 128);
            (side, side)
        } else {
            self.choose_decode_dims(path, req_w, req_h, 1440, 960)
        };

        use mac_imageio::ImageSource;
        let src = ImageSource::from_bytes(&bytes)?;
        let count = src.count();
        if count == 0 {
            return None;
        }
        let mut first_rgba = decode_frame_rgba(&src, 0, w_px, h_px)?;
        if circle {
            apply_circle_mask_rgba(&mut first_rgba, w_px, h_px);
        }
        let slot = self.alloc_slot(w_px, h_px)?;
        if count == 1 || circle {
            self.pending.push((slot, first_rgba));
            return Some(AtlasEntry { slot, anim: None });
        }

        // Multi-frame WebP/GIF animation (animated WebPs, `packages/shell/fixtures/readme-dark.gif`).
        let capped = count.min(600);
        let mut frame_ends_ms = Vec::with_capacity(capped);
        let mut total_ms = 0u64;
        for i in 0..capped {
            total_ms = total_ms.saturating_add(read_frame_delay_ms(&src, i));
            frame_ends_ms.push(total_ms);
        }
        let cache_enabled = capped <= 48 && w_px.checked_mul(h_px)? <= 1024 * 600;
        let backend = if cache_enabled {
            let mut frames = vec![None; capped];
            *frames.first_mut()? = Some(first_rgba.clone());
            AnimBackend::Cached { src, frames }
        } else {
            let (req_tx, req_rx) = std::sync::mpsc::sync_channel::<usize>(2);
            let (frame_tx, frame_rx) = std::sync::mpsc::sync_channel::<(usize, Vec<u8>)>(2);
            if let Err(error) = std::thread::Builder::new()
                .name("blaze-shell-anim".to_owned())
                .spawn(move || {
                    while let Ok(mut target_idx) = req_rx.recv() {
                        while let Ok(newer) = req_rx.try_recv() {
                            target_idx = newer;
                        }
                        if let Some(rgba) = decode_frame_rgba(&src, target_idx, w_px, h_px) {
                            if frame_tx.send((target_idx, rgba)).is_err() {
                                break;
                            }
                        }
                    }
                })
            {
                use std::io::Write;
                let _ = writeln!(std::io::stderr(), "blaze-shell: could not start animation decoder: {error}");
                self.pending.push((slot, first_rgba));
                return Some(AtlasEntry { slot, anim: None });
            }
            AnimBackend::Streamed { req_tx, frame_rx, in_flight: None }
        };
        self.pending.push((slot, first_rgba));
        Some(AtlasEntry {
            slot,
            anim: Some(AnimatedSource {
                frame_ends_ms,
                total_ms,
                last_frame: 0,
                backend,
            }),
        })
    }

    /// Convert visible [`ImageQuad`]s into GPU [`GlyphInst`] quads, culling offscreen images so
    /// scrolled-away animations (`packages/shell/fixtures/demo.avif`, etc.) do zero decoding & zero GPU upload!
    pub fn rasterize_quads(
        &mut self,
        quads: &[ImageQuad],
        now_ms: u64,
        viewport_h: f32,
    ) -> (Vec<GlyphInst>, bool) {
        let mut out = Vec::with_capacity(quads.len().min(4096));
        let mut any_anim = false;
        let inv = 1.0 / crate::count_f32(IMAGE_ATLAS_SIZE);
        for q in quads {
            // Viewport cull: never decode or upload offscreen images/animations!
            if q.y + q.h < -32.0 || q.y > viewport_h + 32.0 {
                continue;
            }
            let w_px = crate::pixel_count((f64::from(q.w) * self.scale).round().clamp(1.0, 1200.0));
            let h_px = crate::pixel_count((f64::from(q.h) * self.scale).round().clamp(1.0, 840.0));
            let Some((slot, is_anim)) = self.ensure_entry(&q.path, w_px, h_px, q.circle, now_ms) else {
                continue;
            };
            if is_anim {
                any_anim = true;
            }
            let u0 = crate::count_f32(slot.x) * inv;
            let v0 = crate::count_f32(slot.y) * inv;
            let u1 = crate::count_f32(slot.x + slot.w) * inv;
            let v1 = crate::count_f32(slot.y + slot.h) * inv;
            out.push(GlyphInst {
                rect: [q.x, q.y, q.x + q.w, q.y + q.h],
                uv: [u0, v0, u1, v1],
                color: [1.0, 1.0, 1.0, q.alpha],
                clip_info: [q.clip_id, 0, 0, 0],
            });
        }
        (out, any_anim)
    }
}

#[cfg(all(test, target_os = "macos"))]
mod tests {
    use super::{ImageAtlas, ImageQuad, Path, probe_image_size};

    #[test]
    fn decodes_animated_gif_and_avif_and_svg_chart() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let fire = root.join("packages/shell/fixtures/readme-dark.gif");
        let life = root.join("packages/shell/fixtures/demo.avif");
        let chart = root.join("docs/benchmarks/charts/trend-macos-arm64-live-dark.svg");

        let mut atlas = ImageAtlas::new(2.0);
        if fire.is_file() {
            let q = ImageQuad {
                x: 0.0,
                y: 0.0,
                w: 148.0,
                h: 192.0,
                path: fire.to_string_lossy().into_owned(),
                alpha: 1.0,
                circle: false,
                clip_id: 0,
            };
            let (insts, anim) = atlas.rasterize_quads(core::slice::from_ref(&q), 0, 1000.0);
            assert_eq!(insts.len(), 1);
            assert!(anim, "readme-dark.gif must be recognized as animated");
            atlas.pending.clear();
            let (_, _) = atlas.rasterize_quads(core::slice::from_ref(&q), 400, 1000.0);
            assert!(!atlas.pending.is_empty(), "advancing timestamp must upload next animation frame");
        }
        if life.is_file() {
            let dims = probe_image_size(&life);
            assert!(dims.is_some(), "packages/shell/fixtures/demo.avif dimensions must probe cleanly");
            let q = ImageQuad {
                x: 0.0,
                y: 0.0,
                w: 480.0,
                h: 300.0,
                path: life.to_string_lossy().into_owned(),
                alpha: 1.0,
                circle: false,
                clip_id: 0,
            };
            let (insts, anim) = atlas.rasterize_quads(core::slice::from_ref(&q), 0, 1000.0);
            assert_eq!(insts.len(), 1);
            assert!(anim, "packages/shell/fixtures/demo.avif must be recognized as animated");
        }
        if chart.is_file() {
            let dims = probe_image_size(&chart);
            assert_eq!(dims, Some((760, 444)));
            let q = ImageQuad {
                x: 0.0,
                y: 0.0,
                w: 600.0,
                h: 350.0,
                path: chart.to_string_lossy().into_owned(),
                alpha: 1.0,
                circle: false,
                clip_id: 0,
            };
            let (insts, _) = atlas.rasterize_quads(&[q], 0, 1000.0);
            assert_eq!(insts.len(), 1, "SVG chart must rasterize into ImageAtlas");
        }
    }
}

/// Rasterize a UTF-8 emoji or custom symbol string (`"🦑"`, `"👋🌎"`, `"🔥"`, `"λ"`) into a
/// straight-RGBA8 Retina bitmap using CoreText + Apple Color Emoji cascade.
#[cfg(target_os = "macos")]
pub(crate) fn rasterize_coretext_rgba(text: &str, w_px: usize, h_px: usize) -> Option<Vec<u8>> {
    use mac_imageio::{CGColor, FontSpec, LineStyle, MeasuredLine, cg_size, make_ct_font, make_ct_line};
    if text.is_empty() || w_px == 0 || h_px == 0 {
        return None;
    }
    let fg = CGColor::new_generic_rgb(0.93, 0.94, 0.96, 1.0);
    let build_line = |pt: f64| -> Option<MeasuredLine> {
        let font = make_ct_font(FontSpec::Ui { bold: false }, pt)?;
        make_ct_line(text, &font, LineStyle::Colored(&fg))
    };

    let (width, height) = cg_size(w_px, h_px)?;
    let mut pt = height * 0.80;
    let mut measured = build_line(pt);
    if let Some(m) = measured.as_ref().filter(|m| m.width > (width - 2.0).max(1.0)) {
        let fit_scale = ((width - 2.0) / m.width).clamp(0.35, 1.0);
        pt *= fit_scale;
        measured = build_line(pt);
    }

    render_centered_line(w_px, h_px, measured)
}

#[cfg(target_os = "macos")]
fn render_centered_line(
    w_px: usize,
    h_px: usize,
    measured: Option<mac_imageio::MeasuredLine>,
) -> Option<Vec<u8>> {
    use mac_imageio::{CGContext, cg_size, draw_ct_line};
    let (width, height) = cg_size(w_px, h_px)?;
    with_rgba_bitmap(w_px, h_px, |ctx| {
        CGContext::set_should_antialias(Some(ctx), true);
        if let Some(ref m) = measured {
            let draw_x = ((width - m.width) * 0.5).max(0.5);
            let total_h = (m.ascent + m.descent).max(1.0);
            let draw_y = ((height - total_h) * 0.5 + m.descent).max(0.5);
            CGContext::set_text_position(Some(ctx), draw_x, draw_y);
            draw_ct_line(&m.line, ctx);
        }
    })
}

/// Rasterize a single Unicode `codepoint` from an in-memory TTF/OTF font buffer (`font_bytes`),
/// an installed macOS font name (`font_name`), or the system UI font into a centered straight-RGBA8
/// Retina bitmap (`w_px x h_px`). When `tint` is `None`, renders pure white so Metal's
/// `GlyphInst.color` can tint the glyph on the GPU.
#[cfg(target_os = "macos")]
pub(crate) fn rasterize_custom_font_glyph_rgba(
    font_name: Option<&str>,
    font_bytes: Option<&[u8]>,
    codepoint: u32,
    w_px: usize,
    h_px: usize,
    tint: Option<[u8; 4]>,
) -> Option<Vec<u8>> {
    use mac_imageio::{CGColor, FontSpec, LineStyle, MeasuredLine, cg_size, make_ct_font, make_ct_line};
    if w_px == 0 || h_px == 0 {
        return None;
    }
    let ch = char::from_u32(codepoint)?;
    let mut ch_buf = [0u8; 4];
    let text = ch.encode_utf8(&mut ch_buf);
    let [fg_r, fg_g, fg_b, fg_a] = tint.unwrap_or([255; 4]).map(|c| f64::from(c) / 255.0);
    let fg = CGColor::new_generic_rgb(fg_r, fg_g, fg_b, fg_a);
    let spec = if let Some(bytes) = font_bytes.filter(|b| !b.is_empty()) {
        FontSpec::Bytes(bytes)
    } else if let Some(name) = font_name.filter(|s| !s.is_empty()) {
        FontSpec::Named(name)
    } else {
        FontSpec::Ui { bold: false }
    };
    let build_line = |pt: f64| -> Option<MeasuredLine> {
        let font = make_ct_font(spec, pt)?;
        make_ct_line(text, &font, LineStyle::Colored(&fg))
    };

    let (width, height) = cg_size(w_px, h_px)?;
    let mut pt = height * 0.84;
    let mut measured = build_line(pt)?;
    let max_w = (width - 2.0).max(1.0);
    let max_h = (height - 2.0).max(1.0);
    let total_h = measured.ascent + measured.descent;
    let scale_w = if measured.width > max_w && measured.width > 1.0 {
        max_w / measured.width
    } else {
        1.0
    };
    let scale_h = if total_h > max_h && total_h > 1.0 { max_h / total_h } else { 1.0 };
    let fit_scale = scale_w.min(scale_h);
    if fit_scale < 1.0 {
        pt *= fit_scale.clamp(0.25, 1.0);
        measured = build_line(pt)?;
    }

    render_centered_line(w_px, h_px, Some(measured))
}

/// Decode in-memory PNG bytes via ImageIO and rasterize centered with preserved aspect ratio
/// into a straight-RGBA8 Retina bitmap (`w_px x h_px`).
#[cfg(target_os = "macos")]
pub(crate) fn rasterize_png_bytes_rgba(
    png_bytes: &[u8],
    w_px: usize,
    h_px: usize,
) -> Option<Vec<u8>> {
    use mac_imageio::{CGContext, CGImage, CGInterpolationQuality, ImageSource, cg_rect, cg_size};
    if png_bytes.is_empty() || w_px == 0 || h_px == 0 {
        return None;
    }
    let src = ImageSource::from_bytes(png_bytes)?;
    let img = src.frame_image(0)?;
    let src_w = CGImage::width(Some(&img));
    let src_h = CGImage::height(Some(&img));
    if src_w == 0 || src_h == 0 {
        return None;
    }
    let (width, height) = cg_size(w_px, h_px)?;
    let (src_w, src_h) = cg_size(src_w, src_h)?;
    let scale = (width / src_w).min(height / src_h);
    let draw_w = src_w * scale;
    let draw_h = src_h * scale;
    let draw_x = (width - draw_w) * 0.5;
    let draw_y = (height - draw_h) * 0.5;
    with_rgba_bitmap(w_px, h_px, |ctx| {
        CGContext::set_interpolation_quality(Some(ctx), CGInterpolationQuality::High);
        CGContext::draw_image(Some(ctx), cg_rect(draw_x, draw_y, draw_w, draw_h), Some(&img));
    })
}

/// Shape an ASCII operator sequence (`->`, `-->`, `=>`, `!=`, `|>`, etc.) with CoreText OpenType
/// `calt` + `liga` ligatures. Returns `Some(alpha_bytes)` of size `w * h` ONLY when CoreText
/// actually substitutes ligature glyphs different from `plain_gids`.
#[cfg(target_os = "macos")]
pub(crate) fn shape_and_raster_ligature_alpha(
    font: &objc2_core_text::CTFont,
    text: &str,
    plain_gids: &[u16],
    w: usize,
    h: usize,
    baseline: f64,
) -> Option<Vec<u8>> {
    use mac_imageio::{CGContext, LineStyle, ct_line_glyph_ids, draw_ct_line, make_ct_line};
    if text.is_empty() || w == 0 || h == 0 {
        return None;
    }

    let measured = make_ct_line(text, font, LineStyle::LigatureFromContext(2))?;
    let shaped_gids = ct_line_glyph_ids(&measured.line, plain_gids.len());
    if shaped_gids.as_slice() == plain_gids {
        return None;
    }
    let height = f64::from(u32::try_from(h).ok()?);
    let buf = with_gray_bitmap(w, h, |ctx| {
        CGContext::set_should_antialias(Some(ctx), true);
        CGContext::set_allows_font_smoothing(Some(ctx), false);
        CGContext::set_gray_fill_color(Some(ctx), 1.0, 1.0);
        CGContext::set_text_position(Some(ctx), 0.0, height - baseline);
        draw_ct_line(&measured.line, ctx);
    })?;
    if buf.iter().all(|&a| a == 0) {
        return None;
    }
    Some(buf)
}
