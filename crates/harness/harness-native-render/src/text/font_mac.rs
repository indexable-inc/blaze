//! [`FontSource`] on macOS, and all den's typesetter asks of it: CoreText chooses fonts and the font a character falls
//! back to (`CTFontCreateForString`, the system's cascade), measures them (metrics, `CTFontGetAdvancesForGlyphs` with
//! Apple's tracking in it), hands over their tables to shape from (`CTFontCopyTable`), and CoreGraphics rasterises
//! glyphs and formula outlines for the atlas. Shaping, breaking, bidi, carets and hits are den's own (text/shaper.rs).
use super::font::FontSource;
use crate::math::PathSeg;
use objc2_core_foundation::{
    CFArray, CFData, CFDictionary, CFNumber, CFRange, CFRetained, CFString, CFType,
    CGFloat, CGPoint, CGRect, CGSize,
};
use objc2_core_graphics::{
    CGBitmapContextCreate, CGColorSpace, CGContext, CGDataProvider, CGFont,
};
use objc2_core_text::{
    CTFont, CTFontDescriptor, CTFontOrientation, CTFontSymbolicTraits, CTFontTableOptions,
    CTFontUIFontType, kCTFontFeatureSelectorIdentifierKey, kCTFontFeatureSettingsAttribute,
    kCTFontFeatureTypeIdentifierKey, kCTFontOpenTypeFeatureTag, kCTFontOpenTypeFeatureValue,
    kCTFontTraitsAttribute, kCTFontVariationAttribute, kCTFontWeightTrait,
};
use read_fonts::model::{Blob, Source};
use read_fonts::types::Tag;
use core::ptr::NonNull;
use std::sync::Arc;

/// A CoreText font at a size.
#[derive(Clone)]
pub struct Font(CFRetained<CTFont>);

// objc2 checks the raw Create/Copy results before constructing CFRetained.
// Nullable factories return Option; nonnull contracts are checked in the binding.
// All owners below release through CFRetained, including on unwinding.

/// CoreText's normalized weight of 500 (`NSFontWeightMedium`).
const MEDIUM_WEIGHT: f32 = 0.23;

/// Tables shaping never reads: glyph images, some of them hundreds of megabytes (Apple Color Emoji's `sbix`).
const IMAGES: [&[u8; 4]; 8] =
    [b"sbix", b"CBDT", b"CBLC", b"EBDT", b"EBLC", b"bdat", b"bloc", b"SVG "];

/// Only a retained font and a table copied by CoreText cross the reader's thread boundary.
struct SharedFont(CFRetained<CTFont>);
// SAFETY: CoreText permits CTFont use and release on any thread.
unsafe impl Send for SharedFont {}
// SAFETY: CoreText explicitly supports concurrent operations on the same font.
unsafe impl Sync for SharedFont {}

impl SharedFont {
    /// The reader closure captures the whole SharedFont through this method.
    const fn get(&self) -> &CFRetained<CTFont> {
        &self.0
    }
}

struct SharedTable(CFRetained<CFData>);
// SAFETY: CTFontCopyTable returns immutable data with thread-independent CF ownership.
unsafe impl Send for SharedTable {}
// SAFETY: no mutable alias exists to these table bytes and CF permits concurrent reads.
unsafe impl Sync for SharedTable {}

impl AsRef<[u8]> for SharedTable {
    fn as_ref(&self) -> &[u8] {
        // SAFETY: the retained table is immutable for this borrow. objc2 returns
        // an empty slice for a null CFDataGetBytePtr on an empty table.
        unsafe { self.0.as_bytes_unchecked() }
    }
}

impl FontSource for Font {
    /// CoreText answers a missing name with another font: one whose name is not `name` is none.
    fn named(name: &str, size: f32) -> Option<Self> {
        // SAFETY: a valid name and size; a null matrix is the identity.
        let f = Self(unsafe {
            CTFont::with_name(&CFString::from_str(name), CGFloat::from(size), core::ptr::null())
        });
        (f.post_script_name() == name).then_some(f)
    }

    fn family(family: &str, size: f32) -> Option<Self> {
        let name = CFString::from_str(family);
        // SAFETY: a plain read of CoreText's key constant.
        let key = unsafe { objc2_core_text::kCTFontFamilyNameAttribute };
        let attrs = CFDictionary::<CFType, CFType>::from_slices(&[key], &[&name]);
        // SAFETY: a dictionary of descriptor attributes.
        let desc = unsafe { CTFontDescriptor::with_attributes(attrs.as_opaque()) };
        // SAFETY: a live descriptor; a null matrix is the identity.
        let f = Self(unsafe {
            CTFont::with_font_descriptor(&desc, CGFloat::from(size), core::ptr::null())
        });
        // SAFETY: a plain getter on a live font.
        let got = unsafe { f.0.family_name() }.to_string();
        got.eq_ignore_ascii_case(family).then_some(f)
    }

    fn system(size: f32, bold: bool) -> Self {
        let kind = if bold { CTFontUIFontType::EmphasizedSystem } else { CTFontUIFontType::System };
        // SAFETY: valid UI font type and size; None language means the current one.
        Self(
            unsafe { CTFont::new_ui_font_for_language(kind, CGFloat::from(size), None) }
                .expect("system UI font"),
        )
    }

    fn fixed(size: f32) -> Self {
        // SAFETY: a valid UI font type and size; None is the current language.
        Self(
            unsafe {
                CTFont::new_ui_font_for_language(
                    CTFontUIFontType::UserFixedPitch,
                    CGFloat::from(size),
                    None,
                )
            }
            .expect("fixed-pitch font"),
        )
    }

    fn from_data(bytes: &[u8], size: f32) -> Option<Self> {
        let provider = CGDataProvider::with_cf_data(Some(&CFData::from_bytes(bytes)))?;
        let graphics = CGFont::with_data_provider(&provider)?;
        // SAFETY: a live graphics font; a null matrix is the identity and no descriptor is asked for.
        Some(Self(unsafe {
            CTFont::with_graphics_font(&graphics, CGFloat::from(size), core::ptr::null(), None)
        }))
    }

    /// Its descriptor with the weight trait set. The system UI font has no name to ask CoreText for (its Medium is only
    /// reached this way), and the weight trait picks it from the family's variations.
    fn medium(&self, size: f32) -> Option<Self> {
        let weight = CFNumber::new_f32(MEDIUM_WEIGHT);
        // SAFETY: plain reads of CoreText's key constants.
        let (weight_key, traits_key) = unsafe { (kCTFontWeightTrait, kCTFontTraitsAttribute) };
        let traits =
            CFDictionary::<CFType, CFType>::from_slices(&[weight_key], &[&weight]);
        let attrs = CFDictionary::<CFType, CFType>::from_slices(&[traits_key], &[&traits]);
        // SAFETY: a live font and a dictionary of descriptor attributes.
        let desc = unsafe { self.0.font_descriptor().copy_with_attributes(attrs.as_opaque()) };
        // SAFETY: a live descriptor; a null matrix is the identity.
        let font = Self(unsafe {
            CTFont::with_font_descriptor(&desc, CGFloat::from(size), core::ptr::null())
        });
        font.post_script_name().ends_with("Medium").then_some(font)
    }

    /// Both the AAT setting (number spacing, monospaced numbers) and OpenType's `tnum` are asked for, and the font keeps
    /// the one it has.
    fn tabular(&self, size: f32) -> Self {
        /// AAT: the number-spacing feature type and its monospaced-numbers selector.
        const NUMBER_SPACING: i32 = 6;
        const MONOSPACED_NUMBERS: i32 = 0;
        let (kind, selector) =
            (CFNumber::new_i32(NUMBER_SPACING), CFNumber::new_i32(MONOSPACED_NUMBERS));
        let (tag, on) = (CFString::from_str("tnum"), CFNumber::new_i32(1));
        // SAFETY: plain reads of CoreText's key constants.
        let (type_key, selector_key, tag_key, value_key, settings_key) = unsafe {
            (
                kCTFontFeatureTypeIdentifierKey,
                kCTFontFeatureSelectorIdentifierKey,
                kCTFontOpenTypeFeatureTag,
                kCTFontOpenTypeFeatureValue,
                kCTFontFeatureSettingsAttribute,
            )
        };
        let aat = CFDictionary::<CFType, CFType>::from_slices(
            &[type_key, selector_key],
            &[&kind, &selector],
        );
        let open_type = CFDictionary::<CFType, CFType>::from_slices(
            &[tag_key, value_key],
            &[&tag, &on],
        );
        let settings =
            CFArray::<CFDictionary<CFType, CFType>>::from_retained_objects(&[aat, open_type]);
        let attrs =
            CFDictionary::<CFType, CFType>::from_slices(&[settings_key], &[&settings]);
        // SAFETY: a live font and a dictionary of descriptor attributes.
        let desc = unsafe { self.0.font_descriptor().copy_with_attributes(attrs.as_opaque()) };
        // SAFETY: a live descriptor; a null matrix is the identity.
        Self(unsafe { CTFont::with_font_descriptor(&desc, CGFloat::from(size), core::ptr::null()) })
    }

    fn italic(&self, size: f32, bold: bool) -> Option<Self> {
        let traits = if bold {
            CTFontSymbolicTraits::ItalicTrait | CTFontSymbolicTraits::BoldTrait
        } else {
            CTFontSymbolicTraits::ItalicTrait
        };
        // SAFETY: a live font; a null matrix is the identity.
        unsafe {
            self.0.copy_with_symbolic_traits(CGFloat::from(size), core::ptr::null(), traits, traits)
        }
        .map(Self)
    }

    /// A copy with `kCTFontVariationAttribute` set to `axes` (keyed by each axis's tag as a number, as CoreText reports
    /// them); none unless CoreText then reports every one of them at its value (a font without the axis ignores it).
    fn varied(&self, size: f32, axes: &[(u32, f32)]) -> Option<Self> {
        if axes.is_empty() {
            return None;
        }
        let tags: Vec<CFRetained<CFNumber>> =
            axes.iter().map(|&(t, _)| CFNumber::new_i64(i64::from(t))).collect();
        let values: Vec<CFRetained<CFNumber>> =
            axes.iter().map(|&(_, v)| CFNumber::new_f64(f64::from(v))).collect();
        let keys: Vec<&CFType> = tags.iter().map(|k| AsRef::<CFType>::as_ref(&**k)).collect();
        let vals: Vec<&CFType> = values.iter().map(|v| AsRef::<CFType>::as_ref(&**v)).collect();
        let variation = CFDictionary::<CFType, CFType>::from_slices(&keys, &vals);
        // SAFETY: a plain read of CoreText's key constant.
        let key = unsafe { kCTFontVariationAttribute };
        let attrs = CFDictionary::<CFType, CFType>::from_slices(&[key], &[&variation]);
        // SAFETY: a dictionary of descriptor attributes.
        let desc = unsafe { CTFontDescriptor::with_attributes(attrs.as_opaque()) };
        // SAFETY: a live font and descriptor; a null matrix is the identity.
        let font = Self(unsafe {
            self.0.copy_with_attributes(CGFloat::from(size), core::ptr::null(), Some(&desc))
        });
        let set = font.variations();
        axes.iter()
            .all(|&(t, v)| set.iter().any(|&(k, x)| k == t && (x - v).abs() < 0.5))
            .then_some(font)
    }

    /// This one when it has the text.
    fn fallback(&self, text: &str) -> Self {
        let s = CFString::from_str(text);
        // SAFETY: CFString length is the UTF-16 count, exactly the units CFRange requires.
        Self(unsafe { self.0.for_string(&s, CFRange { location: 0, length: s.length() }) })
    }

    fn post_script_name(&self) -> String {
        // SAFETY: a plain getter on a live font.
        unsafe { self.0.post_script_name() }.to_string()
    }

    fn size(&self) -> f32 {
        // SAFETY: a plain getter on a live font.
        unsafe { self.0.size() as f32 }
    }

    fn ascent(&self) -> f32 {
        // SAFETY: a plain metric getter.
        unsafe { self.0.ascent() as f32 }
    }

    fn descent(&self) -> f32 {
        // SAFETY: a plain metric getter.
        unsafe { self.0.descent() as f32 }
    }

    fn cap_height(&self) -> f32 {
        // SAFETY: a plain metric getter.
        unsafe { self.0.cap_height() as f32 }
    }

    fn x_height(&self) -> f32 {
        // SAFETY: a plain metric getter.
        unsafe { self.0.x_height() as f32 }
    }

    fn underline_thickness(&self) -> f32 {
        // SAFETY: a plain metric getter.
        unsafe { self.0.underline_thickness() as f32 }
    }

    fn glyph(&self, ch: char) -> u16 {
        let mut units = [0u16; 2];
        let n = ch.encode_utf16(&mut units).len();
        let mut glyphs = [0u16; 2];
        // SAFETY: both buffers hold two units and at most `n` (one or two) are read and written.
        let found = unsafe {
            self.0.glyphs_for_characters(
                NonNull::from(&mut units).cast(),
                NonNull::from(&mut glyphs).cast(),
                n as isize,
            )
        };
        if found { glyphs[0] } else { 0 }
    }

    /// The font's own advance with Apple's tracking for the size, which is not always the `trak` table as HarfRust reads
    /// it (CoreText leaves a lone track other than the normal one off, as PingFang's; it spaces Apple Color Emoji by a
    /// curve of its own, a third of an em wider up to 16 points).
    fn advance(&self, glyph: u16) -> f64 {
        let mut g = glyph;
        let mut adv = CGSize { width: 0.0, height: 0.0 };
        // SAFETY: one glyph and one advance.
        unsafe {
            self.0.advances_for_glyphs(
                CTFontOrientation::Default,
                NonNull::from(&mut g),
                &mut adv,
                1,
            )
        };
        adv.width
    }

    /// Its tables, each read through CoreText when first asked for; the reader may be called from any thread.
    fn source(&self) -> Option<(Source, u32)> {
        let ct = SharedFont(self.0.clone());
        let tables = move |tag: Tag| -> Option<Blob> {
            if IMAGES.iter().any(|t| Tag::new(t) == tag) {
                return None;
            }
            // SAFETY: a live font and a four-byte tag.
            let data = unsafe {
                ct.get().table(u32::from_be_bytes(tag.to_be_bytes()), CTFontTableOptions(0))
            }?;
            Some(Blob::from(Arc::new(SharedTable(data)) as Arc<dyn AsRef<[u8]> + Send + Sync>))
        };
        Some((Source::from(Arc::new(tables) as Arc<dyn Fn(Tag) -> Option<Blob> + Send + Sync>), 0))
    }

    /// `kCTFontFeatureSettingsAttribute`'s OpenType settings.
    fn features(&self) -> Vec<(u32, u32)> {
        let mut out = Vec::new();
        // SAFETY: a plain getter on a live font; the array holds dictionaries.
        let Some(settings) = (unsafe { self.0.feature_settings() }) else { return out };
        // SAFETY: CoreText's key constants.
        let (tag_key, value_key) =
            unsafe { (kCTFontOpenTypeFeatureTag, kCTFontOpenTypeFeatureValue) };
        for i in 0..settings.count() {
            // SAFETY: i is in bounds. The retained settings array owns CF objects,
            // and each feature dictionary maps CF string keys to CF objects.
            let dict = unsafe {
                let entry = settings.value_at_index(i).cast::<CFType>().as_ref();
                let Some(dict) = entry.and_then(|v| v.downcast_ref::<CFDictionary>()) else {
                    continue;
                };
                dict.cast_unchecked::<CFString, CFType>()
            };
            let (Some(tag), Some(value)) = (dict.get(tag_key), dict.get(value_key)) else {
                continue;
            };
            if let (Some(tag), Some(value)) =
                (tag.downcast_ref::<CFString>(), value.downcast_ref::<CFNumber>())
            {
                let tag = tag.to_string();
                if let (Ok(t), Some(v)) = (<[u8; 4]>::try_from(tag.as_bytes()), value.as_i64()) {
                    out.push((u32::from_be_bytes(t), v as u32));
                }
            }
        }
        out
    }

    /// The axes CoreText reports.
    fn variations(&self) -> Vec<(u32, f32)> {
        let mut out = Vec::new();
        // SAFETY: a plain getter on a live font.
        if let Some(dict) = unsafe { self.0.variation() } {
            let n = dict.len();
            if n == 0 {
                return out;
            }
            let (mut keys, mut values) = (vec![core::ptr::null(); n], vec![core::ptr::null(); n]);
            // SAFETY: both arrays have exactly the immutable dictionary's nonzero count.
            unsafe { dict.keys_and_values(keys.as_mut_ptr(), values.as_mut_ptr()) };
            for (k, v) in keys.into_iter().zip(values) {
                // SAFETY: CTFontCopyVariation owns the CF objects through this loop.
                let (Some(k), Some(v)) = (unsafe {
                    (k.cast::<CFType>().as_ref(), v.cast::<CFType>().as_ref())
                }) else {
                    continue;
                };
                let k = k.downcast_ref::<CFNumber>().and_then(CFNumber::as_i64);
                let v = v.downcast_ref::<CFNumber>().and_then(CFNumber::as_f64);
                if let (Some(k), Some(v)) = (k, v) {
                    out.push((k as u32, v as f32));
                }
            }
        }
        out
    }

    fn bounds(&self, glyph: u16) -> [f64; 4] {
        let mut g = glyph;
        let mut bb =
            CGRect { origin: CGPoint { x: 0.0, y: 0.0 }, size: CGSize { width: 0.0, height: 0.0 } };
        // SAFETY: one glyph and one rect, both valid.
        unsafe {
            self.0.bounding_rects_for_glyphs(
                CTFontOrientation::Default,
                NonNull::from(&mut g),
                &mut bb,
                1,
            )
        };
        [bb.origin.x, bb.origin.y, bb.size.width, bb.size.height]
    }

    fn colour(&self) -> bool {
        // SAFETY: a live font.
        unsafe { self.0.symbolic_traits() }.contains(CTFontSymbolicTraits::TraitColorGlyphs)
    }

    fn draw(
        &self,
        glyph: u16,
        buf: &mut [u8],
        w: usize,
        h: usize,
        x0: i32,
        y0: i32,
        scale: f64,
        subx: f64,
    ) {
        let Some(ctx) = context(buf, w, h, if self.colour() { 4 } else { 1 }) else { return };
        CGContext::translate_ctm(Some(&ctx), -f64::from(x0), -f64::from(y0));
        CGContext::scale_ctm(Some(&ctx), scale, scale);
        self.draw_glyph(&ctx, glyph, subx / scale);
    }
}

impl Font {
    /// The line gap the font asks for below its descent, points.
    pub fn leading(&self) -> f32 {
        // SAFETY: a plain metric getter.
        unsafe { self.0.leading() as f32 }
    }

    /// The font's table `tag`, as CoreText hands it over.
    pub fn table_bytes(&self, tag: &[u8; 4]) -> Option<Vec<u8>> {
        // SAFETY: a live font and a four-byte tag.
        let data = unsafe { self.0.table(u32::from_be_bytes(*tag), CTFontTableOptions(0)) }?;
        Some(data.to_vec())
    }

    /// `text` (one grapheme cluster) as CoreText sets it in this font: its glyphs in order. Apple Color Emoji's flag
    /// and ZWJ sequences are joined into their one glyph this way (its `morx` as CoreText applies it).
    pub fn ct_glyphs(&self, text: &str) -> Vec<u16> {
        use objc2_core_foundation::CFAttributedString;
        use objc2_core_text::{CTLine, CTRun, kCTFontAttributeName};
        let s = CFString::from_str(text);
        // SAFETY: a plain read of CoreText's key constant.
        let key = unsafe { kCTFontAttributeName };
        let attrs = CFDictionary::<CFType, CFType>::from_slices(&[key], &[&self.0]);
        // SAFETY: a live string and a dictionary of string attributes.
        let Some(astr) =
            (unsafe { CFAttributedString::new(None, Some(&s), Some(attrs.as_opaque())) })
        else {
            return Vec::new();
        };
        // SAFETY: a live attributed string.
        let line = unsafe { CTLine::with_attributed_string(&astr) };
        // SAFETY: a live line; its runs array holds CTRuns.
        let runs = unsafe { line.glyph_runs() };
        let mut out = Vec::new();
        for i in 0..runs.count() {
            // SAFETY: i is in range and the retained array owns the CF run objects.
            let entry = unsafe { runs.value_at_index(i).cast::<CFType>().as_ref() };
            let Some(run) = entry.and_then(|v| v.downcast_ref::<CTRun>()) else {
                return Vec::new();
            };
            // SAFETY: a live run.
            let n = unsafe { run.glyph_count() };
            if n <= 0 {
                continue;
            }
            let mut glyphs = vec![0u16; n as usize];
            // SAFETY: the buffer holds the run's glyph count.
            unsafe {
                run.glyphs(
                    CFRange { location: 0, length: n },
                    NonNull::from(glyphs.as_mut_slice()).cast(),
                )
            };
            out.extend(glyphs);
        }
        out
    }

    /// This font at another size.
    #[must_use]
    pub fn sized(&self, size: f32) -> Self {
        // SAFETY: a live font; a null matrix is the identity and no attributes change.
        Self(unsafe { self.0.copy_with_attributes(CGFloat::from(size), core::ptr::null(), None) })
    }

    /// `glyph` drawn into `buf` (as [`FontSource::draw`]) with its outline scaled `sx` by `sy` pixels a point and its
    /// origin at (`tx`, `ty`) pixels, the bitmap's bottom-left pixel being (`x0`, `y0`): a glyph stretched or moved into
    /// a terminal cell.
    pub fn draw_placed(
        &self,
        glyph: u16,
        buf: &mut [u8],
        w: usize,
        h: usize,
        x0: i32,
        y0: i32,
        sx: f64,
        sy: f64,
        tx: f64,
        ty: f64,
    ) {
        let Some(ctx) = context(buf, w, h, if self.colour() { 4 } else { 1 }) else { return };
        CGContext::translate_ctm(Some(&ctx), tx - f64::from(x0), ty - f64::from(y0));
        CGContext::scale_ctm(Some(&ctx), sx, sy);
        self.draw_glyph(&ctx, glyph, 0.0);
    }

    fn draw_glyph(&self, ctx: &Bitmap<'_>, mut glyph: u16, x: f64) {
        let mut at = CGPoint { x, y: 0.0 };
        // SAFETY: one glyph and one position remain live for the synchronous draw.
        // The context holds exclusive access to its checked bitmap.
        unsafe { self.0.draw_glyphs(NonNull::from(&mut glyph), NonNull::from(&mut at), 1, ctx) };
    }
}

/// Register each file synchronously for the process. No escaping block or boolean ABI cast.
pub fn register_fonts(paths: &[std::path::PathBuf]) -> Result<(), String> {
    use objc2_core_foundation::CFURL;
    use objc2_core_text::{CTFontManagerRegisterFontsForURL, CTFontManagerScope};
    let urls: Vec<CFRetained<CFURL>> = paths.iter().filter_map(CFURL::from_file_path).collect();
    if urls.len() != paths.len() {
        return Err(format!("not file paths: {paths:?}"));
    }
    let mut failed = Vec::new();
    for (path, url) in paths.iter().zip(urls) {
        // SAFETY: the file URL lives through this synchronous call. Passing null
        // for the optional error out-parameter requests no owned CFError.
        let registered = unsafe {
            CTFontManagerRegisterFontsForURL(&url, CTFontManagerScope::Process, core::ptr::null_mut())
        };
        if !registered {
            failed.push(path);
        }
    }
    if failed.is_empty() { Ok(()) } else { Err(format!("font registration failed: {failed:?}")) }
}

/// A bitmap context over `buf`, `w` by `h` pixels of `px` bytes: device RGB with premultiplied alpha
/// (`kCGImageAlphaPremultipliedLast`), or alpha only (`kCGImageAlphaOnly`).
struct Bitmap<'a> {
    ctx: CFRetained<CGContext>,
    _pixels: core::marker::PhantomData<&'a mut [u8]>,
}

impl core::ops::Deref for Bitmap<'_> {
    type Target = CGContext;

    fn deref(&self) -> &CGContext {
        &self.ctx
    }
}

fn context(buf: &mut [u8], w: usize, h: usize, px: usize) -> Option<Bitmap<'_>> {
    let stride = w.checked_mul(px)?;
    let bytes = stride.checked_mul(h)?;
    if !matches!(px, 1 | 4) || bytes == 0 || bytes > buf.len() {
        return None;
    }
    thread_local! {
        static SPACES: (Option<CFRetained<CGColorSpace>>, Option<CFRetained<CGColorSpace>>) = (CGColorSpace::new_device_rgb(), CGColorSpace::new_device_gray());
    }
    let (space, info) =
        SPACES.with(|(rgb, gray)| if px == 4 { (rgb.clone(), 1) } else { (gray.clone(), 7) });
    let space = space?;
    // SAFETY: the checked, nonempty extent fits the slice. RGB+alpha uses four
    // bytes and alpha-only uses one. Bitmap keeps the exclusive borrow until
    // the sole context owner is released, including on an early return.
    let ctx = unsafe {
        CGBitmapContextCreate(buf.as_mut_ptr().cast(), w, h, 8, stride, Some(&space), info)
    }?;
    CGContext::set_should_antialias(Some(&ctx), true);
    CGContext::set_allows_antialiasing(Some(&ctx), true);
    // No font smoothing: it thickens every stem (0.15 px a side at 16 px to the em), and den's text is a browser's
    // with `-webkit-font-smoothing: antialiased`, as the brand site sets it (fed1eb428d:docs/research/colour-pipeline.md).
    CGContext::set_allows_font_smoothing(Some(&ctx), false);
    CGContext::set_should_smooth_fonts(Some(&ctx), false);
    Some(Bitmap { ctx, _pixels: core::marker::PhantomData })
}

/// [`super::font::fill_outline`] with CoreGraphics: a filled outline even-odd, each piece (from one move to the next) on its
/// own as RaTeX's renderer fills them, or stroked `stroke` ems wide.
pub fn fill_outline(segs: &[PathSeg], fill: bool, stroke: f32, buf: &mut [u8], w: usize, h: usize, x0: i32, y0: i32, s: f64, subx: f64) {
    let Some(ctx) = context(buf, w, h, 1) else { return };
    CGContext::set_gray_fill_color(Some(&ctx), 1.0, 1.0);
    CGContext::set_gray_stroke_color(Some(&ctx), 1.0, 1.0);
    CGContext::translate_ctm(Some(&ctx), -f64::from(x0), -f64::from(y0));
    CGContext::translate_ctm(Some(&ctx), subx, 0.0);
    CGContext::scale_ctm(Some(&ctx), s, -s);
    let pt = |p: [f32; 2]| (f64::from(p[0]), f64::from(p[1]));
    let mut open = false;
    let finish = |ctx: &CGContext, open: &mut bool| {
        if *open {
            if fill {
                CGContext::eo_fill_path(Some(ctx));
            } else {
                CGContext::stroke_path(Some(ctx));
            }
            *open = false;
        }
    };
    CGContext::set_line_width(Some(&ctx), f64::from(stroke));
    CGContext::begin_path(Some(&ctx));
    for seg in segs {
        match *seg {
            PathSeg::Move(a) => {
                // A filled outline's pieces are filled one at a time: where they overlap they must not cancel.
                if fill {
                    finish(&ctx, &mut open);
                    CGContext::begin_path(Some(&ctx));
                }
                let (x, y) = pt(a);
                CGContext::move_to_point(Some(&ctx), x, y);
                open = true;
            }
            PathSeg::Line(a) => {
                let (x, y) = pt(a);
                CGContext::add_line_to_point(Some(&ctx), x, y);
            }
            PathSeg::Quad(a, b) => {
                let ((cx, cy), (x, y)) = (pt(a), pt(b));
                CGContext::add_quad_curve_to_point(Some(&ctx), cx, cy, x, y);
            }
            PathSeg::Cubic(a, b, c) => {
                let ((c1x, c1y), (c2x, c2y), (x, y)) = (pt(a), pt(b), pt(c));
                CGContext::add_curve_to_point(Some(&ctx), c1x, c1y, c2x, c2y, x, y);
            }
            PathSeg::Close => CGContext::close_path(Some(&ctx)),
        }
    }
    finish(&ctx, &mut open);
}
