//! Native drawing shared by the shell's bitmap, text and icon drivers.

use core::ffi::c_void;
use core::ptr::{NonNull, null};

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct CGPoint {
    pub x: f64,
    pub y: f64,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct CGSize {
    pub width: f64,
    pub height: f64,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct CGRect {
    pub origin: CGPoint,
    pub size: CGSize,
}

#[repr(C)]
pub(crate) struct CFRange {
    pub location: isize,
    pub length: isize,
}

#[repr(C)]
pub(crate) struct CFString([u8; 0]);
#[repr(C)]
pub(crate) struct CFData([u8; 0]);
#[repr(C)]
pub(crate) struct CFDictionary([u8; 0]);
#[repr(C)]
pub(crate) struct CFNumber([u8; 0]);
#[repr(C)]
pub(crate) struct CFType([u8; 0]);
#[repr(C)]
pub(crate) struct CFAttributedString([u8; 0]);
#[repr(C)]
pub(crate) struct CGImage([u8; 0]);
#[repr(C)]
pub(crate) struct CGColorSpace([u8; 0]);
#[repr(C)]
pub(crate) struct CGColor([u8; 0]);
#[repr(C)]
pub(crate) struct CGDataProvider([u8; 0]);
#[repr(C)]
pub(crate) struct CGFont([u8; 0]);
#[repr(C)]
pub(crate) struct CGContext([u8; 0], core::marker::PhantomData<*mut ()>);
#[repr(C)]
pub(crate) struct CTFont([u8; 0]);
#[repr(C)]
pub(crate) struct CTLine([u8; 0]);
#[repr(C)]
pub(crate) struct CTRun([u8; 0]);
#[repr(C)]
pub(crate) struct CFArray([u8; 0]);

/// One +1 reference. Only Create/Copy results can cross the ABI as owned.
#[repr(transparent)]
pub(crate) struct Cf<T>(NonNull<T>);

impl<T> Cf<T> {
    /// Safety: ptr owns one CF reference of type T.
    pub(crate) unsafe fn from_raw(ptr: NonNull<T>) -> Self {
        Self(ptr)
    }
}

impl<T> core::ops::Deref for Cf<T> {
    type Target = T;
    fn deref(&self) -> &T {
        // SAFETY: the +1 keeps the object alive through the borrow.
        unsafe { self.0.as_ref() }
    }
}

impl<T> Clone for Cf<T> {
    fn clone(&self) -> Self {
        // SAFETY: our existing reference is live.
        unsafe { CFRetain(self.0.as_ptr().cast()) };
        Self(self.0)
    }
}

impl<T> Drop for Cf<T> {
    fn drop(&mut self) {
        // SAFETY: consume exactly the reference this owner holds.
        unsafe { CFRelease(self.0.as_ptr().cast()) };
    }
}

#[link(name = "CoreFoundation", kind = "framework")]
unsafe extern "C" {
    pub(crate) fn CFRelease(value: *const c_void);
    fn CFRetain(value: *const c_void) -> *const c_void;
    pub(crate) fn CFStringCreateWithBytes(
        alloc: *const c_void, bytes: *const u8, len: isize, encoding: u32, external: u8,
    ) -> Option<NonNull<CFString>>;
    pub(crate) safe fn CFStringGetLength(s: &CFString) -> isize;
    fn CFStringGetCharacterAtIndex(s: &CFString, index: isize) -> u16;
    fn CFDataCreate(alloc: *const c_void, data: *const u8, len: isize) -> Option<Cf<CFData>>;
    fn CFDictionaryGetValue(dict: &CFDictionary, key: &CFString) -> Option<NonNull<CFType>>;
    pub(crate) fn CFGetTypeID(value: &CFType) -> usize;
    pub(crate) fn CFNumberGetTypeID() -> usize;
    fn CFDictionaryGetTypeID() -> usize;
    pub(crate) fn CFNumberGetValue(number: &CFNumber, kind: isize, out: *mut c_void) -> u8;
    fn CFNumberCreate(alloc: *const c_void, kind: isize, value: &i32) -> Option<Cf<CFNumber>>;
    fn CFDictionaryCreate(
        alloc: *const c_void, keys: *const *const c_void, values: *const *const c_void,
        count: isize, key_callbacks: *const u8, value_callbacks: *const u8,
    ) -> Option<Cf<CFDictionary>>;
    fn CFAttributedStringCreate(
        alloc: *const c_void, text: &CFString, attributes: &CFDictionary,
    ) -> Option<Cf<CFAttributedString>>;
    static kCFTypeDictionaryKeyCallBacks: u8;
    static kCFTypeDictionaryValueCallBacks: u8;
    static kCFBooleanTrue: &'static CFType;
    pub(crate) fn CFArrayGetCount(array: &CFArray) -> isize;
    pub(crate) fn CFArrayGetValueAtIndex(array: &CFArray, index: isize) -> *const c_void;
}

impl CFString {
    pub(crate) fn new(text: &str) -> Option<Cf<Self>> {
        // SAFETY: CF copies the UTF-8 slice before returning.
        unsafe {
            let ptr = CFStringCreateWithBytes(
                null(), text.as_ptr(), isize::try_from(text.len()).ok()?, 0x0800_0100, 0,
            )?;
            Some(Cf::from_raw(ptr))
        }
    }
}

impl core::fmt::Display for CFString {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        use core::fmt::Write;
        // SAFETY: PostScript names are immutable and indexed by UTF-16 code unit.
        let units = (0..CFStringGetLength(self)).map(|i| unsafe { CFStringGetCharacterAtIndex(self, i) });
        for ch in char::decode_utf16(units) {
            f.write_char(ch.unwrap_or(char::REPLACEMENT_CHARACTER))?;
        }
        Ok(())
    }
}

impl CFData {
    pub(crate) fn copy(bytes: &[u8]) -> Option<Cf<Self>> {
        // SAFETY: CF copies the slice before returning.
        unsafe { CFDataCreate(null(), bytes.as_ptr(), isize::try_from(bytes.len()).ok()?) }
    }
}

impl CFDictionary {
    /// Safety: only for immutable ImageIO or IOKit dictionaries of string keys and CF values.
    pub(crate) unsafe fn property(&self, key: &str) -> Option<&CFType> {
        let name = CFString::new(key)?;
        // SAFETY: the immutable dictionary keeps its value alive.
        unsafe { Some(CFDictionaryGetValue(self, &name)?.as_ref()) }
    }
}

impl CFType {
    pub(crate) fn dictionary(&self) -> Option<&CFDictionary> {
        // SAFETY: only cast after checking the dynamic type.
        unsafe {
            (CFGetTypeID(self) == CFDictionaryGetTypeID())
                .then(|| &*core::ptr::from_ref(self).cast::<CFDictionary>())
        }
    }

    pub(crate) fn number(&self) -> Option<f64> {
        // SAFETY: check the dynamic type and request kCFNumberFloat64Type.
        unsafe {
            if CFGetTypeID(self) != CFNumberGetTypeID() {
                return None;
            }
            let num = &*core::ptr::from_ref(self).cast::<CFNumber>();
            let mut value = 0.0f64;
            (CFNumberGetValue(num, 6, core::ptr::from_mut(&mut value).cast()) != 0).then_some(value)
        }
    }
}

// SAFETY: safe calls take only borrowed opaque objects and scalar inputs.
// CGFloat is double on both supported macOS targets.
#[link(name = "CoreGraphics", kind = "framework")]
unsafe extern "C" {
    pub(crate) fn CGBitmapContextCreate(
        data: *mut c_void, width: usize, height: usize, bits: usize, stride: usize,
        space: &CGColorSpace, info: u32,
    ) -> Option<NonNull<CGContext>>;
    pub(crate) safe fn CGBitmapContextGetData(ctx: &CGContext) -> *mut c_void;
    pub(crate) safe fn CGBitmapContextGetBytesPerRow(ctx: &CGContext) -> usize;
    pub(crate) safe fn CGColorSpaceCreateDeviceRGB() -> Option<NonNull<CGColorSpace>>;
    pub(crate) safe fn CGColorSpaceCreateDeviceGray() -> Option<Cf<CGColorSpace>>;
    pub(crate) safe fn CGColorCreateGenericRGB(r: f64, g: f64, b: f64, a: f64) -> Option<Cf<CGColor>>;
    pub(crate) safe fn CGDataProviderCreateWithCFData(data: &CFData) -> Option<Cf<CGDataProvider>>;
    pub(crate) safe fn CGFontCreateWithDataProvider(provider: &CGDataProvider) -> Option<Cf<CGFont>>;
    pub(crate) safe fn CGImageGetWidth(image: &CGImage) -> usize;
    pub(crate) safe fn CGImageGetHeight(image: &CGImage) -> usize;
    pub(crate) safe fn CGContextSetInterpolationQuality(ctx: &CGContext, quality: i32);
    pub(crate) safe fn CGContextDrawImage(ctx: &CGContext, rect: CGRect, image: &CGImage);
    pub(crate) safe fn CGContextSetShouldAntialias(ctx: &CGContext, on: bool);
    pub(crate) safe fn CGContextSetAllowsAntialiasing(ctx: &CGContext, on: bool);
    pub(crate) safe fn CGContextSetAllowsFontSmoothing(ctx: &CGContext, on: bool);
    pub(crate) safe fn CGContextSetLineCap(ctx: &CGContext, cap: i32);
    pub(crate) safe fn CGContextSetLineJoin(ctx: &CGContext, join: i32);
    pub(crate) safe fn CGContextSetLineWidth(ctx: &CGContext, width: f64);
    pub(crate) safe fn CGContextSetRGBFillColor(ctx: &CGContext, r: f64, g: f64, b: f64, a: f64);
    pub(crate) safe fn CGContextSetRGBStrokeColor(ctx: &CGContext, r: f64, g: f64, b: f64, a: f64);
    pub(crate) safe fn CGContextSetGrayFillColor(ctx: &CGContext, gray: f64, alpha: f64);
    pub(crate) safe fn CGContextSetTextPosition(ctx: &CGContext, x: f64, y: f64);
    pub(crate) safe fn CGContextSaveGState(ctx: &CGContext);
    pub(crate) safe fn CGContextRestoreGState(ctx: &CGContext);
    pub(crate) safe fn CGContextBeginPath(ctx: &CGContext);
    pub(crate) safe fn CGContextClosePath(ctx: &CGContext);
    pub(crate) safe fn CGContextMoveToPoint(ctx: &CGContext, x: f64, y: f64);
    pub(crate) safe fn CGContextAddLineToPoint(ctx: &CGContext, x: f64, y: f64);
    pub(crate) safe fn CGContextAddRect(ctx: &CGContext, rect: CGRect);
    pub(crate) safe fn CGContextAddEllipseInRect(ctx: &CGContext, rect: CGRect);
    pub(crate) safe fn CGContextAddQuadCurveToPoint(ctx: &CGContext, cx: f64, cy: f64, x: f64, y: f64);
    pub(crate) safe fn CGContextAddCurveToPoint(ctx: &CGContext, x1: f64, y1: f64, x2: f64, y2: f64, x: f64, y: f64);
    pub(crate) safe fn CGContextStrokePath(ctx: &CGContext);
    pub(crate) safe fn CGContextFillPath(ctx: &CGContext);
    pub(crate) safe fn CGContextEOFillPath(ctx: &CGContext);
}

pub(crate) const ROUND_CAP: i32 = 1;
pub(crate) const ROUND_JOIN: i32 = 1;
pub(crate) const HIGH_QUALITY: i32 = 3;

#[link(name = "CoreText", kind = "framework")]
unsafe extern "C" {
    pub(crate) fn CTFontCreateWithName(name: &CFString, size: f64, matrix: *const c_void) -> Cf<CTFont>;
    pub(crate) fn CTFontCreateWithGraphicsFont(
        font: &CGFont, size: f64, matrix: *const c_void, descriptor: *const c_void,
    ) -> Option<Cf<CTFont>>;
    pub(crate) fn CTFontCreateForString(font: &CTFont, s: &CFString, range: CFRange) -> Cf<CTFont>;
    fn CTFontCreateUIFontForLanguage(
        kind: u32, size: f64, language: *const CFString,
    ) -> Option<Cf<CTFont>>;
    pub(crate) safe fn CTFontCopyPostScriptName(font: &CTFont) -> Cf<CFString>;
    pub(crate) safe fn CTFontGetAscent(font: &CTFont) -> f64;
    pub(crate) safe fn CTFontGetDescent(font: &CTFont) -> f64;
    pub(crate) safe fn CTFontGetLeading(font: &CTFont) -> f64;
    pub(crate) fn CTFontGetGlyphsForCharacters(
        font: &CTFont, chars: *const u16, glyphs: *mut u16, count: isize,
    ) -> u8;
    pub(crate) fn CTFontGetAdvancesForGlyphs(
        font: &CTFont, orientation: u32, glyphs: *const u16, advances: *mut CGSize, count: isize,
    ) -> f64;
    pub(crate) fn CTFontDrawGlyphs(
        font: &CTFont, glyphs: *const u16, positions: *const CGPoint, count: usize, ctx: &CGContext,
    );
    static kCTFontAttributeName: &'static CFString;
    static kCTForegroundColorAttributeName: &'static CFString;
    static kCTLigatureAttributeName: &'static CFString;
    static kCTForegroundColorFromContextAttributeName: &'static CFString;
    fn CTLineCreateWithAttributedString(text: &CFAttributedString) -> Option<Cf<CTLine>>;
    pub(crate) safe fn CTLineGetTypographicBounds(
        line: &CTLine, ascent: &mut f64, descent: &mut f64, leading: &mut f64,
    ) -> f64;
    pub(crate) safe fn CTLineDraw(line: &CTLine, ctx: &CGContext);
    pub(crate) fn CTLineGetGlyphRuns(line: &CTLine) -> *const CFArray;
    pub(crate) fn CTRunGetGlyphCount(run: &CTRun) -> isize;
    pub(crate) fn CTRunGetGlyphs(run: &CTRun, range: CFRange, out: *mut u16);
}

pub(crate) fn ui_font(size: f64, bold: bool) -> Option<Cf<CTFont>> {
    // SAFETY: kCTFontUIFontSystem = 2, kCTFontUIFontEmphasizedSystem = 3.
    unsafe { CTFontCreateUIFontForLanguage(if bold { 3 } else { 2 }, size, null()) }
}

pub(crate) enum LineStyle<'a> {
    Colored(&'a CGColor),
    LigatureFromContext(i32),
}

unsafe fn attributes<const N: usize>(
    keys: [&CFString; N], values: [*const c_void; N],
) -> Option<Cf<CFDictionary>> {
    // SAFETY: caller supplies N live CF references. The type callbacks retain
    // keys and values during creation, including the temporary ligature number.
    unsafe {
        CFDictionaryCreate(
            null(), keys.as_ptr().cast(), values.as_ptr(), isize::try_from(N).ok()?,
            &raw const kCFTypeDictionaryKeyCallBacks, &raw const kCFTypeDictionaryValueCallBacks,
        )
    }
}

pub(crate) fn text_line(text: &str, font: &CTFont, style: LineStyle<'_>) -> Option<Cf<CTLine>> {
    let text = CFString::new(text)?;
    // SAFETY: keys are framework constants and values are live CF objects.
    unsafe {
        let font_ptr = core::ptr::from_ref(font).cast::<c_void>();
        let attrs = match style {
            LineStyle::Colored(color) => attributes(
                [kCTFontAttributeName, kCTForegroundColorAttributeName],
                [font_ptr, core::ptr::from_ref(color).cast()],
            ),
            LineStyle::LigatureFromContext(lig) => {
                let number = CFNumberCreate(null(), 3, &lig)?; // kCFNumberSInt32Type
                attributes(
                    [kCTFontAttributeName, kCTLigatureAttributeName, kCTForegroundColorFromContextAttributeName],
                    [font_ptr, core::ptr::from_ref(&*number).cast(), core::ptr::from_ref(kCFBooleanTrue).cast()],
                )
            }
        }?;
        let attributed = CFAttributedStringCreate(null(), &text, &attrs)?;
        CTLineCreateWithAttributedString(&attributed)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn owned_string_keeps_embedded_zero_and_surrogate_pair() {
        let original = "a\0\u{1f30d}";
        let first = CFString::new(original).unwrap();
        let second = first.clone();
        drop(first);
        assert_eq!(CFStringGetLength(&second), 4);
        assert_eq!(second.to_string(), original);
    }

    #[test]
    fn draws_text_into_rgba_bitmap() {
        let pixels = crate::image_atlas::rasterize_coretext_rgba("A", 32, 32).unwrap();
        assert_eq!(pixels.len(), 32 * 32 * 4);
        assert!(pixels.chunks_exact(4).any(|px| px[3] != 0));
    }
}
