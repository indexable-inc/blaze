//! A marker closure identifies the template even when two texts borrow the same types.
use crate::{Parts, Put, Show, Writes, template::{Field, Layout, layout}};

#[rustc_intrinsic]
const fn blaze_text_template<F>() -> &'static str;

/// Fixed parts and options use format syntax. A doubled brace is literal.
/// Inspecting a text imposes no formatting bound on its values.
#[rustc_diagnostic_item = "blaze_text"]
pub trait Text {
    type Holes;
    const TEMPLATE: &'static str;
    const PARTS: Parts = Parts::new(Self::TEMPLATE);
    fn holes(&self) -> &Self::Holes;
    fn template(&self) -> &str {
        Self::TEMPLATE
    }
}

impl<F: FnOnce() -> &'static str, H> Text for (F, H) {
    type Holes = H;
    const TEMPLATE: &'static str = blaze_text_template::<F>();
    fn holes(&self) -> &H {
        &self.1
    }
}

impl Text for &str {
    type Holes = ();
    const TEMPLATE: &'static str = "";
    fn holes(&self) -> &() {
        &()
    }
    fn template(&self) -> &str {
        self
    }
}

fn fixed<P: Put + ?Sized>(out: &mut P, mut text: &str) {
    let mut i = 0;
    while i < text.len() {
        let byte = text.as_bytes()[i];
        if byte == b'{' || byte == b'}' {
            // layout proved the pair and both UTF-8 boundaries.
            out.put_str(&text[..i + 1]);
            text = &text[i + 2..];
            i = 0;
        } else {
            i += 1;
        }
    }
    if !text.is_empty() {
        out.put_str(text);
    }
}

impl Field {
    #[inline]
    fn write<P: Put + ?Sized, T: Show>(&self, out: &mut P, value: &T) {
        fixed(out, self.before);
        if self.debug {
            self.aligned(out, &crate::Dbg(value));
        } else {
            self.aligned(out, value);
        }
    }

    #[inline]
    fn aligned<P: Put + ?Sized, T: Show>(&self, out: &mut P, value: &T) {
        match self.align {
            b'<' => { out.left(value, self.width); }
            b'>' => { out.right(value, self.width); }
            b'^' => { out.center(value, self.width); }
            _ => value.show(out),
        }
    }
}

trait Render {
    const LAYOUT: Layout;
    fn render<P: Put + ?Sized>(&self, out: &mut P);
}

impl<F: FnOnce() -> &'static str, H> Show for (F, H)
where (F, H): Render {
    #[inline]
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        self.render(out);
        fixed(out, Self::LAYOUT.tail);
    }
}

impl<M: FnOnce() -> &'static str> Render for (M, ()) {
    const LAYOUT: Layout = layout(Self::PARTS, 0);
    #[inline]
    fn render<P: Put + ?Sized>(&self, _: &mut P) {}
}

impl<M: FnOnce() -> &'static str, A: Show> Render for (M, (A,)) {
    const LAYOUT: Layout = layout(Self::PARTS, 1);
    #[inline]
    fn render<P: Put + ?Sized>(&self, out: &mut P) {
        Self::LAYOUT.fields[0].write(out, &self.1.0);
    }
}

impl<M: FnOnce() -> &'static str, A: Show, B: Show> Render for (M, (A, B)) {
    const LAYOUT: Layout = layout(Self::PARTS, 2);
    #[inline]
    fn render<P: Put + ?Sized>(&self, out: &mut P) {
        Self::LAYOUT.fields[0].write(out, &self.1.0);
        Self::LAYOUT.fields[1].write(out, &self.1.1);
    }
}

impl<M: FnOnce() -> &'static str, A: Show, B: Show, C: Show> Render for (M, (A, B, C)) {
    const LAYOUT: Layout = layout(Self::PARTS, 3);
    #[inline]
    fn render<P: Put + ?Sized>(&self, out: &mut P) {
        Self::LAYOUT.fields[0].write(out, &self.1.0);
        Self::LAYOUT.fields[1].write(out, &self.1.1);
        Self::LAYOUT.fields[2].write(out, &self.1.2);
    }
}

impl<M: FnOnce() -> &'static str, A: Show, B: Show, C: Show, D: Show> Render for (M, (A, B, C, D)) {
    const LAYOUT: Layout = layout(Self::PARTS, 4);
    #[inline]
    fn render<P: Put + ?Sized>(&self, out: &mut P) {
        Self::LAYOUT.fields[0].write(out, &self.1.0);
        Self::LAYOUT.fields[1].write(out, &self.1.1);
        Self::LAYOUT.fields[2].write(out, &self.1.2);
        Self::LAYOUT.fields[3].write(out, &self.1.3);
    }
}

impl<M: FnOnce() -> &'static str, A: Show, B: Show, C: Show, D: Show, E: Show> Render for (M, (A, B, C, D, E)) {
    const LAYOUT: Layout = layout(Self::PARTS, 5);
    #[inline]
    fn render<P: Put + ?Sized>(&self, out: &mut P) {
        Self::LAYOUT.fields[0].write(out, &self.1.0);
        Self::LAYOUT.fields[1].write(out, &self.1.1);
        Self::LAYOUT.fields[2].write(out, &self.1.2);
        Self::LAYOUT.fields[3].write(out, &self.1.3);
        Self::LAYOUT.fields[4].write(out, &self.1.4);
    }
}

impl<M: FnOnce() -> &'static str, A: Show, B: Show, C: Show, D: Show, E: Show, F: Show> Render for (M, (A, B, C, D, E, F)) {
    const LAYOUT: Layout = layout(Self::PARTS, 6);
    #[inline]
    fn render<P: Put + ?Sized>(&self, out: &mut P) {
        Self::LAYOUT.fields[0].write(out, &self.1.0);
        Self::LAYOUT.fields[1].write(out, &self.1.1);
        Self::LAYOUT.fields[2].write(out, &self.1.2);
        Self::LAYOUT.fields[3].write(out, &self.1.3);
        Self::LAYOUT.fields[4].write(out, &self.1.4);
        Self::LAYOUT.fields[5].write(out, &self.1.5);
    }
}

impl<M: FnOnce() -> &'static str, A: Show, B: Show, C: Show, D: Show, E: Show, F: Show, G: Show> Render for (M, (A, B, C, D, E, F, G)) {
    const LAYOUT: Layout = layout(Self::PARTS, 7);
    #[inline]
    fn render<P: Put + ?Sized>(&self, out: &mut P) {
        Self::LAYOUT.fields[0].write(out, &self.1.0);
        Self::LAYOUT.fields[1].write(out, &self.1.1);
        Self::LAYOUT.fields[2].write(out, &self.1.2);
        Self::LAYOUT.fields[3].write(out, &self.1.3);
        Self::LAYOUT.fields[4].write(out, &self.1.4);
        Self::LAYOUT.fields[5].write(out, &self.1.5);
        Self::LAYOUT.fields[6].write(out, &self.1.6);
    }
}

impl<M: FnOnce() -> &'static str, A: Show, B: Show, C: Show, D: Show, E: Show, F: Show, G: Show, H: Show> Render for (M, (A, B, C, D, E, F, G, H)) {
    const LAYOUT: Layout = layout(Self::PARTS, 8);
    #[inline]
    fn render<P: Put + ?Sized>(&self, out: &mut P) {
        Self::LAYOUT.fields[0].write(out, &self.1.0);
        Self::LAYOUT.fields[1].write(out, &self.1.1);
        Self::LAYOUT.fields[2].write(out, &self.1.2);
        Self::LAYOUT.fields[3].write(out, &self.1.3);
        Self::LAYOUT.fields[4].write(out, &self.1.4);
        Self::LAYOUT.fields[5].write(out, &self.1.5);
        Self::LAYOUT.fields[6].write(out, &self.1.6);
        Self::LAYOUT.fields[7].write(out, &self.1.7);
    }
}
