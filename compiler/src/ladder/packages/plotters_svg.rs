//! plotters-svg = "=0.3.7"
//! plotters-backend = "=0.3.7"
use plotters_backend::{BackendColor, BackendStyle, DrawingBackend}; use plotters_svg::SVGBackend;
struct St; impl BackendStyle for St { fn color(&self) -> BackendColor { BackendColor { alpha: 0.5, rgb: (1, 20, 255) } } fn stroke_width(&self) -> u32 { 2 } }
fn main() { let mut s = String::new(); { let mut b = SVGBackend::with_string(&mut s, (100, 50)); b.draw_line((1, 2), (30, 40), &St).unwrap(); b.draw_rect((5, 5), (9, 9), &St, true).unwrap(); b.draw_circle((7, 7), 3u32, &St, false).unwrap(); b.fill_polygon([(0, 0), (5, 5), (0, 9)], &St).unwrap(); b.draw_path([(1, 1), (2, 3)], &St).unwrap(); b.present().unwrap(); } println!("{s}"); }
