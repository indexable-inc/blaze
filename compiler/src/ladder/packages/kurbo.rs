//! kurbo = "=0.13.2"
use kurbo::*;
fn main() {
    let p = BezPath::from_svg("M10 10 L90 10 C120 40 60 80 90 90 Q 50 120 10 90 Z m5 5 h3 v-2.5 a3 4 30 0 1 5 6").unwrap(); println!("{}", p.to_svg()); println!("{:?} {:.9} {:.9} {}", p.bounding_box(), p.area(), p.perimeter(1e-6), p.winding(Point::new(50.0, 50.0)));
    let c = CubicBez::new((0., 0.), (10., 50.), (60., -20.), (100., 30.)); println!("{:?} {:.12} {:.12}", c.eval(0.3), c.arclen(1e-9), c.inv_arclen(40.0, 1e-9)); println!("{:?} {:?} {:?}", c.extrema(), c.inflections(), c.nearest(Point::new(40., 12.), 1e-9)); println!("{:?}", c.subsegment(0.2..0.7));
    let a = Affine::rotate(0.7) * Affine::scale_non_uniform(2., 3.) * Affine::translate((1., -4.)); println!("{:?} {:?} {:?}", a, a.inverse() * (a * Point::new(3., 4.)), a.determinant()); println!("{:?}", Line::new((0., 0.), (4., 4.)).crossing_point(Line::new((0., 4.), (4., 0.)))); println!("{:?} {:?}", common::solve_cubic(-6., 11., -6., 1.), common::solve_quadratic(2., -3., 1.));
    let mut n = 0; flatten(&p, 0.1, |_| n += 1); println!("{n} {:?} {:?}", Circle::new((1., 2.), 3.).to_path(0.01).elements().len(), Rect::new(0., 0., 5., 4.).inset(-1.).intersect(Rect::new(2., 2., 9., 9.)));
}
