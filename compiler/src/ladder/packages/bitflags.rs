//! bitflags = "=2.9.1"
use bitflags::bitflags;
bitflags! {
    #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
    struct Mode: u32 {
        const READ = 0b001;
        const WRITE = 0b010;
        const RUN = 0b100;
        const ALL = Self::READ.bits() | Self::WRITE.bits() | Self::RUN.bits();
    }
}
fn main() {
    let mode = Mode::READ | Mode::RUN;
    println!("{mode:?} {:#b} {:?}", mode.bits(), !mode);
    println!("{} {} {}", mode.contains(Mode::READ), mode.intersects(Mode::WRITE), Mode::empty().is_empty());
    println!("{:?} {:?} {:?}", Mode::from_bits(8), Mode::from_bits_truncate(10), Mode::from_bits_retain(9));
    for (name, flag) in Mode::ALL.iter_names() { println!("{name} = {}", flag.bits()); }
    let mut m = mode;
    m.toggle(Mode::READ | Mode::WRITE);
    m.insert(Mode::READ);
    m.remove(Mode::RUN);
    println!("{m:?} {:?}", m.symmetric_difference(Mode::ALL));
    println!("{:?} {}", bitflags::parser::from_str::<Mode>("READ | 0x4").unwrap(), bitflags::parser::from_str::<Mode>("FLY").is_err());
}
