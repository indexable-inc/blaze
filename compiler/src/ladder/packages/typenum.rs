//! typenum = "=1.20.1"
use typenum::{consts::*, assert_type_eq, *};
type Fact4 = Prod<U2, Prod<U3, U4>>;
fn main() {
    println!("{} {} {} {}", <Sum<U100, U28>>::USIZE, <Diff<U1000, U1>>::U64, Fact4::U32, <Exp<U3, U20>>::U64);
    println!("{} {} {} {}", <Quot<U1000, U7>>::U8, <Mod<U1000, U7>>::U8, <Gcf<U84, U36>>::U8, <Log2<U1023>>::U8);
    println!("{} {} {} {}", <Sum<N7, P5>>::I32, <Prod<N3, N4>>::I64, <Quot<N7, P2>>::I8, <Mod<N7, P2>>::I8); println!("{} {} {}", <Shleft<U5, U10>>::U32, <Xor<U12, U10>>::U8, <Sqrt<U120>>::U8);
    println!("{:?} {} {}", <U5 as Cmp<U7>>::Output::to_ordering(), <Le<U5, U5>>::BOOL, <Gr<N1, P1>>::BOOL); println!("{} {}", <Maximum<U9, U4>>::U8, <Minimum<N9, P4>>::I8);
    assert_type_eq!(Square<U12>, U144); println!("{:?} {}", U6::new(), <tarr![U1, U2, U3] as Len>::Output::USIZE); println!("{}", <U4294967296 as Unsigned>::U64);
}
