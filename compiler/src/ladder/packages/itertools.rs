//! itertools = "=0.16.0"
use itertools::{EitherOrBoth, Itertools, MinMaxResult, izip};
fn main() {
    let v = [5, 1, 4, 1, 3, 9, 2, 6];
    println!("{:?} {:?}", v.iter().sorted().collect_vec(), v.iter().sorted_by_key(|x| std::cmp::Reverse(**x)).collect_vec());
    println!("{:?}", (0..4).combinations(2).map(|c| c.iter().join("-")).collect_vec());
    println!("{:?} {}", (0..3).permutations(2).collect_vec(), (0..5).permutations(5).count());
    println!("{:?}", ["a", "b"].iter().cartesian_product(0..2).collect_vec());
    println!("{:?}", (1..=3).powerset().collect_vec());
    println!("{:?}", v.iter().chunk_by(|x| **x % 2).into_iter().map(|(k, g)| (k, g.count())).collect_vec());
    println!("{:?}", v.iter().tuple_windows().map(|(a, b, c)| a + b + c).collect_vec());
    println!("{:?} {:?}", v.iter().unique().collect_vec(), v.iter().duplicates().collect_vec());
    if let MinMaxResult::MinMax(a, b) = v.iter().minmax() { println!("{a} {b}"); }
    println!("{:?}", [1, 2].iter().zip_longest([7, 8, 9].iter()).map(|p| match p { EitherOrBoth::Both(a, b) => a * b, EitherOrBoth::Left(a) | EitherOrBoth::Right(a) => *a }).collect_vec());
    println!("{:?} {:?}", [1, 4, 6].iter().merge(&[2, 3, 7]).collect_vec(), [[1, 5], [2, 3]].iter().kmerge().collect_vec());
    println!("{:?}", v.iter().into_group_map_by(|x| **x > 3).into_iter().sorted().collect_vec());
    println!("{} {:?} {:?}", v.iter().format_with("|", |x, f| f(&format_args!("<{x}>"))), v.iter().position_max(), v.iter().k_smallest(3).collect_vec());
    let mut p = v.iter().peekable();
    println!("{:?} {:?}", p.peeking_take_while(|x| **x != 3).collect_vec(), p.collect_vec());
    println!("{:?} {:?}", izip!(&v, 0.., "abc".chars()).collect_vec(), (1..=4).tree_reduce(|a, b| a * 10 + b));
    println!("{:?} {:?}", [1, 1, 2].iter().all_equal(), ["x", "y"].iter().exactly_one().map_err(|e| e.count()));
}
