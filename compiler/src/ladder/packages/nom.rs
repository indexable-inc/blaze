//! nom = "=8.0.0"
use nom::{IResult, Parser, branch::alt, bytes::complete::{tag, take_while1}, character::complete::{char, digit1, multispace0}, combinator::{all_consuming, map, map_res, opt, recognize}, error::Error, multi::{fold_many0, separated_list0}, number::complete::be_u16, sequence::{delimited, pair, preceded}};
#[derive(Debug)] enum V { N(i64), L(Vec<V>), S(String) }
fn value(s: &str) -> IResult<&str, V> {
    preceded(multispace0, alt((
        map(map_res(recognize(pair(opt(char('-')), digit1)), str::parse), V::N),
        map(delimited(char('['), separated_list0(preceded(multispace0, char(',')), value), preceded(multispace0, char(']'))), V::L),
        map(take_while1(char::is_alphabetic), |s: &str| V::S(s.into())),
    ))).parse(s)
}
fn sum(s: &str) -> IResult<&str, i64> {
    let mut n = map_res(digit1, str::parse::<i64>);
    let (s, first) = n.parse(s)?;
    fold_many0(pair(alt((char('+'), char('-'))), n), move || first, |a, (op, b)| if op == '+' { a + b } else { a - b }).parse(s)
}
fn main() {
    for s in ["[1, -22,[x , é], []]rest", "99999999999999999999", "[1,", "", "?"] { println!("{:?}", value(s)); }
    println!("{:?} {:?}", sum("10+20-5*2"), all_consuming(sum).parse("1+"));
    println!("{:?} {:?}", be_u16::<_, Error<&[u8]>>(&[1, 2, 3][..]), tag::<_, _, Error<&[u8]>>("ab").parse(&b"abc"[..]));
}
