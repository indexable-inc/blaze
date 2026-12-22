//! winnow = "=1.0.5"
use winnow::{ascii::*, combinator::*, prelude::*, token::*, binary};
#[derive(Debug, Clone, PartialEq)]
enum Json { Null, Bool(bool), Num(f64), Str(String), List(Vec<Json>), Map(Vec<(String, Json)>) }
fn string(i: &mut &str) -> ModalResult<String> {
    delimited('"', repeat(0.., alt((none_of(['"', '\\']), preceded('\\', alt(('n'.value('\n'), '"', '\\')))))).fold(String::new, |mut s, c| { s.push(c); s }), '"').parse_next(i)
}
fn json(i: &mut &str) -> ModalResult<Json> {
    delimited(multispace0, alt((
        "null".value(Json::Null), "true".value(Json::Bool(true)), "false".value(Json::Bool(false)), float.map(Json::Num), string.map(Json::Str),
        delimited('[', separated(0.., json, ','), ']').map(Json::List),
        delimited('{', separated(0.., separated_pair(preceded(multispace0, string), (multispace0, ':'), json), ','), (multispace0, '}')).map(Json::Map),
    )), multispace0).parse_next(i)
}
fn sum(i: &mut &str) -> ModalResult<i64> { let f = term(i)?; repeat(0.., (one_of(['+', '-']), term)).fold(move || f, |a, (o, b)| if o == '+' { a + b } else { a - b }).parse_next(i) }
fn term(i: &mut &str) -> ModalResult<i64> { let f = atom(i)?; repeat(0.., (one_of(['*', '/']), atom)).fold(move || f, |a, (o, b)| if o == '*' { a * b } else { a / b }).parse_next(i) }
fn atom(i: &mut &str) -> ModalResult<i64> { delimited(space0, alt((dec_int, delimited('(', sum, ')'))), space0).parse_next(i) }
fn main() {
    for s in [r#" {"a": [1, 2.5e3, -0], "b\n": {"c": null}, "d": "x\"y"} "#, "[true,false]", "[1,", "\"open", "nul", "[]"] { println!("{:?}", json.parse(s).map_err(|e| (e.offset(), e.to_string()))); }
    for s in ["1+2*3-4", " ( 2 + 3 ) * -4 / 3", "7-", "9223372036854775808"] { println!("{:?}", sum.parse(s).map_err(|e| e.offset())); }
    let mut b = &[0u8, 1, 2, 3, 4, 5, 6, 7, 8, 9][..];
    let r: ModalResult<(u16, u32, &[u8])> = (binary::be_u16, binary::le_u32, binary::length_take(binary::u8.map(|x: u8| x - 4))).parse_next(&mut b); println!("{r:?} {b:?}");
    let mut s = "ff-12,abc;rest";
    let r: ModalResult<(u32, &str, &str)> = (hex_uint, take_until(1.., ';'), take(2usize)).parse_next(&mut s); println!("{r:?} {s:?}");
    let r: ModalResult<(Vec<u8>, &str)> = repeat_till(1.., terminated(dec_uint::<_, u8, _>, ','), "end").parse_next(&mut "1,22,255,end!"); println!("{r:?}");
    let r: ModalResult<Vec<u8>> = separated(2..=3, dec_uint::<_, u8, _>, ' ').parse_next(&mut "1 2 3 4"); println!("{r:?}");
    let r: ModalResult<&str> = peek(take_while(2..4, 'a'..='f')).parse_next(&mut "abcdef"); println!("{r:?}");
}
