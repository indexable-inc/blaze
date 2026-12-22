//! clap_lex = "=1.1.2"
fn main() {
    let r = clap_lex::RawArgs::new(["bin", "--long=v=1", "--flag", "-abc", "-n-5", "-", "--", "-7.5", "file", "-é1", "--="]); let mut c = r.cursor(); r.next(&mut c);
    while let Some(a) = r.next(&mut c) { println!("{:?} {:?} {} {} {} {:?}", a.to_value(), a.to_long(), a.is_stdio(), a.is_escape(), a.is_negative_number(), a.to_short().map(|mut s| { let f = s.next_flag(); (f, s.is_negative_number(), s.next_value_os().map(|x| x.to_owned())) })); } println!("{:?} {}", r.peek(&c), r.is_end(&c));
}
