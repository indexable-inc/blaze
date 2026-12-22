//! pem = "=4.0.1"
use pem::*;
fn main() {
    let mut p = Pem::new("KEY", (0..100u8).collect::<Vec<_>>()); p.headers_mut().add("Proc-Type", "4,ENCRYPTED").unwrap(); println!("{:?}", encode(&p));
    println!("{}", encode_config(&p, EncodeConfig::new().set_line_ending(LineEnding::LF).set_line_wrap(32))); let q = parse(encode(&p)).unwrap(); println!("{} {:?} {:?}", q == p, q.tag(), q.headers().iter().collect::<Vec<_>>()); println!("{}", parse_many(encode_many(&[p.clone(), Pem::new("B", vec![])])).unwrap().len());
    for s in ["", "-----BEGIN A-----\nAA==\n-----END B-----", "-----BEGIN A-----\n!!\n-----END A-----", "-----BEGIN A-----\nAAAA", "junk\n-----BEGIN A-----\r\nQUJD\r\n-----END A-----\r\n"] { println!("{:?}", parse(s).map_err(|e| e.to_string())); } println!("{:?}", p.headers_mut().add("a:b", "c").is_err());
}
