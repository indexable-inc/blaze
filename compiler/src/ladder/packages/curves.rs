//! ed25519-dalek = "=2.2.0"
//! p256 = { version = "=0.13.2", features = ["ecdsa"] }
//! crypto-bigint = "=0.5.5"
use {crypto_bigint::{NonZero, U256, U512}, ed25519_dalek::{Signer, SigningKey, Verifier}, p256::{ProjectivePoint, Scalar, ecdsa, elliptic_curve::{Field, PrimeField, sec1::ToEncodedPoint}}};
fn hex(b: impl AsRef<[u8]>) -> String { b.as_ref().iter().map(|x| format!("{x:02x}")).collect() }
fn main() {
    let k = SigningKey::from_bytes(&[5; 32]); let s = k.sign(b"message"); println!("{} {}", hex(k.verifying_key().as_bytes()), hex(s.to_bytes())); println!("{:?} {:?}", k.verifying_key().verify(b"message", &s).is_ok(), k.verifying_key().verify(b"massage", &s).map_err(|e| e.to_string()));
    let x = Scalar::from_repr([9; 32].into()).unwrap(); let p = ProjectivePoint::GENERATOR * x; println!("{}", hex(p.to_affine().to_encoded_point(true).as_bytes())); println!("{} {}", p + ProjectivePoint::GENERATOR == ProjectivePoint::GENERATOR * (x + Scalar::ONE), x * x.invert().unwrap() == Scalar::ONE); let k = ecdsa::SigningKey::from_bytes(&[7; 32].into()).unwrap(); let s: ecdsa::Signature = k.sign(b"hi"); println!("{} {:?}", hex(s.to_bytes()), ecdsa::VerifyingKey::from(&k).verify(b"hi", &s).is_ok());
    let a = U256::from_be_hex("ffffffff00000001000000000000000000000000ffffffffffffffffffffffff"); let (lo, hi) = a.mul_wide(&a); println!("{hi} {lo}"); let w: U512 = hi.concat(&lo); let (q, r) = w.div_rem(&NonZero::new(U512::from(12345u32)).unwrap()); println!("{q} {r} {}", a.bits()); println!("{}", a.add_mod(&U256::ONE, &a.wrapping_add(&U256::from(2u8))));
}
