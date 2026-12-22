//! pbkdf2 = "=0.13.0"
//! sha2 = "=0.11.3"
//! hmac = "=0.13.0"
fn main() { for (p, s, n) in [("password", "salt", 1), ("password", "salt", 2), ("passwordPASSWORDpassword", "saltSALTsaltSALTsaltSALTsaltSALTsalt", 300)] { let mut k = [0u8; 40]; pbkdf2::pbkdf2_hmac::<sha2::Sha256>(p.as_bytes(), s.as_bytes(), n, &mut k); println!("{k:02x?}"); } println!("{:02x?}", pbkdf2::pbkdf2_hmac_array::<sha2::Sha512, 20>(b"p", b"s", 5)); }
