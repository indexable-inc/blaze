//! sha1 = "=0.10.7"
//! aes = "=0.8.4"
//! cbc = { version = "=0.1.2", features = ["alloc"] }
//! ctr = "=0.9.2"
//! hmac = "=0.12.1"
//! sha2 = "=0.10.9"
//! pbkdf2 = "=0.12.2"
//! rand_chacha = "=0.9.0"
//! flate2 = "=1.1.11"
use {aes::cipher::{BlockDecryptMut, BlockEncryptMut, KeyIvInit, StreamCipher, StreamCipherSeek, block_padding::Pkcs7}, hmac::Mac, rand_chacha::rand_core::{RngCore, SeedableRng}, sha1::Digest, std::io::{Read, Write}};
fn hex(b: impl AsRef<[u8]>) -> String { b.as_ref().iter().map(|x| format!("{x:02x}")).collect() }
fn main() {
    println!("{} {}", hex(sha1::Sha1::digest("abc")), hex(sha1::Sha1::digest(vec![b'a'; 100_000]))); let (k, iv) = ([7u8; 16], [9u8; 16]); let text = b"the quick brown fox jumps over the lazy dog"; let e = cbc::Encryptor::<aes::Aes128>::new(&k.into(), &iv.into()).encrypt_padded_vec_mut::<Pkcs7>(text); println!("{}", hex(&e)); println!("{:?}", cbc::Decryptor::<aes::Aes128>::new(&k.into(), &iv.into()).decrypt_padded_vec_mut::<Pkcs7>(&e).map(|v| v == text)); println!("{:?}", cbc::Decryptor::<aes::Aes128>::new(&k.into(), &iv.into()).decrypt_padded_vec_mut::<Pkcs7>(&e[..16]).is_err());
    let mut b = [0u8; 70]; let mut c = ctr::Ctr64BE::<aes::Aes256>::new(&[3; 32].into(), &iv.into()); c.apply_keystream(&mut b); println!("{}", hex(b)); c.seek(33u32); let mut d = [0u8; 9]; c.apply_keystream(&mut d); println!("{}", d == b[33..42]);
    let mut m = <hmac::Hmac<sha2::Sha256>>::new_from_slice(b"key").unwrap(); m.update(text); let tag = m.clone().finalize().into_bytes(); println!("{} {:?}", hex(tag), m.verify_slice(&tag[..31]).is_err()); println!("{}", hex(pbkdf2::pbkdf2_hmac_array::<sha2::Sha256, 40>(b"password", b"salt", 50)));
    let mut r = rand_chacha::ChaCha20Rng::seed_from_u64(42); println!("{} {}", r.next_u32(), r.next_u64()); r.set_word_pos(1000); println!("{} {}", r.next_u32(), r.get_word_pos()); let mut x = rand_chacha::ChaCha8Rng::from_seed([1; 32]); x.set_stream(5); let mut b = [0; 300]; x.fill_bytes(&mut b); println!("{}", hex(sha1::Sha1::digest(b)));
    let data: Vec<u8> = (0..20_000u32).map(|i| (i * i >> 7) as u8 & 31).collect(); for l in [0, 1, 6, 9] { let mut z = flate2::write::GzEncoder::new(vec![], flate2::Compression::new(l)); z.write_all(&data).unwrap(); let z = z.finish().unwrap(); let mut out = vec![]; flate2::read::GzDecoder::new(&z[..]).read_to_end(&mut out).unwrap(); println!("{} {} {}", z.len(), hex(sha1::Sha1::digest(&z)), out == data); } let mut s = String::new(); println!("{:?}", flate2::read::ZlibDecoder::new(&b"\x78\x9cjunk"[..]).read_to_string(&mut s).map_err(|e| e.to_string()));
}
