//! claxon = "=0.4.3"
use claxon::FlacReader;

fn main() {
    // STREAMINFO followed by one constant mono frame: 16 samples of -2 at 44.1 kHz.
    let mut stream = b"fLaC\x80\x00\x00\x22".to_vec();
    stream.extend_from_slice(&[0, 16, 0, 16, 0, 0, 0, 0, 0, 0]);
    stream.extend_from_slice(&((44100u64 << 44) | (15 << 36) | 16).to_be_bytes());
    stream.extend_from_slice(&[0; 16]);
    stream.extend_from_slice(&[0xff, 0xf8, 0x69, 8, 0, 15, 0x30, 0, 0xff, 0xfe, 0x46, 0x88]);
    let mut reader = FlacReader::new(stream.as_slice()).unwrap();
    let info = reader.streaminfo();
    println!(
        "{} {} {}",
        info.sample_rate, info.channels, info.bits_per_sample
    );
    println!(
        "{:?}",
        reader.samples().collect::<Result<Vec<_>, _>>().unwrap()
    );

    *stream.last_mut().unwrap() ^= 1;
    let mut broken = FlacReader::new(stream.as_slice()).unwrap();
    println!("{}", broken.samples().next().unwrap().is_err());
}
