//! walkdir = "=3.1.1"
//! tempfile = "=3.27.0"
//! memmap2 = "=0.9.12"
use std::{fs, io::{Read, Seek, Write}};
fn main() -> std::io::Result<()> {
    let d = tempfile::tempdir()?; for p in ["a/b/c.txt", "a/z", "m", "q/r/s/t"] { let p = d.path().join(p); fs::create_dir_all(p.parent().unwrap())?; fs::write(&p, p.file_name().unwrap().as_encoded_bytes())?; } let l = |w: walkdir::WalkDir| w.into_iter().map(|e| e.map(|e| format!("{} {:?} {}", e.depth(), e.path().strip_prefix(d.path()).unwrap(), e.file_type().is_dir())).unwrap()).collect::<Vec<_>>(); println!("{:?}", l(walkdir::WalkDir::new(d.path()).sort_by_file_name())); println!("{:?}", l(walkdir::WalkDir::new(d.path()).sort_by_file_name().contents_first(true).min_depth(1).max_depth(2)));
    let mut t = tempfile::NamedTempFile::new_in(d.path())?; t.write_all(&[7; 5000])?; let mut m = unsafe { memmap2::MmapMut::map_mut(t.as_file())? }; m[4096] = 1; m.flush()?; t.rewind()?; let mut v = vec![]; t.read_to_end(&mut v)?; println!("{} {:?}", v.len(), &v[4094..4098]); let r = m.make_read_only()?; println!("{}", r.iter().map(|x| *x as u32).sum::<u32>()); let k = t.persist(d.path().join("kept")).unwrap(); println!("{} {}", k.metadata()?.len(), d.path().join("kept").exists()); let p = d.path().to_owned(); d.close()?; println!("{}", p.exists()); Ok(())
}
