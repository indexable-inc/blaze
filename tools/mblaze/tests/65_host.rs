use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

fn main() -> ExitCode {
    let cwd = std::env::current_dir().unwrap();
    let name = String::from("tools");
    let tools = cwd.join(&name);
    let base = PathBuf::from(name);
    let dir = base.join("mblaze");
    let file = cwd.join(dir).join("README.md");
    let bytes = fs::read(&file).unwrap();
    let text = fs::read_to_string(file).unwrap();
    let mut paths: BTreeMap<u32, PathBuf> = BTreeMap::new();
    paths.insert(42, PathBuf::from("tools"));
    if !paths.contains_key(&42) { return ExitCode::FAILURE; }
    let root = paths.get(&42).unwrap();
    let p = Path::new("tools");
    if !fs::metadata(p).is_ok() || !fs::read_dir(root).is_ok() { return ExitCode::FAILURE; }
    if !tools.is_absolute() || bytes.len() != text.len() { return ExitCode::FAILURE; }
    ExitCode::SUCCESS
}
