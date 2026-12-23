use std::fs::{self, File};
use std::io::{ErrorKind, Result, Write};
use std::path::PathBuf;

/// Keys are single file names. A successful compare-and-swap publishes all
/// bytes at once. A process crash may leave either the old or new value.
pub trait Storage {
    fn get(&self, key: &str) -> Result<Option<Vec<u8>>>;
    fn exists(&self, key: &str) -> Result<bool> {
        Ok(self.get(key)?.is_some())
    }
    fn publish(&self, key: &str, old: Option<&[u8]>, bytes: &[u8]) -> Result<bool>;
}

/// A dedicated, trusted local directory. Keep its path stable while in use.
pub struct Disk {
    root: PathBuf,
    sync: bool,
}

impl Disk {
    pub fn new(root: PathBuf, sync: bool) -> Self {
        Self { root, sync }
    }
}

fn check(key: &str) -> Result<()> {
    if key.is_empty() || !key.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-') {
        return Err(ErrorKind::InvalidInput.into());
    }
    Ok(())
}

impl Storage for Disk {
    fn exists(&self, key: &str) -> Result<bool> {
        check(key)?;
        self.root.join(key).try_exists()
    }

    fn get(&self, key: &str) -> Result<Option<Vec<u8>>> {
        check(key)?;
        match fs::read(self.root.join(key)) {
            Ok(bytes) => Ok(Some(bytes)),
            Err(e) if e.kind() == ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e),
        }
    }

    fn publish(&self, key: &str, old: Option<&[u8]>, bytes: &[u8]) -> Result<bool> {
        check(key)?;
        fs::create_dir_all(&self.root)?;
        // Never rename the lock inode. Death releases it and the next writer
        // truncates any abandoned staging file, even after a complete write.
        let lock = File::options().create(true).write(true).truncate(false).open(self.root.join(".lock"))?;
        lock.lock()?;
        if self.get(key)?.as_deref() != old {
            return Ok(false);
        }
        let temp = self.root.join(".pending");
        let mut file = File::create(&temp)?;
        file.write_all(bytes)?;
        if self.sync {
            file.sync_all()?;
        }
        fs::rename(temp, self.root.join(key))?;
        if self.sync {
            File::open(&self.root)?.sync_all()?;
        }
        Ok(true)
    }
}

pub(crate) fn name(s: &str) -> Result<String> {
    check(s)?;
    // Hex keeps distinct names distinct on case-insensitive volumes.
    let mut key = String::new();
    for b in s.bytes() {
        key.push_str(&format!("{b:02x}"));
    }
    Ok(key)
}

impl Disk {
    pub(crate) fn schemas(&self) -> Result<Vec<(String, String)>> {
        let entries = match fs::read_dir(&self.root) {
            Ok(entries) => entries,
            Err(e) if e.kind() == ErrorKind::NotFound => return Ok(Vec::new()),
            Err(e) => return Err(e),
        };
        let mut schemas = Vec::new();
        for entry in entries {
            let file = entry?.file_name();
            let key = file.to_str().ok_or_else(crate::invalid)?;
            if key.starts_with('.') || key.contains('-') || key.contains('_') { continue; }
            if !key.bytes().all(|b| b.is_ascii_hexdigit()) || key.len() % 2 != 0 {
                return Err(crate::invalid());
            }
            let mut decoded = String::new();
            for i in (0..key.len()).step_by(2) {
                let b = u8::from_str_radix(&key[i..i + 2], 16).map_err(|_| crate::invalid())?;
                decoded.push(char::from(b));
            }
            check(&decoded)?;
            if key.bytes().any(|b| b.is_ascii_uppercase()) { return Err(crate::invalid()); }
            schemas.push((decoded, key.to_string()));
        }
        schemas.sort();
        Ok(schemas)
    }
}
