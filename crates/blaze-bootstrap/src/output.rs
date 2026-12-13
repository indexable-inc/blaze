//! Filesystem boundary for the Stage-1 driver's linked image.

use std::fs;
use std::io;
use std::path::Path;

pub fn write_executable(path: &Path, bytes: &[u8]) -> io::Result<()> {
    // A truncated Mach-O can retain the old vnode's cached signature on macOS.
    // Give each linked image its own inode, even when reusing the same -o path.
    match fs::remove_file(path) {
        Ok(()) => {}
        Err(err) if err.kind() == io::ErrorKind::NotFound => {}
        Err(err) => return Err(err),
    }
    fs::write(path, bytes)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        let mut perms = fs::metadata(path)?.permissions();
        perms.set_mode(0o755);
        fs::set_permissions(path, perms)?;
    }
    Ok(())
}
