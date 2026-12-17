use std::{
    ffi::OsStr,
    path::{Path, PathBuf},
};

/// An owned workspace path known to be UTF-8.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct Utf8PathBuf(PathBuf);

impl Utf8PathBuf {
    /// Return the original path unchanged if it is not UTF-8.
    pub fn from_path_buf(path: PathBuf) -> Result<Self, PathBuf> {
        if path.to_str().is_some() { Ok(Self(path)) } else { Err(path) }
    }

    pub fn as_std_path(&self) -> &Path {
        &self.0
    }

    pub fn join(&self, path: &str) -> Self {
        Self(self.0.join(path))
    }

    pub fn into_std_path_buf(self) -> PathBuf {
        self.0
    }
}

impl From<String> for Utf8PathBuf {
    fn from(text: String) -> Self {
        Self(PathBuf::from(text))
    }
}

impl From<&str> for Utf8PathBuf {
    fn from(text: &str) -> Self {
        Self(PathBuf::from(text))
    }
}

impl From<Utf8PathBuf> for PathBuf {
    fn from(path: Utf8PathBuf) -> Self {
        path.into_std_path_buf()
    }
}

impl AsRef<Path> for Utf8PathBuf {
    fn as_ref(&self) -> &Path {
        self.as_std_path()
    }
}

impl AsRef<OsStr> for Utf8PathBuf {
    fn as_ref(&self) -> &OsStr {
        self.0.as_os_str()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn workspace_path_round_trip() -> Result<(), PathBuf> {
        let root = PathBuf::from("répertoire");
        let checked = Utf8PathBuf::from_path_buf(root.clone())?;
        assert_eq!(checked.as_std_path(), root.as_path());
        assert_eq!(checked.join("crates").into_std_path_buf(), root.join("crates"));
        assert_eq!(checked.into_std_path_buf(), root);
        Ok(())
    }

    #[cfg(unix)]
    #[test]
    fn rejects_non_utf8_bytes() {
        use std::{ffi::OsString, os::unix::ffi::OsStringExt};

        let raw = PathBuf::from(OsString::from_vec(vec![0xff]));
        assert_eq!(Utf8PathBuf::from_path_buf(raw.clone()), Err(raw));
    }

    #[cfg(windows)]
    #[test]
    fn rejects_non_utf8_unc_prefix() {
        use std::{ffi::OsString, os::windows::ffi::OsStringExt};

        let mut wide: Vec<u16> = r"\\server\share".encode_utf16().collect();
        wide.push(0xd800);
        let raw = PathBuf::from(OsString::from_wide(&wide));
        assert_eq!(Utf8PathBuf::from_path_buf(raw.clone()), Err(raw));
    }
}
