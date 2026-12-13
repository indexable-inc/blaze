use std::path::PathBuf;

use super::private;
use crate::{FileName, temp::TempDir, some};

/// A root of its own (the guard that removes it; hold it for the test), and the store under
/// it, not made yet.
fn store(what: &str) -> (TempDir, PathBuf, FileName) {
    let root = TempDir::for_test(&format!("blaze-core-private-{what}-"));
    let store = root.join("store");
    (root, store, some(FileName::new("store")))
}

#[test]
fn a_missing_directory_is_made_and_is_the_users_alone() -> std::io::Result<()> {
    let (_root, dir, _) = store("missing");
    assert_eq!(private(&dir.join("deep"), &some(FileName::new("store/deep")))?, None);
    assert!(dir.join("deep").is_dir());
    Ok(())
}

#[cfg(windows)]
#[test]
fn secrets_refuse_even_read_only_access_by_others() {
    use std::{fs::File, io::ErrorKind, process::Command};

    use super::check_secret_file;

    let (root, _, _) = store("secret");
    let path = root.join("empty");
    let writer = File::create_new(&path).unwrap();
    let change = |args: &[&str]| {
        let status = Command::new("icacls.exe").arg(&path).args(args).status().unwrap();
        assert!(status.success(), "icacls {args:?} failed: {status}");
    };
    // Use SIDs so the test works independent of the OS language. Grant only OWNER RIGHTS.
    change(&["/inheritance:r", "/grant:r", "*S-1-3-4:F"]);
    check_secret_file(&writer).unwrap();
    let reader = File::open(&path).unwrap();
    check_secret_file(&reader).unwrap();

    // Allow Everyone to read. Both handles must see the change before any bytes pass.
    change(&["/grant", "*S-1-1-0:R"]);
    for file in [&reader, &writer] {
        assert_eq!(check_secret_file(file).unwrap_err().kind(), ErrorKind::PermissionDenied);
    }
}

#[cfg(unix)]
mod unix {
    use std::{os::unix::fs::PermissionsExt as _, path::Path};

    use super::{private, store};
    use crate::{Access, FileName, some};

    fn chmod(path: &Path, mode: u32) -> std::io::Result<()> {
        std::fs::set_permissions(path, std::fs::Permissions::from_mode(mode))
    }

    fn mode(path: &Path) -> std::io::Result<u32> {
        Ok(std::fs::metadata(path)?.permissions().mode() & 0o7777)
    }

    #[test]
    fn a_made_directory_is_the_users_to_read_too() -> std::io::Result<()> {
        let (_root, dir, name) = store("made");
        assert_eq!(private(&dir, &name)?, None);
        assert_eq!(mode(&dir)?, 0o700);
        Ok(())
    }

    #[test]
    fn a_directory_others_read_is_closed_to_them() -> std::io::Result<()> {
        let (_root, dir, name) = store("closed");
        std::fs::create_dir(&dir)?;
        chmod(&dir, 0o755)?;
        assert_eq!(private(&dir, &name)?, None);
        assert_eq!(mode(&dir)?, 0o700);
        Ok(())
    }

    #[test]
    fn a_directory_others_write_is_refused_and_left_as_it_is() -> std::io::Result<()> {
        for refused in [0o770, 0o707, 0o777] {
            let (_root, dir, name) = store(&format!("open-{refused:o}"));
            std::fs::create_dir(&dir)?;
            chmod(&dir, refused)?;
            assert_eq!(
                private(&dir, &name)?,
                Some((name, Access::OthersWrite)),
                "{refused:o}"
            );
            assert_eq!(mode(&dir)?, refused);
        }
        Ok(())
    }

    #[test]
    fn a_file_anyone_may_write_is_refused_by_its_name() -> std::io::Result<()> {
        let (_root, dir, name) = store("file");
        std::fs::create_dir_all(dir.join("packs"))?;
        std::fs::write(dir.join("packs/a"), b"a")?;
        chmod(&dir.join("packs/a"), 0o646)?;
        let file = some(FileName::new("store/packs/a"));
        assert_eq!(private(&dir, &name)?, Some((file, Access::OthersWrite)));
        Ok(())
    }

    /// A umask of 002 gives every file its group's write bit: harmless while the group cannot
    /// reach the files, refused while it can.
    #[test]
    fn a_file_its_group_may_write_is_refused_only_while_the_group_gets_in() -> std::io::Result<()> {
        let (_root, dir, name) = store("group");
        std::fs::create_dir(&dir)?;
        chmod(&dir, 0o700)?;
        std::fs::write(dir.join("index"), b"i")?;
        chmod(&dir.join("index"), 0o664)?;
        assert_eq!(private(&dir, &name)?, None);
        chmod(&dir, 0o710)?;
        let file = some(FileName::new("store/index"));
        assert_eq!(private(&dir, &name)?, Some((file, Access::OthersWrite)));
        Ok(())
    }

    #[test]
    fn a_link_is_checked_by_what_it_points_at() -> std::io::Result<()> {
        let (root, dir, name) = store("link");
        std::fs::create_dir(&dir)?;
        let outside = root.join("outside");
        std::fs::write(&outside, b"o")?;
        chmod(&outside, 0o666)?;
        std::os::unix::fs::symlink(&outside, dir.join("value"))?;
        let file = some(FileName::new("store/value"));
        assert_eq!(private(&dir, &name)?, Some((file, Access::OthersWrite)));
        Ok(())
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn a_macos_extended_acl_on_dir_or_child_is_refused() -> std::io::Result<()> {
        use super::super::check_dir_private;

        let (_root, dir, name) = store("macos-acl");
        std::fs::create_dir(&dir)?;
        chmod(&dir, 0o700)?;
        assert_eq!(check_dir_private(&dir)?, Access::Alone);
        assert_eq!(private(&dir, &name)?, None);

        // Attach an extended ACL to the directory itself: POSIX 0700 alone would miss it.
        let added = std::process::Command::new("/bin/chmod")
            .args(["+a", "everyone allow list"])
            .arg(&dir)
            .status()?;
        assert!(added.success(), "/bin/chmod +a failed: {added}");

        assert_eq!(check_dir_private(&dir)?, Access::ExtendedAcl);
        assert_eq!(private(&dir, &name)?, Some((name.clone(), Access::ExtendedAcl)));

        // Stripping the ACL with `chmod -N` makes it pass again.
        let cleared = std::process::Command::new("/bin/chmod")
            .arg("-N")
            .arg(&dir)
            .status()?;
        assert!(cleared.success(), "/bin/chmod -N failed: {cleared}");
        assert_eq!(check_dir_private(&dir)?, Access::Alone);
        assert_eq!(private(&dir, &name)?, None);

        // An extended ACL on a child file under the private dir is also caught.
        let child = dir.join("secret");
        std::fs::write(&child, b"s")?;
        chmod(&child, 0o600)?;
        let child_acl = std::process::Command::new("/bin/chmod")
            .args(["+a", "everyone allow read"])
            .arg(&child)
            .status()?;
        assert!(child_acl.success(), "/bin/chmod +a on child failed: {child_acl}");
        let file = some(FileName::new("store/secret"));
        assert_eq!(private(&dir, &name)?, Some((file, Access::ExtendedAcl)));
        Ok(())
    }
}
