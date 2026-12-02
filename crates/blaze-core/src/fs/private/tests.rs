use std::path::PathBuf;

use super::private;
use crate::{FileName, temp::TempDir};

/// A root of its own (the guard that removes it; hold it for the test), and the store under
/// it, not made yet.
fn store(what: &str) -> (TempDir, PathBuf, FileName) {
    let root = TempDir::for_test(&format!("blaze-core-private-{what}-"));
    let store = root.join("store");
    (root, store, FileName::new("store").unwrap())
}

#[test]
fn a_missing_directory_is_made_and_is_the_users_alone() {
    let (_root, dir, _) = store("missing");
    assert_eq!(private(&dir.join("deep"), &FileName::new("store/deep").unwrap()).unwrap(), None);
    assert!(dir.join("deep").is_dir());
}

#[cfg(unix)]
mod unix {
    use std::{os::unix::fs::PermissionsExt as _, path::Path};

    use super::{private, store};
    use crate::{Access, FileName};

    fn chmod(path: &Path, mode: u32) {
        std::fs::set_permissions(path, std::fs::Permissions::from_mode(mode)).unwrap();
    }

    fn mode(path: &Path) -> u32 {
        std::fs::metadata(path).unwrap().permissions().mode() & 0o7777
    }

    #[test]
    fn a_made_directory_is_the_users_to_read_too() {
        let (_root, dir, name) = store("made");
        assert_eq!(private(&dir, &name).unwrap(), None);
        assert_eq!(mode(&dir), 0o700);
    }

    #[test]
    fn a_directory_others_read_is_closed_to_them() {
        let (_root, dir, name) = store("closed");
        std::fs::create_dir(&dir).unwrap();
        chmod(&dir, 0o755);
        assert_eq!(private(&dir, &name).unwrap(), None);
        assert_eq!(mode(&dir), 0o700);
    }

    #[test]
    fn a_directory_others_write_is_refused_and_left_as_it_is() {
        for refused in [0o770, 0o707, 0o777] {
            let (_root, dir, name) = store(&format!("open-{refused:o}"));
            std::fs::create_dir(&dir).unwrap();
            chmod(&dir, refused);
            assert_eq!(
                private(&dir, &name).unwrap(),
                Some((name, Access::OthersWrite)),
                "{refused:o}"
            );
            assert_eq!(mode(&dir), refused);
        }
    }

    #[test]
    fn a_file_anyone_may_write_is_refused_by_its_name() {
        let (_root, dir, name) = store("file");
        std::fs::create_dir_all(dir.join("packs")).unwrap();
        std::fs::write(dir.join("packs/a"), b"a").unwrap();
        chmod(&dir.join("packs/a"), 0o646);
        let file = FileName::new("store/packs/a").unwrap();
        assert_eq!(private(&dir, &name).unwrap(), Some((file, Access::OthersWrite)));
    }

    /// A umask of 002 gives every file its group's write bit: harmless while the group cannot
    /// reach the files, refused while it can.
    #[test]
    fn a_file_its_group_may_write_is_refused_only_while_the_group_gets_in() {
        let (_root, dir, name) = store("group");
        std::fs::create_dir(&dir).unwrap();
        chmod(&dir, 0o700);
        std::fs::write(dir.join("index"), b"i").unwrap();
        chmod(&dir.join("index"), 0o664);
        assert_eq!(private(&dir, &name).unwrap(), None);
        chmod(&dir, 0o710);
        let file = FileName::new("store/index").unwrap();
        assert_eq!(private(&dir, &name).unwrap(), Some((file, Access::OthersWrite)));
    }

    #[test]
    fn a_link_is_checked_by_what_it_points_at() {
        let (_root, dir, name) = store("link");
        std::fs::create_dir(&dir).unwrap();
        let outside = dir.parent().unwrap().join("outside");
        std::fs::write(&outside, b"o").unwrap();
        chmod(&outside, 0o666);
        std::os::unix::fs::symlink(&outside, dir.join("value")).unwrap();
        let file = FileName::new("store/value").unwrap();
        assert_eq!(private(&dir, &name).unwrap(), Some((file, Access::OthersWrite)));
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn a_macos_extended_acl_on_dir_or_child_is_refused() {
        use super::super::check_dir_private;

        let (_root, dir, name) = store("macos-acl");
        std::fs::create_dir(&dir).unwrap();
        chmod(&dir, 0o700);
        assert_eq!(check_dir_private(&dir).unwrap(), Access::Alone);
        assert_eq!(private(&dir, &name).unwrap(), None);

        // Attach an extended ACL to the directory itself: POSIX 0700 alone would miss it.
        let added = std::process::Command::new("/bin/chmod")
            .args(["+a", "everyone allow list"])
            .arg(&dir)
            .status()
            .expect("run /bin/chmod +a");
        assert!(added.success(), "/bin/chmod +a failed: {added}");

        assert_eq!(check_dir_private(&dir).unwrap(), Access::ExtendedAcl);
        assert_eq!(private(&dir, &name).unwrap(), Some((name.clone(), Access::ExtendedAcl)));

        // Stripping the ACL with `chmod -N` makes it pass again.
        let cleared = std::process::Command::new("/bin/chmod")
            .arg("-N")
            .arg(&dir)
            .status()
            .expect("run /bin/chmod -N");
        assert!(cleared.success(), "/bin/chmod -N failed: {cleared}");
        assert_eq!(check_dir_private(&dir).unwrap(), Access::Alone);
        assert_eq!(private(&dir, &name).unwrap(), None);

        // An extended ACL on a child file under the private dir is also caught.
        let child = dir.join("secret");
        std::fs::write(&child, b"s").unwrap();
        chmod(&child, 0o600);
        let child_acl = std::process::Command::new("/bin/chmod")
            .args(["+a", "everyone allow read"])
            .arg(&child)
            .status()
            .expect("run /bin/chmod +a on child");
        assert!(child_acl.success(), "/bin/chmod +a on child failed: {child_acl}");
        let file = FileName::new("store/secret").unwrap();
        assert_eq!(private(&dir, &name).unwrap(), Some((file, Access::ExtendedAcl)));
    }
}
