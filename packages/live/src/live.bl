//! Builds the package of a module, and builds it again when one of its sources changes.

use crate::{Code, LoadError, Panicked};
use std::fs;
use std::io::ErrorKind;
use std::marker::Tuple;
use std::os::unix::fs::MetadataExt;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

/// The code of a `#[blaze::module]` function that follows its sources.
pub struct Live<F> {
    code: Code<F>,
    source: Source,
}

/// What `Live::refresh` did.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refresh {
    /// No source changed, or what the compiler made of them is the same.
    Same,
    /// The next call runs new code.
    New,
    /// The old code stays, for this reason. The next try waits for another change.
    Failed(String),
}

impl<F: Copy> Live<F> {
    /// Builds the function `entry` of `package` and loads it. The package is a folder with this name: the one that the
    /// program was built from, or one inside or beside it.
    pub fn open(package: &str, entry: &str) -> Result<Live<F>, LoadError> {
        let program = std::env::current_exe().map_err(|error| LoadError::Missing(format!("the path of this program: {error}")))?;
        // PACKAGE/target/blaze/NAME, and one more folder for a test.
        let built = program.ancestors().find(|at| at.ends_with("target/blaze")).and_then(|at| at.ancestors().nth(2));
        let Some(home) = built else {
            return Err(LoadError::Missing(format!("{} is not in the `target/blaze` of a package, so nothing says where `{package}` is", program.display())));
        };
        let places = [Some(home.to_owned()).filter(|own| own.ends_with(package)), Some(home.join(package)), home.parent().map(|up| up.join(package))];
        let Some(folder) = places.into_iter().flatten().find(|at| at.join("Cargo.toml").is_file()) else {
            return Err(LoadError::Missing(format!("there is no package `{package}` in or beside {}", home.display())));
        };
        Live::open_in(folder, entry)
    }

    /// As `open`, for the package in `folder`.
    pub fn open_in(folder: PathBuf, entry: &str) -> Result<Live<F>, LoadError> {
        let mut source = Source { folder, entry: entry.into(), inputs: Vec::new(), image: Vec::new(), failed: false };
        source.build()?;
        let image = source.read_image()?;
        let code = source.load(&image)?;
        source.image = image;
        Ok(Live { code, source })
    }

    /// Builds and loads again when a source changed, and waits for that. Without a change it only asks the system about
    /// each source. Call it where a change of behavior is fine, such as between two frames.
    pub fn refresh(&mut self) -> Refresh {
        match self.source.renew() {
            Ok(None) => Refresh::Same,
            Ok(Some(code)) => {
                self.code = code;
                Refresh::New
            }
            Err(error) => Refresh::Failed(error.to_string()),
        }
    }

    /// Calls the function with a tuple of its arguments. See [`Code::call`].
    pub fn call<A: Tuple, R>(&self, args: A) -> Result<R, Panicked>
    where
        F: Fn<A, Output = R>,
    {
        self.code.call(args)
    }
}

struct Source {
    folder: PathBuf,
    entry: String,
    /// What the last build read, and what it looked for in vain.
    inputs: Vec<Input>,
    /// The file that the running code came from.
    image: Vec<u8>,
    /// The last change did not become code.
    failed: bool,
}

struct Input {
    path: PathBuf,
    /// Its size, inode, and times of change of its text and of the file. Those are of the text that the compiler saw, so
    /// that a change during the build is not lost.
    seen: Option<Stamp>,
}

type Stamp = [i128; 4];

impl Input {
    fn changed(&self) -> bool {
        let nanoseconds = |seconds: i64, rest: i64| i128::from(seconds) * 1_000_000_000 + i128::from(rest);
        let now = match fs::metadata(&self.path) {
            Ok(m) => Some([m.size().into(), m.ino().into(), nanoseconds(m.mtime(), m.mtime_nsec()), nanoseconds(m.ctime(), m.ctime_nsec())]),
            Err(error) if matches!(error.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) => None,
            // Whatever it is, the compiler says it better.
            Err(_) => return true,
        };
        now != self.seen
    }

    fn parse(line: &str) -> Option<Input> {
        if let Some(path) = line.strip_prefix("- ") {
            return Some(Input { path: path.into(), seen: None });
        }
        let mut words = line.splitn(5, ' ');
        let mut seen = [0; 4];
        for number in &mut seen {
            *number = words.next()?.parse().ok()?;
        }
        Some(Input { path: words.next()?.into(), seen: Some(seen) })
    }
}

impl Source {
    /// New code, or none where nothing changed.
    fn renew<F: Copy>(&mut self) -> Result<Option<Code<F>>, LoadError> {
        if !self.inputs.iter().any(Input::changed) {
            return Ok(None);
        }
        let was_failed = std::mem::replace(&mut self.failed, true);
        self.build()?;
        let image = self.read_image()?;
        // A changed comment is no new code. After an error the caller wants to hear that it is gone.
        let code = if image == self.image && !was_failed { None } else { Some(self.load(&image)?) };
        self.image = image;
        self.failed = false;
        Ok(code)
    }

    fn built(&self, ending: &str) -> PathBuf {
        let package = self.folder.file_name().map_or_else(String::new, |name| name.to_string_lossy().replace('-', "_"));
        self.folder.join("target/blaze").join(format!("{package}.{}.{ending}", self.entry))
    }

    fn build(&mut self) -> Result<(), LoadError> {
        let made = Command::new("blaze").arg("build").arg(&self.folder).args(["--module", &self.entry]).output();
        let made = made.map_err(|error| {
            LoadError::Missing(format!("cannot start `blaze build`: {error}. It has to be on the PATH, and a program under `blaze run` starts no other: build it and start it by itself"))
        })?;
        let inputs = self.built("inputs");
        match fs::read_to_string(&inputs) {
            Ok(text) => self.inputs = text.lines().map(Input::parse).collect::<Option<_>>().ok_or_else(|| LoadError::Missing(format!("{} is damaged. Remove it", inputs.display())))?,
            // The package was never read. The message of the compiler says why.
            Err(error) if error.kind() == ErrorKind::NotFound && !made.status.success() => {}
            Err(error) => return Err(LoadError::Missing(format!("{}: {error}. Remove the folder that it is in", inputs.display()))),
        }
        if made.status.success() {
            return Ok(());
        }
        let text = String::from_utf8_lossy(&made.stdout).into_owned() + &String::from_utf8_lossy(&made.stderr);
        Err(LoadError::Build(text))
    }

    fn read_image(&self) -> Result<Vec<u8>, LoadError> {
        let file = self.built("dylib");
        fs::read(&file).map_err(|error| LoadError::Missing(format!("{}: {error}", file.display())))
    }

    /// Loads a copy with a name of its own, since the loader gives the old code for an old name. The copy is gone from
    /// the disk afterwards.
    fn load<F: Copy>(&self, image: &[u8]) -> Result<Code<F>, LoadError> {
        static LOADS: AtomicU64 = AtomicU64::new(0);
        let number = LOADS.fetch_add(1, Ordering::Relaxed);
        let copy = self.built(&format!("{}-{number}.dylib", std::process::id()));
        let failed = |error: std::io::Error| LoadError::Missing(format!("{}: {error}", copy.display()));
        fs::write(&copy, image).map_err(failed)?;
        // SAFETY: `blaze build` just wrote these bytes for a `#[blaze::module]` function of the sources in `folder`.
        let code = unsafe { Code::open(&copy) };
        fs::remove_file(&copy).map_err(failed)?;
        code
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_input_is_changed_when_its_file_is_another_or_gone() {
        let file = std::env::temp_dir().join("blaze live input");
        let gone = Input::parse(&format!("- {}", file.display())).unwrap();
        fs::write(&file, "one").unwrap();
        assert!(gone.changed());
        let m = fs::metadata(&file).unwrap();
        let line = format!("{} {} {}{:09} {}{:09} {}", m.size(), m.ino(), m.mtime(), m.mtime_nsec(), m.ctime(), m.ctime_nsec(), file.display());
        let input = Input::parse(&line).unwrap();
        assert_eq!(input.path, file);
        assert!(!input.changed());
        fs::write(&file, "longer").unwrap();
        assert!(input.changed());
        fs::remove_file(&file).unwrap();
        assert!(input.changed());
        assert!(!gone.changed());
        assert!(Input::parse("1 2 3 file").is_none());
    }
}
