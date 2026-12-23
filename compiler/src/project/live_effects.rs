// Included inside std only for the live host. Each cell has its own module
// image. Never send this channel to either of the program's streams.
#[doc(hidden)]
pub mod __blaze_effects {
    use crate::{fmt, io, path::Path, string::String, sync::Mutex, vec::Vec};

    pub(crate) enum Act { Read, Write, Create, Remove, Connect, Listen, Env, Start }
    struct Effect { act: Act, target: String, grant: Option<String> }
    static LOG: Mutex<Vec<Effect>> = Mutex::new(Vec::new());

    fn record(act: Act, target: String, refused: bool) {
        let grant = if refused {
            Some(match act {
                Act::Read => crate::format!("fs=ro:{}", target),
                Act::Write | Act::Remove => crate::format!("fs=rw:{}", target),
                Act::Create => {
                    let parent = Path::new(&target).parent().and_then(Path::to_str).unwrap_or("");
                    crate::format!("fs=rw:{}", if parent.is_empty() { "." } else { parent })
                }
                Act::Connect | Act::Listen => String::from("net"),
                Act::Env => crate::format!("env={}", target),
                Act::Start => String::new(),
            })
        } else { None };
        LOG.lock().unwrap_or_else(|p| p.into_inner()).push(Effect { act, target, grant });
    }

    pub(crate) fn env(key: &crate::ffi::OsStr, missing: bool) {
        record(Act::Env, key.to_string_lossy().into_owned(), missing);
    }

    // The host grants fork for snapshots. A cell can never request exec.
    pub(crate) fn denied_program(program: &crate::ffi::OsStr) -> io::Error {
        record(Act::Start, program.to_string_lossy().into_owned(), true);
        io::Error::from(io::ErrorKind::PermissionDenied)
    }

    pub(crate) fn observe<T>(act: Act, target: String, result: io::Result<T>) -> io::Result<T> {
        match &result {
            Ok(_) => record(act, target, false),
            Err(e) if e.kind() == io::ErrorKind::PermissionDenied => record(act, target, true),
            Err(_) => {}
        }
        result
    }

    // Count forwards by UTF-8 byte length. The last field gives the number
    // of bytes to step back from the end of the report to the first effect.
    pub fn finish(out: &mut impl fmt::Write) -> fmt::Result {
        let log = crate::mem::take(&mut *LOG.lock().unwrap_or_else(|p| p.into_inner()));
        let mut bytes = 0usize;
        for item in log {
            let tag = match item.act {
                Act::Read => 'r', Act::Write => 'w', Act::Create => 'c', Act::Remove => 'd',
                Act::Connect => 'n', Act::Listen => 'l', Act::Env => 'e',
                Act::Start => 's',
            };
            let tag = if item.grant.is_some() { tag.to_ascii_uppercase() } else { tag };
            let grant = item.grant.as_deref().unwrap_or("");
            let size = item.target.len().saturating_add(grant.len()).saturating_add(17);
            bytes = bytes.saturating_add(size);
            if bytes > u32::MAX as usize { return Err(fmt::Error); }
            write!(out, "{}{:08x}{:08x}{}{}", tag, item.target.len(), grant.len(), item.target, grant)?;
        }
        write!(out, "{:08x}", bytes)
    }
}
