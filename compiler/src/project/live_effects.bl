// Included inside std only for the live host. Each cell has its own module
// image. Never send this channel to either of the program's streams.
#[doc(hidden)]
pub mod __blaze_effects {
    use crate::{io, path::Path, string::String, sync::Mutex, vec::Vec};

    pub(crate) enum Act { Read, Write, Create, Remove, Connect, Listen, Env, Start }
    struct Effect { act: Act, target: String, grant: Option<String> }
    static LOG: Mutex<Vec<Effect>> = Mutex::new(Vec::new());

    fn record(act: Act, target: String, refused: bool) {
        let grant = if refused {
            Some(match act {
                Act::Read => String::from("fs=ro:") + target.as_str(),
                Act::Write | Act::Remove => String::from("fs=rw:") + target.as_str(),
                Act::Create => {
                    let parent = Path::new(&target).parent().and_then(Path::to_str).unwrap_or("");
                    String::from("fs=rw:") + if parent.is_empty() { "." } else { parent }
                }
                Act::Connect | Act::Listen => String::from("net"),
                Act::Env => String::from("env=") + target.as_str(),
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

    pub(crate) fn endpoint(host: &str, port: u16) -> String {
        String::from(host) + ":" + crate::string::ToString::to_string(&port).as_str()
    }

    // std cannot depend on the session. Return owned records and let the
    // 2027 package choose the representation sent to the host.
    pub fn take() -> Vec<(char, String, Option<String>)> {
        let log = crate::mem::take(&mut *LOG.lock().unwrap_or_else(|p| p.into_inner()));
        log.into_iter().map(|item| {
            let tag = match item.act {
                Act::Read => 'r', Act::Write => 'w', Act::Create => 'c', Act::Remove => 'd',
                Act::Connect => 'n', Act::Listen => 'l', Act::Env => 'e',
                Act::Start => 's',
            };
            (tag, item.target, item.grant)
        }).collect()
    }
}
