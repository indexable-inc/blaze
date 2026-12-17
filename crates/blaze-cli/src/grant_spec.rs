//! Host input for the CLI's bounded grants parser.

#[cfg(test)]
pub(crate) use blaze_cli_sandbox::grant_spec::TimeGrant;
pub(crate) use blaze_cli_sandbox::grant_spec::{
    GrantSpec, GrantSpecError, GrantsInput, TryStringWriter, VAR, VERSION_PREFIX, classify_grants_input,
};
use blaze_cli_sandbox::grant_spec::{MAX_SPEC_BYTES, format_trunc, parse_grants_json, trunc_fixed};
use blaze_own::Alloc;
use blaze_tool_rt::guarded::Scratch;

/// Thin OS-edge helper: loads a `--grants` argument from inline JSON, `@path.json`, or `@-` stdin
/// using `alloc` with a strict [`MAX_SPEC_BYTES`] cap.
pub(crate) fn load_grants_spec<'a>(raw: &str, alloc: Alloc<'a>) -> Result<GrantSpec<'a>, GrantSpecError> {
    match classify_grants_input(raw)? {
        GrantsInput::InlineJson(json) => parse_grants_json(json, alloc),
        GrantsInput::FilePath(path) => {
            let mut file = std::fs::File::open(path).map_err(|err| io_error(path, &err))?;
            parse_grants_reader(&mut file, path, alloc)
        }
        GrantsInput::Stdin => {
            let stdin = std::io::stdin();
            let mut locked = stdin.lock();
            parse_grants_reader(&mut locked, "<stdin>", alloc)
        }
    }
}

fn io_error(source: &str, err: &std::io::Error) -> GrantSpecError {
    GrantSpecError::Io {
        source: trunc_fixed(source),
        detail: format_trunc(format_args!("{err}")),
    }
}

fn parse_grants_reader<'a>(
    reader: &mut impl std::io::Read,
    source: &str,
    alloc: Alloc<'a>,
) -> Result<GrantSpec<'a>, GrantSpecError> {
    let mut buf = with alloc = alloc { Scratch::new() };
    let mut chunk = [0u8; 4096];
    loop {
        let n = reader.read(&mut chunk).map_err(|err| io_error(source, &err))?;
        if n == 0 {
            break;
        }
        if buf.len().saturating_add(n) > MAX_SPEC_BYTES {
            return Err(GrantSpecError::LimitExceeded {
                what: "grants specification size",
                limit: MAX_SPEC_BYTES,
            });
        }
        let read = chunk.get(..n).ok_or_else(|| GrantSpecError::Io {
            source: trunc_fixed(source),
            detail: trunc_fixed("grants reader reported more bytes than requested"),
        })?;
        with alloc = alloc {
            buf.try_extend_from_slice(read).map_err(|_| GrantSpecError::Alloc)?;
        }
    }
    let text = core::str::from_utf8(buf.as_slice()).map_err(|_| GrantSpecError::Io {
        source: trunc_fixed(source),
        detail: trunc_fixed("grants specification is not valid UTF-8"),
    })?;
    parse_grants_json(text, alloc)
}
