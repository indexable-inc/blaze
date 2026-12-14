//! Standard I/O for `target_os = "exo"`.
//!
//! Writes route through the Exokernel stdio callback sink (when registered) or submit an
//! `EXO_OP_SEND` SQE targeting capability `0`. Stdin returns EOF.

use crate::io::{self, BorrowedCursor};
use crate::sys::pal::abi;

const STREAM_STDOUT: u32 = 1;
const STREAM_STDERR: u32 = 2;

pub struct Stdin;
pub struct Stdout;
pub struct Stderr;

impl Stdin {
    pub const fn new() -> Stdin {
        Stdin
    }
}

impl io::Read for Stdin {
    fn read(&mut self, _buf: &mut [u8]) -> io::Result<usize> {
        Ok(0)
    }

    fn read_buf(&mut self, _buf: BorrowedCursor<'_, u8>) -> io::Result<()> {
        Ok(())
    }
}

impl Stdout {
    pub const fn new() -> Stdout {
        Stdout
    }
}

impl io::Write for Stdout {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        Ok(abi::write_stream(STREAM_STDOUT, buf))
    }

    #[inline]
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

impl Stderr {
    pub const fn new() -> Stderr {
        Stderr
    }
}

impl io::Write for Stderr {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        Ok(abi::write_stream(STREAM_STDERR, buf))
    }

    #[inline]
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

pub const STDIN_BUF_SIZE: usize = crate::sys::io::DEFAULT_BUF_SIZE;

pub fn is_ebadf(_err: &io::Error) -> bool {
    false
}

pub fn panic_output() -> Option<impl io::Write> {
    Some(Stderr::new())
}
