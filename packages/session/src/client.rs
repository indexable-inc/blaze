//! Newline framing for a duplex byte stream. A request can be sent between any two events.

pub trait ByteStream {
    type Error;

    /// Return the number of bytes read. Zero means EOF.
    fn read(mut self, mut buffer: [u8]) -> Result<usize, Self::Error>;
    /// Return the number of leading bytes accepted, possibly fewer than supplied.
    fn write(mut self, bytes: [u8]) -> Result<usize, Self::Error>;
    fn flush(mut self) -> Result<(), Self::Error>;
}

#[derive(Debug)]
pub enum ClientError<E> {
    Transport(E),
    Wire(crate::WireError),
    /// A transport claimed more bytes than the buffer holds.
    InvalidCount,
    WriteZero,
    /// EOF before the newline that commits an event.
    Truncated,
    TooLong { limit: usize },
    Allocation(blaze_own::AllocFailure),
    /// A failed transfer may have left a partial line on the stream.
    Disconnected,
}

pub struct Session<'a, S> {
    stream: S,
    alloc: blaze_own::Alloc<'a>,
    limit: usize,
    buffer: [u8; 4096],
    start: usize,
    end: usize,
    disconnected: bool,
}

impl<'a, S: ByteStream> Session<'a, S> {
    /// The limit counts bytes per event or request, excluding its newline.
    pub fn new(move stream: S, move alloc: blaze_own::Alloc<'a>, limit: usize) -> Self {
        Self { stream, alloc, limit, buffer: [0; 4096], start: 0, end: 0, disconnected: false }
    }

    pub fn cell(mut self, move by: String, move source: String) -> Result<(), ClientError<S::Error>> {
        self.send(crate::Request::Cell { by, source })
    }

    pub fn sample(mut self, cell: u32, move ask: crate::Ask) -> Result<(), ClientError<S::Error>> {
        self.send(crate::Request::Sample { cell, ask })
    }

    pub fn undo(mut self, cell: u32) -> Result<(), ClientError<S::Error>> {
        self.send(crate::Request::Undo { cell })
    }

    pub fn stop(mut self, cell: u32) -> Result<(), ClientError<S::Error>> {
        self.send(crate::Request::Stop { cell })
    }

    pub fn send(mut self, request: crate::Request) -> Result<(), ClientError<S::Error>> {
        if self.disconnected {
            return Err(ClientError::Disconnected);
        }
        let line = crate::encode(request, self.alloc).map_err(ClientError::Wire)?;
        if line.len() > self.limit {
            return Err(ClientError::TooLong { limit: self.limit });
        }
        self.disconnected = true;
        write_all(mut self.stream, line.as_bytes())?;
        write_all(mut self.stream, b"\n")?;
        self.stream.flush().map_err(ClientError::Transport)?;
        self.disconnected = false;
        Ok(())
    }

    /// Read one complete event, keeping any later events buffered. None means clean EOF.
    pub fn next_event(mut self) -> Result<Option<crate::Event>, ClientError<S::Error>> {
        if self.disconnected {
            return Err(ClientError::Disconnected);
        }
        self.disconnected = true;
        let mut line = blaze_own::Vec::new_in(self.alloc);
        loop {
            if self.start == self.end {
                let n = self.stream.read(mut self.buffer).map_err(ClientError::Transport)?;
                if n > self.buffer.len() {
                    return Err(ClientError::InvalidCount);
                }
                if n == 0 {
                    if !line.is_empty() {
                        return Err(ClientError::Truncated);
                    }
                    self.disconnected = false;
                    return Ok(None);
                }
                self.start = 0;
                self.end = n;
            }
            let chunk = &self.buffer[self.start..self.end];
            let size = chunk.iter().position(|b| *b == b'\n').unwrap_or(chunk.len());
            if size > self.limit.saturating_sub(line.len()) {
                return Err(ClientError::TooLong { limit: self.limit });
            }
            line.try_extend_from_slice(&chunk[..size]).map_err(ClientError::Allocation)?;
            self.start = self.start.checked_add(size).ok_or(ClientError::InvalidCount)?;
            if self.start < self.end {
                self.start = self.start.checked_add(1).ok_or(ClientError::InvalidCount)?;
                self.disconnected = false;
                return crate::decode::<crate::Event>(line.as_slice(), self.alloc)
                    .map(Some).map_err(ClientError::Wire);
            }
        }
    }
}

fn write_all<S: ByteStream>(mut stream: S, bytes: [u8]) -> Result<(), ClientError<S::Error>> {
    let mut rest = &bytes;
    while !rest.is_empty() {
        let n = stream.write(rest).map_err(ClientError::Transport)?;
        if n == 0 {
            return Err(ClientError::WriteZero);
        }
        rest = rest.get(n..).ok_or(ClientError::InvalidCount)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    struct Pipe {
        input: Vec<u8>,
        at: usize,
        output: Vec<u8>,
        chunk: usize,
        flushes: usize,
    }

    impl super::ByteStream for Pipe {
        type Error = ();

        fn read(mut self, mut buffer: [u8]) -> Result<usize, ()> {
            let n = self.chunk.min(buffer.len()).min(self.input.len().checked_sub(self.at).unwrap());
            let end = self.at.checked_add(n).unwrap();
            buffer[..n].copy_from_slice(&self.input[self.at..end]);
            self.at = end;
            Ok(n)
        }

        fn write(mut self, bytes: [u8]) -> Result<usize, ()> {
            let n = self.chunk.min(bytes.len());
            self.output.extend_from_slice(&bytes[..n]);
            Ok(n)
        }

        fn flush(mut self) -> Result<(), ()> {
            self.flushes = self.flushes.checked_add(1).unwrap();
            Ok(())
        }
    }

    fn connect(input: [u8], chunk: usize, limit: usize) -> super::Session<'static, Pipe> {
        super::Session::new(
            Pipe { input: input.to_vec(), at: 0, output: Vec::new(), chunk, flushes: 0 },
            blaze_own::testing::heap().alloc(),
            limit,
        )
    }

    #[test]
    fn events_cross_reads_and_share_reads() {
        let event = crate::Event {
            seq: 1, cell: 7,
            what: crate::What::Started { by: "a".to_string(), source: "x\ny".to_string() },
        };
        let line = crate::encode(event, blaze_own::testing::heap().alloc()).unwrap();
        let mut input = line.as_bytes().to_vec();
        input.push(b'\n');
        input.extend_from_slice(line.as_bytes());
        input.push(b'\n');
        for chunk in [1, 4096] {
            let mut session = connect(input.as_slice(), chunk, line.len());
            assert_eq!(session.next_event().unwrap(), Some(event.clone()));
            session.stop(7).unwrap();
            assert_eq!(session.stream.flushes, 1);
            let sent = session.stream.output.strip_suffix(b"\n").unwrap();
            assert_eq!(crate::decode::<crate::Request>(sent, session.alloc).unwrap(), crate::Request::Stop { cell: 7 });
            assert_eq!(session.next_event().unwrap(), Some(event.clone()));
            assert_eq!(session.next_event().unwrap(), None);
        }
    }

    #[test]
    fn incomplete_frames_do_not_become_new_messages() {
        let mut session = connect(b"{}", 1, 2);
        assert!(matches!(session.next_event(), Err(super::ClientError::Truncated)));
        let mut session = connect(b"123\n", 2, 2);
        assert!(matches!(session.next_event(), Err(super::ClientError::TooLong { limit: 2 })));
        assert!(matches!(session.next_event(), Err(super::ClientError::Disconnected)));
        let mut session = connect(b"", 0, 1024);
        assert!(matches!(session.undo(7), Err(super::ClientError::WriteZero)));
        assert!(matches!(session.stop(7), Err(super::ClientError::Disconnected)));
    }
}
