//! One reader per reply. Check cells from push, run only the batch from finish.
//! Text uses line fences of three or more backticks tagged blaze. A tagged
//! fence inside any block opens a nested block. Only outer cells are sent.
//! A tool takes exactly one JSON argument, the string "code".

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReadError { Utf8, Arguments, Incomplete }

pub struct Reader {
    input: Input,
    cells: Vec<String>,
    error: Option<ReadError>,
}

enum Input {
    Text(Blocks),
    Tool(Arguments),
}

impl Reader {
    pub fn text() -> Self {
        Self {
            input: Input::Text(Blocks {
                line: Vec::new(), fences: Vec::new(), capture: false, body: String::new(),
            }),
            cells: Vec::new(),
            error: None,
        }
    }

    pub fn tool() -> Self {
        Self {
            input: Input::Tool(Arguments {
                state: State::Open, token: Vec::new(), escaped: false,
            }),
            cells: Vec::new(),
            error: None,
        }
    }

    pub fn push(mut self, piece: [u8]) -> Result<Vec<String>, ReadError> {
        if let Some(error) = self.error {
            return Err(error);
        }
        let first = self.cells.len();
        for &byte in &piece {
            let result = match &mut self.input {
                Input::Text(blocks) => blocks.feed(byte),
                Input::Tool(args) => args.feed(byte),
            };
            match move result {
                Ok(Some(cell)) => self.cells.push(move cell),
                Ok(None) => {}
                Err(error) => {
                    self.error = Some(error);
                    return Err(error);
                }
            }
        }
        Ok(self.cells[first..].to_vec())
    }

    pub fn finish(move self) -> Result<Vec<String>, ReadError> {
        if let Some(error) = self.error {
            return Err(error);
        }
        let mut input = self.input;
        let mut cells = self.cells;
        match &mut input {
            Input::Text(blocks) => {
                if let Some(cell) = blocks.end_line()? {
                    cells.push(move cell);
                }
                if !blocks.fences.is_empty() {
                    return Err(ReadError::Incomplete);
                }
            }
            Input::Tool(args) => {
                if args.state != State::Done {
                    return Err(ReadError::Incomplete);
                }
            }
        }
        Ok(move cells)
    }
}

struct Blocks {
    line: Vec<u8>,
    fences: Vec<usize>,
    capture: bool,
    body: String,
}

impl Blocks {
    fn feed(mut self, byte: u8) -> Result<Option<String>, ReadError> {
        self.line.push(byte);
        if byte == b'\n' { self.end_line() } else { Ok(None) }
    }

    fn end_line(mut self) -> Result<Option<String>, ReadError> {
        let line = core::str::from_utf8(&self.line).map_err(|_| ReadError::Utf8)?;
        let marker = line.trim_end();
        let tag = marker.trim_start_matches('`');
        let width = marker.len().saturating_sub(tag.len());
        if width >= 3 {
            if self.fences.is_empty() {
                self.capture = tag.trim() == "blaze";
                self.fences.push(width);
                self.line.clear();
                return Ok(None);
            }
            if !tag.is_empty() {
                self.fences.push(width);
            } else if self.fences.last() == Some(&width) {
                self.fences.pop();
                if self.fences.is_empty() {
                    self.line.clear();
                    if self.capture {
                        self.capture = false;
                        return Ok(Some(core::mem::take(mut self.body)));
                    }
                    return Ok(None);
                }
            }
        }
        if self.capture {
            self.body.push_str(line);
        }
        self.line.clear();
        Ok(None)
    }
}

#[derive(Clone, Copy, PartialEq)]
enum State { Open, Key, Name, Colon, Value, Code, Close, Done }

struct Arguments {
    state: State,
    token: Vec<u8>,
    escaped: bool,
}

impl Arguments {
    fn feed(mut self, byte: u8) -> Result<Option<String>, ReadError> {
        if self.state == State::Name || self.state == State::Code {
            if byte != b'"' || self.escaped {
                self.token.push(byte);
                self.escaped = !self.escaped && byte == b'\\';
                return Ok(None);
            }
            let text = decode(&self.token)?;
            self.token.clear();
            if self.state == State::Code {
                self.state = State::Close;
                return Ok(Some(move text));
            }
            if text != "code" {
                return Err(ReadError::Arguments);
            }
            self.state = State::Colon;
            return Ok(None);
        }
        self.state = match (self.state, byte) {
            (_, b' ' | b'\r' | b'\t' | b'\n') => return Ok(None),
            (State::Open, b'{') => State::Key,
            (State::Key, b'"') => State::Name,
            (State::Colon, b':') => State::Value,
            (State::Value, b'"') => State::Code,
            (State::Close, b'}') => State::Done,
            _ => return Err(ReadError::Arguments),
        };
        Ok(None)
    }
}

fn decode(bytes: [u8]) -> Result<String, ReadError> {
    let raw = core::str::from_utf8(&bytes).map_err(|_| ReadError::Utf8)?;
    let mut chars = raw.chars();
    let mut units = Vec::new();
    while let Some(c) = chars.next() {
        let value = match c {
            '\\' => match chars.next().ok_or(ReadError::Arguments)? {
                'u' => {
                    let mut n = 0u16;
                    for _ in 0..4 {
                        let d = chars.next().and_then(|x| x.to_digit(16)).ok_or(ReadError::Arguments)?;
                        n = (n << 4) | d as u16;
                    }
                    units.push(n);
                    continue;
                }
                'b' => '\x08',
                'f' => '\x0c',
                'n' => '\n',
                'r' => '\r',
                't' => '\t',
                x @ ('"' | '/' | '\\') => x,
                _ => return Err(ReadError::Arguments),
            },
            '\0'..='\x1f' => return Err(ReadError::Arguments),
            x => x,
        };
        units.extend_from_slice(value.encode_utf16(&mut [0; 2]));
    }
    String::from_utf16(&units).map_err(|_| ReadError::Arguments)
}

#[test]
fn split_blocks() {
    let reply = "outside\n```md\n```blaze\nhidden\n```\n```\n```blaze\nλ\n```blaze\ninner\n```\n```\n```blaze\n2\n```";
    for cut in 0..=reply.len() {
        let mut reader = Reader::text();
        let mut seen = reader.push(&reply.as_bytes()[..cut]).unwrap();
        seen.extend(reader.push(&reply.as_bytes()[cut..]).unwrap());
        assert_eq!(seen, ["λ\n```blaze\ninner\n```\n"]);
        assert_eq!(reader.finish().unwrap(), ["λ\n```blaze\ninner\n```\n", "2\n"]);
    }
}

#[test]
fn tool_byte_at_a_time() {
    let mut reader = Reader::tool();
    let mut seen = Vec::new();
    for byte in r#"{"code":"λ\n\"\\\ud83d\ude03""#.as_bytes() {
        seen.extend(reader.push(&[*byte]).unwrap());
    }
    assert_eq!(seen, ["λ\n\"\\😃"]);
    assert!(reader.push(b" }").unwrap().is_empty());
    assert_eq!(reader.finish().unwrap(), seen);
}

#[test]
fn incomplete_reply_releases_nothing() {
    let mut reader = Reader::text();
    assert_eq!(reader.push(b"```blaze\nx\n```\n```blaze\ny").unwrap(), ["x\n"]);
    assert_eq!(reader.finish(), Err(ReadError::Incomplete));
    let mut tool = Reader::tool();
    assert_eq!(tool.push(br#"{"code":"x""#).unwrap(), ["x"]);
    assert_eq!(tool.finish(), Err(ReadError::Incomplete));
}

#[test]
fn malformed_arguments_poison_the_reply() {
    let mut tool = Reader::tool();
    assert_eq!(tool.push(br#"{"code":"x","code":"y"}"#), Err(ReadError::Arguments));
    assert_eq!(tool.finish(), Err(ReadError::Arguments));
    let mut surrogate = Reader::tool();
    assert_eq!(surrogate.push(br#"{"code":"\udc00"}"#), Err(ReadError::Arguments));
}
