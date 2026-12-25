//! TOML cursor shared by Cargo manifests, config files and lockfiles.
const std = @import("std");
const Allocator = std.mem.Allocator;
const mem = std.mem;

const long_string = "\"\"\"";
const long_literal = "'''";
pub const ParseError = Allocator.Error || error{InvalidEscape};

pub const TomlCursor = struct {
    decoded: *std.heap.ArenaAllocator.State,
    src: []const u8,
    pos: usize,

    pub inline fn eof(self: *const TomlCursor) bool {
        return self.pos >= self.src.len;
    }

    pub inline fn peek(self: *const TomlCursor) u8 {
        if (self.pos >= self.src.len) return 0;
        return self.src[self.pos];
    }

    pub inline fn peekAt(self: *const TomlCursor, off: usize) u8 {
        if (self.pos + off >= self.src.len) return 0;
        return self.src[self.pos + off];
    }

    pub inline fn startsWith(self: *const TomlCursor, lit: []const u8) bool {
        return mem.startsWith(u8, self.src[self.pos..], lit);
    }

    pub fn skipHorizWs(self: *TomlCursor) void {
        while (!self.eof() and (self.peek() == ' ' or self.peek() == '\t')) : (self.pos += 1) {}
    }

    pub fn skipLine(self: *TomlCursor) void {
        while (!self.eof() and self.peek() != '\n') : (self.pos += 1) {}
        if (!self.eof()) self.pos += 1;
    }

    pub fn skipWsAndComments(self: *TomlCursor) void {
        while (!self.eof()) {
            const c = self.peek();
            if (c == ' ' or c == '\t' or c == '\r' or c == '\n') {
                self.pos += 1;
            } else if (c == '#') {
                self.skipLine();
            } else {
                break;
            }
        }
    }

    pub fn readUntil(self: *TomlCursor, delim: []const u8) []const u8 {
        const start = self.pos;
        while (!self.eof()) {
            if (self.startsWith(delim)) break;
            if (self.peek() == '\n') break;
            self.pos += 1;
        }
        return self.src[start..self.pos];
    }

    pub fn readKey(self: *TomlCursor) []const u8 {
        const start = self.pos;
        var in_quote: u8 = 0;
        while (!self.eof()) {
            const c = self.peek();
            if (in_quote != 0) {
                if (c == '\\' and in_quote == '"') {
                    self.pos = @min(self.src.len, self.pos + 2);
                    continue;
                }
                if (c == in_quote) in_quote = 0;
                self.pos += 1;
                continue;
            }
            if (c == '"' or c == '\'') {
                in_quote = c;
                self.pos += 1;
                continue;
            }
            if (c == '=' or c == '\n' or c == '\r' or c == '#') break;
            self.pos += 1;
        }
        return self.src[start..self.pos];
    }

    pub fn readStringValue(self: *TomlCursor, gpa: Allocator) ParseError![]const u8 {
        const basic = self.peek() == '"';
        const multiline = self.startsWith(long_string);
        const raw = self.readRawValue();
        if (!basic or mem.indexOfScalar(u8, raw, '\\') == null) return raw;

        // Every escape shrinks or preserves the byte count.
        var arena = self.decoded.promote(gpa);
        defer self.decoded.* = arena.state;
        const out = try arena.allocator().alloc(u8, raw.len);
        var i: usize = 0;
        var n: usize = 0;
        while (i < raw.len) {
            const byte = raw[i];
            i += 1;
            if (byte != '\\') {
                out[n] = byte;
                n += 1;
                continue;
            }
            if (i == raw.len) {
                @branchHint(.unlikely);
                return error.InvalidEscape;
            }
            const escape = raw[i];
            i += 1;
            out[n] = switch (escape) {
                '"', '\\' => escape,
                'n' => '\n',
                'r' => '\r',
                't' => '\t',
                'b' => 8,
                'f' => 12,
                'u', 'U' => {
                    const digits: usize = if (escape == 'u') 4 else 8;
                    if (raw.len - i < digits) {
                        @branchHint(.unlikely);
                        return error.InvalidEscape;
                    }
                    const hex = raw[i..][0..digits];
                    for (hex) |c| {
                        if (!std.ascii.isHex(c)) {
                            @branchHint(.unlikely);
                            return error.InvalidEscape;
                        }
                    }
                    const cp = std.fmt.parseInt(u21, hex, 16) catch {
                        @branchHint(.unlikely);
                        return error.InvalidEscape;
                    };
                    n += std.unicode.utf8Encode(cp, out[n..]) catch {
                        @branchHint(.unlikely);
                        return error.InvalidEscape;
                    };
                    i += digits;
                    continue;
                },
                ' ', '\t', '\n', '\r' => {
                    if (!multiline) {
                        @branchHint(.unlikely);
                        return error.InvalidEscape;
                    }
                    i -= 1;
                    while (i < raw.len and (raw[i] == ' ' or raw[i] == '\t')) i += 1;
                    if (i < raw.len and raw[i] == '\r') i += 1;
                    if (i == raw.len or raw[i] != '\n') {
                        @branchHint(.unlikely);
                        return error.InvalidEscape;
                    }
                    while (i < raw.len and std.ascii.isWhitespace(raw[i])) i += 1;
                    continue;
                },
                else => {
                    @branchHint(.unlikely);
                    return error.InvalidEscape;
                },
            };
            n += 1;
        }
        return out[0..n];
    }

    fn readRawValue(self: *TomlCursor) []const u8 {
        if (self.startsWith(long_string)) {
            self.pos += 3;
            if (self.peek() == '\r') self.pos += 1;
            if (self.peek() == '\n') self.pos += 1;
            const start = self.pos;
            while (!self.eof() and !self.startsWith(long_string)) : (self.pos += 1) {
                if (self.peek() == '\\' and self.peekAt(1) != 0) self.pos += 1;
            }
            const end = self.pos;
            if (self.startsWith(long_string)) self.pos += 3;
            return self.src[start..end];
        }
        if (self.startsWith(long_literal)) {
            self.pos += 3;
            if (self.peek() == '\r') self.pos += 1;
            if (self.peek() == '\n') self.pos += 1;
            const start = self.pos;
            while (!self.eof() and !self.startsWith(long_literal)) : (self.pos += 1) {}
            const end = self.pos;
            if (self.startsWith(long_literal)) self.pos += 3;
            return self.src[start..end];
        }
        if (self.peek() == '"') {
            self.pos += 1;
            const start = self.pos;
            while (!self.eof()) {
                const c = self.peek();
                if (c == '"') {
                    const out = self.src[start..self.pos];
                    self.pos += 1;
                    return out;
                }
                if (c == '\\') {
                    self.pos = @min(self.src.len, self.pos + 2);
                    continue;
                }
                self.pos += 1;
            }
            return self.src[start..self.pos];
        }
        if (self.peek() == '\'') {
            self.pos += 1;
            const start = self.pos;
            while (!self.eof() and self.peek() != '\'') : (self.pos += 1) {}
            const out = self.src[start..self.pos];
            if (!self.eof()) self.pos += 1;
            return out;
        }
        const start = self.pos;
        while (!self.eof() and
            self.peek() != '\n' and
            self.peek() != '\r' and
            self.peek() != '#' and
            self.peek() != ',' and
            self.peek() != '}') : (self.pos += 1)
        {}
        return mem.trim(u8, self.src[start..self.pos], " \t");
    }

    pub fn readBoolValue(self: *TomlCursor) bool {
        const s = self.readRawValue();
        return mem.eql(u8, s, "true");
    }

    pub fn readStringArray(
        self: *TomlCursor,
        gpa: Allocator,
        out: *std.ArrayListUnmanaged([]const u8),
    ) ParseError!void {
        if (self.peek() != '[') {
            self.skipValue();
            return;
        }
        self.pos += 1;
        while (!self.eof()) {
            self.skipWsAndComments();
            if (self.peek() == ']') {
                self.pos += 1;
                return;
            }
            if (self.peek() == ',') {
                self.pos += 1;
                continue;
            }
            const before = self.pos;
            if (self.eof()) break;
            const item = try self.readStringValue(gpa);
            if (item.len > 0) try out.append(gpa, item);
            if (self.pos == before) self.pos += 1;
        }
    }

    pub fn readInlineKey(self: *TomlCursor) []const u8 {
        const start = self.pos;
        while (!self.eof() and
            self.peek() != '=' and
            self.peek() != ',' and
            self.peek() != '}' and
            self.peek() != '\n') : (self.pos += 1)
        {}
        return self.src[start..self.pos];
    }

    pub fn skipValue(self: *TomlCursor) void {
        if (self.startsWith(long_string) or
            self.startsWith(long_literal) or
            self.peek() == '"' or
            self.peek() == '\'')
        {
            _ = self.readRawValue();
            return;
        }
        if (self.peek() == '[' or self.peek() == '{') {
            const open = self.peek();
            const close: u8 = if (open == '[') ']' else '}';
            self.pos += 1;
            var depth: u32 = 1;
            while (!self.eof() and depth > 0) {
                const c = self.peek();
                if (c == '"' or c == '\'') {
                    _ = self.readRawValue();
                    continue;
                }
                if (c == '#') {
                    self.skipLine();
                    continue;
                }
                if (c == open) {
                    depth += 1;
                } else if (c == close) {
                    depth -= 1;
                }
                self.pos += 1;
            }
            return;
        }
        while (!self.eof() and
            self.peek() != '\n' and
            self.peek() != '\r' and
            self.peek() != '#' and
            self.peek() != ',' and
            self.peek() != '}') : (self.pos += 1)
        {}
    }
};
