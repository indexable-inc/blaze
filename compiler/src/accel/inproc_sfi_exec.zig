//! Bounded AArch64 SFI image builder shared by capability, batch and fuel guests.
pub const gate = 0xd63f0320;
pub const leave = 0xd61f0300;
pub const CapId = enum(u32) { write_stdout, clock_ns, exit_code };

pub const SfiBuilder = struct {
    storage: []u32,
    len: usize = 0,

    pub fn words(self: *const SfiBuilder) []const u32 {
        return self.storage[0..self.len];
    }

    pub fn emit(self: *SfiBuilder, w: u32) !void {
        if (self.len >= self.storage.len) return error.CodeTooLarge;
        self.storage[self.len] = w;
        self.len += 1;
    }

    pub fn movz(self: *SfiBuilder, rd: u5, value: u16) !void {
        try self.emit(0xd2800000 | (@as(u32, value) << 5) | rd);
    }

    pub fn cap(self: *SfiBuilder, id: CapId) !void {
        try self.movz(0, @intCast(@backingInt(id)));
        try self.emit(gate);
    }

    pub fn exit(self: *SfiBuilder) !void {
        try self.emit(leave);
    }

    pub fn loadByte(self: *SfiBuilder, dst: u5, index: u5) !void {
        try self.emit(0x38604b40 | (@as(u32, index) << 16) | dst);
    }

    pub fn storeByte(self: *SfiBuilder, index: u16, value: u8) !void {
        try self.movz(4, index);
        try self.movz(5, value);
        try self.emit(0x38204800 | (4 << 16) | (26 << 5) | 5);
    }
};
