//! SCAP v1. Integers are little endian. Tags, flags and name length are
//! single bytes. Hashes use length-framed BLAKE3 derivation. Decoders borrow the input.
//! A valid signature binds the publisher, not a local trust decision or a
//! proof of SFI. Admission must check the publisher, caps and TV certificate.
const std = @import("std");
const cas = @import("../cas.zig");
const ValId = cas.ContentId;
const Ed25519 = std.crypto.sign.Ed25519;
const Reader = std.Io.Reader;
const Writer = std.Io.Writer;
const Bytes = []const u8;
const eq = std.mem.eql;
const mem = std.mem;
const bundle_domain = "SC01-ARTIFACT-BUNDLE-v1";
const manifest_domain = "SC01-DEPLOY-MANIFEST-v1";
const scap = "SCAP\x01";
const scab = "SCAB\x01\x00\x00\x00";
const scve = "SCVE\x01";
const scdm = "SCDM\x01";
const bundle_header = 12 + 108;
const manifest_fixed = 9 + 3 * 32 + 66 + 32 + 64;
const max_manifest = manifest_fixed + 63;
const package_header = scap.len + 2;
const zero: [32]u8 = @splat(0);

pub fn keyedDomainHash(domain: Bytes, parts: []const Bytes) [32]u8 {
    var h = std.crypto.hash.Blake3.initKdf(domain, .{});
    for (parts) |part| {
        var len: [8]u8 = undefined;
        mem.writeInt(u64, &len, part.len, .little);
        h.update(&len);
        h.update(part);
    }
    var digest: [32]u8 = undefined;
    h.final(&digest);
    return digest;
}

fn policyHash(isa: Isa) [32]u8 {
    const policy: Bytes = switch (isa) {
        .sfi_aarch64 => "SfiAArch64_v1_Strict",
        .sfi_x86_64 => "SfiX86_64_v1_Strict",
    };
    return keyedDomainHash("SC01-SFI-POLICY-v1", &.{policy});
}

pub const max_code_len = 4 * 1024 * 1024;
pub const max_package_len = package_header + max_manifest + bundle_header + max_code_len;

pub const Isa = enum(u8) { sfi_aarch64 = 1, sfi_x86_64 = 2 };
pub const Reversibility = enum(u8) { idempotent = 0, irreversible = 1 };
pub const IngressSet = packed struct(u8) {
    ixtp01: bool = false,
    http: bool = false,
    websocket: bool = false,
    webtransport: bool = false,
    reserved: u4 = 0,

    fn validate(self: IngressSet) !void {
        if (self.reserved != 0 or @as(u8, @bitCast(self)) == 0) return error.InvalidIngress;
    }
};

pub const CapLimits = struct {
    fuel: u64 = 0,
    memory_bytes: u64 = 0,
    cas_prefix: [8]u8 = @splat(0),
    cas_prefix_bits: u8 = 0,
    rpc_mask: u64 = 0,
    allow_net_peer: ?[32]u8 = null,

    // Prefixes count from the high bit of byte zero. Unused bits must be zero.
    fn validate(self: CapLimits) !void {
        if (self.cas_prefix_bits > 64 or @ctz(mem.readInt(u64, &self.cas_prefix, .big)) < 64 - self.cas_prefix_bits)
            return error.InvalidPrefix;
    }

    pub fn attenuate(parent: CapLimits, child: CapLimits) !CapLimits {
        try parent.validate();
        try child.validate();
        if (child.fuel > parent.fuel or child.memory_bytes > parent.memory_bytes or
            child.rpc_mask & ~parent.rpc_mask != 0 or child.cas_prefix_bits < parent.cas_prefix_bits)
            return error.CapabilityEscalation;
        const changed = mem.readInt(u64, &child.cas_prefix, .big) ^ mem.readInt(u64, &parent.cas_prefix, .big);
        if (@clz(changed) < parent.cas_prefix_bits) return error.CapabilityEscalation;
        if (child.allow_net_peer) |peer| {
            const allowed = parent.allow_net_peer orelse return error.CapabilityEscalation;
            if (!eq(u8, &peer, &allowed)) return error.CapabilityEscalation;
        }
        return child;
    }

    fn write(self: CapLimits, w: *Writer) !void {
        try w.writeInt(u64, self.fuel, .little);
        try w.writeInt(u64, self.memory_bytes, .little);
        try w.writeAll(&self.cas_prefix);
        try w.writeByte(self.cas_prefix_bits);
        try w.writeInt(u64, self.rpc_mask, .little);
        try w.writeByte(@intFromBool(self.allow_net_peer != null));
        try w.writeAll(&(self.allow_net_peer orelse zero));
    }

    fn read(r: *Reader) !CapLimits {
        const caps: CapLimits = .{
            .fuel = try r.takeInt(u64, .little),
            .memory_bytes = try r.takeInt(u64, .little),
            .cas_prefix = (try r.takeArray(8)).*,
            .cas_prefix_bits = try r.takeByte(),
            .rpc_mask = try r.takeInt(u64, .little),
            .allow_net_peer = switch (try r.takeByte()) {
                0 => if (eq(u8, try r.take(32), &zero)) null else return error.InvalidPeerPadding,
                1 => (try r.takeArray(32)).*,
                else => return error.InvalidPeerTag,
            },
        };
        try caps.validate();
        return caps;
    }
};

pub const Options = struct {
    app_name: Bytes,
    isa: Isa,
    tv_cert_digest: [32]u8,
    caps: CapLimits = .{},
    protocols: IngressSet,
    reversibility: Reversibility = .idempotent,
};

pub fn validateName(name: Bytes) !void {
    if (name.len == 0 or name.len > 63 or name[0] == '-' or name[name.len - 1] == '-') return error.InvalidAppName;
    for (name) |c| switch (c) {
        'a'...'z', '0'...'9', '-' => {},
        else => return error.InvalidAppName,
    };
}

pub const ValIdEnvelope = struct {
    isa: Isa,
    code_len: u32,
    val_id: ValId,
    tv_cert_digest: [32]u8,

    fn validate(self: ValIdEnvelope) !void {
        if (self.isa == .sfi_aarch64 and self.code_len % 4 != 0) return error.InvalidCodeLength;
        if (eq(u8, &self.tv_cert_digest, &zero)) return error.InvalidCertificate;
    }

    fn write(self: ValIdEnvelope, w: *Writer) !void {
        try self.validate();
        try w.writeAll(scve);
        try w.writeByte(@backingInt(self.isa));
        try w.writeInt(u16, 0, .little);
        try w.writeInt(u32, self.code_len, .little);
        try w.writeAll(&self.val_id);
        try w.writeAll(&policyHash(self.isa));
        try w.writeAll(&self.tv_cert_digest);
    }

    fn read(r: *Reader) !ValIdEnvelope {
        if (!eq(u8, try r.take(scve.len), scve)) return error.InvalidEnvelope;
        const isa = try r.takeEnum(Isa, .little);
        if (try r.takeInt(u16, .little) != 0) return error.InvalidEnvelope;
        const len = try r.takeInt(u32, .little);
        const val = (try r.takeArray(32)).*;
        if (!eq(u8, try r.take(32), &policyHash(isa))) return error.InvalidPolicy;
        const env: ValIdEnvelope = .{
            .isa = isa,
            .code_len = len,
            .val_id = val,
            .tv_cert_digest = (try r.takeArray(32)).*,
        };
        try env.validate();
        return env;
    }
};

pub const Bundle = struct {
    envelope: ValIdEnvelope,
    code: Bytes,

    pub fn encode(out: []u8, code: Bytes, isa: Isa, tv: [32]u8) !ValId {
        if (code.len == 0 or code.len > max_code_len or out.len != bundle_header + code.len) {
            return error.InvalidCodeLength;
        }
        const env: ValIdEnvelope = .{
            .code_len = @intCast(code.len),
            .isa = isa,
            .tv_cert_digest = tv,
            .val_id = cas.hashRaw(code),
        };
        var w = Writer.fixed(out);
        try w.writeAll(scab);
        try w.writeInt(u32, env.code_len, .little);
        try env.write(&w);
        try w.writeAll(code);
        return env.val_id;
    }

    pub fn decode(bytes: Bytes) !Bundle {
        if (bytes.len <= bundle_header or bytes.len > bundle_header + max_code_len) return error.InvalidCodeLength;
        var r = Reader.fixed(bytes);
        if (!eq(u8, try r.take(scab.len), scab)) return error.InvalidBundle;
        const len = try r.takeInt(u32, .little);
        const env = try ValIdEnvelope.read(&r);
        const code = r.buffered();
        if (len != env.code_len or len != code.len) return error.InvalidCodeLength;
        if (!eq(u8, &env.val_id, &cas.hashRaw(code))) return error.InvalidValId;
        return .{ .envelope = env, .code = code };
    }
};

pub const DeploymentManifest = struct {
    app_name: Bytes,
    bundle_id: [32]u8,
    val_id: ValId,
    isa: Isa,
    tv_cert_digest: [32]u8,
    caps: CapLimits,
    protocols: IngressSet,
    reversibility: Reversibility,
    publisher_pubkey: [32]u8,
    signature: [64]u8,

    fn sign(out: []u8, opts: Options, id: [32]u8, val: ValId, keys: Ed25519.KeyPair) !void {
        var w = Writer.fixed(out);
        try w.writeAll(scdm);
        try w.writeByte(@intCast(opts.app_name.len));
        try w.writeByte(@backingInt(opts.isa));
        try w.writeByte(@bitCast(opts.protocols));
        try w.writeByte(@backingInt(opts.reversibility));
        try w.writeAll(opts.app_name);
        try w.writeAll(&id);
        try w.writeAll(&val);
        try w.writeAll(&opts.tv_cert_digest);
        try opts.caps.write(&w);
        try w.writeAll(&keys.public_key.toBytes());
        const sig = try keys.sign(&keyedDomainHash(manifest_domain, &.{w.buffered()}), null);
        try w.writeAll(&sig.toBytes());
        std.debug.assert(w.buffered().len == out.len);
    }

    pub fn decode(bytes: Bytes) !DeploymentManifest {
        if (bytes.len <= manifest_fixed or bytes.len > max_manifest) return error.InvalidManifestLength;
        var r = Reader.fixed(bytes);
        if (!eq(u8, try r.take(scdm.len), scdm)) return error.InvalidManifest;
        const n = try r.takeByte();
        if (n > 63) return error.InvalidAppName;
        const isa = try r.takeEnum(Isa, .little);
        const protocols: IngressSet = @bitCast(try r.takeByte());
        const reversibility = try r.takeEnum(Reversibility, .little);
        const name = try r.take(n);
        try validateName(name);
        const m: DeploymentManifest = .{
            .app_name = name,
            .bundle_id = (try r.takeArray(32)).*,
            .val_id = (try r.takeArray(32)).*,
            .isa = isa,
            .tv_cert_digest = (try r.takeArray(32)).*,
            .caps = try CapLimits.read(&r),
            .protocols = protocols,
            .reversibility = reversibility,
            .publisher_pubkey = (try r.takeArray(32)).*,
            .signature = (try r.takeArray(64)).*,
        };
        if (r.bufferedLen() != 0) return error.InvalidManifestLength;
        if (eq(u8, &m.tv_cert_digest, &zero)) return error.InvalidCertificate;
        try m.protocols.validate();
        const key = try Ed25519.PublicKey.fromBytes(m.publisher_pubkey);
        const digest = keyedDomainHash(manifest_domain, &.{bytes[0 .. bytes.len - 64]});
        try Ed25519.Signature.fromBytes(m.signature).verifyStrict(&digest, key);
        return m;
    }
};

pub const DeployPackage = struct {
    manifest: DeploymentManifest,
    code: Bytes,

    pub fn encode(a: mem.Allocator, code: Bytes, opts: Options, keys: Ed25519.KeyPair) ![]u8 {
        try validateName(opts.app_name);
        try opts.protocols.validate();
        try opts.caps.validate();
        if (code.len == 0 or code.len > max_code_len) return error.InvalidCodeLength;
        const mlen = manifest_fixed + opts.app_name.len;
        const blen = bundle_header + code.len;
        const out = try a.alloc(u8, package_header + mlen + blen);
        errdefer a.free(out);
        var w = Writer.fixed(out);
        try w.writeAll(scap);
        try w.writeInt(u16, @intCast(mlen), .little);
        const bundle = out[package_header + mlen ..];
        const val = try Bundle.encode(bundle, code, opts.isa, opts.tv_cert_digest);
        try DeploymentManifest.sign(
            out[package_header..][0..mlen],
            opts,
            keyedDomainHash(bundle_domain, &.{bundle}),
            val,
            keys,
        );
        return out;
    }

    pub fn decode(bytes: Bytes) !DeployPackage {
        if (bytes.len < package_header or bytes.len > max_package_len) return error.InvalidPackageLength;
        var r = Reader.fixed(bytes);
        if (!eq(u8, try r.take(scap.len), scap)) return error.InvalidPackage;
        const mlen = try r.takeInt(u16, .little);
        if (mlen > r.bufferedLen()) return error.InvalidPackageLength;
        const m = try DeploymentManifest.decode(try r.take(mlen));
        const raw = r.buffered();
        const b = try Bundle.decode(raw);
        if (!eq(u8, &m.bundle_id, &keyedDomainHash(bundle_domain, &.{raw}))) return error.InvalidBundleId;
        if (!eq(u8, &m.val_id, &b.envelope.val_id)) return error.InvalidValId;
        if (m.isa != b.envelope.isa or !eq(u8, &m.tv_cert_digest, &b.envelope.tv_cert_digest)) {
            return error.EnvelopeMismatch;
        }
        return .{ .manifest = m, .code = b.code };
    }
};

const t = std.testing;
const example: Options = .{
    .app_name = "test-1",
    .isa = .sfi_aarch64,
    .tv_cert_digest = @splat(7),
    .caps = .{
        .fuel = 0x123456789abcdef,
        .memory_bytes = 0x20000,
        .cas_prefix = .{ 0x80, 0, 0, 0, 0, 0, 0, 0 },
        .cas_prefix_bits = 1,
        .rpc_mask = 3,
        .allow_net_peer = @splat(2),
    },
    .protocols = .{ .ixtp01 = true, .http = true, .websocket = true, .webtransport = true },
    .reversibility = .irreversible,
};

test "store.store_tests.deploy SCAP canonical framing and signed round trip" {
    const keys = try Ed25519.KeyPair.generateDeterministic(@splat(1));
    const code = "\xc0\x03\x5f\xd6";
    const bytes = try DeployPackage.encode(t.allocator, code, example, keys);
    defer t.allocator.free(bytes);
    try t.expectEqualSlices(u8, "SCAP\x01\x11\x01SCDM\x01\x06\x01\x0f\x01test-1", bytes[0..22]);
    try t.expectEqualStrings(
        "05b5f9fcd15b9eb8ed4a30a0a4f103f76c0bb4337fb82584d7dd09160b639f62",
        &cas.formatHex(cas.hashRaw(bytes)),
    );
    const raw = bytes[7 + 273 ..];
    try t.expectEqualSlices(u8, "SCAB\x01\x00\x00\x00\x04\x00\x00\x00SCVE\x01\x01\x00\x00\x04\x00\x00\x00", raw[0..24]);
    const decoded = try DeployPackage.decode(bytes);
    const m = decoded.manifest;
    try t.expectEqualSlices(u8, code, decoded.code);
    try t.expectEqualSlices(u8, example.app_name, m.app_name);
    try t.expectEqualDeep(example.caps, m.caps);
    try t.expectEqual(example.protocols, m.protocols);
    try t.expectEqual(example.reversibility, m.reversibility);
    try t.expectEqual(example.isa, m.isa);
    try t.expectEqual(example.tv_cert_digest, m.tv_cert_digest);
    try t.expectEqual(keys.public_key.toBytes(), m.publisher_pubkey);
    try t.expectEqual(cas.hashRaw(code), m.val_id);
    try t.expectEqual(keyedDomainHash(bundle_domain, &.{raw}), m.bundle_id);
}

test "store.store_tests.deploy SCAP rejects truncation, tampering and signed mismatches" {
    const keys = try Ed25519.KeyPair.generateDeterministic(@splat(5));
    var opts: Options = .{
        .app_name = "a",
        .tv_cert_digest = @splat(2),
        .isa = .sfi_x86_64,
        .protocols = .{ .http = true },
    };
    const bytes = try DeployPackage.encode(t.allocator, "\xc3", opts, keys);
    defer t.allocator.free(bytes);
    const m = (try DeployPackage.decode(bytes)).manifest;
    try t.expectEqual(null, m.caps.allow_net_peer);
    for (0..bytes.len) |i| {
        if (DeployPackage.decode(bytes[0..i])) |_| return error.AcceptedTruncation else |_| {}
    }
    for ([_]usize{
        0,   4,   5,   6,   7,   11,  12,  13,  14,  15,  16, 17, 49, 81, 113, 146, 147, 179, 211, 275, 279, 280,
        283, 287, 291, 292, 293, 295, 299, 331, 363, 395,
    }) |i| {
        bytes[i] ^= 2;
        defer bytes[i] ^= 2;
        if (DeployPackage.decode(bytes)) |_| return error.AcceptedTampering else |_| {}
    }

    const manifest = bytes[7..275];
    try DeploymentManifest.sign(manifest, opts, @splat(0), m.val_id, keys);
    try t.expectError(error.InvalidBundleId, DeployPackage.decode(bytes));
    try DeploymentManifest.sign(manifest, opts, m.bundle_id, @splat(0), keys);
    try t.expectError(error.InvalidValId, DeployPackage.decode(bytes));
    opts.tv_cert_digest = @splat(1);
    try DeploymentManifest.sign(manifest, opts, m.bundle_id, m.val_id, keys);
    try t.expectError(error.EnvelopeMismatch, DeployPackage.decode(bytes));
}

test "store.store_tests.deploy fail closed on invalid policy and widening" {
    for ([_]Bytes{ "", "UP", "test.com", "-test", "test-", "ä", &@as([64]u8, @splat(97)) }) |bad|
        try t.expectError(error.InvalidAppName, validateName(bad));
    try validateName(&@as([63]u8, @splat(120)));
    try t.expectError(error.InvalidIngress, (IngressSet{}).validate());
    try t.expectError(error.InvalidIngress, (IngressSet{ .reserved = 1 }).validate());
    const parent = example.caps;
    var child = parent;
    child.cas_prefix_bits = 2;
    child.cas_prefix[0] = 0xc0;
    child.rpc_mask = 1;
    child.allow_net_peer = null;
    _ = try parent.attenuate(child);
    try t.expectError(error.CapabilityEscalation, child.attenuate(parent));
    child.allow_net_peer = @splat(3);
    try t.expectError(error.CapabilityEscalation, parent.attenuate(child));
    child.allow_net_peer = null;
    child.cas_prefix[0] = 0;
    try t.expectError(error.CapabilityEscalation, parent.attenuate(child));
    child.cas_prefix_bits = 65;
    try t.expectError(error.InvalidPrefix, parent.attenuate(child));
    child = parent;
    child.rpc_mask = 4;
    try t.expectError(error.CapabilityEscalation, parent.attenuate(child));
    child = parent;
    child.fuel += 1;
    try t.expectError(error.CapabilityEscalation, parent.attenuate(child));
}

test "store.store_tests.deploy BLAKE3 derive_key and length framing" {
    const empty = keyedDomainHash("BLAKE3 2019-12-27 16:29:52 test vectors context", &.{});
    try t.expectEqualStrings("2cc39783c223154fea8dfb7c1b1660f2ac2dcbd1c1de8277b0b0dd39b7e50d7d", &cas.formatHex(empty));
    const a = "abc";
    const whole = keyedDomainHash("test", &.{a});
    const split = keyedDomainHash("test", &.{ a[0..1], "", a[1..] });
    try t.expect(!eq(u8, &whole, &split));
    try t.expectEqualStrings("c9ea467cd90e1f9610422359614af68b8b60ec99df40d1237c1fb45dc4b9498f", &cas.formatHex(whole));
    try t.expectEqualStrings("1c0a8658aac1ddef6ea802c71d273ee0d02e9dbb3d81f985a24a23ed4bacd734", &cas.formatHex(split));
}

test "store.store_tests.deploy SCVE rejects invalid alignment, missing TV and policy mismatch" {
    var raw: [121]u8 = undefined;
    try t.expectError(error.InvalidCodeLength, Bundle.encode(&raw, "\xc3", .sfi_aarch64, example.tv_cert_digest));
    try t.expectError(error.InvalidCertificate, Bundle.encode(&raw, "\xc3", .sfi_x86_64, zero));
    _ = try Bundle.encode(&raw, "\xc3", .sfi_x86_64, example.tv_cert_digest);
    @memcpy(raw[56..88], &policyHash(.sfi_aarch64));
    try t.expectError(error.InvalidPolicy, Bundle.decode(&raw));
}
