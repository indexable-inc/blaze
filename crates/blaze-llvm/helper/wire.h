// blaze-opt's side of the wire protocol (byte-for-byte mirror of crates/blaze-llvm/src/wire.rs).
// Version 1.
//
// Every message travels on fd 3 behind a 4-byte big-endian body length prefix. All integers
// inside a body are big-endian.
//
// From helper -> host:
//   0x01 Hello     magic[8] ("BZOP01\0\0"), u16 version (1), u8 confinement,
//                  u16 llvm_major, u16 llvm_minor, u16 llvm_patch
//   0x02 Out       u32 job_id, u8 kind (1 Object, 2 Remarks, 3 Bitcode, 4 Assembly), bytes (<= 1 MiB)
//   0x03 Done      u32 job_id, u8 status (0 Ok, 1 VerifyErr, 2 PipelineErr, 3 CodegenErr),
//                  UTF-8 error message (empty on Ok)
//
// From host -> helper:
//   0x81 Compile   magic[8], u32 job_id, u8 opt_level (0..5), u8 emit_bitcode (0 or 1),
//                  u16 triple_len + triple, u16 cpu_len + cpu, u32 features_len + features,
//                  u16 pipeline_len + pipeline, u16 root_sym_len + root_sym,
//                  u32 ir_len + ir_bytes, u32 offered_count,
//                  offered_count * (u16 sym_len + sym, u32 bc_len + bc)
//   0x82 Shutdown  magic[8]

#ifndef BLAZE_OPT_WIRE_H
#define BLAZE_OPT_WIRE_H

#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace blaze_opt_wire {

inline constexpr std::array<uint8_t, 8> MAGIC = {'B', 'Z', 'O', 'P', '0', '1', '\0', '\0'};
inline constexpr uint16_t VERSION = 1;
inline constexpr size_t PREFIX = 4;
inline constexpr size_t MOST_OUT_PIECE = size_t(1) << 20;
inline constexpr uint32_t MOST_OFFERED = 4096;

enum class Confinement : uint8_t {
  None = 0,
  Seatbelt = 1,
  Seccomp = 2,
  SeccompLandlock = 3,
};

enum class OptLevel : uint8_t {
  O0 = 0,
  O1 = 1,
  O2 = 2,
  O3 = 3,
  Os = 4,
  Oz = 5,
};

enum class OutKind : uint8_t {
  Object = 1,
  Remarks = 2,
  Bitcode = 3,
  Assembly = 4,
};

enum class DoneStatus : uint8_t {
  Ok = 0,
  VerifyErr = 1,
  PipelineErr = 2,
  CodegenErr = 3,
};

inline void put_u8(std::vector<uint8_t> &out, uint8_t v) { out.push_back(v); }
inline void put_u16(std::vector<uint8_t> &out, uint16_t v) {
  out.push_back(uint8_t(v >> 8));
  out.push_back(uint8_t(v));
}
inline void put_u32(std::vector<uint8_t> &out, uint32_t v) {
  out.push_back(uint8_t(v >> 24));
  out.push_back(uint8_t(v >> 16));
  out.push_back(uint8_t(v >> 8));
  out.push_back(uint8_t(v));
}
inline void put_bytes(std::vector<uint8_t> &out, std::string_view bytes) {
  out.insert(out.end(), bytes.begin(), bytes.end());
}

inline uint16_t get_u16(const uint8_t *p) { return uint16_t((uint16_t(p[0]) << 8) | uint16_t(p[1])); }
inline uint32_t get_u32(const uint8_t *p) {
  return (uint32_t(p[0]) << 24) | (uint32_t(p[1]) << 16) | (uint32_t(p[2]) << 8) | uint32_t(p[3]);
}

inline bool frame(std::vector<uint8_t> &out, const std::vector<uint8_t> &body) {
  if (body.size() > UINT32_MAX) return false;
  put_u32(out, uint32_t(body.size()));
  out.insert(out.end(), body.begin(), body.end());
  return true;
}

inline std::vector<uint8_t> hello(Confinement confinement, uint16_t llvm_major, uint16_t llvm_minor,
                                  uint16_t llvm_patch) {
  std::vector<uint8_t> body;
  body.reserve(18);
  put_u8(body, 0x01);
  body.insert(body.end(), MAGIC.begin(), MAGIC.end());
  put_u16(body, VERSION);
  put_u8(body, uint8_t(confinement));
  put_u16(body, llvm_major);
  put_u16(body, llvm_minor);
  put_u16(body, llvm_patch);
  return body;
}

inline std::vector<uint8_t> out_piece(uint32_t job_id, OutKind kind, std::string_view bytes) {
  std::vector<uint8_t> body;
  body.reserve(6 + bytes.size());
  put_u8(body, 0x02);
  put_u32(body, job_id);
  put_u8(body, uint8_t(kind));
  put_bytes(body, bytes);
  return body;
}

inline std::vector<uint8_t> done(uint32_t job_id, DoneStatus status, std::string_view message) {
  std::vector<uint8_t> body;
  body.reserve(6 + message.size());
  put_u8(body, 0x03);
  put_u32(body, job_id);
  put_u8(body, uint8_t(status));
  put_bytes(body, message);
  return body;
}

struct OfferedBc {
  std::string symbol;
  std::string bitcode;
};

struct CompileRequest {
  uint32_t job_id = 0;
  OptLevel opt_level = OptLevel::O2;
  bool emit_bitcode = false;
  std::string triple;
  std::string cpu;
  std::string features;
  std::string pipeline;
  std::string root_sym;
  std::string ir_bytes;
  std::vector<OfferedBc> offered_bc;
};

enum class HostTag : uint8_t {
  Compile = 0x81,
  Shutdown = 0x82,
};

struct HostMessage {
  HostTag tag = HostTag::Shutdown;
  CompileRequest compile;
};

inline bool take_str16(const uint8_t *body, size_t len, size_t &at, std::string &out) {
  if (len - at < 2) return false;
  uint16_t n = get_u16(body + at);
  at += 2;
  if (len - at < n) return false;
  out.assign(reinterpret_cast<const char *>(body + at), n);
  at += n;
  return true;
}

inline bool take_bytes32(const uint8_t *body, size_t len, size_t &at, std::string &out) {
  if (len - at < 4) return false;
  uint32_t n = get_u32(body + at);
  at += 4;
  if (len - at < n) return false;
  out.assign(reinterpret_cast<const char *>(body + at), n);
  at += n;
  return true;
}

inline std::optional<HostMessage> read_host_message(const uint8_t *body, size_t len) {
  if (len < 9) return std::nullopt;
  if (std::memcmp(body + 1, MAGIC.data(), MAGIC.size()) != 0) return std::nullopt;

  uint8_t tag = body[0];
  if (tag == 0x82) {
    if (len != 9) return std::nullopt;
    HostMessage msg;
    msg.tag = HostTag::Shutdown;
    return msg;
  }
  if (tag != 0x81) return std::nullopt;

  size_t at = 9;
  if (len - at < 6) return std::nullopt;

  HostMessage msg;
  msg.tag = HostTag::Compile;
  auto &req = msg.compile;
  req.job_id = get_u32(body + at);
  at += 4;

  uint8_t opt = body[at++];
  if (opt > uint8_t(OptLevel::Oz)) return std::nullopt;
  req.opt_level = static_cast<OptLevel>(opt);

  uint8_t emit_bc = body[at++];
  if (emit_bc != 0 && emit_bc != 1) return std::nullopt;
  req.emit_bitcode = (emit_bc == 1);

  if (!take_str16(body, len, at, req.triple)) return std::nullopt;
  if (!take_str16(body, len, at, req.cpu)) return std::nullopt;
  if (!take_bytes32(body, len, at, req.features)) return std::nullopt;
  if (!take_str16(body, len, at, req.pipeline)) return std::nullopt;
  if (!take_str16(body, len, at, req.root_sym)) return std::nullopt;
  if (!take_bytes32(body, len, at, req.ir_bytes)) return std::nullopt;

  if (len - at < 4) return std::nullopt;
  uint32_t offered_count = get_u32(body + at);
  at += 4;
  if (offered_count > MOST_OFFERED) return std::nullopt;

  req.offered_bc.reserve(offered_count);
  for (uint32_t i = 0; i < offered_count; ++i) {
    OfferedBc item;
    if (!take_str16(body, len, at, item.symbol)) return std::nullopt;
    if (!take_bytes32(body, len, at, item.bitcode)) return std::nullopt;
    req.offered_bc.push_back(std::move(item));
  }

  if (at != len) return std::nullopt;
  return msg;
}

} // namespace blaze_opt_wire

#endif
