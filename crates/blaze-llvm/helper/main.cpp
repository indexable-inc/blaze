// blaze-opt: confined, reusable single-threaded LLVM 23 optimizing helper for crates/blaze-llvm.
//
// Architecture (matches crates/blaze-cc/helper/main.cpp, D174):
//   - Confines itself BEFORE sending Hello (macOS Seatbelt `(deny default)` or Linux Landlock
//     zero-paths + seccomp-BPF filter): opens zero files, makes zero network calls, spawns zero
//     processes.
//   - Communicates exclusively over descriptor 3 using 4-byte length-prefixed big-endian binary
//     frames (wire.h <-> crates/blaze-llvm/src/wire.rs).
//   - Serves N sequential Compile jobs over one process. Every job creates and destroys a fresh
//     `llvm::LLVMContext` + `llvm::Module` + `llvm::TargetMachine` so compiling alone and in a
//     batch yield byte-identical objects.
//   - Custom named pipeline `blaze-opt-v1`: explicit `AlwaysInlinerPass` +
//     `ModuleInlinerWrapperPass` over the function simplification pipeline + `GlobalDCEPass`,
//     with ZERO interprocedural fact-inference passes (facts come solely from blaze's
//     `CalleeFacts` attributes).
//   - Captures YAML `inline|always-inline` optimization remarks in memory and returns them via
//     `OutKind::Remarks` so blaze's `remarks.rs` builds an exact read list.

#include "wire.h"

#include "llvm/Analysis/CGSCCPassManager.h"
#include "llvm/Analysis/InlineCost.h"
#include "llvm/Analysis/LoopAnalysisManager.h"
#include "llvm/AsmParser/Parser.h"
#include "llvm/Bitcode/BitcodeReader.h"
#include "llvm/Bitcode/BitcodeWriter.h"
#include "llvm/Config/llvm-config.h"
#include "llvm/IR/GlobalValue.h"
#include "llvm/IR/LLVMContext.h"
#include "llvm/IR/LLVMRemarkStreamer.h"
#include "llvm/IR/LegacyPassManager.h"
#include "llvm/IR/Module.h"
#include "llvm/IR/PassManager.h"
#include "llvm/IR/Verifier.h"
#include "llvm/Linker/IRMover.h"
#include "llvm/MC/TargetRegistry.h"
#include "llvm/Passes/PassBuilder.h"
#include "llvm/Support/CodeGen.h"
#include "llvm/Support/MemoryBufferRef.h"
#include "llvm/Support/SmallVectorMemoryBuffer.h"
#include "llvm/Support/SourceMgr.h"
#include "llvm/Support/TargetSelect.h"
#include "llvm/Support/raw_ostream.h"
#include "llvm/Target/TargetMachine.h"
#include "llvm/Target/TargetOptions.h"
#include "llvm/TargetParser/Triple.h"
#include "llvm/Transforms/IPO/AlwaysInliner.h"
#include "llvm/Transforms/IPO/GlobalDCE.h"
#include "llvm/Transforms/IPO/Inliner.h"

#include <algorithm>
#include <cerrno>
#include <csignal>
#include <memory>
#include <string>
#include <string_view>
#include <vector>

#include <sys/socket.h>
#include <unistd.h>

#if defined(__linux__)
#include <linux/audit.h>
#include <linux/filter.h>
#include <linux/seccomp.h>
#include <stddef.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#endif

#if defined(__APPLE__)
extern "C" int sandbox_init(const char *profile, uint64_t flags, char **errorbuf);
extern "C" void sandbox_free_error(char *errorbuf);
#endif

namespace {

constexpr int CHANNEL = 3;
constexpr uint32_t MOST_MESSAGE = 256u << 20; // 256 MiB max incoming Compile request

enum ExitCode : int {
  WireBroken = 2,
  ConfineFailed = 3,
  BadUsage = 4,
};

[[noreturn]] void stop(int status) { _exit(status); }

// ---------------------------------------------------------------------------------------------
// Channel I/O (descriptor 3).

void write_all(const uint8_t *p, size_t n) {
  while (n > 0) {
#if defined(__linux__)
    ssize_t w = send(CHANNEL, p, n, MSG_NOSIGNAL);
#else
    ssize_t w = write(CHANNEL, p, n);
#endif
    if (w < 0 && errno == EINTR) continue;
    if (w <= 0) stop(WireBroken);
    p += w;
    n -= size_t(w);
  }
}

bool read_all_or_eof(uint8_t *p, size_t n) {
  size_t got = 0;
  while (got < n) {
    ssize_t r = read(CHANNEL, p + got, n - got);
    if (r < 0 && errno == EINTR) continue;
    if (r == 0) {
      if (got == 0) return false; // clean EOF at frame boundary
      stop(WireBroken);
    }
    if (r < 0) stop(WireBroken);
    got += size_t(r);
  }
  return true;
}

void send_msg(const std::vector<uint8_t> &body) {
  std::vector<uint8_t> framed;
  framed.reserve(body.size() + blaze_opt_wire::PREFIX);
  if (!blaze_opt_wire::frame(framed, body)) stop(WireBroken);
  write_all(framed.data(), framed.size());
}

std::optional<std::vector<uint8_t>> receive_msg() {
  uint8_t prefix[blaze_opt_wire::PREFIX];
  if (!read_all_or_eof(prefix, sizeof prefix)) return std::nullopt;
  uint32_t len = blaze_opt_wire::get_u32(prefix);
  if (len > MOST_MESSAGE) stop(WireBroken);
  std::vector<uint8_t> body(len);
  if (len > 0 && !read_all_or_eof(body.data(), len)) stop(WireBroken);
  return body;
}

void send_out(uint32_t job_id, blaze_opt_wire::OutKind kind, llvm::StringRef bytes) {
  if (bytes.empty()) return;
  size_t at = 0;
  while (at < bytes.size()) {
    size_t n = std::min(bytes.size() - at, blaze_opt_wire::MOST_OUT_PIECE);
    send_msg(blaze_opt_wire::out_piece(job_id, kind, std::string_view(bytes.data() + at, n)));
    at += n;
  }
}

// ---------------------------------------------------------------------------------------------
// OS confinement (identical to blaze-cfront: applied before Hello).

blaze_opt_wire::Confinement confine() {
#if defined(__APPLE__)
  const char *profile = "(version 1)(deny default)(allow sysctl-read)(allow signal (target self))";
  char *error = nullptr;
  if (sandbox_init(profile, 0, &error) != 0) {
    if (error) sandbox_free_error(error);
    stop(ConfineFailed);
  }
  return blaze_opt_wire::Confinement::Seatbelt;
#elif defined(__linux__)
  if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) stop(ConfineFailed);

  bool landlock = false;
  {
    struct Attr {
      uint64_t handled_access_fs;
    };
    long abi = syscall(444 /* landlock_create_ruleset */, nullptr, 0, 1u);
    if (abi >= 1) {
      uint64_t bits = (1ull << 13) - 1;
      if (abi >= 2) bits |= 1ull << 13;
      if (abi >= 3) bits |= 1ull << 14;
      if (abi >= 5) bits |= 1ull << 15;
      Attr attr{bits};
      long fd = syscall(444, &attr, sizeof attr, 0u);
      if (fd < 0) stop(ConfineFailed);
      if (syscall(446 /* landlock_restrict_self */, int(fd), 0u) != 0) stop(ConfineFailed);
      close(int(fd));
      landlock = true;
    }
  }

#if defined(__aarch64__)
  constexpr uint32_t ARCH = AUDIT_ARCH_AARCH64;
#elif defined(__x86_64__)
  constexpr uint32_t ARCH = AUDIT_ARCH_X86_64;
#else
#error "blaze-opt: no seccomp architecture for this target"
#endif
  const long denied[] = {
#ifdef __NR_open
      __NR_open,
#endif
#ifdef __NR_creat
      __NR_creat,
#endif
      __NR_openat,
#ifdef __NR_openat2
      __NR_openat2,
#endif
      __NR_open_by_handle_at,
      __NR_socket,
      __NR_socketpair,
      __NR_connect,
      __NR_bind,
      __NR_execve,
      __NR_execveat,
#ifdef __NR_fork
      __NR_fork,
#endif
#ifdef __NR_vfork
      __NR_vfork,
#endif
      __NR_ptrace,
  };
  std::vector<sock_filter> prog;
  prog.push_back(BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(seccomp_data, arch)));
  prog.push_back(BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, ARCH, 1, 0));
  prog.push_back(BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS));
  prog.push_back(BPF_STMT(BPF_LD | BPF_W | BPF_ABS, offsetof(seccomp_data, nr)));
  for (long nr : denied) {
    prog.push_back(BPF_JUMP(BPF_JMP | BPF_JEQ | BPF_K, uint32_t(nr), 0, 1));
    prog.push_back(BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | (EPERM & SECCOMP_RET_DATA)));
  }
  prog.push_back(BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW));
  sock_fprog fprog{static_cast<unsigned short>(prog.size()), prog.data()};
  if (prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, &fprog, 0, 0) != 0) stop(ConfineFailed);
  return landlock ? blaze_opt_wire::Confinement::SeccompLandlock : blaze_opt_wire::Confinement::Seccomp;
#else
  return blaze_opt_wire::Confinement::None;
#endif
}

// ---------------------------------------------------------------------------------------------
// Optimization & codegen of a single compile job (fresh LLVMContext per call).

llvm::OptimizationLevel map_opt_level(blaze_opt_wire::OptLevel lvl) {
  switch (lvl) {
  case blaze_opt_wire::OptLevel::O0: return llvm::OptimizationLevel::O0;
  case blaze_opt_wire::OptLevel::O1: return llvm::OptimizationLevel::O1;
  case blaze_opt_wire::OptLevel::O2: return llvm::OptimizationLevel::O2;
  case blaze_opt_wire::OptLevel::O3: return llvm::OptimizationLevel::O3;
  case blaze_opt_wire::OptLevel::Os:
  case blaze_opt_wire::OptLevel::Oz: return llvm::OptimizationLevel::O2;
  }
  return llvm::OptimizationLevel::O2;
}

llvm::CodeGenOptLevel map_cg_opt(blaze_opt_wire::OptLevel lvl) {
  switch (lvl) {
  case blaze_opt_wire::OptLevel::O0: return llvm::CodeGenOptLevel::None;
  case blaze_opt_wire::OptLevel::O1: return llvm::CodeGenOptLevel::Less;
  case blaze_opt_wire::OptLevel::O2:
  case blaze_opt_wire::OptLevel::Os:
  case blaze_opt_wire::OptLevel::Oz: return llvm::CodeGenOptLevel::Default;
  case blaze_opt_wire::OptLevel::O3: return llvm::CodeGenOptLevel::Aggressive;
  }
  return llvm::CodeGenOptLevel::Default;
}

unsigned inline_opt_num(blaze_opt_wire::OptLevel lvl) {
  switch (lvl) {
  case blaze_opt_wire::OptLevel::O0: return 0;
  case blaze_opt_wire::OptLevel::O1: return 1;
  case blaze_opt_wire::OptLevel::O2:
  case blaze_opt_wire::OptLevel::Os:
  case blaze_opt_wire::OptLevel::Oz: return 2;
  case blaze_opt_wire::OptLevel::O3: return 3;
  }
  return 2;
}

void run_compile_job(const blaze_opt_wire::CompileRequest &req) {
  using blaze_opt_wire::DoneStatus;
  using blaze_opt_wire::OutKind;

  // Fresh LLVMContext per job guarantees alone == batched determinism.
  llvm::LLVMContext ctx;
  ctx.setDiscardValueNames(false);

  // 1. Parse textual LLVM IR (.ll).
  llvm::SMDiagnostic parse_err;
  std::unique_ptr<llvm::Module> mod = llvm::parseAssemblyString(
      llvm::StringRef(req.ir_bytes.data(), req.ir_bytes.size()), parse_err, ctx);
  if (!mod) {
    std::string err_str;
    llvm::raw_string_ostream os(err_str);
    parse_err.print("blaze-opt", os, /*ShowColors=*/false);
    os.flush();
    send_msg(blaze_opt_wire::done(req.job_id, DoneStatus::VerifyErr, err_str));
    return;
  }

  // 2. Target lookup and TargetMachine construction (explicit CPU, never "native").
  llvm::Triple triple(req.triple);
  std::string target_err;
  const llvm::Target *target = llvm::TargetRegistry::lookupTarget(triple, target_err);
  if (!target) {
    send_msg(blaze_opt_wire::done(req.job_id, DoneStatus::CodegenErr, target_err));
    return;
  }

  llvm::TargetOptions target_opts;
  target_opts.FunctionSections = false;
  target_opts.DataSections = false;
  std::unique_ptr<llvm::TargetMachine> tm(target->createTargetMachine(
      triple, req.cpu, req.features, target_opts, llvm::Reloc::PIC_, llvm::CodeModel::Small,
      map_cg_opt(req.opt_level)));
  if (!tm) {
    send_msg(blaze_opt_wire::done(req.job_id, DoneStatus::CodegenErr, "failed to create TargetMachine"));
    return;
  }

  mod->setTargetTriple(triple);
  mod->setDataLayout(tm->createDataLayout());

  // 3. Import any offered callee bitcode slices as `available_externally`.
  if (!req.offered_bc.empty()) {
    llvm::IRMover mover(*mod);
    for (const auto &item : req.offered_bc) {
      llvm::MemoryBufferRef buf(llvm::StringRef(item.bitcode.data(), item.bitcode.size()), item.symbol);
      auto parsed_bc = llvm::parseBitcodeFile(buf, ctx);
      if (!parsed_bc) {
        std::string msg = llvm::toString(parsed_bc.takeError());
        send_msg(blaze_opt_wire::done(req.job_id, DoneStatus::VerifyErr, msg));
        return;
      }
      std::unique_ptr<llvm::Module> src = std::move(*parsed_bc);
      llvm::SmallVector<llvm::GlobalValue *, 4> to_link;
      for (llvm::Function &fn : *src) {
        if (!fn.isDeclaration()) {
          fn.setLinkage(llvm::GlobalValue::AvailableExternallyLinkage);
          to_link.push_back(&fn);
        }
      }
      llvm::Error move_err = mover.move(
          std::move(src), to_link,
          [](llvm::GlobalValue &, llvm::IRMover::ValueAdder) {},
          /*IsPerformingImport=*/true);
      if (move_err) {
        std::string msg = llvm::toString(std::move(move_err));
        send_msg(blaze_opt_wire::done(req.job_id, DoneStatus::VerifyErr, msg));
        return;
      }
    }
  }

  // 4. Verify input IR before optimization.
  {
    std::string verify_err;
    llvm::raw_string_ostream os(verify_err);
    if (llvm::verifyModule(*mod, &os)) {
      os.flush();
      send_msg(blaze_opt_wire::done(req.job_id, DoneStatus::VerifyErr, verify_err));
      return;
    }
  }

  // 5. Capture YAML optimization remarks in memory (`inline|always-inline`).
  llvm::SmallVector<char, 4096> remarks_buf;
  llvm::raw_svector_ostream remarks_os(remarks_buf);
  if (llvm::Error rem_err = llvm::setupLLVMOptimizationRemarks(
          ctx, remarks_os, /*RemarksPasses=*/"inline|always-inline", /*RemarksFormat=*/"yaml",
          /*RemarksWithHotness=*/false)) {
    std::string msg = llvm::toString(std::move(rem_err));
    send_msg(blaze_opt_wire::done(req.job_id, DoneStatus::PipelineErr, msg));
    return;
  }

  // 6. Run custom named pipeline (`blaze-opt-v1` or `blaze-gpu-opt-v1`): zero interprocedural fact inference!
  const bool is_gpu_pipeline = (req.pipeline == "blaze-gpu-opt-v1");
  if (req.pipeline != "blaze-opt-v1" && !is_gpu_pipeline) {
    llvm::finalizeLLVMOptimizationRemarks(ctx);
    send_msg(blaze_opt_wire::done(req.job_id, DoneStatus::PipelineErr, "unknown pipeline: " + req.pipeline));
    return;
  }

  if (req.opt_level != blaze_opt_wire::OptLevel::O0) {
    llvm::LoopAnalysisManager LAM;
    llvm::FunctionAnalysisManager FAM;
    llvm::CGSCCAnalysisManager CGAM;
    llvm::ModuleAnalysisManager MAM;

    llvm::PassBuilder PB(tm.get());
    PB.registerModuleAnalyses(MAM);
    PB.registerCGSCCAnalyses(CGAM);
    PB.registerFunctionAnalyses(FAM);
    PB.registerLoopAnalyses(LAM);
    PB.crossRegisterProxies(LAM, FAM, CGAM, MAM);

    llvm::OptimizationLevel OL = map_opt_level(req.opt_level);
    llvm::ModulePassManager MPM;

    // Step A: mandatory `alwaysinline` callees.
    MPM.addPass(llvm::AlwaysInlinerPass());

    // Step B: heuristic inlining over offered `available_externally` bodies paired with
    // per-function `-O2` simplification. Crucially omits PostOrderFunctionAttrsPass,
    // Attributor, IPSCCP, ArgumentPromotion, GlobalOpt so LLVM never infers cross-function
    // facts outside blaze's explicit `CalleeFacts` + YAML inline remarks.
    llvm::ModuleInlinerWrapperPass MIWP(
        llvm::getInlineParamsFromOptLevel(inline_opt_num(req.opt_level)),
        /*MandatoryFirst=*/true);
    MIWP.getPM().addPass(llvm::createCGSCCToFunctionPassAdaptor(
        PB.buildFunctionSimplificationPipeline(OL, llvm::ThinOrFullLTOPhase::None)));
    MPM.addPass(std::move(MIWP));

    // Step C: drop all `available_externally` bodies before codegen.
    MPM.addPass(llvm::GlobalDCEPass());

    // Step D: final per-function simplification on the root function alone.
    MPM.addPass(llvm::createModuleToFunctionPassAdaptor(
        PB.buildFunctionSimplificationPipeline(OL, llvm::ThinOrFullLTOPhase::None)));

    MPM.run(*mod, MAM);
  } else {
    // Even at O0, drop unused available_externally bodies before object emission.
    llvm::ModuleAnalysisManager MAM;
    llvm::ModulePassManager MPM;
    MPM.addPass(llvm::GlobalDCEPass());
    MPM.run(*mod, MAM);
  }

  llvm::finalizeLLVMOptimizationRemarks(ctx);

  // 7. Optional post-simplification bitcode emission for downstream offer sets.
  llvm::SmallVector<char, 0> bitcode_buf;
  if (req.emit_bitcode) {
    llvm::raw_svector_ostream bc_os(bitcode_buf);
    llvm::WriteBitcodeToFile(*mod, bc_os);
  }

  // 8. Emit target assembly (`.ptx` for NVPTX) or relocatable object into memory buffer.
  const bool emit_asm = triple.isNVPTX() || (is_gpu_pipeline && triple.isAMDGPU() && req.opt_level == blaze_opt_wire::OptLevel::O0);
  llvm::SmallVector<char, 0> out_buf;
  {
    llvm::raw_svector_ostream out_os(out_buf);
    llvm::legacy::PassManager codegen_pm;
    const auto file_type = emit_asm ? llvm::CodeGenFileType::AssemblyFile : llvm::CodeGenFileType::ObjectFile;
    if (tm->addPassesToEmitFile(codegen_pm, out_os, nullptr, file_type)) {
      send_msg(blaze_opt_wire::done(
          req.job_id, DoneStatus::CodegenErr,
          emit_asm ? "TargetMachine cannot emit AssemblyFile" : "TargetMachine cannot emit ObjectFile"));
      return;
    }
    codegen_pm.run(*mod);
  }

  // 9. Stream outputs and completion status back to blaze.
  send_out(req.job_id, emit_asm ? OutKind::Assembly : OutKind::Object,
           llvm::StringRef(out_buf.data(), out_buf.size()));
  send_out(req.job_id, OutKind::Remarks, llvm::StringRef(remarks_buf.data(), remarks_buf.size()));
  if (req.emit_bitcode) {
    send_out(req.job_id, OutKind::Bitcode, llvm::StringRef(bitcode_buf.data(), bitcode_buf.size()));
  }
  send_msg(blaze_opt_wire::done(req.job_id, DoneStatus::Ok, ""));
}

} // namespace

int main(int argc, char **argv) {
  // Ignore SIGPIPE so a closed channel becomes a clean read/write error instead of a signal kill.
  std::signal(SIGPIPE, SIG_IGN);

  if (argc != 2 || std::string_view(argv[1]) != "--serve") {
    stop(BadUsage);
  }

  // Initialize AArch64, X86, NVPTX, and AMDGPU LLVM backends once before confinement.
  LLVMInitializeAArch64TargetInfo();
  LLVMInitializeAArch64Target();
  LLVMInitializeAArch64TargetMC();
  LLVMInitializeAArch64AsmPrinter();
  LLVMInitializeAArch64AsmParser();

  LLVMInitializeX86TargetInfo();
  LLVMInitializeX86Target();
  LLVMInitializeX86TargetMC();
  LLVMInitializeX86AsmPrinter();
  LLVMInitializeX86AsmParser();

  LLVMInitializeNVPTXTargetInfo();
  LLVMInitializeNVPTXTarget();
  LLVMInitializeNVPTXTargetMC();
  LLVMInitializeNVPTXAsmPrinter();

  LLVMInitializeAMDGPUTargetInfo();
  LLVMInitializeAMDGPUTarget();
  LLVMInitializeAMDGPUTargetMC();
  LLVMInitializeAMDGPUAsmPrinter();
  LLVMInitializeAMDGPUAsmParser();

  // Confine process BEFORE reading or sending any wire message.
  blaze_opt_wire::Confinement conf = confine();

  // Send Hello with protocol magic, version, confinement, and exact LLVM version.
  send_msg(blaze_opt_wire::hello(conf, uint16_t(LLVM_VERSION_MAJOR), uint16_t(LLVM_VERSION_MINOR),
                                 uint16_t(LLVM_VERSION_PATCH)));

  // Reusable single-threaded job loop.
  while (auto body = receive_msg()) {
    auto msg = blaze_opt_wire::read_host_message(body->data(), body->size());
    if (!msg) stop(WireBroken);
    if (msg->tag == blaze_opt_wire::HostTag::Shutdown) {
      return 0;
    }
    run_compile_job(msg->compile);
  }

  return 0;
}
