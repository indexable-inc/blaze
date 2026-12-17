//! End-to-end integration tests for OS-confined proc-macro workers (`confined_worker.rs`),
//! automatic `ProcMacroExecTier` routing (`host.rs` + `module.rs`), FD-4 `BlazePmHostCallbacks`
//! + `host_comptime_frame` read tracking, OS sandbox write confinement (Rule 9), single-job crash
//! containment (Rule 20), worker pool reuse, and zero unconfined fallback (Rule 3).
//!
//! Uses `blaze_sim::kind_test! { process fn ... }` so on macOS `blaze test` runs this test
//! outside the outer test-runner Seatbelt, allowing `Runtime` to apply a REAL `(deny default)`
//! Seatbelt SBPL profile to each spawned proc-macro worker child!

#![cfg(any(target_os = "macos", target_os = "linux"))]

use std::{
    fs,
    os::unix::fs::PermissionsExt as _,
    path::{Path, PathBuf},
    process::Command,
    sync::Arc,
};

use blaze_comptime::{Call as ComptimeCall, Want as ComptimeWant, WireLimits, wire::write_call};
use blaze_expand::{CallPath, Edition, ProcCall, ProcKind, ReadKind, lex};
use blaze_own::{DropWith, LinearGuard, cap};
use blaze_proc_macro::{
    host::{CallError, Limits, ProcMacroExecTier, Runtime, RuntimeError, SandboxError},
    module::{Exported, ModuleRecord, NATIVE_MODULE_FILE, SAFETY_MARKER_FILE, sha256_hex},
    package_env::PackageEnv,
    sandbox::{Files, ListedBytes, Package},
};

/// Tiny C native proc-macro test fixture exercising all `BlazePmHostCallbacks` over both
/// `InProcVerifiedSafe` (`dlopen` in-process) and `ConfinedWorker` (FD-4 OS-confined child):
/// - index 0 (`echo_and_read`): calls `env_var("CARGO_PKG_NAME")`, `current_dir`, `comptime_frame`
///   (`Call::Look(Read, "/package/hello.txt")`), then `dispatch(TsFromStr)` + `output` with
///   `const EXPANDED: (&str, &str, u32, u32) = ("<pkg>", "<cwd>", <pid>, <comptime_ok>);`
/// - index 1 (`escape_write`): attempts `open(target, O_WRONLY|O_CREAT|O_TRUNC, 0644)` outside
///   the sandbox and emits `const ESCAPE: (&str, i32) = ("blocked"|"ALLOWED", <errno>);`
/// - index 2 (`crash_abort`): calls `abort()` (`SIGABRT`)
/// - index 3 (`crash_segv`): raises `SIGSEGV` without an undefined null write
const FIXTURE_C: &str = r#"
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>
#include <unistd.h>

typedef int (*ComptimeFrameFn)(
    uint8_t* ctx,
    const uint8_t* req_ptr,
    size_t req_len,
    const uint8_t** reply_ptr_out,
    size_t* reply_len_out
);

typedef struct {
    uint8_t* ctx;
    size_t (*dispatch)(uint8_t* ctx, const uint8_t* req, size_t len);
    void (*reply)(uint8_t* ctx, uint8_t* into);
    void (*output)(uint8_t* ctx, const uint8_t* bytes, size_t len);
    ssize_t (*env_var)(uint8_t* ctx, const uint8_t* name, size_t len, uint8_t* into, size_t cap);
    ssize_t (*current_dir)(uint8_t* ctx, uint8_t* into, size_t cap);
    ComptimeFrameFn comptime_frame;
} BlazePmHostCallbacks;

const uint8_t test_pm_decls[1] = { 1 };

static int hex_nibble(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static size_t decode_hex(const char* hex, size_t hex_len, uint8_t* out, size_t out_cap) {
    size_t n = 0;
    for (size_t i = 0; i + 1 < hex_len && n < out_cap; i += 2) {
        int hi = hex_nibble(hex[i]);
        int lo = hex_nibble(hex[i + 1]);
        if (hi < 0 || lo < 0) return 0;
        out[n++] = (uint8_t)((hi << 4) | lo);
    }
    return n;
}

static uint32_t emit_tokens(const BlazePmHostCallbacks* cb, const char* code) {
    size_t code_len = strlen(code);
    uint8_t req[2048];
    if (1 + 8 + code_len > sizeof(req)) return 1;
    /* Method::TsFromStr = tag 8, followed by u64_le length + UTF-8 bytes */
    req[0] = 8;
    uint64_t len64 = (uint64_t)code_len;
    memcpy(req + 1, &len64, 8);
    memcpy(req + 9, code, code_len);

    size_t reply_len = cb->dispatch(cb->ctx, req, 9 + code_len);
    uint8_t reply[64];
    if (reply_len < 6 || reply_len > sizeof(reply)) return 2;
    cb->reply(cb->ctx, reply);
    if (reply[0] != 0 || reply[1] != 0) return 3;
    uint32_t handle = 0;
    memcpy(&handle, reply + 2, 4);

    uint8_t out[6];
    out[0] = 0;
    out[1] = 0;
    memcpy(out + 2, &handle, 4);
    cb->output(cb->ctx, out, sizeof(out));
    return 0;
}

uint32_t blaze_proc_macro_expand(
    const BlazePmHostCallbacks* cb,
    const void* decls,
    uint32_t macro_index,
    const uint8_t* input_ptr,
    size_t input_len
) {
    (void)decls;
    (void)input_ptr;
    (void)input_len;

    if (macro_index == 2) {
        abort();
    }
    if (macro_index == 3) {
        raise(SIGSEGV);
        return 0;
    }
    if (macro_index == 1) {
        char target[512];
        const char* var_name = "BLAZE_TEST_ESCAPE_PATH";
        ssize_t n = cb->env_var(cb->ctx, (const uint8_t*)var_name, strlen(var_name), (uint8_t*)target, sizeof(target) - 1);
        if (n <= 0 || (size_t)n >= sizeof(target)) return 10;
        target[n] = '\0';
        errno = 0;
        int fd = open(target, O_WRONLY | O_CREAT | O_TRUNC, 0644);
        int saved_errno = errno;
        const char* verdict = "blocked";
        if (fd >= 0) {
            const char* boom = "escaped";
            (void)write(fd, boom, strlen(boom));
            close(fd);
            verdict = "ALLOWED";
        }
        char code[256];
        snprintf(code, sizeof(code), "const ESCAPE: (&str, i32) = (\"%s\", %d);", verdict, saved_errno);
        return emit_tokens(cb, code);
    }

    char pkg[128];
    const char* pkg_var = "CARGO_PKG_NAME";
    ssize_t pkg_n = cb->env_var(cb->ctx, (const uint8_t*)pkg_var, strlen(pkg_var), (uint8_t*)pkg, sizeof(pkg) - 1);
    if (pkg_n < 0 || (size_t)pkg_n >= sizeof(pkg)) {
        strcpy(pkg, "<unset>");
    } else {
        pkg[pkg_n] = '\0';
    }

    char cwd[256];
    ssize_t cwd_n = cb->current_dir(cb->ctx, (uint8_t*)cwd, sizeof(cwd) - 1);
    if (cwd_n < 0 || (size_t)cwd_n >= sizeof(cwd)) {
        strcpy(cwd, "<err>");
    } else {
        cwd[cwd_n] = '\0';
    }

    char hex_req[512];
    const char* req_var = "BLAZE_TEST_COMPTIME_REQ_HEX";
    ssize_t hex_n = cb->env_var(cb->ctx, (const uint8_t*)req_var, strlen(req_var), (uint8_t*)hex_req, sizeof(hex_req) - 1);
    int comptime_ok = 0;
    if (hex_n > 0 && (size_t)hex_n < sizeof(hex_req) && cb->comptime_frame != NULL) {
        uint8_t raw_req[256];
        size_t raw_len = decode_hex(hex_req, (size_t)hex_n, raw_req, sizeof(raw_req));
        const uint8_t* reply_ptr = NULL;
        size_t reply_len = 0;
        if (raw_len > 0 && cb->comptime_frame(cb->ctx, raw_req, raw_len, &reply_ptr, &reply_len) == 0 && reply_ptr != NULL && reply_len > 0) {
            const char* needle = "from-sandbox";
            size_t needle_len = strlen(needle);
            for (size_t i = 0; i + needle_len <= reply_len; ++i) {
                if (memcmp(reply_ptr + i, needle, needle_len) == 0) {
                    comptime_ok = 1;
                    break;
                }
            }
        }
    }

    char code[512];
    snprintf(
        code,
        sizeof(code),
        "const EXPANDED: (&str, &str, u32, u32) = (\"%s\", \"%s\", %u, %d);",
        pkg,
        cwd,
        (unsigned)getpid(),
        comptime_ok
    );
    return emit_tokens(cb, code);
}
"#;

/// Standalone native worker executable speaking the exact FD-4 `confined_worker.rs` protocol
/// (`HostTag`/`WorkerTag`) so `blaze test` (which runs Rust tests inside JIT `blaze-launcher`)
/// can spawn a real standalone executable under macOS Seatbelt / Linux Landlock+seccomp!
/// (In production, `blaze-cli`'s own standalone binary handles `--blaze-proc-macro-worker` via
/// `blaze_proc_macro::host::maybe_run_worker_and_exit()`.)
const WORKER_BIN_C: &str = r#"
#include <dlfcn.h>
#include <errno.h>
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>
#include <unistd.h>

#define PM_WORKER_FD 4

/* HostTag (matches confined_worker.rs) */
#define HOST_EXPAND_REQ 0x01
#define HOST_DISPATCH_REPLY 0x02
#define HOST_OUTPUT_ACK 0x03
#define HOST_ENV_VAR_REPLY 0x04
#define HOST_CURRENT_DIR_REPLY 0x05
#define HOST_COMPTIME_REPLY 0x06
#define HOST_ABORT 0x07
#define HOST_SHUTDOWN 0x08

/* WorkerTag (matches confined_worker.rs) */
#define WORKER_READY_OK 0x81
#define WORKER_READY_ERR 0x82
#define WORKER_DISPATCH 0x83
#define WORKER_OUTPUT 0x84
#define WORKER_ENV_VAR 0x85
#define WORKER_CURRENT_DIR 0x86
#define WORKER_COMPTIME_FRAME 0x87
#define WORKER_EXPAND_DONE_OK 0x88

typedef int (*ComptimeFrameFn)(
    uint8_t* ctx,
    const uint8_t* req_ptr,
    size_t req_len,
    const uint8_t** reply_ptr_out,
    size_t* reply_len_out
);

typedef struct {
    uint8_t* ctx;
    size_t (*dispatch)(uint8_t* ctx, const uint8_t* req, size_t len);
    void (*reply)(uint8_t* ctx, uint8_t* into);
    void (*output)(uint8_t* ctx, const uint8_t* bytes, size_t len);
    ssize_t (*env_var)(uint8_t* ctx, const uint8_t* name, size_t len, uint8_t* into, size_t cap);
    ssize_t (*current_dir)(uint8_t* ctx, uint8_t* into, size_t cap);
    ComptimeFrameFn comptime_frame;
} BlazePmHostCallbacks;

typedef uint32_t (*NativeExpandFn)(
    const BlazePmHostCallbacks*,
    const void*,
    uint32_t,
    const uint8_t*,
    size_t
);

static int write_all(int fd, const uint8_t* buf, size_t len) {
    size_t off = 0;
    while (off < len) {
        ssize_t n = write(fd, buf + off, len - off);
        if (n < 0) {
            if (errno == EINTR) continue;
            return -1;
        }
        if (n == 0) return -1;
        off += (size_t)n;
    }
    return 0;
}

static int read_exact(int fd, uint8_t* buf, size_t len) {
    size_t off = 0;
    while (off < len) {
        ssize_t n = read(fd, buf + off, len - off);
        if (n < 0) {
            if (errno == EINTR) continue;
            return -1;
        }
        if (n == 0) return -1;
        off += (size_t)n;
    }
    return 0;
}

static int send_frame(uint8_t tag, const uint8_t* payload, size_t len) {
    uint32_t body_len = (uint32_t)(1 + len);
    uint8_t hdr[5];
    memcpy(hdr, &body_len, 4);
    hdr[4] = tag;
    if (write_all(PM_WORKER_FD, hdr, 5) != 0) return -1;
    if (len > 0 && write_all(PM_WORKER_FD, payload, len) != 0) return -1;
    return 0;
}

static int recv_frame(uint8_t* tag_out, uint8_t** payload_out, size_t* len_out) {
    uint32_t body_len = 0;
    if (read_exact(PM_WORKER_FD, (uint8_t*)&body_len, 4) != 0) return -1;
    if (body_len == 0 || body_len > (64u << 20)) return -1;
    uint8_t tag = 0;
    if (read_exact(PM_WORKER_FD, &tag, 1) != 0) return -1;
    size_t plen = (size_t)(body_len - 1);
    uint8_t* buf = plen > 0 ? (uint8_t*)malloc(plen) : NULL;
    if (plen > 0 && !buf) return -1;
    if (plen > 0 && read_exact(PM_WORKER_FD, buf, plen) != 0) {
        free(buf);
        return -1;
    }
    *tag_out = tag;
    *payload_out = buf;
    *len_out = plen;
    return 0;
}

typedef struct {
    uint8_t* last_reply;
    size_t last_reply_len;
    uint8_t* last_comptime;
    size_t last_comptime_len;
} WorkerCtx;

static size_t w_dispatch(uint8_t* raw, const uint8_t* req, size_t len) {
    WorkerCtx* c = (WorkerCtx*)raw;
    free(c->last_reply);
    c->last_reply = NULL;
    c->last_reply_len = 0;
    if (send_frame(WORKER_DISPATCH, req, len) != 0) _exit(10);
    uint8_t tag = 0;
    uint8_t* p = NULL;
    size_t plen = 0;
    if (recv_frame(&tag, &p, &plen) != 0 || tag != HOST_DISPATCH_REPLY) _exit(11);
    c->last_reply = p;
    c->last_reply_len = plen;
    return plen;
}

static void w_reply(uint8_t* raw, uint8_t* into) {
    WorkerCtx* c = (WorkerCtx*)raw;
    if (c->last_reply_len > 0 && c->last_reply != NULL) {
        memcpy(into, c->last_reply, c->last_reply_len);
    }
}

static void w_output(uint8_t* raw, const uint8_t* bytes, size_t len) {
    (void)raw;
    if (send_frame(WORKER_OUTPUT, bytes, len) != 0) _exit(12);
    uint8_t tag = 0;
    uint8_t* p = NULL;
    size_t plen = 0;
    if (recv_frame(&tag, &p, &plen) != 0 || tag != HOST_OUTPUT_ACK) _exit(12);
    free(p);
}

static ssize_t w_env_var(uint8_t* raw, const uint8_t* name, size_t len, uint8_t* into, size_t cap) {
    (void)raw;
    if (send_frame(WORKER_ENV_VAR, name, len) != 0) _exit(13);
    uint8_t tag = 0;
    uint8_t* p = NULL;
    size_t plen = 0;
    if (recv_frame(&tag, &p, &plen) != 0 || tag != HOST_ENV_VAR_REPLY || plen < 1) _exit(14);
    if (p[0] == 0) {
        free(p);
        return -1;
    }
    size_t vlen = plen - 1;
    if (vlen > cap) {
        free(p);
        return -1;
    }
    if (vlen > 0) memcpy(into, p + 1, vlen);
    free(p);
    return (ssize_t)vlen;
}

static ssize_t w_current_dir(uint8_t* raw, uint8_t* into, size_t cap) {
    (void)raw;
    if (send_frame(WORKER_CURRENT_DIR, NULL, 0) != 0) _exit(15);
    uint8_t tag = 0;
    uint8_t* p = NULL;
    size_t plen = 0;
    if (recv_frame(&tag, &p, &plen) != 0 || tag != HOST_CURRENT_DIR_REPLY || plen < 1) _exit(16);
    if (p[0] == 0) {
        free(p);
        return -1;
    }
    size_t vlen = plen - 1;
    if (vlen > cap) {
        free(p);
        return -1;
    }
    if (vlen > 0) memcpy(into, p + 1, vlen);
    free(p);
    return (ssize_t)vlen;
}

static int w_comptime_frame(
    uint8_t* raw,
    const uint8_t* req_ptr,
    size_t req_len,
    const uint8_t** reply_ptr_out,
    size_t* reply_len_out
) {
    WorkerCtx* c = (WorkerCtx*)raw;
    free(c->last_comptime);
    c->last_comptime = NULL;
    c->last_comptime_len = 0;
    if (send_frame(WORKER_COMPTIME_FRAME, req_ptr, req_len) != 0) _exit(17);
    uint8_t tag = 0;
    uint8_t* p = NULL;
    size_t plen = 0;
    if (recv_frame(&tag, &p, &plen) != 0 || tag != HOST_COMPTIME_REPLY || plen < 1) _exit(18);
    if (p[0] == 0) {
        free(p);
        return -1;
    }
    size_t rlen = plen - 1;
    if (rlen > 0) {
        c->last_comptime = (uint8_t*)malloc(rlen);
        if (!c->last_comptime) _exit(19);
        memcpy(c->last_comptime, p + 1, rlen);
    }
    c->last_comptime_len = rlen;
    free(p);
    *reply_ptr_out = c->last_comptime;
    *reply_len_out = rlen;
    return 0;
}

int main(int argc, char** argv) {
    if (argc != 4 || strcmp(argv[1], "--blaze-proc-macro-worker") != 0) {
        return 2;
    }
    void* handle = dlopen(argv[2], RTLD_LOCAL | RTLD_NOW);
    if (!handle) {
        const char* err = dlerror();
        if (!err) err = "dlopen failed";
        (void)send_frame(WORKER_READY_ERR, (const uint8_t*)err, strlen(err));
        return 3;
    }
    NativeExpandFn expand_fn = (NativeExpandFn)dlsym(handle, "blaze_proc_macro_expand");
    const void* decls_ptr = dlsym(handle, argv[3]);
    if (!expand_fn || !decls_ptr) {
        const char* err = "dlsym failed";
        (void)send_frame(WORKER_READY_ERR, (const uint8_t*)err, strlen(err));
        return 4;
    }
    if (send_frame(WORKER_READY_OK, NULL, 0) != 0) return 5;

    WorkerCtx ctx = {0};
    BlazePmHostCallbacks cb = {
        .ctx = (uint8_t*)&ctx,
        .dispatch = w_dispatch,
        .reply = w_reply,
        .output = w_output,
        .env_var = w_env_var,
        .current_dir = w_current_dir,
        .comptime_frame = w_comptime_frame,
    };

    for (;;) {
        uint8_t tag = 0;
        uint8_t* p = NULL;
        size_t plen = 0;
        if (recv_frame(&tag, &p, &plen) != 0) break;
        if (tag == HOST_SHUTDOWN) {
            free(p);
            break;
        }
        if (tag != HOST_EXPAND_REQ || plen < 4) {
            free(p);
            return 6;
        }
        uint32_t macro_index = 0;
        memcpy(&macro_index, p, 4);
        uint32_t code = expand_fn(&cb, decls_ptr, macro_index, p + 4, plen - 4);
        free(p);
        uint8_t done[4];
        memcpy(done, &code, 4);
        if (send_frame(WORKER_EXPAND_DONE_OK, done, sizeof(done)) != 0) return 7;
    }
    return 0;
}
"#;

fn cc_path() -> &'static str {
    if Path::new("/usr/bin/cc").is_file() { "/usr/bin/cc" } else { "cc" }
}

fn compile_fixture_dylib(work_dir: &Path) -> PathBuf {
    let c_path = work_dir.join("fixture_pm.c");
    let dylib_path = work_dir.join(NATIVE_MODULE_FILE);
    fs::write(&c_path, FIXTURE_C).unwrap_or_else(|e| panic!("write fixture_pm.c: {e:?}"));

    let mut cmd = Command::new(cc_path());
    #[cfg(target_os = "macos")]
    cmd.args(["-dynamiclib", "-fPIC", "-O2"]);
    #[cfg(not(target_os = "macos"))]
    cmd.args(["-shared", "-fPIC", "-O2"]);
    let out = cmd
        .arg(&c_path)
        .arg("-o")
        .arg(&dylib_path)
        .output()
        .unwrap_or_else(|e| panic!("spawn system cc to compile C test fixture dylib: {e:?}"));
    assert!(
        out.status.success(),
        "cc failed compiling test fixture: status={:?}\nstderr={}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    dylib_path
}

fn compile_worker_bin(work_dir: &Path) -> PathBuf {
    let c_path = work_dir.join("pm_worker_bin.c");
    let bin_path = work_dir.join("pm_worker_bin");
    fs::write(&c_path, WORKER_BIN_C).unwrap_or_else(|e| panic!("write pm_worker_bin.c: {e:?}"));

    let mut cmd = Command::new(cc_path());
    cmd.args(["-O2"]);
    cmd.arg(&c_path).arg("-o").arg(&bin_path);
    #[cfg(target_os = "linux")]
    cmd.arg("-ldl");
    let out = cmd.output().unwrap_or_else(|e| panic!("spawn system cc to compile C worker binary: {e:?}"));
    assert!(
        out.status.success(),
        "cc failed compiling worker binary: status={:?}\nstderr={}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    fs::set_permissions(&bin_path, fs::Permissions::from_mode(0o755))
        .unwrap_or_else(|e| panic!("chmod worker bin: {e:?}"));
    bin_path
}

fn make_module_record(base: &Path, key: &str, dylib_src: &Path, safety_marker: Option<&str>) -> ModuleRecord {
    let dir = base.join("modules").join(key);
    fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("create module dir: {e:?}"));
    fs::set_permissions(&dir, fs::Permissions::from_mode(0o755))
        .unwrap_or_else(|e| panic!("chmod module dir: {e:?}"));

    let dst = dir.join(NATIVE_MODULE_FILE);
    fs::copy(dylib_src, &dst).unwrap_or_else(|e| panic!("copy fixture dylib: {e:?}"));
    fs::set_permissions(&dst, fs::Permissions::from_mode(0o644)).unwrap_or_else(|e| panic!("chmod dylib: {e:?}"));
    let bytes = fs::read(&dst).unwrap_or_else(|e| panic!("read dylib bytes: {e:?}"));
    let digest = sha256_hex(&bytes);

    if let Some(marker) = safety_marker {
        let marker_path = dir.join(SAFETY_MARKER_FILE);
        fs::write(&marker_path, marker).unwrap_or_else(|e| panic!("write safety marker: {e:?}"));
        fs::set_permissions(&marker_path, fs::Permissions::from_mode(0o644))
            .unwrap_or_else(|e| panic!("chmod safety: {e:?}"));
    }

    ModuleRecord {
        key: key.to_owned(),
        name: format!("test_pm_{key}"),
        version: "0.1.0".to_owned(),
        wasm_sha256: digest,
        macros: vec![
            Exported { index: 0, kind: ProcKind::FnLike, name: "echo_and_read".to_owned(), helpers: Vec::new() },
            Exported { index: 1, kind: ProcKind::FnLike, name: "escape_write".to_owned(), helpers: Vec::new() },
            Exported { index: 2, kind: ProcKind::FnLike, name: "crash_abort".to_owned(), helpers: Vec::new() },
            Exported { index: 3, kind: ProcKind::FnLike, name: "crash_segv".to_owned(), helpers: Vec::new() },
        ],
        decls: "test_pm_decls".to_owned(),
        dir,
        compiled: base.join("compiled"),
    }
}

fn make_package(escape_path: &Path) -> Arc<Package> {
    let alloc = blaze_own::testing::heap().alloc();
    let req_hex = with alloc = alloc {
        let mut framed = LinearGuard::new(cap::Vec::new(), |bytes| bytes.drop_with(alloc));
        write_call(
            &ComptimeCall::Look { path: b"/package/hello.txt", want: ComptimeWant::Read },
            &mut framed,
            WireLimits::SHIPPED,
        )
        .unwrap_or_else(|e| panic!("encode comptime Look(Read): {e:?}"));
        blaze_hex::Hex(framed.as_slice()).to_string()
    };

    let files = Files::Listed(Arc::from(vec![("hello.txt".to_owned(), ListedBytes::Static(b"from-sandbox"))]));
    let env = PackageEnv::set_only(vec![
        ("CARGO_PKG_NAME".to_owned(), "demo_caller".to_owned()),
        ("BLAZE_TEST_COMPTIME_REQ_HEX".to_owned(), req_hex),
        ("BLAZE_TEST_ESCAPE_PATH".to_owned(), escape_path.to_str()
            .unwrap_or_else(|| panic!("utf8 escape path")).to_owned()),
    ])
    .unwrap_or_else(|e| panic!("package env: {e:?}"));
    Arc::new(Package::new(files, env).unwrap_or_else(|e| panic!("package: {e:?}")))
}

fn render_tokens(stream: &blaze_expand::TokenStream<'_>) -> String {
    use blaze_expand::{Delim, TokenKind};
    let mut out = String::new();
    for tok in stream.tokens() {
        if !out.is_empty() {
            out.push(' ');
        }
        match tok.kind {
            TokenKind::Open(Delim::Paren) => out.push('('),
            TokenKind::Close(Delim::Paren) => out.push(')'),
            TokenKind::Open(Delim::Brace) => out.push('{'),
            TokenKind::Close(Delim::Brace) => out.push('}'),
            TokenKind::Open(Delim::Bracket) => out.push('['),
            TokenKind::Close(Delim::Bracket) => out.push(']'),
            TokenKind::Open(Delim::Invisible) | TokenKind::Close(Delim::Invisible) => {}
            TokenKind::Punct { char, .. } => out.push(char),
            TokenKind::Ident { .. } | TokenKind::Literal { .. } => out.push_str(stream.text_of(tok)),
        }
    }
    out
}

fn extract_pid_from_expanded(rendered: &str) -> u32 {
    let after_eq = rendered.split_once('=').unwrap_or_else(|| panic!("`=` in expanded tokens")).1;
    let nums: Vec<u32> = after_eq
        .split(|c: char| !c.is_ascii_digit())
        .filter(|s| !s.is_empty())
        .filter_map(|s| s.parse::<u32>().ok())
        .collect();
    assert!(nums.len() >= 2, "expected (pid, comptime_ok) integers in `{rendered}`, got {nums:?}");
    assert_eq!(nums[1], 1, "comptime_frame read of /package/hello.txt must succeed: `{rendered}`");
    nums[0]
}

blaze_sim::kind_test! {
    process fn confined_proc_macro_worker_tiers_sandbox_and_crash_containment() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let host_pid = std::process::id();

        let root = std::env::temp_dir().join(format!("blaze-confined-pm-test-{host_pid}"));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root).unwrap_or_else(|e| panic!("create temp root: {e:?}"));
        let root = root.canonicalize().unwrap_or_else(|e| panic!("canonicalize root: {e:?}"));
        fs::set_permissions(&root, fs::Permissions::from_mode(0o755))
            .unwrap_or_else(|e| panic!("chmod root: {e:?}"));
        let modules_dir = root.join("modules");
        fs::create_dir_all(&modules_dir).unwrap_or_else(|e| panic!("create modules dir: {e:?}"));
        fs::set_permissions(&modules_dir, fs::Permissions::from_mode(0o755))
            .unwrap_or_else(|e| panic!("chmod modules dir: {e:?}"));

        let dylib_src = compile_fixture_dylib(&root);
        let worker_bin = compile_worker_bin(&root);
        let escape_path = std::env::temp_dir().join(format!("blaze-pm-escape-test-{host_pid}"));
        let _ = fs::remove_file(&escape_path);

        let package = make_package(&escape_path);
        let input = lex("", Edition::E2024, alloc).unwrap_or_else(|e| panic!("lex empty input: {e:?}"));
        let call = ProcCall {
            kind: ProcKind::FnLike,
            input: &input,
            attr_args: None,
            file: Ok("src/lib.rs"),
            call_path: CallPath::Written,
        };

        let has_read = |reads: &blaze_expand::Reads<'_>, expected_subject: &str| {
            reads.list().iter().any(|r| r.kind == ReadKind::ProcMacro && reads.subject(r) == expected_subject)
        };
        let reads_of = |reads: &blaze_expand::Reads<'_>| -> Vec<(ReadKind, String, blaze_expand::ReadAnswer)> {
            reads.list().iter().map(|r| (r.kind, reads.subject(r).to_owned(), r.answer)).collect()
        };

        let rt = Runtime::new(heap)
            .unwrap_or_else(|e| panic!("create runtime: {e:?}")).with_worker_exe(worker_bin);

        // 1. VerifiedSafe proc macro runs via InProcVerifiedSafe (same PID, zero spawn, exact reads).
        let proof_hex = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
        let safe_mod = make_module_record(&root, "verified_safe", &dylib_src, Some(&format!("verified-safe {proof_hex}\n")));
        let loaded_safe = rt.load(&safe_mod).unwrap_or_else(|e| panic!("load VerifiedSafe module: {e:?}"));
        assert_eq!(loaded_safe.tier(), ProcMacroExecTier::InProcVerifiedSafe);
        let ran_safe = rt
            .expand(&loaded_safe, &safe_mod.macros[0], &call, Edition::E2024, Arc::clone(&package), Limits::STANDARD, alloc)
            .unwrap_or_else(|e| panic!("expand VerifiedSafe: {e:?}"));
        let safe_text = render_tokens(&ran_safe.produced.tokens);
        let safe_pid = extract_pid_from_expanded(&safe_text);
        assert_eq!(safe_pid, host_pid, "VerifiedSafe must run in-process (host_pid={host_pid}, got {safe_pid}): {safe_text}");
        assert!(has_read(&ran_safe.produced.reads, "env:CARGO_PKG_NAME"));
        assert!(has_read(&ran_safe.produced.reads, "file:hello.txt"));

        // 2. MemUnsafeOnly proc macro automatically runs via ConfinedWorker under REAL OS
        //    confinement (Seatbelt / Landlock+seccomp), returns exact TokenStream + byte-for-byte
        //    identical tracked reads over FD 4, and reuses the pooled worker across calls.
        let mem_mod = make_module_record(&root, "mem_unsafe", &dylib_src, Some("mem-unsafe-only\n"));
        let loaded_mem = rt.load(&mem_mod).unwrap_or_else(|e| panic!("load MemUnsafeOnly module: {e:?}"));
        assert_eq!(loaded_mem.tier(), ProcMacroExecTier::ConfinedWorker);

        let ran_mem1 = rt
            .expand(&loaded_mem, &mem_mod.macros[0], &call, Edition::E2024, Arc::clone(&package), Limits::STANDARD, alloc)
            .unwrap_or_else(|e| panic!("expand MemUnsafeOnly #1: {e:?}"));
        let mem_text1 = render_tokens(&ran_mem1.produced.tokens);
        let mem_pid1 = extract_pid_from_expanded(&mem_text1);
        assert_ne!(mem_pid1, host_pid, "MemUnsafeOnly must run in OS-confined worker child, not host PID {host_pid}: {mem_text1}");
        assert_eq!(
            reads_of(&ran_mem1.produced.reads),
            reads_of(&ran_safe.produced.reads),
            "ConfinedWorker read list must match InProcVerifiedSafe byte-for-byte"
        );

        let ran_mem2 = rt
            .expand(&loaded_mem, &mem_mod.macros[0], &call, Edition::E2024, Arc::clone(&package), Limits::STANDARD, alloc)
            .unwrap_or_else(|e| panic!("expand MemUnsafeOnly #2: {e:?}"));
        let mem_pid2 = extract_pid_from_expanded(&render_tokens(&ran_mem2.produced.tokens));
        assert_eq!(mem_pid2, mem_pid1, "ConfinedWorker pool must reuse warm worker across calls");

        // NativeFfi and unmarked modules both route automatically to ConfinedWorker.
        let ffi_mod = make_module_record(&root, "native_ffi", &dylib_src, Some("native-ffi\n"));
        let loaded_ffi = rt.load(&ffi_mod).unwrap_or_else(|e| panic!("load NativeFfi module: {e:?}"));
        assert_eq!(loaded_ffi.tier(), ProcMacroExecTier::ConfinedWorker);
        let ran_ffi = rt
            .expand(&loaded_ffi, &ffi_mod.macros[0], &call, Edition::E2024, Arc::clone(&package), Limits::STANDARD, alloc)
            .unwrap_or_else(|e| panic!("expand NativeFfi: {e:?}"));
        let ffi_pid = extract_pid_from_expanded(&render_tokens(&ran_ffi.produced.tokens));
        assert_ne!(ffi_pid, host_pid, "NativeFfi must run in OS-confined worker child");

        let unmarked_mod = make_module_record(&root, "unmarked", &dylib_src, None);
        let loaded_unmarked = rt.load(&unmarked_mod).unwrap_or_else(|e| panic!("load unmarked module: {e:?}"));
        assert_eq!(loaded_unmarked.tier(), ProcMacroExecTier::ConfinedWorker);

        // 3. OS sandbox blocks ambient filesystem write escape (`/tmp/blaze-pm-escape-test-<pid>`).
        let ran_escape = rt
            .expand(&loaded_mem, &mem_mod.macros[1], &call, Edition::E2024, Arc::clone(&package), Limits::STANDARD, alloc)
            .unwrap_or_else(|e| panic!("escape_write returns blocked verdict: {e:?}"));
        let escape_text = render_tokens(&ran_escape.produced.tokens);
        assert!(
            escape_text.contains("blocked") && !escape_text.contains("ALLOWED"),
            "OS sandbox MUST block write outside sandbox: {escape_text}"
        );
        assert!(
            !escape_path.exists(),
            "escape file {} must NOT exist after confined proc-macro write attempt",
            escape_path.display()
        );

        // 4. Crash (`abort()` / `SIGABRT` and `SIGSEGV`) inside ConfinedWorker is trapped as a
        //    typed single-job error without crashing the host test process, AND the pool discards
        //    the dead worker so subsequent expansions succeed on a fresh worker!
        let abort_err = match rt.expand(&loaded_mem, &mem_mod.macros[2], &call, Edition::E2024, Arc::clone(&package), Limits::STANDARD, alloc) {
            Ok(_) => panic!("crash_abort must fail with typed error"),
            Err(err) => err,
        };
        assert!(
            matches!(abort_err.error, CallError::Failed(_) | CallError::Sandbox(_)),
            "expected typed single-job error on SIGABRT, got {:?}",
            abort_err.error
        );

        let segv_err = match rt.expand(&loaded_mem, &mem_mod.macros[3], &call, Edition::E2024, Arc::clone(&package), Limits::STANDARD, alloc) {
            Ok(_) => panic!("crash_segv must fail with typed error"),
            Err(err) => err,
        };
        assert!(
            matches!(segv_err.error, CallError::Failed(_) | CallError::Sandbox(_)),
            "expected typed single-job error on SIGSEGV, got {:?}",
            segv_err.error
        );

        let ran_after_crash = rt
            .expand(&loaded_mem, &mem_mod.macros[0], &call, Edition::E2024, Arc::clone(&package), Limits::STANDARD, alloc)
            .unwrap_or_else(|e| panic!("pool must spawn a fresh confined worker after a worker crash: {e:?}"));
        let recovered_pid = extract_pid_from_expanded(&render_tokens(&ran_after_crash.produced.tokens));
        assert_ne!(recovered_pid, host_pid);
        assert_ne!(recovered_pid, mem_pid1, "recovered worker must be a fresh child process");

        // 5. Rule 3 & Rule 9: if the confined worker executable cannot be resolved, fail loudly
        //    at load time with `RuntimeError::Sandbox(SandboxError::WorkerExe { .. })` — NEVER
        //    fall back to unconfined in-process execution!
        let broken_rt = Runtime::new(heap)
            .unwrap_or_else(|e| panic!("create runtime: {e:?}"))
            .with_worker_exe(PathBuf::from("/nonexistent/blaze-worker-missing"));
        let load_err = match broken_rt.load(&mem_mod) {
            Ok(_) => panic!("missing confined worker exe must fail loudly at load time"),
            Err(err) => err,
        };
        assert!(
            matches!(load_err, RuntimeError::Sandbox(SandboxError::WorkerExe { .. })),
            "missing confined worker exe must return RuntimeError::Sandbox(WorkerExe), got {load_err:?}"
        );

        let _ = fs::remove_file(&escape_path);
        let _ = fs::remove_dir_all(&root);
    }
}
