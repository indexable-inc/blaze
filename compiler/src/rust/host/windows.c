// zig cc -target x86_64-windows-gnu -municode windows.c -luserenv -ladvapi32 -lole32
// The caller owns immutable canonical local inputs and a fresh OUT_DIR.
// Never install a profile. A per-invocation SID has no persistent grants.
#undef _WIN32_WINNT
#define _WIN32_WINNT 0x0A00
#define WINVER 0x0A00
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <userenv.h>
#include <aclapi.h>
#include <sddl.h>
#include <objbase.h>
#include <stdio.h>
#include <wchar.h>

static int refused(const wchar_t *op, const wchar_t *path) {
    DWORD code = GetLastError();
    fwprintf(stderr, L"%ls(%ls) failed: %lu\n", op, path, code);
    return 0;
}

static int join(wchar_t *dest, const wchar_t *base, const wchar_t *name) {
    if (wcslen(base) + wcslen(name) + 2 > MAX_PATH) {
        SetLastError(ERROR_FILENAME_EXCED_RANGE);
        return refused(L"path", base);
    }
    wcscpy(dest, base);
    wcscat(dest, L"\\");
    wcscat(dest, name);
    return 1;
}

static int local_path(const wchar_t *path, int dir) {
    if (wcslen(path) < 4 || path[1] != ':' || path[2] != '\\') return 0;
    wchar_t drive[] = {path[0], ':', '\\', 0};
    if (GetDriveTypeW(drive) != DRIVE_FIXED) return 0;
    DWORD flags = GetFileAttributesW(path);
    return flags != INVALID_FILE_ATTRIBUTES && !(flags & FILE_ATTRIBUTE_REPARSE_POINT)
        && !!(flags & FILE_ATTRIBUTE_DIRECTORY) == dir;
}

// Copy bytes only. CopyFile can copy security attributes, including a DACL
// that would give the guest write access to the staged executable.
static int stage_file(const wchar_t *src, const wchar_t *dest) {
    HANDLE in = CreateFileW(src, GENERIC_READ, FILE_SHARE_READ, NULL, OPEN_EXISTING,
                            FILE_FLAG_OPEN_REPARSE_POINT, NULL);
    if (in == INVALID_HANDLE_VALUE) return refused(L"read", src);
    HANDLE out = CreateFileW(dest, GENERIC_WRITE, 0, NULL, CREATE_NEW, 0, NULL);
    int ok = 0;
    if (out != INVALID_HANDLE_VALUE) {
        BYTE chunk[65536];
        DWORD n, written;
        while (ReadFile(in, chunk, sizeof(chunk), &n, NULL)) {
            if (!n) { ok = 1; break; }
            if (!WriteFile(out, chunk, n, &written, NULL) || written != n) break;
        }
        CloseHandle(out);
    }
    CloseHandle(in);
    return ok || refused(L"stage", dest);
}

enum traversal { COPY, REMOVE, EMPTY };
static int walk(const wchar_t *dir, const wchar_t *dest, enum traversal mode) {
    wchar_t pattern[MAX_PATH];
    if (!join(pattern, dir, L"*")) return 0;
    WIN32_FIND_DATAW data;
    HANDLE scan = FindFirstFileW(pattern, &data);
    if (scan == INVALID_HANDLE_VALUE)
        return GetLastError() == ERROR_FILE_NOT_FOUND || refused(L"enumerate", dir);
    int ok = 1;
    do {
        const wchar_t *name = data.cFileName;
        if (!wcscmp(name, L".") || !wcscmp(name, L"..")) continue;
        wchar_t src[MAX_PATH], dst[MAX_PATH];
        if (mode == EMPTY || (data.dwFileAttributes & FILE_ATTRIBUTE_REPARSE_POINT)
            || !join(src, dir, name) || (mode == COPY && !join(dst, dest, name))) {
            ok = 0;
            break;
        }
        if (data.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) {
            if (mode == COPY) ok = CreateDirectoryW(dst, NULL) && walk(src, dst, COPY);
            else ok = walk(src, NULL, REMOVE) && RemoveDirectoryW(src);
        } else {
            ok = mode == COPY ? stage_file(src, dst) : DeleteFileW(src);
        }
        if (!ok) break;
    } while (FindNextFileW(scan, &data));
    if (ok && GetLastError() != ERROR_NO_MORE_FILES) ok = 0;
    FindClose(scan);
    return ok || refused(mode == EMPTY ? L"expected empty OUT_DIR" : L"walk", dir);
}

struct grant {
    HANDLE dir;
    PSECURITY_DESCRIPTOR old;
    SECURITY_INFORMATION info;
};

// Operate on the root handle, never recurse into guest-created entries.
static int grant(struct grant *g, const wchar_t *path, PSID sid, int write) {
    g->dir = CreateFileW(path, READ_CONTROL | WRITE_DAC | (write ? WRITE_OWNER : 0),
        FILE_SHARE_READ | FILE_SHARE_WRITE, NULL, OPEN_EXISTING,
        FILE_FLAG_BACKUP_SEMANTICS | FILE_FLAG_OPEN_REPARSE_POINT, NULL);
    if (g->dir == INVALID_HANDLE_VALUE) return refused(L"open grant", path);
    g->info = DACL_SECURITY_INFORMATION | (write ? LABEL_SECURITY_INFORMATION : 0);
    PACL prior = NULL;
    DWORD err = GetSecurityInfo(g->dir, SE_FILE_OBJECT, g->info,
                                NULL, NULL, &prior, NULL, &g->old);
    if (err != ERROR_SUCCESS || !prior) {
        SetLastError(err);
        return refused(L"read ACL", path);
    }
    EXPLICIT_ACCESSW rule = {0};
    rule.grfAccessPermissions = FILE_GENERIC_READ | FILE_GENERIC_EXECUTE;
    if (write) rule.grfAccessPermissions |= FILE_GENERIC_WRITE | FILE_DELETE_CHILD;
    rule.grfAccessMode = GRANT_ACCESS;
    rule.grfInheritance = SUB_CONTAINERS_AND_OBJECTS_INHERIT;
    BuildTrusteeWithSidW(&rule.Trustee, sid);
    PACL acl = NULL;
    err = SetEntriesInAclW(1, &rule, prior, &acl);
    if (err != ERROR_SUCCESS) {
        SetLastError(err);
        return refused(L"new ACL", path);
    }
    PSECURITY_DESCRIPTOR sd = NULL;
    int ok = ConvertStringSecurityDescriptorToSecurityDescriptorW(
        write ? L"S:(ML;OICI;NW;;;LW)" : L"D:", SDDL_REVISION_1, &sd, NULL);
    PACL label = NULL;
    BOOL present, defaulted;
    SECURITY_DESCRIPTOR next;
    ok = ok && InitializeSecurityDescriptor(&next, SECURITY_DESCRIPTOR_REVISION)
        && SetSecurityDescriptorDacl(&next, TRUE, acl, FALSE);
    if (ok && write) {
        ok = GetSecurityDescriptorSacl(sd, &present, &label, &defaulted) && present
            && SetSecurityDescriptorSacl(&next, TRUE, label, FALSE);
    }
    ok = ok && SetKernelObjectSecurity(g->dir, g->info, &next);
    if (!ok) refused(L"apply ACL", path);
    LocalFree(sd);
    LocalFree(acl);
    return ok;
}

static int release(struct grant *g) {
    if (!g->dir || g->dir == INVALID_HANDLE_VALUE) return 1;
    int ok = !g->old || SetKernelObjectSecurity(g->dir, g->info, g->old);
    if (!ok) refused(L"restore ACL", L"directory");
    LocalFree(g->old);
    CloseHandle(g->dir);
    return ok;
}

static int guest(int argc, wchar_t **argv) {
    HANDLE token;
    DWORD low = 0, size;
    BOOL jailed = FALSE;
    if (!OpenProcessToken(GetCurrentProcess(), TOKEN_QUERY, &token)) return 67;
    BOOL valid = GetTokenInformation(token, TokenIsLessPrivilegedAppContainer,
        &low, sizeof(low), &size) && low && IsProcessInJob(GetCurrentProcess(), NULL, &jailed)
        && jailed;
    CloseHandle(token);
    if (!valid || !SetDefaultDllDirectories(LOAD_LIBRARY_SEARCH_SYSTEM32)) return 67;
    wchar_t root[MAX_PATH], image[MAX_PATH], source[MAX_PATH];
    DWORD n = GetModuleFileNameW(NULL, root, MAX_PATH);
    if (!n || n >= MAX_PATH || !wcsrchr(root, '\\')) return 66;
    *wcsrchr(root, '\\') = 0;
    if (!join(image, root, L"guest.dll") || !join(source, root, L"source")
        || !SetCurrentDirectoryW(source)) return 66;
    for (int i = 4; i < argc; i++) {
        wchar_t *eq = wcschr(argv[i], '=');
        if (!eq || eq == argv[i]) return 68;
        *eq = 0;
        if (!SetEnvironmentVariableW(argv[i], eq + 1)) return 68;
    }
    if (!SetEnvironmentVariableW(L"OUT_DIR", argv[3])
        || !SetEnvironmentVariableW(L"CARGO_MANIFEST_DIR", source)) return 68;
    HMODULE module = LoadLibraryExW(image, NULL, LOAD_LIBRARY_SEARCH_SYSTEM32);
    if (!module) {
        refused(L"LoadLibraryEx", image);
        return 69;
    }
    int (__cdecl *entry)(void) = (int (__cdecl *)(void))GetProcAddress(module, "blaze_entry");
    if (!entry) return 70;
    return entry();
}

static int launch(PSID sid, wchar_t *exe, wchar_t *root) {
    int code = 71;
    HANDLE job = CreateJobObjectW(NULL, NULL);
    if (!job) return 71;
    JOBOBJECT_EXTENDED_LIMIT_INFORMATION limits = {0};
    limits.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_ACTIVE_PROCESS
        | JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE | JOB_OBJECT_LIMIT_PROCESS_MEMORY;
    limits.BasicLimitInformation.ActiveProcessLimit = 1;
    limits.ProcessMemoryLimit = 256u << 20;
    STARTUPINFOEXW si = {0};
    si.StartupInfo.cb = sizeof(si);
    si.StartupInfo.dwFlags = STARTF_USESTDHANDLES;
    SECURITY_ATTRIBUTES inherit = {sizeof(inherit), NULL, TRUE};
    HANDLE fds[3] = {CreateFileW(L"NUL", GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE,
        &inherit, OPEN_EXISTING, 0, NULL), NULL, NULL};
    SIZE_T bytes = 0;
    BOOL initialized = FALSE;
    wchar_t *cmd = NULL;
    if (fds[0] == INVALID_HANDLE_VALUE || !SetInformationJobObject(job,
        JobObjectExtendedLimitInformation, &limits, sizeof(limits))) goto done;
    for (int i = 1; i <= 2; i++) {
        HANDLE pipe = GetStdHandle(i == 1 ? STD_OUTPUT_HANDLE : STD_ERROR_HANDLE);
        if (GetFileType(pipe) != FILE_TYPE_PIPE || !DuplicateHandle(GetCurrentProcess(),
            pipe, GetCurrentProcess(), &fds[i], 0, TRUE, DUPLICATE_SAME_ACCESS)) goto done;
    }
    si.StartupInfo.hStdInput = fds[0];
    si.StartupInfo.hStdOutput = fds[1];
    si.StartupInfo.hStdError = fds[2];
    InitializeProcThreadAttributeList(NULL, 4, 0, &bytes);
    if (!bytes || !(si.lpAttributeList = LocalAlloc(LPTR, bytes))) goto done;
    initialized = InitializeProcThreadAttributeList(si.lpAttributeList, 4, 0, &bytes);
    SECURITY_CAPABILITIES caps = {0};
    caps.AppContainerSid = sid;
    DWORD policy = PROCESS_CREATION_ALL_APPLICATION_PACKAGES_OPT_OUT;
#define ATTR(key, value) UpdateProcThreadAttribute(si.lpAttributeList, 0, \
        PROC_THREAD_ATTRIBUTE_##key, &(value), sizeof(value), NULL, NULL)
    if (!initialized || !ATTR(SECURITY_CAPABILITIES, caps) || !ATTR(JOB_LIST, job)
        || !ATTR(ALL_APPLICATION_PACKAGES_POLICY, policy) || !ATTR(HANDLE_LIST, fds)) goto done;
#undef ATTR
    PROCESS_INFORMATION proc = {0};
    wchar_t clean[] = L"\0";
    cmd = _wcsdup(GetCommandLineW());
    if (!cmd || !CreateProcessW(exe, cmd, NULL, NULL, TRUE,
        EXTENDED_STARTUPINFO_PRESENT | CREATE_UNICODE_ENVIRONMENT | CREATE_NO_WINDOW,
        clean, root, &si.StartupInfo, &proc)) goto done;
    CloseHandle(proc.hThread);
    DWORD wait = WaitForSingleObject(proc.hProcess, 5000), result;
    if (wait == WAIT_TIMEOUT) code = 73;
    if (wait == WAIT_OBJECT_0 && GetExitCodeProcess(proc.hProcess, &result))
        code = !result ? 0 : result == 0xC0000017 ? 74 : 72;
    if (wait != WAIT_OBJECT_0) {
        if (!TerminateJobObject(job, 73) || WaitForSingleObject(proc.hProcess, 5000) != WAIT_OBJECT_0)
            code = 71;
    }
    CloseHandle(proc.hProcess);
done:
    if (code == 71) refused(L"start or monitor LPAC job", exe);
    free(cmd);
    if (initialized) DeleteProcThreadAttributeList(si.lpAttributeList);
    LocalFree(si.lpAttributeList);
    CloseHandle(job);
    for (int i = 0; i < 3; i++) if (fds[i] && fds[i] != INVALID_HANDLE_VALUE) CloseHandle(fds[i]);
    return code;
}

int wmain(int argc, wchar_t **argv) {
    if (argc < 4) return 64;
    HANDLE token;
    DWORD container, size;
    if (!OpenProcessToken(GetCurrentProcess(), TOKEN_QUERY, &token)) return 67;
    BOOL queried = GetTokenInformation(token, TokenIsAppContainer, &container, sizeof(container), &size);
    CloseHandle(token);
    if (!queried) return 67;
    if (container) return guest(argc, argv);
    for (int i = 1; i <= 3; i++) {
        if (!local_path(argv[i], i != 1)) {
            refused(L"expected local canonical path", argv[i]);
            return 64;
        }
    }
    if (!walk(argv[3], NULL, EMPTY)) return 64;
    GUID guid;
    wchar_t name[64] = L"blaze.", root[MAX_PATH], self[MAX_PATH], exe[MAX_PATH],
        image[MAX_PATH], source[MAX_PATH];
    if (FAILED(CoCreateGuid(&guid)) || !StringFromGUID2(&guid, name + 6, 58)) return 71;
    for (wchar_t *c = name; *c; c++) if (*c == '{' || *c == '}') *c = 'a';
    DWORD n = GetModuleFileNameW(NULL, self, MAX_PATH);
    if (!n || n >= MAX_PATH || wcslen(argv[3]) + 1 + wcslen(name) >= MAX_PATH) return 71;
    wcscpy(root, argv[3]);
    wcscat(root, L".");
    wcscat(root, name);
    PSID sid = NULL;
    if (FAILED(DeriveAppContainerSidFromAppContainerName(name, &sid))) return 71;
    struct grant stage = {0}, output = {0};
    int code = 71;
    if (CreateDirectoryW(root, NULL)) {
        if (grant(&stage, root, sid, 0) && join(exe, root, L"worker.exe")
            && join(source, root, L"source") && join(image, root, L"guest.dll")
            && stage_file(self, exe) && stage_file(argv[1], image)
            && CreateDirectoryW(source, NULL) && walk(argv[2], source, COPY)
            && grant(&output, argv[3], sid, 1))
            code = launch(sid, exe, root);
        if (!release(&output)) code = 71;
        if (!release(&stage)) code = 71;
        if (!walk(root, NULL, REMOVE) || !RemoveDirectoryW(root)) code = 71;
    } else refused(L"create stage", root);
    FreeSid(sid);
    return code;
}
