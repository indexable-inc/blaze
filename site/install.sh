#!/bin/sh
# Installs blaze, so that `blaze build`, `blaze test` and `blaze run` work, on a machine with or
# without Rust:
#
#   curl -fsSL https://ix.dev/blaze | sh
#   curl -fsSL https://ix.dev/blaze | sh -s -- --channel canary
#   curl -fsSL https://ix.dev/blaze | sh -s -- --version 0.2
#
# It downloads the release built for this machine (macOS on Apple silicon, Linux on x86-64 or
# ARM64) from https://blaze-releases.ix.dev (docs/release.md, "Where the bytes are"), verifies its
# OpenSSH signature (when available, or strictly with --verify-sig / BLAZE_VERIFY_SIG=1) and
# SHA-256 checksum against the published SHA256SUMS, puts `blaze`, its sibling binaries, and its
# self-contained pinned standard library shelf into ${BLAZE_HOME:-~/.blaze} (zero rustup needed).
# It never asks anything. Running it again installs the newest release of the channel over the one there.
#
#   --channel C        stable (the default: releases that passed the heavy tests) or canary (the
#                      newest release, a prerelease until it is promoted); or BLAZE_CHANNEL=C.
#                      docs/release.md says what each is.
#   --version V        install release V (or BLAZE_VERSION=V), whatever the channel
#   --verify-sig       require OpenSSH signature verification of SHA256SUMS (BLAZE_VERIFY_SIG=1)
#   --no-toolchain     skip initial toolchain check (BLAZE_NO_TOOLCHAIN=1)
#   --no-completions   do not install shell completions (BLAZE_NO_COMPLETIONS=1)
#   --no-man           do not install manual pages (BLAZE_NO_MAN=1)
#   --verbose          say each step
#   --yes, -y          accepted; nothing is asked anyway
#
# BLAZE_RELEASES=https://... installs from another place laid out as blaze's (what blaze reads
# too: <it>/v<version>/<asset>, <it>/channels/<channel>).
# BLAZE_ARCHIVE=file installs that archive, a build of blaze laid out as a release's, instead of
# downloading one.

set -eu

say() { printf '%s\n' "$*"; }
step() { if [ -n "${VERBOSE:-}" ]; then printf '  %s\n' "$*"; fi; }
# What went wrong in plain words, then the details for whoever wants them.
fail() {
    printf 'error: %s\n' "$1" >&2
    if [ $# -gt 1 ] && [ -n "$2" ]; then printf '%s\n' "$2" | sed 's/^/  /' >&2; fi
    exit 1
}

REPO=indexable-inc/blaze
RELEASES="${BLAZE_RELEASES:-https://blaze-releases.ix.dev}"
RELEASES="${RELEASES%/}"
case "$RELEASES" in
    https://*) ;;
    *) fail "BLAZE_RELEASES is $RELEASES, which is not an https:// address." "A release and its checksums come from there together, so they are fetched over HTTPS only." ;;
esac
# Official Ed25519 release signing public key (keys/release-signing.pub; SHA256:w0E8nZs7CBtr1AJ7uCyKIsWOsKTNQrfG3ar61sNWncU).
RELEASE_SIGNING_PUBKEY="${BLAZE_RELEASE_SIGNING_PUBKEY:-ssh-ed25519 AAAAC3NzaC1lZDI1NTE5AAAAIMJpoalwWeJ1VzOol1EQh6vDYgcnn9fTxWWfNDzOrSJk blaze-release@ix.dev}"
RELEASE_SIGNING_IDENTITY="${BLAZE_RELEASE_SIGNING_IDENTITY:-blaze-release@ix.dev}"
RELEASE_SIGNING_NAMESPACE="blaze-release"
VERIFY_SIG="${BLAZE_VERIFY_SIG:-}"
VERSION="${BLAZE_VERSION:-}"
CHANNEL="${BLAZE_CHANNEL:-}"
NO_TOOLCHAIN="${BLAZE_NO_TOOLCHAIN:-}"
NO_COMPLETIONS="${BLAZE_NO_COMPLETIONS:-}"
NO_MAN="${BLAZE_NO_MAN:-}"
ARCHIVE="${BLAZE_ARCHIVE:-}"
VERBOSE=""

while [ $# -gt 0 ]; do
    case "$1" in
        --version)
            [ $# -gt 1 ] || fail "--version needs a version, such as --version 0.2"
            VERSION="$2"
            shift 2
            ;;
        --version=*) VERSION="${1#--version=}"; shift ;;
        --channel)
            [ $# -gt 1 ] || fail "--channel needs a channel: stable or canary"
            CHANNEL="$2"
            shift 2
            ;;
        --channel=*) CHANNEL="${1#--channel=}"; shift ;;
        --verify-sig) VERIFY_SIG=1; shift ;;
        --no-toolchain) NO_TOOLCHAIN=1; shift ;;
        --no-completions) NO_COMPLETIONS=1; shift ;;
        --no-man) NO_MAN=1; shift ;;
        --verbose | -v) VERBOSE=1; shift ;;
        --yes | -y) shift ;;
        --help | -h)
            sed -n '2,/^$/s/^# \{0,1\}//p' "$0" 2>/dev/null || say "See https://ix.dev/blaze"
            exit 0
            ;;
        *) fail "this installer has no option $1" "It takes --channel C, --version V, --verify-sig, --no-toolchain, --no-completions, --no-man, --verbose and --yes." ;;
    esac
done

# A workspace pins blaze with a version or a channel's name, and so does --version.
case "$VERSION" in stable | canary) CHANNEL="$VERSION"; VERSION="" ;; esac
case "$CHANNEL" in
    "" | stable) CHANNEL=stable ;;
    canary) ;;
    *) fail "blaze has no channel $CHANNEL." "The channels are stable (the default) and canary." ;;
esac

# ---------------------------------------------------------------------------------------------
# Which build this machine takes

os=$(uname -s)
arch=$(uname -m)
case "$os" in
    Darwin)
        # A shell under Rosetta says x86_64 on an Apple silicon Mac.
        if [ "$arch" = x86_64 ] && [ "$(sysctl -n sysctl.proc_translated 2>/dev/null || true)" = 1 ]; then
            arch=arm64
        fi
        case "$arch" in
            arm64 | aarch64) target=aarch64-apple-darwin; machine="macOS on Apple silicon" ;;
            *) fail "blaze has no build for Intel Macs yet." "It runs on macOS with Apple silicon and on Linux (x86-64, ARM64)." ;;
        esac
        ;;
    Linux)
        case "$arch" in
            x86_64 | amd64) target=x86_64-unknown-linux-gnu; machine="Linux on x86-64" ;;
            aarch64 | arm64) target=aarch64-unknown-linux-gnu; machine="Linux on ARM64" ;;
            *) fail "blaze has no build for Linux on $arch yet." "It runs on Linux on x86-64 and ARM64, and on macOS with Apple silicon." ;;
        esac
        if ldd --version 2>&1 | grep -qi musl; then
            fail "blaze's Linux builds need glibc, and this system uses musl (Alpine?)." \
                "A glibc-based distribution (Debian, Ubuntu, Fedora, ...) or a container of one works."
        fi
        # The newest glibc blaze's Linux builds ask for.
        glibc_floor=34
        glibc=$(getconf GNU_LIBC_VERSION 2>/dev/null | sed -n 's/^glibc //p')
        glibc_major=${glibc%%.*}
        glibc_minor=${glibc#*.}
        glibc_minor=${glibc_minor%%.*}
        case "$glibc_major.$glibc_minor" in
            *[!0-9.]* | .* | *.) ;;
            *)
                if [ "$glibc_major" -lt 2 ] || { [ "$glibc_major" -eq 2 ] && [ "$glibc_minor" -lt "$glibc_floor" ]; }; then
                    fail "blaze's Linux builds need glibc 2.$glibc_floor or newer, and this system has glibc $glibc." \
                        "RHEL 9, Debian 12, Ubuntu 22.04 and newer have it, as does a container of one."
                fi
                ;;
        esac
        ;;
    MINGW* | MSYS* | CYGWIN* | Windows_NT)
        fail "use PowerShell to install blaze on Windows:" \
            "irm https://ix.dev/blaze/install.ps1 | iex
(Windows x86-64 and ARM64 tracking: https://github.com/$REPO/issues/1389 or https://discord.gg/KWnzdyJpZ3)"
        ;;
    *) fail "blaze has no build for $os yet." "It runs on macOS (Apple silicon), Linux (x86-64, ARM64), and Windows (x86-64, ARM64 via install.ps1)." ;;
esac

# ---------------------------------------------------------------------------------------------
# Downloading

if command -v curl >/dev/null 2>&1; then
    fetch() { curl --proto '=https' --tlsv1.2 -fsSL --retry 3 -o "$2" "$1"; }
elif command -v wget >/dev/null 2>&1; then
    fetch() { wget -q -O "$2" "$1"; }
else
    fail "downloading blaze needs curl or wget, and neither is installed."
fi

if command -v sha256sum >/dev/null 2>&1; then
    sha256() { sha256sum "$1" | cut -d ' ' -f 1; }
elif command -v shasum >/dev/null 2>&1; then
    sha256() { shasum -a 256 "$1" | cut -d ' ' -f 1; }
elif command -v openssl >/dev/null 2>&1; then
    sha256() { openssl dgst -sha256 -r "$1" | cut -d ' ' -f 1; }
else
    fail "checking the download needs sha256sum, shasum or openssl, and none is installed."
fi

tmp=$(mktemp -d 2>/dev/null || mktemp -d -t blaze)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 130' INT TERM

if [ -n "$ARCHIVE" ]; then
    [ -f "$ARCHIVE" ] || fail "there is no file $ARCHIVE to install blaze from." "BLAZE_ARCHIVE names a release's archive, such as blaze-v0.2-$target.tar.xz."
    asset=$(basename "$ARCHIVE")
    tag=""
    say "Installing blaze from $asset for $machine..."
    cp "$ARCHIVE" "$tmp/$asset"
else
    releases="$RELEASES"

    # The release: the one asked for, else the one the channel's pointer names
    # (<releases>/channels/<channel>: its version and a newline, which release.yaml, promote.yaml
    # and yank.yaml keep at the channel's newest release that is not yanked).
    if [ -n "$VERSION" ]; then
        tag="v${VERSION#v}"
    else
        fetch "$releases/channels/$CHANNEL" "$tmp/channel" 2>"$tmp/error" ||
            fail "which release is blaze's $CHANNEL could not be read; is the network up?" \
                "$(cat "$tmp/error")
$releases/channels/$CHANNEL"
        named=$(tr -d ' \r\n' < "$tmp/channel")
        case "$named" in
            *[!0-9.]* | .* | *. | *..* | *.*.*.*) fail "blaze's $CHANNEL channel names $named, which is not a version." "$releases/channels/$CHANNEL" ;;
            [0-9]*.[0-9]*) tag="v$named" ;;
            *) fail "blaze's $CHANNEL channel names $named, which is not a version." "$releases/channels/$CHANNEL" ;;
        esac
    fi
    step "release $tag from $releases ($CHANNEL)"

    if ! fetch "$releases/$tag/SHA256SUMS" "$tmp/SHA256SUMS" 2>"$tmp/error"; then
        if [ -n "$VERSION" ]; then
            fail "there is no blaze release $VERSION." "Releases: https://github.com/$REPO/releases"
        fi
        fail "the list of blaze's releases could not be read; is the network up?" \
            "$(cat "$tmp/error")
$releases/$tag/SHA256SUMS"
    fi

    # Verify OpenSSH SSHSIG signature of SHA256SUMS when available (strict when BLAZE_VERIFY_SIG=1 / --verify-sig).
    if fetch "$releases/$tag/SHA256SUMS.sig" "$tmp/SHA256SUMS.sig" 2>"$tmp/sig_error"; then
        if command -v ssh-keygen >/dev/null 2>&1; then
            printf '%s %s\n' "$RELEASE_SIGNING_IDENTITY" "$RELEASE_SIGNING_PUBKEY" > "$tmp/allowed_signers"
            if ! ssh-keygen -Y verify -f "$tmp/allowed_signers" -I "$RELEASE_SIGNING_IDENTITY" -n "$RELEASE_SIGNING_NAMESPACE" -s "$tmp/SHA256SUMS.sig" < "$tmp/SHA256SUMS" >"$tmp/sig_out" 2>&1; then
                fail "OpenSSH signature verification of SHA256SUMS failed for $tag; refusing to install." \
                    "$(cat "$tmp/sig_out")
Expected signer: $RELEASE_SIGNING_IDENTITY ($RELEASE_SIGNING_NAMESPACE)"
            fi
            step "verified OpenSSH signature on SHA256SUMS ($RELEASE_SIGNING_IDENTITY)"
        elif [ -n "$VERIFY_SIG" ] && [ "$VERIFY_SIG" != "0" ]; then
            fail "BLAZE_VERIFY_SIG=1 requires ssh-keygen on PATH to verify SHA256SUMS.sig, and ssh-keygen was not found." \
                "Install OpenSSH client tools or unset BLAZE_VERIFY_SIG."
        else
            step "ssh-keygen not found; skipping OpenSSH signature verification (set BLAZE_VERIFY_SIG=1 to require it)"
        fi
    elif [ -n "$VERIFY_SIG" ] && [ "$VERIFY_SIG" != "0" ]; then
        fail "BLAZE_VERIFY_SIG=1 was requested, but $releases/$tag/SHA256SUMS.sig could not be downloaded." \
            "$(cat "$tmp/sig_error")"
    else
        step "no SHA256SUMS.sig published for $tag; verifying download with SHA256SUMS"
    fi

    # Releases ship .tar.xz (multi-threaded xz, ~3x smaller than gzip); fall back to .tar.gz only
    # for historical releases that did not publish .tar.xz.
    xz_asset="blaze-$tag-$target.tar.xz"
    gz_asset="blaze-$tag-$target.tar.gz"
    has_xz=0
    has_gz=0
    if awk -v n="$xz_asset" '$2 == n || $2 == "*" n { found = 1 } END { exit !found }' "$tmp/SHA256SUMS"; then has_xz=1; fi
    if awk -v n="$gz_asset" '$2 == n || $2 == "*" n { found = 1 } END { exit !found }' "$tmp/SHA256SUMS"; then has_gz=1; fi
    if [ "$has_xz" -eq 1 ]; then
        if command -v xz >/dev/null 2>&1 || tar --version 2>/dev/null | grep -q bsdtar; then
            asset="$xz_asset"
        elif [ "$has_gz" -eq 1 ]; then
            step "no xz here: downloading the larger .tar.gz"
            asset="$gz_asset"
        else
            fail "unpacking $xz_asset needs xz (or bsdtar), and neither is installed." \
                "Install xz-utils (Debian/Ubuntu) or xz (Fedora/Alpine) and run this again."
        fi
    elif [ "$has_gz" -eq 1 ]; then
        asset="$gz_asset"
    else
        fail "blaze release $tag has no build for $machine." "Its files: https://github.com/$REPO/releases/tag/$tag"
    fi
    want=$(awk -v n="$asset" '$2 == n || $2 == "*" n { print $1; exit }' "$tmp/SHA256SUMS")

    shown="blaze ${tag#v}"
    if [ -z "$VERSION" ] && [ "$CHANNEL" = canary ]; then shown="$shown (canary)"; fi
    say "Installing $shown for $machine..."
    step "downloading $asset"
    fetch "$releases/$tag/$asset" "$tmp/$asset" 2>"$tmp/error" ||
        fail "the download of blaze stopped before it finished; running this again retries it." \
            "$(cat "$tmp/error")
$releases/$tag/$asset"
    got=$(sha256 "$tmp/$asset")
    [ "$got" = "$want" ] ||
        fail "the download is not the file the release published, so it was not installed. Running this again downloads it again." \
            "$asset: sha256 $got, the release's SHA256SUMS says $want"
fi

mkdir "$tmp/unpacked"
# -o: as root, tar gives files the archive's owner, which a container's user namespace may not have.
# tar tells .tar.xz from .tar.gz itself.
tar -xof "$tmp/$asset" -C "$tmp/unpacked" 2>"$tmp/error" ||
    fail "the downloaded archive could not be unpacked." "$(cat "$tmp/error")"
# The archive's one folder, whatever the file is named.
set -- "$tmp/unpacked"/*/
if [ $# -ne 1 ] || [ ! -d "$1" ]; then
    fail "$asset is not a blaze release's archive: it does not hold one folder of programs." \
        "Download blaze-<version>-$target.tar.xz from https://github.com/$REPO/releases and name it in BLAZE_ARCHIVE."
fi
unpacked="${1%/}"
[ -x "$unpacked/blaze" ] ||
    fail "$asset is not a blaze release's archive: it has no blaze in $(basename "$unpacked")." \
        "Download blaze-<version>-$target.tar.xz from https://github.com/$REPO/releases and name it in BLAZE_ARCHIVE."

# ---------------------------------------------------------------------------------------------
# Installing

blaze_home="${BLAZE_HOME:-$HOME/.blaze}"
bin="$blaze_home/bin"
mkdir -p "$bin" 2>"$tmp/error" || fail "blaze's folder could not be made." "$(cat "$tmp/error")"

# Each program is copied beside its place and renamed into it, so that a daemon running the
# one before goes on running it, and is replaced by the next command.
# `blaze` itself is installed under a versioned filename (`blaze-<version>`) with an atomic
# `blaze -> blaze-<version>` symlink so macOS Activity Monitor, `top`, `ps`, and crash reports
# show the exact version in the process name while sibling binaries stay beside it in `$bin`.
put() {
    cp "$1" "$bin/.$2.blaze-new"
    chmod 755 "$bin/.$2.blaze-new"
    mv -f "$bin/.$2.blaze-new" "$bin/$2"
}
blaze_ver=""
if [ -n "$tag" ]; then
    blaze_ver="${tag#v}"
elif [ -x "$unpacked/blaze" ]; then
    blaze_ver=$("$unpacked/blaze" --version 2>/dev/null | awk '{print $2; exit}' || true)
fi
case "$blaze_ver" in
    [0-9]*)
        step "installing blaze-$blaze_ver (linked from blaze)"
        put "$unpacked/blaze" "blaze-$blaze_ver"
        rm -f "$bin/.blaze.blaze-new"
        ln -s "blaze-$blaze_ver" "$bin/.blaze.blaze-new"
        mv -f "$bin/.blaze.blaze-new" "$bin/blaze"
        for stale in "$bin"/blaze-[0-9]*; do
            if [ -f "$stale" ] && [ "$(basename "$stale")" != "blaze-$blaze_ver" ]; then
                rm -f "$stale"
            fi
        done
        ;;
    *)
        step "installing blaze"
        put "$unpacked/blaze" "blaze"
        ;;
esac
for program in "$unpacked"/*; do
    base=$(basename "$program")
    case "$base" in
        blaze | blaze-[0-9]*) continue ;;
    esac
    if [ -f "$program" ] && [ -x "$program" ]; then
        step "installing $base"
        put "$program" "$base"
    fi
done
# The explorer core the daemon serves the page, read from beside its binary (a release before
# 2026-11 has none, and its daemon reads none).
if [ -f "$unpacked/explore-core.wasm" ]; then
    step "installing explore-core.wasm"
    cp "$unpacked/explore-core.wasm" "$bin/.explore-core.wasm.blaze-new"
    chmod 644 "$bin/.explore-core.wasm.blaze-new"
    mv -f "$bin/.explore-core.wasm.blaze-new" "$bin/explore-core.wasm"
fi

# blaze's updates (docs/install.md, "Updates"): the blaze installed last runs, so a default an
# earlier `blaze update` installed goes; and a canary install has `blaze update` follow canary,
# unless its settings name a channel already.

# The pinned toolchain shelf (content-addressed BLAKE3 manifest + std/bstd source packs),
# bundled in release archives so `blaze warm-toolchain` and builds work on a bare HOME.
if [ -d "$unpacked/toolchain" ]; then
    shelf="$blaze_home/toolchain"
    mkdir -p "$shelf" 2>"$tmp/error" || fail "blaze's toolchain shelf could not be made." "$(cat "$tmp/error")"
    shelf_new=0
    shelf_kept=0
    for entry in "$unpacked/toolchain"/*; do
        [ -f "$entry" ] || continue
        name=$(basename "$entry")
        if [ -f "$shelf/$name" ]; then
            shelf_kept=$((shelf_kept + 1))
            continue
        fi
        cp "$entry" "$shelf/.$name.blaze-new"
        chmod 644 "$shelf/.$name.blaze-new"
        mv -f "$shelf/.$name.blaze-new" "$shelf/$name"
        shelf_new=$((shelf_new + 1))
    done
    step "installed toolchain shelf in $shelf ($shelf_new new, $shelf_kept already there)"
fi

rm -f "$blaze_home/default"
# config.toml read as TOML enough for this: a table header (comments after it allowed), and the key
# `channel` in the table [update] (or `update.channel` before any table); a commented line is no key.
# (Bracket expressions, not \[ and \]: awk -v takes the escapes out of what it is given.)
update_header='^[ 	]*[[][ 	]*update[ 	]*[]][ 	]*(#.*)?$'
names_channel() {
    awk -v h="$update_header" '
        /^[ \t]*\[/ { here = ($0 ~ h); top = 0; next }
        BEGIN { top = 1 }
        here && /^[ \t]*channel[ \t]*=/ { found = 1 }
        top && /^[ \t]*update[ \t]*\.[ \t]*channel[ \t]*=/ { found = 1 }
        END { exit !found }' "$1"
}
if [ "$CHANNEL" = canary ] && [ -z "$VERSION" ] && ! { [ -f "$blaze_home/config.toml" ] && names_channel "$blaze_home/config.toml"; }; then
    mkdir -p "$blaze_home"
    if [ -f "$blaze_home/config.toml" ] && awk -v h="$update_header" '$0 ~ h { found = 1 } END { exit !found }' "$blaze_home/config.toml"; then
        awk -v h="$update_header" '{ print } !done && $0 ~ h { print "channel = \"canary\""; done = 1 }' "$blaze_home/config.toml" > "$blaze_home/.config.toml.new" &&
            mv -f "$blaze_home/.config.toml.new" "$blaze_home/config.toml"
    else
        printf '\n[update]\nchannel = "canary"\n' >> "$blaze_home/config.toml"
    fi
    step "\`blaze update\` follows canary: [update] channel in $blaze_home/config.toml"
fi

# ---------------------------------------------------------------------------------------------
# Pinned toolchain check

# Blaze ships its own bundled standard library shelf in the release archive (no rustup required).
if [ -n "$NO_TOOLCHAIN" ]; then
    step "skipping initial toolchain check (--no-toolchain)"
elif "$bin/blaze" toolchain >"$tmp/toolchain"; then
    step "$(cat "$tmp/toolchain")"
else
    fail "blaze is installed, but its bundled toolchain check failed; re-run 'blaze toolchain' for details."
fi

if [ -z "$NO_MAN" ]; then
    if "$bin/blaze" man --install >/dev/null 2>&1; then
        step "installed man pages in ${XDG_DATA_HOME:-$HOME/.local/share}/man/man1"
    fi
fi
if [ -z "$NO_COMPLETIONS" ]; then
    if "$bin/blaze" completions --install >/dev/null 2>&1; then
        step "installed shell completions (fish, nushell, bash, zsh)"
    fi
fi

# Rust links a program with the system's C compiler, which blaze does not bring.
linker_note=""
if [ "$os" = Darwin ]; then
    xcode-select -p >/dev/null 2>&1 ||
        linker_note="blaze links programs with Apple's command line tools, which are not installed. Install them with:

    xcode-select --install"
elif ! command -v cc >/dev/null 2>&1; then
    linker_note="blaze links programs with the system's C compiler (cc), and none is installed. Install one:

    sudo apt install gcc libc6-dev     (Debian, Ubuntu)
    sudo dnf install gcc               (Fedora)"
fi

# ---------------------------------------------------------------------------------------------
# What to do next

run="blaze run"
case ":${PATH}:" in
    *":$bin:"*) path_note="" ;;
    *)
        # Under $HOME show $HOME/... for POSIX/fish and `$env.HOME | path join` for nushell.
        case "$bin" in
            "$HOME"/*)
                rel_bin="${bin#"$HOME"/}"
                shown_bin="\$HOME/$rel_bin"
                fish_bin="\$HOME/$rel_bin"
                nu_bin="(\$env.HOME | path join '$rel_bin')"
                ;;
            *)
                shown_bin="$bin"
                fish_bin="$bin"
                nu_bin="'$bin'"
                ;;
        esac
        path_note="Your shell finds blaze once your PATH has $shown_bin, which it does not yet. Add it to your shell:

    zsh / bash (~/.zshrc, ~/.bashrc):
        export PATH=\"$shown_bin:\$PATH\"

    fish (~/.config/fish/config.fish):
        fish_add_path $fish_bin

    nushell (~/.config/nushell/env.nu):
        \$env.PATH = (\$env.PATH | prepend $nu_bin)"
        ;;
esac

say ""
case "$tag" in
    "") say "blaze is installed." ;;
    *) say "$shown is installed." ;;
esac
if [ -n "$linker_note" ]; then say ""; say "$linker_note"; fi
if [ -n "$path_note" ]; then say ""; say "$path_note"; fi
say ""
say "In a Rust project, run:"
say ""
say "    $run"
say ""
say "Tip: enable smart <Tab> completions: blaze completions --install  (zsh, bash, fish, nushell)"
