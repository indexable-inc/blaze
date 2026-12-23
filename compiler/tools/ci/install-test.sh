#!/bin/sh
# Runs packages/site-web/install.sh against a pretend release, over a network that breaks. No real downloads.
#   sh compiler/tools/ci/install-test.sh [shell to run it with]
set -eu
shell=${1:-sh}
script=$PWD/packages/site-web/install.sh
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
www=$work/www; mkdir -p "$www/channels" "$work/bin" "$work/user"

# Give each archive enough bytes for three interrupted downloads.
for v in 1.0 2.0; do
    dir=$www/v$v; mkdir -p "$dir"; top=$work/blaze-$v; mkdir -p "$top"
    cat > "$top/blaze" <<P
#!/bin/sh
case "\$1" in --version) echo "blaze \${REPORT_VERSION:-$v}" ;; esac
P
    head -c 300000 /dev/urandom > "$top/blaze-host-tool"
    chmod +x "$top/blaze" "$top/blaze-host-tool"
    if [ "$v" = 1.0 ]; then
        mv "$top/blaze" "$top/blaze-$v"
        ln -s "blaze-$v" "$top/blaze"
        mkdir "$top/toolchain"
        echo input > "$top/toolchain/one"
    fi
    for t in aarch64-apple-darwin aarch64-unknown-linux-gnu x86_64-unknown-linux-gnu; do
        folder=blaze-v$v-$t
        mv "$top" "$work/$folder"
        tar -C "$work" -czf "$dir/$folder.tar.gz" "$folder"
        mv "$work/$folder" "$top"
    done
    (cd "$dir" && if command -v sha256sum >/dev/null; then sha256sum -- *; else shasum -a 256 -- *; fi) > "$work/sums"
    mv "$work/sums" "$dir/SHA256SUMS"
done
echo 1.0 > "$www/channels/stable"

# A curl that serves those files, honours -C, and breaks archives after $CUT bytes until $BREAKS runs out.
cat > "$work/bin/curl" <<'P'
#!/bin/sh
from=0
while [ $# -gt 0 ]; do case "$1" in -C) from=$2; shift 2 ;; https://*) file=$WWW/${1#https://test/}; shift ;; *) shift ;; esac; done
echo "$from ${file##*/}" >> "$LOG"
[ -f "$file" ] || { echo "curl: (22) 404" >&2; exit 22; }
left=$(cat "$BREAKS")
case "$file" in *.tar.*) if [ "$left" -gt 0 ]; then
    echo $((left - 1)) > "$BREAKS"; tail -c +$((from + 1)) "$file" | head -c "$CUT"; echo "curl: (28) stalled" >&2; exit 28
fi ;; esac
tail -c +$((from + 1)) "$file"
P
printf '#!/bin/sh\n' > "$work/bin/sleep"
export REAL_TAR="$(command -v tar)" TAR_LOG="$work/tar-log"
cat > "$work/bin/tar" <<'P'
#!/bin/sh
echo unpack >> "$TAR_LOG"
exec "$REAL_TAR" "$@"
P
export REAL_MV="$(command -v mv)"
cat > "$work/bin/mv" <<'P'
#!/bin/sh
for last do :; done
if [ "${FAIL_MOVE:-}" = "$last" ] && [ ! -e "$WWW/failed" ]; then
    touch "$WWW/failed"
    exit 1
fi
exec "$REAL_MV" "$@"
P
cat > "$work/bin/gh" <<'P'
#!/bin/sh
set -eu
[ "$GH_HOST" = github.com ] && [ "$GH_NO_UPDATE_NOTIFIER" = 1 ] || exit 1
[ "$1 $2" = 'attestation verify' ] || exit 1
manifest=$3
shift 3
policy='-R indexable-inc/blaze --signer-workflow indexable-inc/blaze/.github/workflows/release.yaml --source-ref refs/heads/main --deny-self-hosted-runners --hostname github.com'
if [ -n "${BLAZE_ARCHIVE:-}" ]; then
    [ "$*" = "$policy --bundle $BLAZE_BUNDLE --custom-trusted-root $BLAZE_TRUSTED_ROOT" ] || exit 1
    [ "$manifest" != "$BLAZE_SHA256SUMS" ] && cmp "$manifest" "$BLAZE_SHA256SUMS" || exit 1
else
    [ "$*" = "$policy" ] || exit 1
    cmp "$manifest" "$WWW/v$BLAZE_VERSION/SHA256SUMS" || exit 1
fi
echo verified >> "$VERIFY_LOG"
[ -z "${BAD_SIGNATURE:-}" ]
P
chmod +x "$work/bin/curl" "$work/bin/sleep" "$work/bin/tar" "$work/bin/mv" "$work/bin/gh"
unset BLAZE_VERIFY BLAZE_BUNDLE BLAZE_TRUSTED_ROOT BAD_SIGNATURE || :
export VERIFY_LOG=$work/verify
export WWW="$www" LOG="$work/log" BREAKS="$work/breaks" CUT=70000 BLAZE_RELEASES=https://test
export HOME="$work/user" SHELL=/bin/zsh; unset ZDOTDIR BLAZE_HOME XDG_CONFIG_HOME BLAZE_VERSION BLAZE_MINIMAL BLAZE_ARCHIVE BLAZE_SHA256SUMS FAIL_MOVE || :
PATH=$work/bin:$PATH; echo 0 > "$BREAKS"
blaze=$HOME/.blaze/bin/blaze
install() { "$shell" "$script" "$@" > "$work/out" 2>&1; }
check() { if ! eval "$2"; then echo "FAIL: $1"; cat "$work/out" "$LOG"; exit 1; fi; echo "ok: $1"; }
refused() { if install "$@"; then echo "FAIL: accepted $*"; exit 1; fi; }

install
check "a verified archive reaches tar" '[ -s "$TAR_LOG" ]'
check "installs the latest" '[ "$($blaze --version)" = "blaze 1.0" ] && [ -x ~/.blaze/bin/blaze-host-tool ]'
check "keeps data from earlier releases" '[ -f ~/.blaze/toolchain/one ]'
check "adds PATH once" 'install && [ "$(grep -c blaze/bin ~/.zshrc)" = 1 ]'
check "asks the network three times" ': > "$LOG"; install && [ "$(wc -l < "$LOG")" -eq 3 ]'
sh compiler/tools/ci/stamp-install.sh 1.0 "$www/v1.0/SHA256SUMS" > "$work/stamped.sh"; plain=$script; script=$work/stamped.sh
check "stamped, asks the network once" ': > "$LOG"; rm -rf ~/.blaze; install && [ "$(wc -l < "$LOG")" -eq 1 ] && [ "$($blaze --version)" = "blaze 1.0" ]'
check "stamped, still installs another version" 'install --version 2.0 && [ "$($blaze --version)" = "blaze 2.0" ]'
echo "00 blaze.tar.gz" > "$work/bad"
check "refuses to stamp bad checksums" '! sh compiler/tools/ci/stamp-install.sh 1.0 "$work/bad" > /dev/null 2>&1'
script=$plain; install
echo 3 > "$BREAKS"; : > "$LOG"; install --version 2.0
check "resumes where it stopped" '[ "$($blaze --version)" = "blaze 2.0" ] && grep -q "^210000 " "$LOG"'
check "keeps one version" '[ "$(ls ~/.blaze/bin | grep -c "^blaze-[0-9]")" = 1 ]'
asset=$(awk '$2 ~ /\.tar\.gz$/ {print $2; exit}' "$LOG")
archive=$www/v2.0/$asset
sums=$www/v2.0/SHA256SUMS
export BLAZE_VERIFY=1 BLAZE_VERSION=2.0
check "online verifies the original manifest even when stamped" 'sh compiler/tools/ci/stamp-install.sh 2.0 "$sums" > "$work/signed.sh" && "$shell" "$work/signed.sh" --minimal && [ -s "$VERIFY_LOG" ]'
export BAD_SIGNATURE=1
: > "$TAR_LOG"
refused
check "online signature failure stops before tar" '[ ! -s "$TAR_LOG" ] && grep -q attestation "$work/out"'
unset BAD_SIGNATURE BLAZE_VERIFY BLAZE_VERSION
export BLAZE_ARCHIVE="$archive" BLAZE_SHA256SUMS="$sums"
: > "$LOG"
refused
check "offline needs an explicit version" '[ ! -s "$LOG" ]'
export BLAZE_VERSION=2.0
refused
check "offline requires provenance" '[ ! -s "$LOG" ] && grep -q BLAZE_BUNDLE "$work/out"'
export BLAZE_BUNDLE="$work/bundle" BLAZE_TRUSTED_ROOT="$work/trusted root"
touch "$BLAZE_BUNDLE" "$BLAZE_TRUSTED_ROOT"
export BAD_SIGNATURE=1 BLAZE_VERIFY=0
: > "$VERIFY_LOG"
refused
check "offline always verifies before tar" '[ -s "$VERIFY_LOG" ] && [ ! -s "$LOG" ] && [ ! -s "$TAR_LOG" ] && grep -q attestation "$work/out"'
unset BAD_SIGNATURE BLAZE_VERIFY
check "offline uses local bytes without curl" 'install && [ ! -s "$LOG" ]'
unset BLAZE_SHA256SUMS
refused
check "offline does not substitute remote checksums" 'grep -q "BLAZE_SHA256SUMS" "$work/out"'
export BLAZE_SHA256SUMS=$work/manifest
cat "$sums" "$sums" > "$work/manifest"
refused
check "one checksum row per target" 'grep -q "duplicate checksum" "$work/out"'
awk '{print $0, "extra"}' "$sums" > "$work/manifest"
refused
check "checksum rows have two fields" 'grep -q "invalid" "$work/out"'
export BLAZE_SHA256SUMS=$sums BLAZE_ARCHIVE=$work/offline
refused
check "offline names the missing artifact" 'grep -q "missing offline archive" "$work/out"'
cp "$archive" "$work/offline"
printf x >> "$work/offline"
: > "$TAR_LOG"
refused
check "offline rehashes before unpacking" '[ ! -s "$TAR_LOG" ]'
other=$(awk -v asset="$asset" '$2 != asset {print $2; exit}' "$sums")
export BLAZE_ARCHIVE=$www/v2.0/$other BLAZE_SHA256SUMS=$work/manifest
awk -v other="$other" -v asset="$asset" '$2 == other {print $1, asset}' "$sums" > "$work/manifest"
refused
check "offline rejects a different root without networking" '[ ! -s "$LOG" ] && grep -q "archive root" "$work/out"'
script=$work/stamped.sh
export BLAZE_VERSION=1.0
awk '{print $1, $2}' "$www/v1.0/SHA256SUMS" | sed 's/^[^ ]*/0000000000000000000000000000000000000000000000000000000000000000/' > "$work/manifest"
refused
check "a local manifest cannot replace a stamped pin" '[ ! -s "$LOG" ] && grep -q "installer pin" "$work/out"'
script=$plain
unset BLAZE_VERSION BLAZE_ARCHIVE BLAZE_SHA256SUMS BLAZE_BUNDLE BLAZE_TRUSTED_ROOT
for file in blaze-host-tool blaze; do
    export FAIL_MOVE=$HOME/.blaze/bin/$file
    rm -f "$www/failed"
    refused --version 1.0
    check "rollback after replacing $file failed" '[ -f "$www/failed" ] && [ "$($blaze --version)" = "blaze 2.0" ] && cmp "$work/blaze-2.0/blaze-host-tool" ~/.blaze/bin/blaze-host-tool && [ ! -f ~/.blaze/bin/blaze-1.0 ]'
done
unset FAIL_MOVE
export ZDOTDIR=$work/blocked
touch "$ZDOTDIR"
refused --version 1.0
unset ZDOTDIR
check "a failed PATH update restores the launcher and helper" '[ "$($blaze --version)" = "blaze 2.0" ] && cmp "$work/blaze-2.0/blaze-host-tool" ~/.blaze/bin/blaze-host-tool && [ ! -f ~/.blaze/bin/blaze-1.0 ]'
export REPORT_VERSION=9.0
refused --version 1.0
unset REPORT_VERSION
check "a mismatched program leaves the previous version active" '[ "$($blaze --version)" = "blaze 2.0" ]'
refused --channel canary
check "says that there are no channels" 'grep -q "no channels any more" "$work/out"'
: > "$TAR_LOG"
echo 99 > "$BREAKS"; refused --version 1.0
check "an incomplete archive never reaches tar" '[ ! -s "$TAR_LOG" ]'
check "a dead network changes nothing" '[ "$($blaze --version)" = "blaze 2.0" ] && grep -q "download stopped" "$work/out"'
echo 0 > "$BREAKS"; for f in "$www"/v1.0/*.tar.*; do printf x >> "$f"; done; refused --version 1.0
check "a modified archive never reaches tar" '[ ! -s "$TAR_LOG" ]'
check "a wrong checksum changes nothing" '[ "$($blaze --version)" = "blaze 2.0" ] && grep -q checksum "$work/out"'
refused --version 9.9
check "names a missing release" 'grep -q "no blaze release 9.9" "$work/out"'
rm -rf ~/.blaze ~/.zshrc; install --version 2.0 --minimal
check "--minimal installs only programs" '[ -x $blaze ] && [ ! -e ~/.zshrc ]'
check "leaves no temporary files" '[ -z "$(ls -d ~/.blaze/.install.* 2>/dev/null)" ]'
