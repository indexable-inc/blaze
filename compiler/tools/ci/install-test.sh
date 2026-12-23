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
        tar -C "$work" -czf "$dir/blaze-v$v-$t.tar.gz" "blaze-$v"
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
chmod +x "$work/bin/curl" "$work/bin/sleep" "$work/bin/tar"
export WWW="$www" LOG="$work/log" BREAKS="$work/breaks" CUT=70000 BLAZE_RELEASES=https://test
export HOME="$work/user" SHELL=/bin/zsh; unset ZDOTDIR BLAZE_HOME XDG_CONFIG_HOME BLAZE_VERSION BLAZE_MINIMAL || :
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
