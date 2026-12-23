{
  lib,
  stdenv,
  stdenvNoCC,
  fetchurl,
  runtimeShell,
  autoPatchelfHook,
}:
let
  inherit (import ./release.nix) version targets;
  inherit (stdenv.hostPlatform) system isLinux;
  target = targets.${system} or (throw "Blaze has no release for ${system}");
in
stdenvNoCC.mkDerivation {
  pname = "blaze";
  inherit version;

  src = fetchurl {
    url = "https://blaze-releases.ix.dev/v${version}/blaze-v${version}-${target.triple}.tar.gz";
    inherit (target) sha256;
  };

  nativeBuildInputs = lib.optional isLinux autoPatchelfHook;
  buildInputs = lib.optional isLinux stdenv.cc.cc.lib;
  dontConfigure = true;
  dontBuild = true;
  dontStrip = true;

  installPhase = ''
    runHook preInstall
    # The compiler resolves its workers and libraries relative to its executable.
    bin=$out/libexec/blaze
    mkdir -p "$bin" "$out/bin"
    cp blaze blaze-host-tool blaze-host-worker libblaze-host-parents.* libblaze-macro-host.* "$bin/"
    ln -s "$bin/blaze" "$out/bin/blaze"

    # Only the ARM archives contain the older compiler. Its commands read
    # immutable toolchain records from the user's shelf, like site/install.sh.
    if [ -f blaze-old ]; then
      cp blaze-old "$bin/legacy"
      cp blaze-launcher blaze-fact-shim "$bin/"
      ln -s "$bin/blaze-launcher" "$bin/blaze-fact-shim" "$out/bin/"
      mkdir -p "$out/share/blaze"
      cp -r toolchain "$out/share/blaze/"
      cat > "$bin/blaze-old" <<EOF
    #!${runtimeShell}
    set -eu
    shelf="\''${BLAZE_HOME:-\$HOME/.blaze}/toolchain"
    mkdir -p "\$shelf"
    for record in $out/share/blaze/toolchain/*; do
      name=\''${record##*/}
      if [ ! -f "\$shelf/\$name" ]; then
        tmp=\$(mktemp "\$shelf/.blaze.XXXXXXXX")
        cp "\$record" "\$tmp"
        chmod 644 "\$tmp"
        mv -f "\$tmp" "\$shelf/\$name"
      fi
    done
    exec "$bin/legacy" "\$@"
    EOF
      chmod +x "$bin/blaze-old"
    fi
    runHook postInstall
  '';

  doInstallCheck = stdenv.buildPlatform.canExecute stdenv.hostPlatform;
  installCheckPhase = ''
    runHook preInstallCheck
    [[ $("$out/bin/blaze" --version) == "blaze ${version}"* ]]
    runHook postInstallCheck
  '';

  meta = {
    description = "Rust compiler and build system";
    homepage = "https://github.com/indexable-inc/blaze";
    license = with lib.licenses; [
      asl20
      mit
    ];
    platforms = builtins.attrNames targets;
    mainProgram = "blaze";
  };
}
