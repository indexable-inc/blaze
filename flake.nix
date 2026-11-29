{
  # The published release of blaze, wrapped for Nix (decided 2026-11-04: nix is no dependency of
  # blaze's; this flake only repackages a release, and nothing in the repository uses it).
  description = "blaze: the published release binaries (blaze, blaze-launcher, blaze-fact-shim), wrapped for Nix";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";

  outputs = { self, nixpkgs }:
    let
      # The release this flake wraps and each archive's sha256, as the release's SHA256SUMS
      # publishes them (https://blaze-releases.ix.dev/v<version>/SHA256SUMS). A release builds
      # these two targets only (.github/workflows/release.yaml); moving the version means moving
      # both hashes with it.
      release = {
        version = "0.20261127.0";
        targets = {
          aarch64-darwin = {
            triple = "aarch64-apple-darwin";
            sha256 = "6609cacfd2256545e37f6850aaf4c39a8fe38616641c3cc450f6ad3776ada62e";
          };
          aarch64-linux = {
            triple = "aarch64-unknown-linux-gnu";
            sha256 = "0596aa141016ef068ae3cf9191881f9661d6a824cbc561267df4eb54a401fbc9";
          };
        };
      };
      forEach = f: nixpkgs.lib.genAttrs (builtins.attrNames release.targets)
        (system: f system nixpkgs.legacyPackages.${system} release.targets.${system});
    in {
      packages = forEach (system: pkgs: target:
        let
          blaze = pkgs.stdenv.mkDerivation {
            pname = "blaze";
            inherit (release) version;
            src = pkgs.fetchurl {
              url = "https://blaze-releases.ix.dev/v${release.version}/blaze-v${release.version}-${target.triple}.tar.xz";
              inherit (target) sha256;
            };
            # The Linux binaries ask for the system's loader, libc, libm and libgcc_s.
            nativeBuildInputs = pkgs.lib.optionals pkgs.stdenv.hostPlatform.isLinux [ pkgs.autoPatchelfHook ];
            buildInputs = pkgs.lib.optionals pkgs.stdenv.hostPlatform.isLinux [ pkgs.stdenv.cc.cc.lib ];
            dontConfigure = true;
            dontBuild = true;
            dontStrip = true;
            # The programs stay side by side in libexec, where `blaze` finds `blaze-launcher` and
            # `blaze-fact-shim`. The archive's toolchain shelf (content-addressed records named by
            # their digest) goes to share/; `bin/blaze` copies the records the home's shelf lacks
            # into it before each run, as site/install.sh does once, because blaze reads its shelf
            # only from the home (crates/blaze-cli/src/toolchain.rs).
            installPhase = ''
              runHook preInstall
              mkdir -p $out/bin $out/libexec/blaze $out/share/blaze
              cp blaze blaze-launcher blaze-fact-shim $out/libexec/blaze/
              cp -r toolchain $out/share/blaze/toolchain
              ln -s $out/libexec/blaze/blaze-launcher $out/bin/blaze-launcher
              ln -s $out/libexec/blaze/blaze-fact-shim $out/bin/blaze-fact-shim
              cat > $out/bin/blaze <<EOF
              #!${pkgs.runtimeShell}
              set -eu
              shelf="\''${BLAZE_HOME:-\$HOME/.blaze}/v2/toolchain"
              mkdir -p "\$shelf"
              for record in $out/share/blaze/toolchain/*; do
                name=\''${record##*/}
                if [ ! -f "\$shelf/\$name" ]; then
                  cp "\$record" "\$shelf/.\$name.blaze-new"
                  chmod 644 "\$shelf/.\$name.blaze-new"
                  mv -f "\$shelf/.\$name.blaze-new" "\$shelf/\$name"
                fi
              done
              exec $out/libexec/blaze/blaze "\$@"
              EOF
              chmod 755 $out/bin/blaze
              runHook postInstall
            '';
            meta = {
              description = "blaze ${release.version}, the published release";
              homepage = "https://github.com/indexable-inc/blaze";
              license = with pkgs.lib.licenses; [ asl20 mit ];
              platforms = [ system ];
              mainProgram = "blaze";
            };
          };
        in {
          # `nix profile install github:indexable-inc/blaze` (or `#blaze`).
          default = blaze;
          inherit blaze;
        });
      # `nix run github:indexable-inc/blaze -- build` is `blaze build`.
      apps = forEach (system: pkgs: target: {
        default = {
          type = "app";
          program = "${self.packages.${system}.blaze}/bin/blaze";
        };
      });
    };
}
