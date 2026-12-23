{
  description = "Blaze release binaries";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";

  outputs =
    { self, nixpkgs }:
    let
      forEach = nixpkgs.lib.genAttrs (builtins.attrNames (import ./nix/release.nix).targets);
    in
    {
      overlays.default = import ./nix/overlay.nix;
      packages = forEach (
        system:
        let
          pkgs = nixpkgs.legacyPackages.${system}.extend self.overlays.default;
        in
        {
          default = pkgs.blaze;
          inherit (pkgs) blaze;
        }
      );
      apps = forEach (system: {
        default = {
          type = "app";
          program = nixpkgs.lib.getExe self.packages.${system}.blaze;
          inherit (self.packages.${system}.blaze) meta;
        };
      });
      checks = forEach (
        system:
        let
          standalone = import ./default.nix { pkgs = nixpkgs.legacyPackages.${system}; };
        in
        {
          blaze =
            assert standalone.drvPath == self.packages.${system}.blaze.drvPath;
            standalone;
        }
      );
    };
}
