# Update all three hashes from https://blaze-releases.ix.dev/v<version>/SHA256SUMS.
{
  version = "0.20261222.2";
  targets = {
    aarch64-darwin = {
      triple = "aarch64-apple-darwin";
      sha256 = "02a3633b38f690a1ccf3d15b8ca09e178ffd8a34b246850846384f657c2a1a7a";
    };
    aarch64-linux = {
      triple = "aarch64-unknown-linux-gnu";
      sha256 = "bcbb24d5f321532d2812377dd41e94626b4f2aaf7d32483c80a4b8fb9c8f61f2";
    };
    x86_64-linux = {
      triple = "x86_64-unknown-linux-gnu";
      sha256 = "b7014a6ecfdf7ab9bfc93412be0e13b27850bb3900fe1dc3818d1cba953f67f4";
    };
  };
}
