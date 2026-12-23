class Blaze < Formula
  desc "Incremental Rust compiler and build system"
  homepage "https://github.com/indexable-inc/blaze"
  version "0.20261222.2"
  license any_of: ["MIT", "Apache-2.0"]

  on_macos do
    depends_on arch: :arm64
    url "https://blaze-releases.ix.dev/v#{version}/blaze-v#{version}-aarch64-apple-darwin.tar.gz"
    sha256 "02a3633b38f690a1ccf3d15b8ca09e178ffd8a34b246850846384f657c2a1a7a"
  end

  on_linux do
    on_arm do
      url "https://blaze-releases.ix.dev/v#{version}/blaze-v#{version}-aarch64-unknown-linux-gnu.tar.gz"
      sha256 "bcbb24d5f321532d2812377dd41e94626b4f2aaf7d32483c80a4b8fb9c8f61f2"
    end
    on_intel do
      url "https://blaze-releases.ix.dev/v#{version}/blaze-v#{version}-x86_64-unknown-linux-gnu.tar.gz"
      sha256 "b7014a6ecfdf7ab9bfc93412be0e13b27850bb3900fe1dc3818d1cba953f67f4"
    end
  end

  def install
    # The compiler locates workers and shared libraries beside its executable.
    libexec.install Dir["blaze*", "libblaze-*", "toolchain"]
    bin.install_symlink libexec/"blaze"
  end

  test do
    assert_equal "blaze #{version}", shell_output("#{bin}/blaze --version").strip
    assert_path_exists libexec/"blaze-host-tool"
    assert_path_exists libexec/"blaze-host-worker"
    assert_match "Rust nightly", shell_output("#{bin}/blaze toolchain") if Hardware::CPU.arm?
  end
end
