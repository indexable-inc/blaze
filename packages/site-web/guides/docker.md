# Running Blaze in Docker

Use a glibc image on Linux ARM64 or x86-64. The host kernel must meet the
[Linux requirements](install.md#what-you-need). If the container blocks Landlock,
review the [example seccomp profile](docker/seccomp-blaze.json) before using it.
It also allows io_uring, namespace and mount operations.

Start with `blaze --version` and `blaze --help` under Docker's default profile.
Neither command needs to start a build. The [archive workflow](/.github/workflows/archive.yml)
also checks a source file with the example profile, without network access.

On rootless Podman, check the host's SELinux audit log for access denials
and compare `ulimit -Sl` with `ulimit -Hl` inside the container. SELinux
can deny an operation that seccomp permits, and a rootless process cannot
raise its locked-memory limit past the hard limit inherited from the host.

From the Blaze checkout, substitute an image with Blaze installed for `my-builder`
and the path to your project for `/path/to/project`.

```sh
docker run --rm \
  --security-opt seccomp=packages/site-web/guides/docker/seccomp-blaze.json \
  -v blaze-home:/root/.blaze \
  -v /path/to/project:/src -w /src \
  my-builder blaze check
```

## Multi-stage BuildKit build

The [Dockerfile](docker/Dockerfile) keeps the store in a BuildKit cache and copies
only the executable into the runtime image. Configure seccomp on the BuildKit worker
if needed. Use a single package with a lockfile as the build context. For a workspace,
adapt the copy step to include member manifests, sources and other build inputs.

```sh
docker buildx build \
  -f packages/site-web/guides/docker/Dockerfile \
  --build-arg APP_BIN=server \
  -t my-service:latest /path/to/server
```
