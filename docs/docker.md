---
status: current
summary: "Run Blaze in a Linux container or build a service image with BuildKit."
---
# Running Blaze in Docker

Use a glibc image on Linux ARM64 or x86-64. The host kernel must meet the
[Linux requirements](install.md#what-you-need). If the container blocks Landlock,
review the [example seccomp profile](docker/seccomp-blaze.json) before using it.
It also allows io_uring, namespace and mount operations.

From the Blaze checkout, substitute an image with Blaze installed for `my-builder`
and the path to your project for `/path/to/project`.

```sh
docker run --rm \
  --security-opt seccomp=docs/docker/seccomp-blaze.json \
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
  -f docs/docker/Dockerfile \
  --build-arg APP_BIN=server \
  -t my-service:latest /path/to/server
```
