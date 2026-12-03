# syntax=docker/dockerfile:1.7
#
# Reproducible multi-stage Docker build for a Rust service built with Blaze.
#
# Usage (from your workspace root, passing the minimal seccomp profile to the
# Docker / BuildKit runtime — see docs/docker.md):
#
#   docker buildx build \
#     -f examples/docker/Dockerfile \
#     --build-arg APP_PACKAGE=server \
#     --build-arg APP_BIN=server \
#     -t my-service:latest .
#
# The builder stage keeps Blaze's content-addressed record store in a
# persistent BuildKit cache mount (`/root/.blaze`) so editing one function
# reuses cached records on the next build. The runtime stage copies ONLY the
# standalone executable (`/out/app`) with no Blaze binary or toolchain.

FROM debian:bookworm-slim AS build

ARG BLAZE_VERSION=0.2
ARG APP_PACKAGE=app
ARG APP_BIN=app

RUN apt-get update \
 && apt-get install -y --no-install-recommends \
      ca-certificates \
      curl \
      gcc \
      libc6-dev \
 && rm -rf /var/lib/apt/lists/*

# Install a pinned Blaze release + its bundled toolchain shelf into /opt/blaze
# so that mounting the BuildKit cache at /root/.blaze never hides /opt/blaze/bin
# or the immutable toolchain records.
RUN BLAZE_HOME=/opt/blaze \
    curl -fsSL https://ix.dev/blaze \
    | BLAZE_HOME=/opt/blaze sh -s -- \
        --version "${BLAZE_VERSION}" \
        --no-completions \
        --no-man

ENV BLAZE_HOME=/root/.blaze
ENV PATH="/opt/blaze/bin:${PATH}"

WORKDIR /src

# Copy manifests first for cleaner BuildKit layer caching, then workspace sources.
COPY Cargo.toml Cargo.lock ./
COPY src ./src

# Build a standalone native executable with a persistent BuildKit cache at
# /root/.blaze. Seeding /root/.blaze/toolchain from /opt/blaze/toolchain is
# idempotent (content-addressed 64-hex files, never overwritten).
# Pass `--opt-all` alongside `--aot-experimental` to optimize every function
# with Optimizer instead of hot/PGO paths only.
RUN --mount=type=cache,id=blaze-home,target=/root/.blaze \
    mkdir -p /root/.blaze/toolchain /out \
 && cp -rn /opt/blaze/toolchain/. /root/.blaze/toolchain/ \
 && blaze build --aot-experimental \
      -p "${APP_PACKAGE}" \
      --bin "${APP_BIN}" \
      -o /out/app

# Minimal runtime stage: glibc + libgcc_s only, no shell, no Blaze, no toolchain.
FROM gcr.io/distroless/cc-debian12:nonroot AS runtime

COPY --from=build /out/app /usr/local/bin/app

ENTRYPOINT ["/usr/local/bin/app"]
