# syntax=docker/dockerfile:1.7
#
# Multi-stage Docker build for a Rust service built with Blaze.
#
# Use a single-package service directory as the build context. Configure the
# BuildKit worker with the minimal seccomp profile described in docs/docker.md.
#
#   docker buildx build \
#     -f examples/docker/Dockerfile \
#     --build-arg APP_PACKAGE=server \
#     --build-arg APP_BIN=server \
#     -t my-service:latest /path/to/server
#
# The builder stage keeps Blaze's content-addressed record store in a
# persistent BuildKit cache mount (`/opt/blaze/store`) so editing one function
# reuses cached records on the next build. The runtime stage copies ONLY the
# standalone executable (`/out/app`) with no Blaze binary or toolchain.

FROM debian:bookworm-slim AS install

ARG BLAZE_VERSION=0.2
ARG TARGETARCH

RUN apt-get update \
 && apt-get install -y --no-install-recommends \
      ca-certificates \
      curl \
      gcc \
      xz-utils \
      libc6-dev \
 && rm -rf /var/lib/apt/lists/*

ENV BLAZE_HOME=/opt/blaze
ENV PATH="/opt/blaze/bin:${PATH}"
RUN curl --proto '=https' --proto-redir '=https' -fsSL https://ix.dev/blaze -o /tmp/install.sh \
 && sh /tmp/install.sh --version "${BLAZE_VERSION}" --no-completions --no-man \
 && mkdir -p /opt/blaze/store \
 && rm /tmp/install.sh

FROM install AS build
ARG APP_PACKAGE=app
ARG APP_BIN=app

WORKDIR /src

# For workspaces, copy member manifests, sources and any other build inputs too.
COPY Cargo.toml Cargo.lock ./
COPY src ./src

# Seed a cold cache from the installed sysroot. Legacy releases keep their
# toolchain shelf alongside the store, outside the mount.
# Pass `--opt-all` alongside `--aot-experimental` to optimize every function
# with Optimizer instead of hot/PGO paths only.
RUN --mount=type=cache,id=blaze-store-${TARGETARCH}-${BLAZE_VERSION},from=install,source=/opt/blaze/store,target=/opt/blaze/store,sharing=locked \
    mkdir -p /out \
 && blaze build --aot-experimental \
      -p "${APP_PACKAGE}" \
      --bin "${APP_BIN}" \
      -o /out/app

# Minimal runtime stage: glibc + libgcc_s only, no shell, no Blaze, no toolchain.
FROM gcr.io/distroless/cc-debian12:nonroot AS runtime

COPY --from=build /out/app /usr/local/bin/app

ENTRYPOINT ["/usr/local/bin/app"]
