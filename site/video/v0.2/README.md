# Blaze v0.2 Programmatic Launch Video

Deterministic 60 FPS native 4K (`3840×2160`) and supersampled 1080p (`1920×1080`) launch video renderer with zero npm dependencies (uses Bun, local Google Chrome headless CDP, and `ffmpeg`).

## Updating Metrics & Re-rendering

1. Edit `config.json` with final v0.2 benchmark measurements and set `"placeholder": false` to hide the placeholder footnote pills.
2. Render both 4K60 and 1080p60 MP4s plus mid-scene preview PNGs:

```bash
./render.sh
```

### Options

- `./render.sh --previews` — render only the 7 mid-scene 4K preview PNGs (`~3 s`) for rapid visual inspection.
- `./render.sh --out-dir /path/to/dir` — write rendered MP4s and preview PNGs to a custom directory (defaults to `./out`).
- `./render.sh --workers 8` — override parallel headless Chrome worker count (defaults to `10`).

## Output Specs (X.com Optimized)

- `blaze-v0.2-launch-4k60.mp4`: `3840×2160`, `60 fps`, H.264 High@L5.1, `yuv420p`, `crf 16`, `+faststart`, AAC 48 kHz 192 kbps stereo (`-16 LUFS`).
- `blaze-v0.2-launch-1080p60.mp4`: `1920×1080` (Lanczos supersampled from native 4K), `60 fps`, H.264 High@L4.2, `yuv420p`, `crf 16`, `+faststart`, AAC 48 kHz 192 kbps stereo (`-16 LUFS`).
