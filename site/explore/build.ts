/**
 * Builds the live explore page into a site output directory, as graph/build.ts does:
 *
 *   explore.html          the page, served at <base>/explore (worker gives it loopback connect CSP)
 *   explore/explore.js    main.ts bundled
 *   explore/explore.css
 */
import { copyFileSync, existsSync, mkdirSync } from 'node:fs';
import path from 'node:path';

const here = import.meta.dirname;

export async function buildExplorePage(out: string): Promise<void> {
	const dir = path.join(out, 'explore');
	mkdirSync(dir, { recursive: true });
	const bundled = await Bun.build({
		entrypoints: [path.join(here, 'main.ts')],
		outdir: dir,
		naming: 'explore.js',
		minify: true,
		target: 'browser',
		format: 'esm',
	});
	if (!bundled.success) throw new AggregateError(bundled.logs, 'explore page bundle failed (site/explore/main.ts)');
	copyFileSync(path.join(here, 'explore.css'), path.join(dir, 'explore.css'));
	copyFileSync(path.join(here, 'explore.html'), path.join(out, 'explore.html'));
	// The explore core is a member of the root workspace: it lands in the root target directory under the `wasm` profile.
	const wasmSrc = path.join(here, '../../target/wasm32-unknown-unknown/wasm/blaze_explore_wasm.wasm');
	if (!existsSync(wasmSrc)) {
		throw new Error(
			`explore page: no ${wasmSrc}; build it first, from the repository root: ` +
				'cargo build -p blaze-explore-wasm --target wasm32-unknown-unknown --profile wasm',
		);
	}
	copyFileSync(wasmSrc, path.join(dir, 'explore_core.wasm'));
}
