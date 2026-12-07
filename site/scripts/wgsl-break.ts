// A WGSL shape Apple's GPUs (an M5 Max under Chrome's Metal) ran wrong now and then: a `break;` in a block that also
// sets a variable (`hi = t; break;`, or `{ if (..) { best = ..; } break; }`). Lanes of a SIMD group that left the loop
// on that pass were seen reading the variable as it was before, or a later statement's inputs as they were (site/README.md,
// "trample and Apple's GPUs"). A break at the top of a pass with nothing set in its block (`if (i >= n) { break; }`) is
// not this shape. Written safe: a flag the loop tests instead of breaking (`if (!found) { .. found = true; }`), the
// value read after the loop. The hero and film WGSL checks run it over every assembled module.
export type BreakHit = { line: number; assign: string; code: string };

/** Each `break;` in `code` whose block (the innermost braces round it) sets a variable before it. */
export function assignThenBreak(code: string): BreakHit[] {
	// (Comments out first, as spaces, so offsets and lines stay put.)
	const src = code.replace(/\/\/[^\n]*/g, (c) => ' '.repeat(c.length));
	const lines = code.split('\n');
	const hits: BreakHit[] = [];
	const open: number[] = [];
	let line = 1;
	for (let i = 0; i < src.length; i++) {
		const c = src[i];
		if (c === '\n') line++;
		else if (c === '{') open.push(i);
		else if (c === '}') open.pop();
		else if (c === 'b' && open.length && src.startsWith('break;', i) && !/\w/.test(src[i - 1] ?? '')) {
			// A statement that starts with a name (or a field or element of one) and sets it: `=` or `op=`, not `==`.
			const m = /(?:^|[;{}])\s*([A-Za-z_]\w*(?:\.\w+|\[[^\]]*\])*\s*(?:<<|>>|[-+*/%&|^])?=(?!=)[^;]*);/.exec(src.slice(open[open.length - 1]! + 1, i));
			if (m) hits.push({ line, assign: m[1]!.trim(), code: lines[line - 1]!.trim() });
		}
	}
	return hits;
}
