/** The engine's one texture slot. "First fire" draws everything from geometry and the shaders, so this is one pixel. */
export function paintAtlas(): HTMLCanvasElement {
	const c = document.createElement('canvas');
	c.width = 1;
	c.height = 1;
	c.getContext('2d')?.fillRect(0, 0, 1, 1);
	return c;
}
