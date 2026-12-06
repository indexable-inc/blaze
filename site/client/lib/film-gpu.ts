/**
 * The film's renderer, split by concern under client/lib/film/ (see renderer.ts there for the passes and
 * common.wgsl.ts for the uniform slots). This file only re-exports it, so the player, the scenes and the audio keep
 * importing from here.
 */
export * from './film/math';
export * from './film/renderer';
export * from './film/world';
