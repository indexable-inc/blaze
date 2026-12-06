// What Apple's LinkPresentation (the engine behind Messages' link previews) makes of a URL, as one JSON line: title,
// original URL and, for the image, icon and video it downloaded, their types and bytes. scripts/preview-check.ts
// compiles it (swiftc -parse-as-library) and runs it against the site in wrangler dev.
import Foundation
import LinkPresentation
import UniformTypeIdentifiers

func size(_ p: NSItemProvider?, _ type: UTType) async -> [String: Any]? {
	guard let p else { return nil }
	let ids = p.registeredTypeIdentifiers
	return await withCheckedContinuation { c in
		_ = p.loadFileRepresentation(forTypeIdentifier: ids.first ?? type.identifier) { u, e in
			if let u, let a = try? FileManager.default.attributesOfItem(atPath: u.path) {
				c.resume(returning: ["types": ids, "bytes": (a[.size] as? NSNumber)?.intValue ?? -1])
			} else {
				c.resume(returning: ["types": ids, "error": e.map { "\($0)" } ?? "no file"])
			}
		}
	}
}
@main struct Probe {
	static func main() async throws {
		guard CommandLine.arguments.count > 1, let url = URL(string: CommandLine.arguments[1]) else {
			FileHandle.standardError.write("usage: lp-probe <url>\n".data(using: .utf8)!)
			exit(2)
		}
		let provider = LPMetadataProvider()
		provider.timeout = 30
		var out: [String: Any] = ["url": url.absoluteString]
		do {
			let m = try await provider.startFetchingMetadata(for: url)
			out["title"] = m.title ?? NSNull()
			out["originalURL"] = m.originalURL?.absoluteString ?? NSNull()
			out["remoteVideoURL"] = m.remoteVideoURL?.absoluteString ?? NSNull()
			out["image"] = await size(m.imageProvider, .image) ?? NSNull()
			out["icon"] = await size(m.iconProvider, .image) ?? NSNull()
			out["video"] = await size(m.videoProvider, .movie) ?? NSNull()
		} catch {
			out["error"] = "\(error)"
		}
		let data = try JSONSerialization.data(withJSONObject: out, options: [.sortedKeys])
		print(String(data: data, encoding: .utf8)!)
	}
}
