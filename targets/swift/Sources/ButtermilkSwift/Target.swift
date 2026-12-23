// buttermilk-swift: the Swift target (notebook: targets/swift).
//
// Reads the IR `buttermilk ir` writes and writes a Swift package (notebook:
// targets, Generated and agent code): generated/, everything written in
// Buttermilk, and tests/, a recorder for each contract and a runner, both
// rewritten on every run; and agent/, the agent's, each file written only when
// missing, but for its promises' tests.
import Foundation

public func run(_ args: [String]) throws {
    guard args.count == 2 else { throw TargetError(description: "usage: buttermilk-swift <file.json> <directory>") }
    let program = try readProgram(Data(contentsOf: URL(fileURLWithPath: args[0])))
    let out = URL(fileURLWithPath: args[1])
    try regenerate(out.appendingPathComponent("generated"), generate(program))
    try regenerate(out.appendingPathComponent("tests"), runner(program))
    let package = out.appendingPathComponent("Package.swift")
    try writeOnce(package, packageFile(program))
    for f in agentFiles(program) { try writeOnce(out.appendingPathComponent("agent/" + f.name), f.text) }
    try regenerate(out.appendingPathComponent("agent/promises"), [promiseTests(program)])
    let review = out.appendingPathComponent("review.md")
    if let text = reviewFile(program) {
        try write(review, text)
    } else if exists(review) {
        try FileManager.default.removeItem(at: review)
    }
    if let warning = missingMain(program, package: try String(contentsOf: package, encoding: .utf8)) {
        FileHandle.standardError.write(Data("warning: \(warning)\n".utf8))
    }
}

/// Whether anything is at a path, a link to nothing included.
private func exists(_ path: URL) -> Bool {
    (try? FileManager.default.attributesOfItem(atPath: path.path)) != nil
}

private func isPlainFile(_ path: URL) -> Bool {
    (try? FileManager.default.attributesOfItem(atPath: path.path))?[.type] as? FileAttributeType == .typeRegular
}

/// Writes a file, leaving one that already says the same alone, so that Swift does
/// not build it again.
private func write(_ path: URL, _ text: String) throws {
    let data = Data(text.utf8)
    if isPlainFile(path), try Data(contentsOf: path) == data { return }
    try FileManager.default.createDirectory(at: path.deletingLastPathComponent(), withIntermediateDirectories: true)
    try data.write(to: path)
}

private func writeOnce(_ path: URL, _ text: String) throws {
    if !exists(path) { try write(path, text) }
}

/// Makes a folder the target owns hold these files and nothing else. A link in it
/// is removed, never followed.
private func regenerate(_ folder: URL, _ files: [File]) throws {
    let manager = FileManager.default
    if exists(folder) {
        if try manager.attributesOfItem(atPath: folder.path)[.type] as? FileAttributeType != .typeDirectory { try manager.removeItem(at: folder) }
    }
    try manager.createDirectory(at: folder, withIntermediateDirectories: true)
    let expected = Set(files.map(\.name))
    for name in try manager.contentsOfDirectory(atPath: folder.path) {
        let path = folder.appendingPathComponent(name)
        if !expected.contains(name) || !isPlainFile(path) { try manager.removeItem(at: path) }
    }
    for f in files { try write(folder.appendingPathComponent(f.name), f.text) }
}
