// Tests for buttermilk-swift (notebook: targets/swift): what it writes from a
// given IR. Running what it writes against the reference is check.sh.
import Foundation
import Testing

@testable import ButtermilkSwift

/// A program's IR, each section as JSON; what is left out is empty.
private func ir(source: String = "points.bm", version: String = "0.0.0", _ sections: [String: String] = [:]) -> Data {
    let stored = #"{"name": "Meters", "builtin": false, "file": "points", "stored": "int"}, {"name": "ExitCode", "builtin": false, "file": "points", "stored": "int"}"#
    let types = "\"types\": [" + [stored, sections["types"]].compactMap { $0 }.joined(separator: ", ") + "]"
    let rest = ["operations", "contracts", "values", "functions", "tests"].map { "\"\($0)\": [\(sections[$0] ?? "")]" }
    let files = "\"files\": [{\"name\": \"points\"}]"
    return Data("{\"version\": \"\(version)\", \"source\": \"\(source)\", \(([files, types] + rest).joined(separator: ", "))}".utf8)
}

private func function(_ name: String, params: String = "", result: String = "Meters", entry: Bool = false, method: Bool = false, needs: String = "", steps: String = "", returns: String) -> String {
    """
    {"name": "\(name)", "entry": \(entry), "method": \(method), "at": {"line": 1, "column": 1}, "file": "points",
     "params": [\(params)], "result": "\(result)", "needs": [\(needs)], "steps": [\(steps)], "returnValue": \(returns)}
    """
}

private func value(_ name: String, _ expr: String, type: String = "Meters") -> String {
    #"{"name": "\#(name)", "type": "\#(type)", "at": {"line": 1, "column": 1}, "file": "points", "value": \#(expr)}"#
}

private func ref(_ name: String, _ kind: String = "param", _ type: String = "Meters") -> String {
    #"{"ref": "\#(name)", "kind": "\#(kind)", "type": "\#(type)"}"#
}

private func number(_ n: Int, _ type: String = "Meters") -> String { #"{"number": \#(n), "type": "\#(type)"}"# }

private func generated(_ sections: [String: String]) throws -> String {
    try generate(readProgram(ir(sections))).map(\.text).joined(separator: "\n")
}

private func expect(_ text: String, has wanted: String..., sourceLocation: SourceLocation = #_sourceLocation) {
    for want in wanted { #expect(text.contains(want), "missing \(want) in:\n\(text)", sourceLocation: sourceLocation) }
}

private let main = function("main", result: "ExitCode", entry: true, returns: number(0, "ExitCode"))

@Test func anIRVersionItDoesNotKnowIsRefused() {
    #expect(throws: TargetError.self) { try readProgram(ir(version: "0.1.0")) }
    #expect(throws: TargetError.self) { try readProgram(Data("[]".utf8)) }
}

@Test func namesSwiftTakesGetAnUnderscore() throws {
    let src = try generated([
        "types": #"{"name": "Hasher", "builtin": false, "file": "points", "stored": "int"}, {"name": "Pair", "builtin": false, "file": "points", "parts": [{"name": "default", "type": "Meters"}, {"name": "show", "type": "Meters"}, {"name": "hash", "type": "Meters"}]}"#,
        "values": value("in", number(1)) + ", " + value("open", number(2)),
    ])
    expect(src, has: "public struct Hasher_:", "public var default_: Meters", "public var show_: Meters", "public var hash: Meters", "public let in_: Meters = Meters(1)", "public let open: Meters = Meters(2)",
           "\"(default = \\(default_.show()), show = \\(show_.show()), hash = \\(hash.show()))\"")
}

@Test func aLocalNeverHidesWhatTheModuleDeclares() throws {
    let src = try generated([
        "values": value("start", number(1)),
        "functions": function("twice", params: #"{"name": "start", "type": "Meters"}, {"name": "_", "type": "Meters"}"#,
                              steps: #"{"let": "twice", "type": "Meters", "at": {"line": 1, "column": 1}, "value": \#(ref("start"))}"#,
                              returns: #"{"call": "+", "kind": "primitive", "type": "Meters", "left": \#(ref("twice", "local")), "right": \#(ref("start", "value"))}"#),
    ])
    expect(src, has: "public func twice(start start_: Meters, _: Meters) -> Meters {\n    let twice_: Meters = start_\n    return twice_ + start\n}")
}

@Test func aMethodReachesPastItsTypesOwnNames() throws {
    let src = try generated([
        "types": #"{"name": "Box", "builtin": false, "file": "points", "parts": [{"name": "size", "type": "Meters"}]}"#,
        "values": value("size", number(1)),
        "functions": function("Box.grown", params: #"{"name": "box", "type": "Box"}"#, method: true,
                              returns: #"{"call": "+", "kind": "primitive", "type": "Meters", "left": {"part": "size", "of": \#(ref("box", "param", "Box")), "type": "Meters"}, "right": \#(ref("size", "value"))}"#),
    ])
    expect(src, has: "extension Box {\n    public func grown() -> Meters {\n        return self.size + Points.size\n    }\n}")
}

@Test func onlyAChoiceThatHoldsItsOwnTypeIsIndirect() throws {
    let src = try generated(["types": #"{"name": "Path", "builtin": false, "file": "points", "choices": [{"tag": "step", "parts": [{"name": "rest", "type": "Node"}]}, {"tag": "far", "parts": [{"name": "by", "type": "Meters"}]}, {"tag": "end", "parts": []}]}, {"name": "Node", "builtin": false, "file": "points", "parts": [{"name": "path", "type": "Path"}]}"#])
    expect(src, has: "    indirect case step(rest: Node)\n    case far(by: Meters)\n    case end\n")
}

@Test func aFoldThatNeverChangesItsAccumulatorKeepsAConstant() throws {
    let fold = { (result: String) in
        #"{"let": "sum", "type": "Meters", "at": {"line": 1, "column": 1}, "for": \#(ref("all", "param", "All")), "item": "one", "itemType": "Meters", "accumulator": "so", "initial": \#(number(0)), "steps": [], "result": \#(result)}"#
    }
    func total(_ result: String) throws -> String {
        try generated([
            "types": #"{"name": "All", "builtin": false, "file": "points", "list": "Meters"}"#,
            "functions": function("total", params: #"{"name": "all", "type": "All"}"#, steps: fold(result), returns: ref("sum", "local")),
        ])
    }
    expect(try total(ref("one", "local")), has: "    var so: Meters = Meters(0)\n    for one in all.items {\n        so = one\n    }\n    return so\n")
    expect(try total(ref("so", "local")), has: "    let so: Meters = Meters(0)\n    for _ in all.items {\n    }\n    return so\n")
}

@Test func aMatchInsideAMatchOnTheSameValueReadsWhatTheFirstBound() throws {
    let size = #"{"part": "size", "of": \#(ref("mode", "param", "Mode")), "type": "Meters"}"#
    func match(_ name: String, steps: String, result: String) -> String {
        #"{"let": "\#(name)", "type": "Meters", "at": {"line": 1, "column": 1}, "match": \#(ref("mode", "param", "Mode")), "arms": [{"tag": "on", "steps": [\#(steps)], "result": \#(result)}, {"tag": "off", "steps": [], "result": \#(number(0))}]}"#
    }
    let src = try generated([
        "types": #"{"name": "Mode", "builtin": false, "file": "points", "choices": [{"tag": "on", "parts": [{"name": "size", "type": "Meters"}]}, {"tag": "off", "parts": []}]}"#,
        "functions": function("size", params: #"{"name": "mode", "type": "Mode"}"#,
                              steps: match("outer", steps: match("inner", steps: "", result: size), result: ref("inner", "local")), returns: ref("outer", "local")),
    ])
    expect(src, has: "    case .on(let size_):\n        switch mode {\n        case .on:\n            return size_\n")
}

@Test func aLimitPastTheTypeIsNotCompared() throws {
    let src = try generated(["types": #"{"name": "Count", "builtin": false, "file": "points", "stored": "int", "limits": {"from": "0", "until": "2147483648"}}"#])
    expect(src, has: "if checked.value < 0 {")
    #expect(try !generated([:]).contains("func check"))
}

@Test func textIsEscaped() {
    #expect(literal("a\"\\\n\u{0}\\(b)") == #""a\"\\\n\u{0}\\(b)""#)
}

@Test func modulesAreNamedAfterTheProgram() {
    let plain = Modules(source: "app/long_values.bm", types: [])
    #expect((plain.package, plain.generated, plain.tests) == ("long_values", "LongValues", "LongValuesTests"))
    // `Money.Money` would look inside the type.
    let money = Modules(source: "money.bm", types: ["Money"])
    #expect((money.generated, money.agent) == ("Money_", "MoneyAgent"))
    #expect(Modules(source: "swift.bm", types: []).generated == "Swift_")
}

@Test func aContractsNameBecomesAParameters() {
    #expect(["Console", "HTTPServer", "ID"].map(lowerFirst) == ["console", "httpServer", "id"])
}

@Test func aRunRewritesItsOwnFoldersAndNeverTheAgents() throws {
    let manager = FileManager.default
    let folder = manager.temporaryDirectory.appendingPathComponent("buttermilk-swift-\(UUID().uuidString)")
    defer { try? manager.removeItem(at: folder) }
    try manager.createDirectory(at: folder, withIntermediateDirectories: true)
    func path(_ name: String) -> URL { folder.appendingPathComponent(name) }
    func text(_ name: String) throws -> String { try String(contentsOf: path(name), encoding: .utf8) }
    func write(_ sections: [String: String]) throws {
        try ir(sections).write(to: path("ir.json"))
        try run([path("ir.json").path, path("out").path])
    }

    try write([:])
    #expect(try text("out/agent/src/Agent.swift").contains("yours from now on"))
    #expect(try !text("out/Package.swift").contains("PointsMain"))

    try Data("old".utf8).write(to: path("out/generated/old.swift"))
    try Data("mine".utf8).write(to: path("out/agent/src/Agent.swift"))
    try Data("mine".utf8).write(to: path("out/agent/src/Extra.swift"))
    try manager.createSymbolicLink(at: path("out/generated/link.swift"), withDestinationURL: path("out/agent/src/Extra.swift"))
    try write(["functions": main])
    #expect(try manager.contentsOfDirectory(atPath: path("out/generated").path).sorted() == ["builtin.swift", "points.swift"])
    #expect(try text("out/agent/src/Agent.swift") == "mine")
    #expect(try text("out/agent/src/Extra.swift") == "mine")
    #expect(try text("out/agent/main/main.swift").contains("exit(fromExitCode(Points.main()))"))
    // Package.swift is the agent's, so the target only says what to add.
    #expect(try !text("out/Package.swift").contains("PointsMain"))
    let program = try readProgram(ir(["functions": main]))
    #expect(missingMain(program, package: try text("out/Package.swift"))?.contains("PointsMain") == true)
    #expect(missingMain(program, package: packageFile(program)) == nil)
}
