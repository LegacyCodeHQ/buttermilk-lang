// agent/: the agent's code, a library, with an executable when the program has
// `main`. Each file is written only when it is not there: a placeholder for each
// contract's implementation and each entry point's conversions, which compiles
// and stops when run before it is written.

/// The header of a file in agent/: who wrote it, who owns it, what to write.
private func owned(_ p: Program, _ what: String) -> String {
    "// Written by buttermilk-swift from \(p.source), once: yours from now on.\n// \(what)\n"
}

/// The package, written once: the three folders' modules.
func packageFile(_ p: Program) -> String {
    let m = Context(p).modules
    let main = p.functions.contains { $0.entry && $0.name == "main" }
        ? "\n        .executableTarget(name: \"\(m.main)\", dependencies: [\"\(m.generated)\", \"\(m.agent)\"], path: \"agent/main\")," : ""
    return """
        // swift-tools-version: 6.0
        // Written by buttermilk-swift from \(p.source), once: yours from now on.
        // generated/, tests/ and agent/promises/ are rewritten on every run; the rest of
        // agent/ is yours.
        import PackageDescription

        let package = Package(
            name: "\(m.package)",
            products: [
                .library(name: "\(m.generated)", targets: ["\(m.generated)"]),
                .library(name: "\(m.agent)", targets: ["\(m.agent)"]),
            ],
            targets: [
                .target(name: "\(m.generated)", path: "generated"),
                .executableTarget(name: "\(m.tests)", dependencies: ["\(m.generated)"], path: "tests"),
                .target(name: "\(m.agent)", dependencies: ["\(m.generated)"], path: "agent/src"),\(main)
                // What each operation promises, checked against the implementations here:
                // swift run \(m.promises)
                .executableTarget(name: "\(m.promises)", dependencies: ["\(m.generated)", "\(m.agent)"], path: "agent/promises"),
            ]
        )

        """
}

/// What to add to a `Package.swift` written before the program had a `main`: it is
/// the agent's, so buttermilk-swift says what to change and changes nothing.
func missingMain(_ p: Program, package: String) -> String? {
    let m = Context(p).modules
    guard p.functions.contains(where: { $0.entry && $0.name == "main" }), !package.contains("\"\(m.main)\"") else { return nil }
    return """
        Package.swift was written before \(p.source) had a `main`. It is yours, so add to its targets:
            .executableTarget(name: "\(m.main)", dependencies: ["\(m.generated)", "\(m.agent)"], path: "agent/main"),
        """
}

/// Every file of agent/ the agent owns, each written only where none is.
func agentFiles(_ p: Program) -> [File] {
    let cx = Context(p)
    let generated = cx.modules.generated
    var files: [File] = []
    // macOS keeps one file where two names differ only in case, so they are told
    // apart without it.
    var stems = Set(p.contracts.map { "\($0.name)Impl".lowercased() })
    for c in p.contracts {
        let promised = c.operations.contains { !$0.promises.isEmpty || !$0.assumes.isEmpty }
        let bound = promised ? " Keep what each operation promises and assumes: its protocol says what." : ""
        let methods = c.operations.map { o in
            ["public \(signature(cx, c, o, module: generated + ".")) {", "    fatalError(\"\(c.name).\(o.name) is not written yet\")", "}"]
        }
        let lines = ["public final class \(c.name)Impl: \(generated).\(cx.typeName(c.name)) {"]
            + indented(([["public init() {}"]] + methods).joined(separator: [""]).map { $0 }) + ["}"]
        files.append(File(
            name: "src/\(c.name)Impl.swift",
            text: owned(p, "Implement the contract `\(c.name)`, \(generated).\(cx.typeName(c.name)): Buttermilk calls it, and you decide what it does.\(bound)")
                + "import \(generated)\n\n" + lines.joined(separator: "\n") + "\n"
        ))
    }
    func converts(_ type: String, _ directions: Set<String>) -> Bool { cx.types[type]?.platform.map(directions.contains) ?? false }
    for f in p.functions where f.entry && f.name != "main" {
        let entry = cx.function(f.name), name = upperFirst(entry)
        var sections: [String] = []
        for (i, q) in f.params.enumerated() where converts(q.type, ["in", "in out"]) {
            sections.append("""
                public func to\(name)Arg\(i + 1)(_ incoming: Any) -> \(generated).\(cx.typeName(q.type)) {
                    fatalError("to\(name)Arg\(i + 1) is not written yet")
                }
                """)
        }
        if converts(f.result, ["out", "in out"]) {
            sections.append("""
                public func from\(name)Result(_ result: \(generated).\(cx.typeName(f.result))) -> Any {
                    fatalError("from\(name)Result is not written yet")
                }
                """)
        }
        var stem = name
        while !stems.insert(stem.lowercased()).inserted { stem += "_" }
        files.append(File(
            name: "src/\(stem).swift",
            text: owned(p, "Call \(generated).\(entry) (\(p.source), line \(f.at.line)) from your platform: turn what comes in into its parameters, and what it returns into what goes out.")
                + "import \(generated)\n" + sections.map { "\n\($0)\n" }.joined()
        ))
    }
    if files.isEmpty {
        // Swift refuses a module with no files.
        files.append(File(name: "src/Agent.swift", text: owned(p, "The program needs nothing from its platform yet.")))
    }
    if let f = p.functions.first(where: { $0.entry && $0.name == "main" }) { files.append(mainFile(cx, f)) }
    return files
}

/// agent/main/main.swift: the program's `main`, filled in. It calls the generated
/// one with each contract's implementation and the process's arguments, and exits
/// with what it returns; the agent writes only the two conversions.
private func mainFile(_ cx: Context, _ f: Function) -> File {
    let p = cx.program, generated = cx.modules.generated
    let labels = cx.labels(f)
    var given = f.needs.map { "\(cx.modules.agent).\($0)Impl()" }
    var conversions: [String] = []
    if let q = f.params.first {
        given.append("to\(q.type)(Array(CommandLine.arguments.dropFirst()))")
        conversions.append("""
            func to\(q.type)(_ incoming: [String]) -> \(generated).\(cx.typeName(q.type)) {
                fatalError("to\(q.type) is not written yet")
            }
            """)
    }
    conversions.append("""
        func from\(f.result)(_ result: \(generated).\(cx.typeName(f.result))) -> Int32 {
            fatalError("from\(f.result) is not written yet")
        }
        """)
    return File(name: "main/main.swift", text: owned(
        p, "It starts the program: \(generated).main (\(p.source), line \(f.at.line)) gets each contract's implementation and the process's arguments, and its exit code is the process's. Write the conversions."
    ) + """
        import Foundation
        import \(generated)
        import \(cx.modules.agent)

        \(conversions.joined(separator: "\n\n"))

        exit(from\(f.result)(\(generated).\(cx.function(f.name))(\(labelled(labels.needs + labels.params, given)))))

        """)
}

/// review.md: each operation's assumptions, which nothing can check, with the file
/// and method a reviewer reads; `nil` when no operation assumes anything.
func reviewFile(_ p: Program) -> String? {
    let cx = Context(p)
    let items = p.contracts.flatMap { c in
        c.operations.flatMap { o in
            o.assumes.map { a in
                """
                ## \(c.name).\(o.name)

                - read: `agent/src/\(c.name)Impl.swift`, method `\(cx.operation(c.name, o.name))` of `\(c.name)Impl`
                - check that it holds: \(a)

                """
            }
        }
    }
    if items.isEmpty { return nil }
    return """
        # Review

        Written by buttermilk-swift from \(p.source) on every run. Each item is an assumption of a platform's operation \
        that nothing can check: read the implementation it names and confirm it holds. Everything else is checked by the \
        verifier, the promises' tests or the tests' snapshots.


        """ + items.joined(separator: "\n")
}
