// What every file the target writes needs to know of the program: the Swift name
// of each thing Buttermilk declares, which choices are indirect, and which types
// hold a value with a range.

/// The modules' names, each after the program, the root `.bm` file's stem
/// (notebook: targets/swift, Module names).
struct Modules {
    /// The package: the stem, `points`.
    let package: String
    /// generated/'s: `Points`, or `Money_` when the program declares `Money`.
    let generated: String
    let tests: String
    let agent: String
    let main: String
    let promises: String

    init(source: String, types: Set<String>) {
        let file = source.split(separator: "/").last.map(String.init) ?? source
        package = file.hasSuffix(".bm") ? String(file.dropLast(3)) : file
        let name = upperCamel(package)
        generated = free(name, from: types.union(reservedTypes).union(keywords))
        tests = name + "Tests"
        agent = name + "Agent"
        main = name + "Main"
        promises = name + "Promises"
    }
}

struct Context {
    let program: Program
    let modules: Modules
    let types: [String: TypeDecl]
    let contracts: [String: Contract]
    let functions: [String: Function]
    private let typeNames: Names
    /// The module's functions, values and checks, which share one namespace.
    private let globals: Names
    /// Each type's parts, choices and methods: what is in scope inside it.
    private let members: [String: Names]
    /// Each choice's parts, by type and tag.
    private let choiceParts: [String: Names]
    /// Each contract's operations.
    private let operations: [String: Names]
    /// The types whose values hold, at any depth, a value of a type with a range.
    let guarded: Set<String>

    /// Every name the module declares that a local would hide.
    var globalNames: Set<String> { globals.taken }

    init(_ program: Program) {
        self.program = program
        types = Dictionary(uniqueKeysWithValues: program.types.map { ($0.name, $0) })
        contracts = Dictionary(uniqueKeysWithValues: program.contracts.map { ($0.name, $0) })
        functions = Dictionary(uniqueKeysWithValues: program.functions.map { ($0.name, $0) })
        guarded = findGuarded(program.types)

        var typeNames = Names(reserved: reservedTypes)
        for t in program.types { typeNames.name(t.name) }
        for c in program.contracts { typeNames.name(c.name) }
        self.typeNames = typeNames
        modules = Modules(source: program.source, types: typeNames.taken)

        // Entry points first: they are what an application calls.
        var globals = Names(reserved: ["showText", "divided", "boundaryError"])
        for f in program.functions where f.entry { globals.name("fn " + f.name, as: f.name) }
        for f in program.functions where !f.entry && !f.method { globals.name("fn " + f.name, as: f.name) }
        for v in program.values { globals.name("value " + v.name, as: v.name) }
        for t in program.types where guarded.contains(t.name) { globals.name("check " + t.name, as: "check" + t.name) }
        self.globals = globals

        var members: [String: Names] = [:]
        var choiceParts: [String: Names] = [:]
        for t in program.types {
            var space = Names(reserved: ["show", "hashValue", "value", "items", "appending", "checked"])
            if t.range != nil {
                space.name("start")
                space.name("end")
            }
            for part in t.parts ?? [] { space.name(part.name) }
            for choice in t.choices ?? [] {
                space.name(choice.tag)
                var parts = Names()
                for part in choice.parts { parts.name(part.name) }
                choiceParts[t.name + "." + choice.tag] = parts
            }
            members[t.name] = space
        }
        for f in program.functions where f.method {
            let (type, name) = splitMethod(f.name)
            members[type]?.name("fn " + name, as: name)
        }
        self.members = members
        self.choiceParts = choiceParts

        operations = Dictionary(uniqueKeysWithValues: program.contracts.map { c in
            var space = Names()
            for o in c.operations { space.name(o.name) }
            return (c.name, space)
        })
    }

    func typeName(_ name: String) -> String { typeNames[name] ?? name }

    func function(_ name: String) -> String { globals["fn " + name] ?? name }

    func value(_ name: String) -> String { globals["value " + name] ?? name }

    func check(_ type: String) -> String { globals["check " + type] ?? "check" + type }

    func method(_ name: String) -> String {
        let (type, method) = splitMethod(name)
        return members[type]?["fn " + method] ?? method
    }

    /// A part of a type with parts, or an end of a range.
    func part(_ type: String, _ part: String) -> String { members[type]?[part] ?? part }

    func choice(_ type: String, _ tag: String) -> String { members[type]?[tag] ?? tag }

    func choicePart(_ type: String, _ tag: String, _ part: String) -> String { choiceParts[type + "." + tag]?[part] ?? part }

    func operation(_ contract: String, _ name: String) -> String { operations[contract]?[name] ?? name }

    /// Whether `name` means something of its own inside the type `owner`.
    func isMember(_ name: String, of owner: String) -> Bool { members[owner]?.taken.contains(name) ?? false }

    func partTypes(_ type: String, tag: String) -> [PartType] {
        types[type]?.choices?.first { $0.tag == tag }?.parts ?? []
    }

    /// Whether a choice's parts contain the type itself, directly or through other
    /// parts. A list is an array, already on the heap, so it ends the search.
    func isIndirect(_ type: String, _ choice: Choice) -> Bool {
        var seen: Set<String> = []
        var stack = choice.parts.map(\.type)
        while let name = stack.popLast() {
            if name == type { return true }
            if seen.insert(name).inserted, let t = types[name] { stack += inside(t) }
        }
        return false
    }

    /// The labels an entry point or a function takes its contracts and its
    /// parameters by; `_` for none.
    func labels(_ f: Function) -> (needs: [String], params: [String]) {
        var space = Names()
        let needs = f.needs.map { space.name("need " + $0, as: lowerFirst($0)) }
        return (needs, labels(f.params.map(\.name), in: &space))
    }

    func labels(_ o: ContractOp) -> [String] {
        var space = Names()
        return labels(o.params.map(\.name), in: &space)
    }

    private func labels(_ names: [String], in space: inout Names) -> [String] {
        names.map { $0 == "_" ? "_" : space.name($0) }
    }
}

/// `Money.doubled` as its type and its name.
func splitMethod(_ name: String) -> (type: String, name: String) {
    let parts = name.split(separator: ".", maxSplits: 1).map(String.init)
    return parts.count == 2 ? (parts[0], parts[1]) : ("", name)
}

/// A call's arguments, each after its label.
func labelled(_ labels: [String], _ values: [String]) -> String {
    zip(labels, values).map { $0 == "_" ? $1 : "\($0): \($1)" }.joined(separator: ", ")
}

/// The types directly inside a type: its parts', its choices' parts', its range's item.
private func inside(_ t: TypeDecl) -> [String] {
    (t.parts ?? []).map(\.type) + (t.choices ?? []).flatMap { $0.parts.map(\.type) } + [t.range].compactMap { $0 }
}

private func findGuarded(_ types: [TypeDecl]) -> Set<String> {
    var guarded = Set(types.filter { $0.limits != nil || $0.set == true || $0.map == true }.map(\.name))
    var changed = true
    while changed {
        changed = false
        for t in types where !guarded.contains(t.name) {
            if (inside(t) + [t.list].compactMap { $0 }).contains(where: guarded.contains) {
                guarded.insert(t.name)
                changed = true
            }
        }
    }
    return guarded
}
