// Values and steps as Swift: what a function, an operation, a top-level value or
// a test computes. A match and a fold are statements in Swift, not values, so each
// step is written to put its value where it is wanted.

/// Where a step's value goes.
enum Destination {
    /// A new constant of a type: `let name: Type = …`.
    case constant(name: String, type: String)
    /// A variable or a constant already declared: `name = …`.
    case variable(String)
    /// The function's result: `return …`.
    case result
    /// Nowhere. It is still computed: a division by zero must stop.
    case nowhere
}

/// Swift code for a value: `atom` when a member or an operator can follow it
/// without parentheses.
struct Code {
    var text: String
    var atom = true
    var wrapped: String { atom ? text : "(\(text))" }
}

struct Body {
    let cx: Context
    /// What names from generated/ start with: nothing inside it, its module's,
    /// `Points.`, outside.
    let module: String
    /// The type the code is inside, whose members would hide the module's names.
    let owner: String?
    /// The Swift name of each local in scope.
    private var locals: [String: String] = [:]
    /// Inside a match's arm, each part of the matched value it reads, by the
    /// constant that holds it.
    private var parts: [String: [String: String]] = [:]
    private var taken: Set<String>
    /// Each contract the function needs, by the name of its parameter.
    private var needs: [String: String] = [:]
    /// The variables assigned so far: one that never is must be a `let`.
    private var assigned: Set<String> = []

    init(_ cx: Context, module: String = "", owner: String? = nil) {
        self.cx = cx
        self.module = module
        self.owner = owner
        taken = cx.globalNames
    }

    // MARK: Names

    func type(_ name: String) -> String {
        switch name {
        case "any": "any \(module)Show"
        case "unit": "Void"
        case "int": "Int32"
        case "long": "Int64"
        default: module + cx.typeName(name)
        }
    }

    /// A name of the module's own, qualified where a member of the type the code is
    /// inside would hide it.
    private func global(_ name: String) -> String {
        if module.isEmpty, let owner, cx.isMember(name, of: owner) { return "\(cx.modules.generated).\(name)" }
        return module + name
    }

    /// A new name in this scope, for what the target itself declares.
    mutating func fresh(_ candidate: String) -> String {
        let name = free(candidate, from: taken.union(keywords))
        taken.insert(name)
        return name
    }

    /// Declares a local, and gives its Swift name.
    mutating func declare(_ name: String) -> String {
        let swift = fresh(name)
        bind(name, to: swift)
        return swift
    }

    mutating func bind(_ name: String, to swift: String) {
        locals[name] = swift
        parts[name] = nil
    }

    mutating func declareNeed(_ contract: String) -> String {
        let name = fresh(lowerFirst(contract))
        needs[contract] = name
        return name
    }

    /// Writes a block in braces: what it declares is out of scope after it.
    private mutating func scoped(_ write: (inout Body) -> [String]) -> [String] {
        let (locals, parts, taken) = (locals, parts, taken)
        let lines = write(&self)
        (self.locals, self.parts, self.taken) = (locals, parts, taken)
        return indented(lines)
    }

    // MARK: Values

    /// A local by its Swift name.
    func local(_ name: String) -> String { locals[name] ?? name }

    func value(_ e: Expr) -> Code {
        if let name = e.ref {
            return Code(text: e.kind == "value" ? global(cx.value(name)) : local(name))
        }
        if let part = e.part, let of = e.of {
            if let name = of.local, let constant = parts[name]?[part] { return Code(text: constant) }
            let base = value(of).wrapped
            if cx.types[of.type]?.list != nil {
                if part == "#list length" {
                    let width = cx.types[e.type]?.stored == "long" ? "Int64" : "Int32"
                    return Code(text: "\(type(e.type))(\(width)(\(base).items.count))")
                }
                return Code(text: "\(base).items[0]")
            }
            return Code(text: "\(base).\(cx.part(of.type, part))")
        }
        if let bits = e.double {
            return Code(text: "\(type(e.type))(Swift.Double(bitPattern: \(bits)))")
        }
        if let digits = e.long ?? e.number.map(String.init) {
            if isPrimitive(e.type) { return Code(text: digits, atom: !digits.hasPrefix("-")) }
            return Code(text: "\(type(e.type))(\(digits))")
        }
        if let of = e.convert {
            if cx.types[e.type]?.list != nil {
                return Code(text: "\(type(e.type))(\(value(of).wrapped).items)")
            }
            return Code(text: "\(type(e.type))(\(number(of).text))")
        }
        if let text = e.text { return Code(text: "\(type(e.type))(\(literal(text)))") }
        if let tag = e.tag {
            let name = "\(type(e.type)).\(cx.choice(e.type, tag))"
            let declared = cx.partTypes(e.type, tag: tag).map(\.name)
            if declared.isEmpty { return Code(text: name) }
            return Code(text: "\(name)(\(fields(e.parts ?? [], declared) { cx.choicePart(e.type, tag, $0) }))")
        }
        if let parts = e.parts {
            let declared = (cx.types[e.type]?.parts ?? []).map(\.name)
            return Code(text: "\(type(e.type))(\(fields(parts, declared) { cx.part(e.type, $0) }))")
        }
        if let op = e.call, let left = e.left, let right = e.right {
            if isPrimitive(e.type) {
                // Arithmetic on the primitive itself, inside a conversion: it wraps, as an
                // operation of a type stored as it does.
                if op == "/" { return Code(text: "\(global("divided"))(\(number(left).text), \(number(right).text))") }
                return Code(text: "\(number(left).wrapped) &\(op) \(number(right).wrapped)", atom: false)
            }
            return Code(text: "\(value(left).wrapped) \(op) \(value(right).wrapped)", atom: false)
        }
        if e.compare != nil {
            let (holds, fails) = (cx.choice(e.type, "holds"), cx.choice(e.type, "fails"))
            return Code(text: "\(comparison(e)) ? \(type(e.type)).\(holds) : \(type(e.type)).\(fails)", atom: false)
        }
        if let name = e.apply {
            let given = (e.arguments ?? []).map(value)
            let labels = cx.functions[name].map { cx.labels($0).params } ?? []
            if cx.functions[name]?.method == true, let receiver = given.first {
                return Code(text: "\(receiver.wrapped).\(cx.method(name))(\(labelled(Array(labels.dropFirst()), given.dropFirst().map(\.text))))")
            }
            return Code(text: "\(global(cx.function(name)))(\(labelled(labels, given.map(\.text))))")
        }
        if let items = e.list { return Code(text: "\(type(e.type))([\(items.map { value($0).text }.joined(separator: ", "))])") }
        if let list = e.append, let item = e.item { return Code(text: "\(value(list).wrapped).appending(\(value(item).text))") }
        if let start = e.start, let end = e.end {
            let at = e.at ?? At(line: 0, column: 0)
            return Code(text: "\(type(e.type)).checked(\(value(start).text), \(value(end).text), line: \(at.line), column: \(at.column))")
        }
        return Code(text: "()")
    }

    /// The parts of a value in the order its type declares them, as Swift requires.
    private func fields(_ given: [Field], _ declared: [String], _ label: (String) -> String) -> String {
        declared.compactMap { name in given.first { $0.name == name }.map { "\(label(name)): \(value($0.value).text)" } }.joined(separator: ", ")
    }

    private func comparison(_ e: Expr) -> String {
        guard let op = e.compare, let left = e.left, let right = e.right else { return "true" }
        if cx.types[left.type]?.list != nil {
            return "\(value(left).wrapped).items.isEmpty && \(value(right).wrapped).items.isEmpty"
        }
        return "\(value(left).wrapped) \(op) \(value(right).wrapped)"
    }

    /// A value as the number it is stored as, where a primitive is expected.
    private func number(_ e: Expr) -> Code {
        let code = value(e)
        return isPrimitive(e.type) ? code : Code(text: "\(code.wrapped).value")
    }

    // MARK: Steps

    private mutating func put(_ value: String, _ to: Destination) -> [String] {
        switch to {
        case .constant(let name, let type): return ["let \(name): \(type) = \(value)"]
        case .variable(let name):
            // Swift refuses to assign a variable to itself, and it changes nothing.
            if value == name { return [] }
            assigned.insert(name)
            return ["\(name) = \(value)"]
        case .result: return ["return \(value)"]
        case .nowhere: return ["_ = \(value)"]
        }
    }

    /// A block's steps, then the value it ends with, put where it is wanted.
    mutating func block(_ steps: [Step], _ result: Expr, _ to: Destination) -> [String] {
        var lines: [String] = []
        for (i, s) in steps.enumerated() {
            // A last step that names the result is the result: it needs no name. An
            // answer to check does.
            if i == steps.count - 1, let name = s.binding, result.local == name, !isCheckedAnswer(s) {
                return lines + step(s, to)
            }
            let rest = steps[(i + 1)...]
            let used = s.binding.map { name in rest.contains { reads(name, $0) } || reads(name, result) } ?? false
            lines += bound(s, used: used)
        }
        return lines + put(value(result).text, to)
    }

    private func isCall(_ s: Step) -> Bool { s.value == nil && s.subject == nil && s.over == nil }

    private func isCheckedAnswer(_ s: Step) -> Bool { isCall(s) && s.type.map(cx.guarded.contains) == true }

    /// A step as statements that bind its value, when anything reads it.
    private mutating func bound(_ s: Step, used: Bool) -> [String] {
        let checked = isCheckedAnswer(s)
        guard used || checked else { return step(s, .nowhere) }
        let name = s.binding ?? "_"
        let given = type(s.type ?? "unit")
        // The step cannot read its own name, so it is written before it is bound.
        let swift = fresh(name == "_" ? "answer" : name)
        var lines = step(s, .constant(name: swift, type: given))
        bind(name, to: swift)
        // An answer the platform hands back is checked where it comes in.
        if checked, let type = s.type {
            lines.append("\(global(cx.check(type)))(\(swift), at: \(literal("\(s.contract ?? "").\(s.operation ?? "")")))")
        }
        return lines
    }

    private mutating func step(_ s: Step, _ to: Destination) -> [String] {
        if let over = s.over { return fold(s, over, to) }
        if let subject = s.subject { return match(s, subject, to) }
        if let e = s.value { return put((isPrimitive(s.type ?? "") ? number(e) : value(e)).text, to) }
        let contract = s.contract ?? "", operation = s.operation ?? ""
        let declared = cx.contracts[contract]?.operations.first { $0.name == operation }
        let given = (s.arguments ?? []).map { value($0).text }
        let call = "\(needs[contract] ?? contract).\(cx.operation(contract, operation))(\(labelled(declared.map(cx.labels) ?? [], given)))"
        if case .nowhere = to, declared?.returns == "unit" { return [call] }
        return put(call, to)
    }

    /// The statements that give a destination its value on each branch: a constant
    /// is declared first, and assigned once by whichever branch runs.
    private func branching(_ to: Destination) -> (before: [String], each: Destination) {
        if case .constant(let name, let type) = to { return (["let \(name): \(type)"], .variable(name)) }
        return ([], to)
    }

    /// A match: on a comparison, an `if`; otherwise a `switch`, whose cases bind each
    /// part the arm reads.
    private mutating func match(_ s: Step, _ subject: Expr, _ to: Destination) -> [String] {
        let cx = cx
        let (before, each) = branching(to)
        let arms = s.arms ?? []
        var lines = before
        if subject.compare != nil {
            let test = comparison(subject)
            var branch: [String: [String]] = [:]
            for arm in arms { branch[arm.tag] = scoped { $0.block(arm.steps, arm.result, each) } }
            let holds = branch["holds"] ?? [], fails = branch["fails"] ?? []
            if holds.isEmpty && !fails.isEmpty { return lines + ["if !(\(test)) {"] + fails + ["}"] }
            lines += ["if \(test) {"] + holds
            return lines + (fails.isEmpty ? ["}"] : ["} else {"] + fails + ["}"])
        }
        lines.append("switch \(value(subject).text) {")
        for arm in arms {
            var pattern = ".\(cx.choice(subject.type, arm.tag))"
            let body = scoped { body in
                let declared = cx.partTypes(subject.type, tag: arm.tag)
                // A part that a match around this one already bound is read from there.
                var constants = subject.local.flatMap { body.parts[$0] } ?? [:]
                let known = Set(constants.keys)
                let bindings = declared.map { part -> String in
                    guard !known.contains(part.name), let name = subject.local, arm.steps.contains(where: { reads(name, $0, part: part.name) }) || reads(name, arm.result, part: part.name)
                    else { return "_" }
                    let constant = body.fresh(cx.choicePart(subject.type, arm.tag, part.name))
                    constants[part.name] = constant
                    return "let \(constant)"
                }
                if let name = subject.local, constants.count > known.count {
                    body.parts[name] = constants
                    pattern += "(\(bindings.joined(separator: ", ")))"
                }
                return body.block(arm.steps, arm.result, each)
            }
            lines.append("case \(pattern):")
            lines += body.isEmpty ? indented(["break"]) : body
        }
        if let choices = cx.types[subject.type]?.choices, !choices.allSatisfy({ c in arms.contains { $0.tag == c.tag } }) {
            lines += ["default:", "    Swift.fatalError(\"No arm for the matched tag\")"]
        }
        return lines + ["}"]
    }

    /// A fold: a loop over one variable, the accumulator.
    private mutating func fold(_ s: Step, _ over: Expr, _ to: Destination) -> [String] {
        guard let initial = s.initial, let result = s.result, let item = s.item, let accumulator = s.accumulator else { return [] }
        let steps = s.steps ?? []
        let collection = value(over)
        let start = value(initial).text
        let itemUsed = steps.contains { reads(item, $0) } || reads(item, result)
        var lines: [String] = []

        // What the accumulator was called before the loop comes back after it.
        let (outerLocals, outerParts) = (locals, parts)
        let state = declare(accumulator)
        assigned.remove(state)
        var loop: [String]
        if let itemType = cx.types[over.type]?.range {
            var range = collection.wrapped
            if over.ref == nil {
                range = fresh("range")
                lines.append("let \(range): \(type(over.type)) = \(collection.text)")
            }
            var cursor = "_"
            let body = scoped { body in
                var first: [String] = []
                if itemUsed {
                    cursor = body.fresh("cursor")
                    first = ["let \(body.declare(item)): \(body.type(itemType)) = \(body.type(itemType))(\(cursor))"]
                }
                return first + body.block(steps, result, .variable(state))
            }
            // Not `..<`, which stops on a reversed range the platform handed in.
            loop = ["for \(cursor) in Swift.stride(from: \(range).start.value, to: \(range).end.value, by: 1) {"] + body + ["}"]
        } else {
            var name = "_"
            let body = scoped { body in
                if itemUsed { name = body.declare(item) }
                return body.block(steps, result, .variable(state))
            }
            loop = ["for \(name) in \(collection.wrapped).items {"] + body + ["}"]
        }
        lines.append("\(assigned.contains(state) ? "var" : "let") \(state): \(type(s.type ?? initial.type)) = \(start)")
        lines += loop
        (locals, parts) = (outerLocals, outerParts)
        return lines + put(state, to)
    }
}

/// Whether a type is a primitive itself, as inside a conversion (notebook:
/// reference/conversions).
func isPrimitive(_ type: String) -> Bool { type == "int" || type == "long" }

/// Whether a value reads the local `name`, or, given `part`, that part of it.
func reads(_ name: String, _ e: Expr, part: String? = nil) -> Bool {
    if let part {
        if e.part == part, e.of?.local == name { return true }
    } else if e.local == name {
        return true
    }
    return e.children.contains { reads(name, $0, part: part) }
}

func reads(_ name: String, _ s: Step, part: String? = nil) -> Bool {
    let values = [s.value, s.subject, s.over, s.initial, s.result].compactMap { $0 } + (s.arguments ?? [])
    return values.contains { reads(name, $0, part: part) }
        || (s.steps ?? []).contains { reads(name, $0, part: part) }
        || (s.arms ?? []).contains { arm in arm.steps.contains { reads(name, $0, part: part) } || reads(name, arm.result, part: part) }
}
