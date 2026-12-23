// Promises written as Buttermilk writes them, for comments and reports.

func text(_ t: Term) -> String {
    switch t {
    case .param(let name, let parts): ([name] + parts).joined(separator: ".")
    case .query(let name, let arguments): "\(name)(\(arguments.map(text).joined(separator: ", ")))"
    case .tag(let tag, _, let parts):
        parts.isEmpty ? tag : "\(tag)(\(parts.map { "\($0.name) = \(text($0.value))" }.joined(separator: ", ")))"
    case .number(let n): n
    case .text(let s): literal(s)
    }
}

func text(_ p: Promise) -> String {
    if let both = p.and { return both.map(text).joined(separator: " and ") }
    if let either = p.or { return either.map(text).joined(separator: " or ") }
    guard let left = p.left, let right = p.right else { return "" }
    return "\(text(left)) \(p.compare ?? "") \(text(right))"
}

/// What an operation promises and assumes, as comment lines.
func promisesComment(_ o: ContractOp) -> [String] {
    o.promises.map { "/// Promises: once it has run, \(text($0)). Its tests check this." }
        + o.assumes.map { "/// Assumes: \($0). Nothing can check this; a reviewer reads the implementation for it." }
}
