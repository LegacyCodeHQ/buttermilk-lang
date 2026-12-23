// Buttermilk's names as Swift's (notebook: targets/swift). A name keeps its
// case; one Swift takes, or one already given in the same namespace, gets `_`
// after it until it is free. Buttermilk names have no `_`, so this clashes with
// nothing.

/// Swift's keywords, and the words it could read as one where a name stands. Those
/// it cannot, such as `open` and `get`, are free.
let keywords: Set<String> = [
    "associatedtype", "class", "deinit", "enum", "extension", "fileprivate", "func", "import", "init", "inout", "internal",
    "let", "operator", "private", "precedencegroup", "protocol", "public", "rethrows", "static", "struct",
    "subscript", "typealias", "var", "break", "case", "catch", "continue", "default", "defer", "do", "else", "fallthrough",
    "for", "guard", "if", "in", "repeat", "return", "throw", "switch", "where", "while", "Any", "as", "await", "false", "is",
    "nil", "self", "Self", "super", "throws", "true", "try", "Type", "Protocol", "async", "some", "any", "each",
    "consume", "borrowing", "consuming", "sending",
    "unsafe", "nonisolated", "isolated",
]

/// The type names the generated code writes unqualified, or that would hide what
/// it needs.
let reservedTypes: Set<String> = [
    "Swift", "Foundation", "Int", "Int32", "Int64", "String", "Bool", "Never", "Hashable", "Equatable", "Comparable", "Sendable",
    "Hasher", "AnyObject", "Show",
]

/// Gives each Buttermilk name of one namespace a Swift name of its own: the same
/// one every time it is asked, and never one already taken.
struct Names {
    private var given: [String: String] = [:]
    private(set) var taken: Set<String>

    init(reserved: Set<String> = []) {
        taken = keywords.union(reserved)
    }

    mutating func take(_ swift: String) {
        taken.insert(swift)
    }

    /// The Swift name of `key`: `candidate`, or the key itself, freed with `_`.
    @discardableResult
    mutating func name(_ key: String, as candidate: String? = nil) -> String {
        if let name = given[key] { return name }
        let name = free(candidate ?? key, from: taken)
        taken.insert(name)
        given[key] = name
        return name
    }

    subscript(key: String) -> String? { given[key] }
}

func free(_ candidate: String, from taken: Set<String>) -> String {
    var name = candidate
    while taken.contains(name) { name += "_" }
    return name
}

/// `handle` as `Handle`.
func upperFirst(_ name: String) -> String {
    name.prefix(1).uppercased() + name.dropFirst()
}

/// A contract as the name of a parameter: `Console` is `console`, `HTTPServer`
/// is `httpServer`, `ID` is `id`.
func lowerFirst(_ name: String) -> String {
    let capitals = name.prefix { $0.isUppercase }.count
    let lowered = capitals > 1 && capitals < name.count ? capitals - 1 : capitals
    return name.prefix(lowered).lowercased() + name.dropFirst(lowered)
}

/// A file's stem in upper camel case: `long_values` is `LongValues`.
func upperCamel(_ stem: String) -> String {
    let name = stem.split { !($0.isLetter || $0.isNumber) }.map { upperFirst(String($0)) }.joined()
    return name.first?.isLetter == true ? name : "M" + name
}

/// Text as a Swift string literal.
func literal(_ text: String) -> String {
    "\"" + escaped(text) + "\""
}

/// Text as it is written inside a Swift string literal.
func escaped(_ text: String) -> String {
    var out = ""
    for c in text.unicodeScalars {
        switch c {
        case "\"": out += "\\\""
        case "\\": out += "\\\\"
        case "\n": out += "\\n"
        case "\r": out += "\\r"
        case "\t": out += "\\t"
        case _ where c.value < 0x20 || c.value == 0x7f: out += "\\u{" + String(c.value, radix: 16) + "}"
        default: out.unicodeScalars.append(c)
        }
    }
    return out
}

/// Each line after `indent` levels of four spaces.
func indented(_ lines: [String], _ levels: Int = 1) -> [String] {
    lines.map { $0.isEmpty ? $0 : String(repeating: "    ", count: levels) + $0 }
}
