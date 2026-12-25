// The IR `buttermilk ir` writes (targets/ir.schema.json), read from JSON.
import Foundation

struct PartType: Decodable {
    var name: String
    var type: String
}

struct Choice: Decodable {
    var tag: String
    var parts: [PartType]
}

/// The first value of a range and the one just after its last, as decimal text.
struct Limits: Decodable {
    var from: String
    var until: String
}

struct TypeDecl: Decodable {
    var name: String
    var file: String
    var platform: String?
    /// A range type's item type.
    var range: String?
    /// The primitive it is stored as: int, long or string.
    var stored: String?
    var parts: [PartType]?
    var choices: [Choice]?
    /// A list type's item type.
    var list: String?
    var set: Bool?
    var map: Bool?
    var nonEmpty: Bool?
    var limits: Limits?
}

struct Field: Decodable {
    var name: String
    var value: Expr
}

struct At: Decodable {
    var line: Int
    var column: Int
}

/// A value: exactly one of its kinds, with its type.
final class Expr: Decodable {
    let type: String
    let number: Int64?
    /// Decimal text, so that no reader rounds it.
    let long: String?
    let double: String?
    let text: String?
    let tag: String?
    let parts: [Field]?
    let ref: String?
    /// What `ref` names: a top-level `value`, a `param` or a `local`.
    let kind: String?
    let part: String?
    let of: Expr?
    let call: String?
    let start: Expr?
    let end: Expr?
    let at: At?
    let compare: String?
    let left: Expr?
    let right: Expr?
    let apply: String?
    let arguments: [Expr]?
    let list: [Expr]?
    let append: Expr?
    let item: Expr?
    /// A conversion's value, a number of its type's primitive (notebook: reference/conversions).
    let convert: Expr?

    /// The name of the local or parameter it is, if it is one.
    var local: String? { kind == "value" ? nil : ref }

    /// The values directly inside it.
    var children: [Expr] {
        [of, start, end, left, right, append, item, convert].compactMap { $0 }
            + (parts ?? []).map(\.value) + (list ?? []) + (arguments ?? [])
    }
}

struct Operation: Decodable {
    var type: String
    var file: String
    var op: String
    var primitive: Bool?
    var left: String?
    var right: String?
    var body: Expr?
}

struct Arm: Decodable {
    var tag: String
    var steps: [Step]
    var result: Expr
}

/// A step: a value, a call to a contract's operation, a match or a fold; in a
/// test, also an answer, a call with what it `returns`.
struct Step: Decodable {
    var binding: String?
    var type: String?
    var value: Expr?
    var contract: String?
    var operation: String?
    var arguments: [Expr]?
    var subject: Expr?
    var arms: [Arm]?
    var over: Expr?
    var item: String?
    var itemType: String?
    var accumulator: String?
    var initial: Expr?
    var steps: [Step]?
    var result: Expr?
    var returns: Expr?

    enum CodingKeys: String, CodingKey {
        case binding = "let", subject = "match", over = "for"
        case type, value, contract, operation, arguments, arms, item, itemType, accumulator, initial, steps, result, returns
    }
}

/// A promise: a comparison of two terms, or two promises joined by `and` or `or`.
struct Promise: Decodable {
    var compare: String?
    var left: Term?
    var right: Term?
    var and: [Promise]?
    var or: [Promise]?
}

struct TermPart: Decodable {
    var name: String
    var value: Term
}

/// A value a promise reads.
indirect enum Term: Decodable {
    case param(name: String, parts: [String])
    case query(name: String, arguments: [Term])
    case tag(tag: String, type: String, parts: [TermPart])
    case number(String)
    case text(String)

    enum CodingKeys: String, CodingKey { case param, parts, query, arguments, tag, type, number, text }

    init(from decoder: any Decoder) throws {
        let c = try decoder.container(keyedBy: CodingKeys.self)
        if let name = try c.decodeIfPresent(String.self, forKey: .param) {
            self = .param(name: name, parts: try c.decodeIfPresent([String].self, forKey: .parts) ?? [])
        } else if let name = try c.decodeIfPresent(String.self, forKey: .query) {
            self = .query(name: name, arguments: try c.decodeIfPresent([Term].self, forKey: .arguments) ?? [])
        } else if let tag = try c.decodeIfPresent(String.self, forKey: .tag) {
            self = .tag(tag: tag, type: try c.decode(String.self, forKey: .type), parts: try c.decodeIfPresent([TermPart].self, forKey: .parts) ?? [])
        } else if let text = try? c.decode(String.self, forKey: .number) {
            self = .number(text)
        } else if let number = try c.decodeIfPresent(Int64.self, forKey: .number) {
            self = .number(String(number))
        } else {
            self = .text(try c.decode(String.self, forKey: .text))
        }
    }
}

struct ContractOp: Decodable {
    var name: String
    var params: [PartType]
    var returns: String
    var promises: [Promise]
    var assumes: [String]
}

struct Contract: Decodable {
    var name: String
    var file: String
    var operations: [ContractOp]
}

struct ValueDecl: Decodable {
    var name: String
    var file: String
    var type: String
    var value: Expr
}

struct Function: Decodable {
    var name: String
    var entry: Bool
    var at: At
    var params: [PartType]
    var result: String
    var needs: [String]
    var steps: [Step]
    var returnValue: Expr
    /// Whether it is a type's function, `Money.doubled`: a method of its first parameter.
    var method: Bool
    var file: String
}

struct Test: Decodable {
    var name: String
    var steps: [Step]
    var call: Expr
}

struct SourceFile: Decodable {
    var name: String
}

struct Program: Decodable {
    var version: String
    var source: String
    var files: [SourceFile]
    var types: [TypeDecl]
    var operations: [Operation]
    var contracts: [Contract]
    var values: [ValueDecl]
    var functions: [Function]
    var tests: [Test]
}

/// The IR version this target reads.
let irVersion = "0.0.0"

struct TargetError: Error, CustomStringConvertible {
    var description: String
}

func readProgram(_ data: Data) throws -> Program {
    struct Version: Decodable { var version: String }
    do {
        let decoder = JSONDecoder()
        // The version first: another one may not have the shape this target knows.
        let version = try decoder.decode(Version.self, from: data).version
        if version != irVersion {
            throw TargetError(description: "IR version \"\(version)\" is not one buttermilk-swift reads: it reads \"\(irVersion)\"")
        }
        return try decoder.decode(Program.self, from: data)
    } catch let error as DecodingError {
        throw TargetError(description: "not an IR file: \(error)")
    }
}
