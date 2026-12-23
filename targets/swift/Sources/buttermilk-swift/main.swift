// Usage: buttermilk-swift <file.json> <directory>
import ButtermilkSwift
import Foundation

do {
    try run(Array(CommandLine.arguments.dropFirst()))
} catch {
    FileHandle.standardError.write(Data("error: \(error)\n".utf8))
    exit(1)
}
