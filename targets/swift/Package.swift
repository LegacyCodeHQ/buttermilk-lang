// swift-tools-version: 6.0
// buttermilk-swift, the Swift target (notebook: targets/swift).
import PackageDescription

let package = Package(
    name: "buttermilk-swift",
    products: [.executable(name: "buttermilk-swift", targets: ["buttermilk-swift"])],
    targets: [
        .target(name: "ButtermilkSwift"),
        .executableTarget(name: "buttermilk-swift", dependencies: ["ButtermilkSwift"]),
        .testTarget(name: "ButtermilkSwiftTests", dependencies: ["ButtermilkSwift"]),
    ]
)
