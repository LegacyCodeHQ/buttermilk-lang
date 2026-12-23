// Buttermilk's names as Dart's (notebook: targets/dart). A name keeps its case;
// one Dart takes, or one already given in the same namespace, gets `_` after it
// until it is free. A name the target makes starts with `$`, which no Buttermilk
// name does.

/// The words Dart never takes as a name, and `when` and `as`, which it reads as its
/// own in a pattern. The others, such as `get` and `late`, are free.
const keywords = {
  'as', 'assert', 'break', 'case', 'catch', 'class', 'const', 'continue', 'default', 'do', 'else', 'enum', 'extends', 'false', //
  'final', 'finally', 'for', 'if', 'in', 'is', 'new', 'null', 'rethrow', 'return', 'super', 'switch', 'this', 'throw', 'true',
  'try', 'var', 'void', 'when', 'while', 'with',
};

/// The type names the generated code writes, which a program's own would hide.
const reservedTypes = {'BoundaryError', 'Comparable', 'Error', 'Function', 'List', 'Never', 'Object', 'Show', 'StateError', 'String'};

/// Gives each Buttermilk name of one namespace a Dart name of its own: the same one
/// every time it is asked, and never one already taken.
class Names {
  final Map<String, String> _given = {};
  final Set<String> taken;

  Names([Set<String> reserved = const {}]) : taken = {...keywords, ...reserved};

  /// The Dart name of [key]: [candidate], or the key itself, freed with `_`.
  String name(String key, [String? candidate]) => _given.putIfAbsent(key, () {
    final name = free(candidate ?? key, taken);
    taken.add(name);
    return name;
  });

  String? operator [](String key) => _given[key];
}

String free(String candidate, Set<String> taken) {
  var name = candidate;
  while (taken.contains(name)) {
    name += '_';
  }
  return name;
}

/// `handle` as `Handle`.
String upperFirst(String name) => name.isEmpty ? name : name[0].toUpperCase() + name.substring(1);

/// `Console` as `console`, `HTTPServer` as `httpServer`, `ID` as `id`.
String lowerFirst(String name) =>
    name.replaceFirstMapped(RegExp(r'^(?:[A-Z]+(?=[A-Z][a-z])|[A-Z]+)'), (m) => m[0]!.toLowerCase());

/// A file's name: `ConsoleImpl` is `console_impl`, `HTTPServer` is `http_server`.
String snake(String name) => name
    .replaceAllMapped(RegExp('([A-Z])([A-Z][a-z])'), (m) => '${m[1]}_${m[2]}')
    .replaceAllMapped(RegExp('([a-z0-9])([A-Z])'), (m) => '${m[1]}_${m[2]}')
    .replaceAll(RegExp('[^A-Za-z0-9_]'), '_')
    .toLowerCase();

/// Text as a Dart string literal.
String literal(String text) => "'${escaped(text)}'";

/// Text as it is written inside a Dart string literal.
String escaped(String text) {
  final out = StringBuffer();
  for (final c in text.runes) {
    out.write(switch (c) {
      0x27 => r"\'",
      0x5c => r'\\',
      0x24 => r'\$',
      0x0a => r'\n',
      0x0d => r'\r',
      0x09 => r'\t',
      < 0x20 || 0x7f => '\\u{${c.toRadixString(16)}}',
      _ => String.fromCharCode(c),
    });
  }
  return out.toString();
}

/// Each line after two spaces.
List<String> indented(Iterable<String> lines) => [for (final line in lines) line.isEmpty ? line : '  $line'];

/// Groups of lines with an empty line between each.
List<String> spaced(Iterable<List<String>> groups) => [
  for (final (i, group) in groups.where((g) => g.isNotEmpty).indexed) ...[if (i > 0) '', ...group],
];
