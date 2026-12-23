// agent/: the agent's package. Each file is written only when it is not there: a
// placeholder for each contract's implementation and each entry point's
// conversions, which the analyzer accepts and which throws when run before it is
// written.
import 'body.dart';
import 'context.dart';
import 'generate.dart';
import 'ir.dart';
import 'names.dart';

String _written(Program p) => 'Written by buttermilk-dart from ${p.source}, once: yours from now on.';

/// The workspace's pubspec.yaml, written once: the three packages.
String workspace(Program p) =>
    '# ${_written(p)}\n'
    '# generated/ and tests/ are rewritten on every run; agent/ is yours.\n'
    'name: ${Context(p).agent.replaceFirst(RegExp(r'_agent$'), '_workspace')}\n'
    'publish_to: none\nenvironment:\n  sdk: ^3.7.0\nworkspace:\n  - generated\n  - tests\n  - agent\n';

/// Every file of agent/, each written only where none is.
Files agentFiles(Program p) {
  final cx = Context(p), points = cx.prefix, prefix = '$points.';
  final import = "import 'package:${cx.package}/${cx.package}.dart' as $points;";
  String placeholder(String what) => 'throw UnimplementedError(${literal('$what is not written yet')});';
  final files = <String, String>{
    'pubspec.yaml': pubspec('# ${_written(p)}', cx.agent, {cx.package: '../generated'}),
    for (final c in p.contracts)
      'lib/${cx.implementationFile(c.name)}': [
        '// ${_written(p)}',
        '// Implement the contract `${c.name}`, $prefix${cx.type(c.name)}: Buttermilk calls it, and you decide what it does.'
            '${c.operations.any((o) => o.promises.isNotEmpty || o.assumes.isNotEmpty) ? ' Keep what each operation promises and assumes: its interface says what.' : ''}',
        import,
        '',
        'final class ${cx.implementation(c.name)} implements $prefix${cx.type(c.name)} {',
        ...indented(
          spaced([
            for (final o in c.operations)
              ['@override', '${signature(cx, c, o, prefix: prefix)} {', '  ${placeholder('${c.name}.${o.name}')}', '}'],
          ]),
        ),
        '}',
        '',
      ].join('\n'),
  };
  bool converts(String type, Set<String> directions) => directions.contains(cx.types[type]?.platform);
  for (final f in p.functions.where((f) => f.entry && f.name != 'main')) {
    final entry = cx.function(f.name), name = upperFirst(entry), body = Body(cx, prefix: prefix);
    final conversions = [
      for (final (i, q) in f.params.indexed)
        if (converts(q.type, {'in', 'in out'}))
          ['${body.type(q.type)} to${name}Arg${i + 1}(Object? incoming) {', '  ${placeholder('to${name}Arg${i + 1}')}', '}'],
      if (converts(f.result, {'out', 'in out'}))
        ['Object? from${name}Result(${body.type(f.result)} result) {', '  ${placeholder('from${name}Result')}', '}'],
    ];
    var file = 'lib/${snake(entry)}.dart';
    while (files.containsKey(file)) {
      file = file.replaceFirst('.dart', '_.dart');
    }
    files[file] = [
      '// ${_written(p)}',
      '// Call $prefix$entry (${p.source}, line ${f.line}) from your platform: turn what comes in into its parameters, and what it returns into what goes out.',
      if (conversions.isNotEmpty) ...[import, '', ...spaced(conversions)],
      '',
    ].join('\n');
  }
  if (p.main case final f?) {
    final body = Body(cx, prefix: prefix), q = f.params.firstOrNull;
    files['bin/main.dart'] = [
      '// ${_written(p)}',
      '// It starts the program: $prefix${cx.function(f.name)} (${p.source}, line ${f.line}) gets each contract\'s implementation and the arguments, and its exit code is the process\'s. Write the conversions.',
      "import 'dart:io';",
      '',
      import,
      for (final n in f.needs) "import 'package:${cx.agent}/${cx.implementationFile(n)}';",
      '',
      if (q != null) ...['${body.type(q.type)} to${q.type}(List<String> incoming) {', '  ${placeholder('to${q.type}')}', '}', ''],
      'int from${f.result}(${body.type(f.result)} result) {',
      '  ${placeholder('from${f.result}')}',
      '}',
      '',
      'void main(List<String> arguments) {',
      '  exitCode = from${f.result}($prefix${cx.function(f.name)}(${[
        for (final n in f.needs) '${cx.implementation(n)}()',
        if (q != null) 'to${q.type}(arguments)',
      ].join(', ')}));',
      '}',
      '',
    ].join('\n');
  }
  return files;
}

/// review.md: each operation's assumptions, which nothing can check, with the file
/// and method a reviewer reads; `null` when no operation assumes anything.
String? reviewFile(Program p) {
  final cx = Context(p);
  final items = [
    for (final c in p.contracts)
      for (final o in c.operations)
        for (final a in o.assumes)
          '## ${c.name}.${o.name}\n\n'
              '- read: `agent/lib/${cx.implementationFile(c.name)}`, method `${cx.operation(c.name, o.name)}` of `${cx.implementation(c.name)}`\n'
              '- check that it holds: $a\n',
  ];
  if (items.isEmpty) return null;
  return '# Review\n\n'
      "Written by buttermilk-dart from ${p.source} on every run. Each item is an assumption of a platform's operation that nothing can "
      "check: read the implementation it names and confirm it holds. Everything else is checked by the verifier, the promises' tests or "
      "the tests' snapshots.\n\n${items.join('\n')}";
}
