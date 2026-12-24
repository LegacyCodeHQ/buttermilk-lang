// tests/: a program, rewritten on every run, with a recorder for each contract a
// test reaches and a runner that runs each test, printing what
// `buttermilk-reference` prints (notebook: reference/tests). It names what
// generated/ declares by its prefix, `$p.Meters`, and starts its own names with
// `$`, so none of them meets one of the program's.
import 'body.dart';
import 'context.dart';
import 'generate.dart';
import 'ir.dart';
import 'names.dart';

/// A call as a literal that shows it: `'Console.print(${value.show()})'`.
String callText(String name, Iterable<String> values) => "'$name(${values.map((v) => '\${$v.show()}').join(', ')})'";

Files runner(Program p) {
  final cx = Context(p), prefix = r'$p.';
  final tested = [for (final t in p.tests) if (cx.functions[t.call.apply] case final f?) (t, f)];
  final needed = {for (final (_, f) in tested) ...f.needs};
  final recorders = [
    for (final c in p.contracts.where((c) => needed.contains(c.name)))
      [
        'class ${c.name}\$Recorder implements $prefix${cx.type(c.name)} {',
        ...indented(
          spaced([
            ['/// What a test answers each call to a query with, by the call.', 'final Map<String, \$p.Show> \$answers;', '${c.name}\$Recorder(this.\$answers);'],
            for (final o in c.operations)
              () {
                final call = callText('${c.name}.${o.name}', [for (var i = 0; i < o.params.length; i++) '\$$i']);
                return [
                  '@override',
                  '${signature(cx, c, o, prefix: prefix, name: (i) => '\$$i')} {',
                  if (o.returns == 'unit')
                    "  \$record($call);"
                  else ...[
                    '  final \$call = $call;',
                    r'  $record($call);',
                    "  return (\$answers[\$key(\$call)] ?? (throw StateError('\${\$call} has no answer'))) as $prefix${cx.type(o.returns)};",
                  ],
                  '}',
                ];
              }(),
          ]),
        ),
        '}',
      ],
  ];
  final runs = [
    for (final (t, f) in tested)
      () {
        final body = Body(cx, prefix: prefix), lines = <String>[];
        for (final (i, s) in t.steps.indexed) {
          if (s.returns case final returns?) {
            lines.add('\$answers[\$key(${callText('${s.contract}.${s.operation}', s.arguments.map((a) => body.value(a).wrapped))})] = ${body.value(returns).text};');
          } else if ((s.binding, s.value) case (final name?, final e?)) {
            // A test may name a value it never reads.
            final used = t.call.reads(name) || t.steps.skip(i + 1).any((u) => u.reads(name) || (u.returns?.reads(name) ?? false));
            final value = body.value(e).text;
            if (used) lines.add('final ${body.type(s.type)} ${body.declare(name)} = $value;');
          }
        }
        final given = [for (var i = 0; i < f.params.length; i++) '\$$i'];
        return [
          'void \$${t.name}() {',
          ...indented([
            if (t.steps.any((s) => s.returns != null)) 'final \$answers = <String, \$p.Show>{};',
            ...lines,
            for (final (i, q) in f.params.indexed) 'final ${body.type(q.type)} \$$i = ${body.value(t.call.arguments[i]).text};',
            'print(${literal('test ${t.name}')});',
            '\$record(${callText(f.name, given)});',
            'final \$result = $prefix${cx.function(f.name)}(${[
              for (final n in f.needs) '$n\$Recorder(${t.steps.any((s) => s.returns != null) ? r'$answers' : 'const {}'})',
              ...given,
            ].join(', ')});',
            r"$record('returns ${$result.show()}');",
          ]),
          '}',
        ];
      }(),
  ];
  return {
    'pubspec.yaml': pubspec('# ${generatedHeader(p.source)}', cx.tests, {cx.package: '../generated'}),
    'bin/${cx.tests}.dart':
        spaced([
          [
            '// ${generatedHeader(p.source)}',
            '// Runs each test, recording each call to a contract (notebook: reference/tests).',
            if (tested.isNotEmpty) "import 'package:${cx.package}/${cx.package}.dart' as \$p;",
          ],
          if (tested.isNotEmpty) [r"void $record(String text) => print('  $text');"],
          if (p.contracts.any((c) => needed.contains(c.name) && c.operations.any((o) => o.returns != 'unit')))
            [r'''String $key(String call) => call.replaceAll('double("9223372036854775808")', 'double("0")');'''],
          ...recorders,
          ...runs,
          ['void main() {', for (final (t, _) in tested) '  \$${t.name}();', '}'],
        ]).join('\n') +
        '\n',
  };
}
