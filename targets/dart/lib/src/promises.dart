// agent/bin/promises.dart: each promise of each platform's operation, checked
// against the agent's implementation (notebook: reference/promises), rewritten on
// every run. For each promise it tries every sequence of earlier calls to the
// platform, shortest first, then the operation with each sample of its arguments,
// and reads the promise through the queries; the first sequence that breaks it is
// the shortest, and is reported, blaming the implementation.
import 'body.dart';
import 'context.dart';
import 'generate.dart';
import 'ir.dart';
import 'names.dart';
import 'promise_text.dart';
import 'runner.dart';

/// Every way to pick one of each, at most [limit].
List<List<String>> _combinations(Iterable<List<String>> choices, int limit) => choices.fold([[]], (rows, values) {
  return [
    for (final row in rows)
      for (final v in values) [...row, v],
  ].take(limit).toList();
});

class _Writer {
  final Context cx;
  final Contract contract;
  final Body body;
  _Writer(this.cx, this.contract) : body = Body(cx, prefix: r'$p.');

  /// Sample values of a type, as Dart: each choice, a few of each other type.
  List<String> samples(String type, [int depth = 0]) {
    final t = cx.types[type];
    if (type == 'any') return ["\$Number('0')"];
    if (depth > 3 || t == null) return [];
    final name = body.type(type);
    List<List<String>> combined(List<PartType> parts) =>
        _combinations(parts.map((q) => samples(q.type, depth + 1).take(2).toList()), 4);
    if (t.choices case final choices?) {
      return [
        for (final c in choices)
          for (final row in combined(c.parts)) body.choice(type, c.tag, {for (final (i, q) in c.parts.indexed) q.name: row[i]}).text,
      ];
    }
    if (t.parts case final parts?) {
      return [
        for (final row in combined(parts)) '$name(${[for (final (i, q) in parts.indexed) '${cx.part(type, q.name)}: ${row[i]}'].join(', ')})',
      ];
    }
    if (t.list case final item?) return ['$name([])', for (final v in samples(item, depth + 1).take(1)) '$name([$v])'];
    if (t.limits case final l?) {
      final from = BigInt.parse(l.from), next = from + BigInt.one;
      return ['$name($from)', if (next < BigInt.parse(l.until)) '$name($next)'];
    }
    return switch (t.stored) {
      'string' => ["$name('a')", "$name('b')"],
      null => [],
      _ => ['$name(0)', '$name(1)'],
    };
  }

  /// Every combination of sample arguments for an operation, at most eight.
  List<List<String>> argumentSets(ContractOp o) => _combinations(o.params.map((q) => samples(q.type)), 8);

  /// One call of an operation, `text` and `run` of a step or a target, with its
  /// arguments bound to `$0`, `$1`.
  List<String> call(ContractOp o, List<String> values, String kind, [List<String> more = const []]) {
    final names = [for (var i = 0; i < values.length; i++) '\$$i'];
    return [
      '() {',
      ...indented([
        for (final (i, v) in values.indexed) 'final ${body.type(o.params[i].type)} \$$i = $v;',
        'return $kind<${body.type(contract.name)}>(',
        '  ${callText(o.name, names)},',
        '  (\$it) => \$it.${cx.operation(contract.name, o.name)}(${names.join(', ')}),',
        ...indented(more),
        ');',
      ]),
      '}(),',
    ];
  }

  /// A term as Dart that evaluates it, asking the implementation's queries and noting
  /// what each answered.
  String term(ContractOp o, Term t) {
    switch (t) {
      case ParamTerm(:final name, :final parts):
        final i = o.params.indexWhere((q) => q.name == name);
        var code = '\$$i', type = o.params[i].type;
        for (final part in parts) {
          code += '.${cx.part(type, part)}';
          type = cx.types[type]!.parts!.firstWhere((q) => q.name == part).type;
        }
        return code;
      case QueryTerm(:final name, :final arguments):
        final given = [for (final a in arguments) term(o, a)];
        return '\$seen.ask(${callText(name, given)}, \$it.${cx.operation(contract.name, name)}(${given.join(', ')}))';
      case TagTerm(:final tag, :final type, :final parts):
        return body.choice(type, tag, {for (final MapEntry(:key, :value) in parts.entries) key: term(o, value)}).text;
      case NumberTerm(:final digits):
        return "\$Number('$digits')";
      case TextTerm(:final text):
        return '\$Text(${literal(text)})';
    }
  }

  String condition(ContractOp o, Promise p) {
    if (p.and.isNotEmpty) return '(${p.and.map((q) => condition(o, q)).join(' && ')})';
    if (p.or.isNotEmpty) return '(${p.or.map((q) => condition(o, q)).join(' || ')})';
    final left = term(o, p.left!), right = term(o, p.right!);
    return switch (p.compare) {
      '==' => '$left.show() == $right.show()',
      '!=' => '$left.show() != $right.show()',
      final op => 'int.parse($left.show()) $op int.parse($right.show())',
    };
  }
}

/// agent/bin/promises.dart. With nothing promised, it says so and passes.
String promiseTests(Program p) {
  final cx = Context(p);
  final head =
      '// ${generatedHeader(p.source)}\n'
      "// Checks what each platform's operation promises against the implementation in\n"
      '// agent/lib/ (notebook: reference/promises): dart run ${cx.agent}:promises.\n'
      '// It runs the implementation itself.\n';
  final promised = p.contracts.where((c) => c.operations.any((o) => o.promises.isNotEmpty)).toList();
  if (promised.isEmpty) return "$head\nvoid main() => print('nothing to check: no operation promises anything');\n";
  final checks = [
    for (final c in promised)
      () {
        final w = _Writer(cx, c), platform = w.body.type(c.name);
        return [
          'final \$steps${c.name} = <\$Step<$platform>>[',
          for (final o in c.operations)
            for (final values in w.argumentSets(o)) ...indented(w.call(o, values, r'$Step')),
          '];',
          for (final o in c.operations)
            for (final promise in o.promises) ...[
              '\$check<$platform>(',
              ...indented([
                '${literal('${c.name}.${o.name}')},',
                '${literal(promiseText(promise))},',
                '${literal('agent/lib/${cx.implementationFile(c.name)} (${cx.implementation(c.name)}.${cx.operation(c.name, o.name)})')},',
                '${cx.implementation(c.name)}.new,',
                '\$steps${c.name},',
                '[',
                for (final values in w.argumentSets(o))
                  ...indented(w.call(o, values, r'$Target', ['(\$it, \$seen) => ${w.condition(o, promise)},'])),
                '],',
              ]),
              ');',
            ],
        ];
      }(),
  ];
  return '$head'
      "import 'dart:io';\n\n"
      "import 'package:${cx.package}/${cx.package}.dart' as \$p;\n"
      '${promised.map((c) => "import 'package:${cx.agent}/${cx.implementationFile(c.name)}';\n").join()}\n'
      '$_harness\nvoid main() {\n${indented(spaced(checks)).join('\n')}\n\n'
      '  if (\$broken > 0) {\n    exitCode = 1;\n  } else {\n    print(\'every promise holds: \${\$checked} checked\');\n  }\n}\n';
}

const _harness = r'''
/// How long a sequence of earlier calls is tried, and how many trials each promise
/// gets at most.
const $depth = 2;
const $trials = 20000;

int $checked = 0;
int $broken = 0;

/// A call to the platform, made before the operation whose promise is checked.
class $Step<P> {
  final String text;
  final void Function(P) run;

  $Step(this.text, this.run);
}

/// The operation with one sample of its arguments, and its promise read after it.
class $Target<P> extends $Step<P> {
  final bool Function(P, $Seen) holds;

  $Target(super.text, super.run, this.holds);
}

/// What the queries answered while a promise was read.
class $Seen {
  final List<String> lines = [];

  A ask<A extends $p.Show>(String query, A answer) {
    lines.add('$query -> ${answer.show()}');
    return answer;
  }
}

/// A number a promise reads, shown as Buttermilk shows one.
class $Number implements $p.Show {
  final String digits;

  $Number(this.digits);

  @override
  String show() => digits;
}

/// Text a promise reads.
class $Text implements $p.Show {
  final String text;

  $Text(this.text);

  @override
  String show() => $p.$showText(text);
}

/// Every sequence of steps of each length up to `$depth`, shortest first.
Iterable<List<$Step<P>>> $sequences<P>(List<$Step<P>> steps) sync* {
  var level = [<$Step<P>>[]];
  yield* level;
  for (var length = 1; length <= $depth; length++) {
    level = [
      for (final before in level)
        for (final step in steps) [...before, step],
    ];
    yield* level;
  }
}

/// Runs one sequence and the operation, then reads the promise: `null` when it
/// holds, else what went wrong.
String? $attempt<P>(P it, List<$Step<P>> before, $Target<P> target, $Seen seen) {
  try {
    for (final step in before) {
      step.run(it);
    }
    target.run(it);
    return target.holds(it, seen) ? null : 'it does not hold';
  } catch (error) {
    return 'the implementation threw: $error';
  }
}

/// Checks one promise, and reports the first sequence that breaks it.
void $check<P>(String operation, String promise, String blamed, P Function() make, List<$Step<P>> steps, List<$Target<P>> targets) {
  if (targets.isEmpty) {
    return;
  }
  $checked++;
  var tried = 0;
  for (final before in $sequences(steps)) {
    for (final target in targets) {
      if (tried++ >= $trials) {
        return;
      }
      final seen = $Seen();
      final failure = $attempt(make(), before, target, seen);
      if (failure == null) {
        continue;
      }
      $broken++;
      print('PromiseBroken: $operation broke its promise');
      print('  promise: once it has run, $promise');
      print('  blaming: the implementation, $blamed');
      print('  calls:');
      for (final (i, step) in [...before, target].indexed) {
        print('    ${i + 1}. ${step.text}');
      }
      if (seen.lines.isNotEmpty) {
        print('  then:');
      }
      for (final line in seen.lines) {
        print('    $line');
      }
      print('  so: $failure');
      print('  (assuming the promise is right; if it cannot be kept, tell whoever wrote it)');
      return;
    }
  }
}
''';
