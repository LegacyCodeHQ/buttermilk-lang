// Tests for buttermilk-dart (notebook: targets/dart): what it writes from a given
// IR. Running what it writes against the reference is check.sh. They use no
// package, so that nothing is downloaded: dart test/target_test.dart
import 'dart:convert';
import 'dart:io';

import 'package:buttermilk_dart/src/context.dart';
import 'package:buttermilk_dart/src/generate.dart';
import 'package:buttermilk_dart/src/ir.dart';
import 'package:buttermilk_dart/src/names.dart';
import 'package:buttermilk_dart/target.dart';

typedef Part = Map<String, Object?>;

const _at = {'line': 1, 'column': 1};

Part stored(String name, [Part more = const {}]) => {'name': name, 'builtin': false, 'file': 'points', 'stored': 'int', ...more};
Part type(String name, Part more) => {'name': name, 'builtin': false, 'file': 'points', ...more};
Part part(String name, [String type = 'Meters']) => {'name': name, 'type': type};

/// A program's IR; a section left out is empty.
String ir({String source = 'points.bm', String version = '0.0.0', List<Part> types = const [], List<Part> values = const [], List<Part> functions = const []}) => jsonEncode({
  'version': version,
  'source': source,
  'files': [{'name': 'points'}],
  'types': [stored('Meters'), stored('ExitCode'), ...types],
  'operations': <Part>[],
  'contracts': <Part>[],
  'values': values,
  'functions': functions,
  'tests': <Part>[],
});

Part function(String name, {List<Part> params = const [], String result = 'Meters', bool entry = false, bool method = false, List<Part> steps = const [], required Part returns}) => {
  'name': name, 'entry': entry, 'method': method, 'at': _at, 'file': 'points', 'params': params, 'result': result, 'needs': <String>[], 'steps': steps, 'returnValue': returns, //
};

Part value(String name, Part expr) => {'name': name, 'type': 'Meters', 'at': _at, 'file': 'points', 'value': expr};
Part ref(String name, [String kind = 'param', String type = 'Meters']) => {'ref': name, 'kind': kind, 'type': type};
Part number(int n, [String type = 'Meters']) => {'number': n, 'type': type};
Part sum(Part left, Part right) => {'call': '+', 'kind': 'primitive', 'type': 'Meters', 'left': left, 'right': right};

String generated({List<Part> types = const [], List<Part> values = const [], List<Part> functions = const []}) =>
    generate(readProgram(ir(types: types, values: values, functions: functions))).values.join('\n');

void expect(bool holds, String otherwise) {
  if (!holds) throw StateError(otherwise);
}

void same(Object? actual, Object? wanted) => expect('$actual' == '$wanted', 'got $actual, not $wanted');

void has(String text, List<String> wanted) {
  for (final want in wanted) {
    expect(text.contains(want), 'missing:\n$want\nin:\n$text');
  }
}

void refused(void Function() run) {
  try {
    run();
  } on TargetException {
    return;
  }
  throw StateError('it is not refused');
}

final tests = <String, void Function()>{
  'an IR version it does not know is refused': () {
    refused(() => readProgram(ir(version: '0.1.0')));
    refused(() => readProgram('[]'));
    refused(() => readProgram('{'));
  },
  'names Dart takes get an underscore': () {
    final src = generated(
      types: [stored('Object'), type('Pair', {'parts': [part('default'), part('show'), part('get')]})],
      values: [value('in', number(1)), value('late', number(2))],
      functions: [function('main', result: 'ExitCode', entry: true, returns: number(0, 'ExitCode'))],
    );
    has(src, [
      'final class Object_ implements', 'final Meters default_;', 'final Meters show_;', 'final Meters get;', //
      'final Meters in_ = Meters(1);', 'final Meters late = Meters(2);', 'ExitCode main_() {',
      r"'(default = ${default_.show()}, show = ${show_.show()}, get = ${get.show()})'",
    ]);
  },
  'a local never hides what the library declares': () {
    final src = generated(
      values: [value('start', number(1))],
      functions: [
        function('twice', params: [part('start'), part('_')], steps: [{'let': 'twice', 'type': 'Meters', 'at': _at, 'value': ref('start')}], returns: sum(ref('twice', 'local'), ref('start', 'value'))),
      ],
    );
    has(src, ['Meters twice(Meters start_, Meters _) {\n  final Meters twice_ = start_;\n  return twice_ + start;\n}']);
  },
  "a method reaches past its type's own names": () {
    final src = generated(
      types: [type('Box', {'parts': [part('size')]})],
      values: [value('size', number(1))],
      functions: [
        function('Box.grown', params: [part('box', 'Box')], method: true, returns: sum({'part': 'size', 'of': ref('box', 'param', 'Box'), 'type': 'Meters'}, ref('size', 'value'))),
      ],
    );
    has(src, [r"import '../points.dart' as $program;", '  Meters grown() {\n    return this.size + \$program.size;\n  }\n']);
  },
  'only choices without parts are an enum': () {
    final src = generated(types: [
      type('Door', {'choices': [{'tag': 'open', 'parts': <Part>[]}, {'tag': 'default', 'parts': <Part>[]}]}),
      type('Mode', {'choices': [{'tag': 'on', 'parts': [part('size')]}, {'tag': 'off', 'parts': <Part>[]}]}),
      stored('ModeOn'),
    ]);
    has(src, ["  open('open'), default_('default');", 'sealed class Mode implements Show', 'const factory Mode.on({required Meters size}) = ModeOn_;', 'const factory Mode.off() = ModeOff;']);
  },
  'a match inside a match on the same value reads what the first bound': () {
    final mode = ref('mode', 'param', 'Mode');
    Part match(String name, List<Part> steps, Part result) => {
      'let': name, 'type': 'Meters', 'at': _at, 'match': mode, //
      'arms': [{'tag': 'on', 'steps': steps, 'result': result}, {'tag': 'off', 'steps': <Part>[], 'result': number(0)}],
    };
    final inner = match('inner', [], {'part': 'size', 'of': mode, 'type': 'Meters'});
    final src = generated(
      types: [type('Mode', {'choices': [{'tag': 'on', 'parts': [part('size')]}, {'tag': 'off', 'parts': <Part>[]}]})],
      functions: [function('size', params: [part('mode', 'Mode')], steps: [match('outer', [inner], ref('inner', 'local'))], returns: ref('outer', 'local'))],
    );
    has(src, ['    case ModeOn(size: final size_):\n      switch (mode) {\n        case ModeOn():\n          return size_;\n']);
  },
  "a part named as the other side of `==` is still this one's": () {
    has(generated(types: [type('Pair', {'parts': [part('other')]})]), ['other is Pair && this.other == other.other;']);
  },
  'a limit past the type is not compared': () {
    final src = generated(types: [stored('Count', {'limits': {'from': '0', 'until': '2147483648'}})]);
    has(src, ['if (checked.value < 0) {']);
    expect(!generated().contains(r'void $check'), 'a program without ranges has a check');
  },
  'text is escaped': () => same(literal('a\'"\\\n\u0000\$b'), r"""'a\'"\\\n\u{0}\$b'"""),
  'packages are named after the program': () {
    Context named(String source) => Context(readProgram(ir(source: source)));
    same(named('app/long_values.bm').package, 'long_values');
    same(named('switch.bm').package, 'switch_');
    same(named('switch.bm').tests, 'switch_tests');
  },
  "a contract's name becomes a parameter's and a file's": () {
    same(['Console', 'HTTPServer', 'ID'].map(lowerFirst).toList(), ['console', 'httpServer', 'id']);
    same(['ConsoleImpl', 'HTTPServerImpl'].map(snake).toList(), ['console_impl', 'http_server_impl']);
  },
  "a run rewrites its own folders and never the agent's": () {
    final folder = Directory.systemTemp.createTempSync('buttermilk-dart');
    try {
      File at(String name) => File('${folder.path}/$name');
      void write([List<Part> functions = const []]) {
        at('ir.json').writeAsStringSync(ir(functions: functions));
        run([at('ir.json').path, '${folder.path}/out']);
      }

      final entries = [
        function('main', result: 'ExitCode', entry: true, returns: number(0, 'ExitCode')),
        function('handle', entry: true, returns: number(0)),
      ];
      write();
      expect(!at('out/agent/bin/main.dart').existsSync(), 'a program without main has a main.dart');
      at('out/generated/lib/src/old.dart').writeAsStringSync('old');
      at('out/agent/lib/handle.dart')
        ..createSync(recursive: true)
        ..writeAsStringSync('mine');
      at('out/agent/bin/promises.dart').writeAsStringSync('old');
      at('out/pubspec.yaml').writeAsStringSync('mine');
      Link(at('out/generated/lib/link.dart').path).createSync(at('out/agent/lib/handle.dart').path);
      write(entries);
      final names = Directory(at('out/generated/lib').path).listSync(recursive: true).whereType<File>().map((f) => f.uri.pathSegments.last).toList()..sort();
      same(names, ['builtin.dart', 'points.dart', 'points.dart']);
      same(at('out/agent/lib/handle.dart').readAsStringSync(), 'mine');
      same(at('out/pubspec.yaml').readAsStringSync(), 'mine');
      has(at('out/agent/bin/main.dart').readAsStringSync(), ['exitCode = fromExitCode(points.main_());']);
      has(at('out/agent/bin/promises.dart').readAsStringSync(), ['nothing to check']);
    } finally {
      folder.deleteSync(recursive: true);
    }
  },
};

void main() {
  tests.forEach((name, test) {
    try {
      test();
      print('✓ $name');
    } catch (error) {
      print('✗ $name: $error');
      exitCode = 1;
    }
  });
}
