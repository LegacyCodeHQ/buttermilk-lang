/// buttermilk-dart: the Dart target (notebook: targets/dart).
///
/// Reads the IR `buttermilk ir` writes and writes a Dart workspace (notebook:
/// targets, Generated and agent code): generated/, everything written in
/// Buttermilk, and tests/, a recorder for each contract and a runner, both
/// rewritten on every run; and agent/, the agent's, each file written only when
/// missing, but for its promises' tests.
library;

import 'dart:io';

import 'src/agent.dart';
import 'src/generate.dart';
import 'src/ir.dart';
import 'src/promises.dart';
import 'src/runner.dart';

export 'src/ir.dart' show TargetException;

void run(List<String> arguments) {
  if (arguments.length != 2) throw TargetException('usage: buttermilk_dart <file.json> <directory>');
  final [input, out] = arguments;
  final program = readProgram(File(input).readAsStringSync());
  _regenerate('$out/generated', generate(program));
  _regenerate('$out/tests', runner(program));
  _writeOnce('$out/pubspec.yaml', workspace(program));
  agentFiles(program).forEach((name, text) => _writeOnce('$out/agent/$name', text));
  _write('$out/agent/bin/promises.dart', promiseTests(program));
  final review = reviewFile(program);
  if (review != null) {
    _write('$out/review.md', review);
  } else if (_exists('$out/review.md')) {
    File('$out/review.md').deleteSync();
  }
}

FileSystemEntityType _kind(String path) => FileSystemEntity.typeSync(path, followLinks: false);

bool _exists(String path) => _kind(path) != FileSystemEntityType.notFound;

/// Writes a file. A link in its place is replaced, never followed.
void _write(String path, String text) {
  final file = File(path);
  if (_kind(path) == FileSystemEntityType.link) Link(path).deleteSync();
  if (_exists(path) && file.readAsStringSync() == text) return;
  file.parent.createSync(recursive: true);
  file.writeAsStringSync(text);
}

void _writeOnce(String path, String text) {
  if (!_exists(path)) _write(path, text);
}

/// Makes a folder the target owns hold these files and nothing else, but for what
/// Dart's own tools keep there. A link in it is removed, never followed.
void _regenerate(String folder, Files files) {
  if (_kind(folder) == FileSystemEntityType.link) Link(folder).deleteSync();
  final directory = Directory(folder)..createSync(recursive: true);
  final expected = {for (final name in files.keys) '$folder/$name'};
  for (final entity in directory.listSync(recursive: true, followLinks: false)) {
    if (entity.path.startsWith('$folder/.dart_tool')) continue;
    if (entity is Link || entity is File && !expected.contains(entity.path)) entity.deleteSync();
  }
  files.forEach((name, text) => _write('$folder/$name', text));
}
