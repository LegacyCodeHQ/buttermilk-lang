// Usage: dart run bin/buttermilk_dart.dart <file.json> <directory>
import 'dart:io';

import 'package:buttermilk_dart/target.dart';

void main(List<String> arguments) {
  try {
    run(arguments);
  } on TargetException catch (error) {
    stderr.writeln('error: ${error.message}');
    exitCode = 1;
  } on FileSystemException catch (error) {
    stderr.writeln('error: $error');
    exitCode = 1;
  }
}
