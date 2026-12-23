// Promises written as Buttermilk writes them, for comments and reports.
import 'dart:convert';

import 'ir.dart';

String termText(Term t) => switch (t) {
  ParamTerm(:final name, :final parts) => [name, ...parts].join('.'),
  QueryTerm(:final name, :final arguments) => '$name(${arguments.map(termText).join(', ')})',
  TagTerm(:final tag, :final parts) =>
    parts.isEmpty ? tag : '$tag(${[for (final MapEntry(:key, :value) in parts.entries) '$key = ${termText(value)}'].join(', ')})',
  NumberTerm(:final digits) => digits,
  // JSON quotes text as Buttermilk does.
  TextTerm(:final text) => jsonEncode(text),
};

String promiseText(Promise p) {
  if (p.and.isNotEmpty) return p.and.map(promiseText).join(' and ');
  if (p.or.isNotEmpty) return p.or.map(promiseText).join(' or ');
  return '${termText(p.left!)} ${p.compare} ${termText(p.right!)}';
}

/// What an operation promises and assumes, as comment lines.
List<String> promisesComment(ContractOp o) => [
  for (final p in o.promises) '/// Promises: once it has run, ${promiseText(p)}. Its tests check this.',
  for (final a in o.assumes) '/// Assumes: $a. Nothing can check this; a reviewer reads the implementation for it.',
];
