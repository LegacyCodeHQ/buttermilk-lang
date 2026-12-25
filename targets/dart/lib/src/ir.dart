// The IR `buttermilk ir` writes (targets/ir.schema.json), read from JSON.
import 'dart:convert';

/// Why the target stops: its arguments, or an IR it does not read.
class TargetException implements Exception {
  final String message;
  TargetException(this.message);

  @override
  String toString() => message;
}

/// The IR version this target reads.
const irVersion = '0.0.0';

typedef Json = Map<String, Object?>;

extension on Json {
  String text(String key) => this[key] as String? ?? '';
  bool flag(String key) => this[key] == true;
  T? opt<T>(String key, T Function(Json) read) => this[key] == null ? null : read(this[key] as Json);
  List<T>? optList<T>(String key, T Function(Json) read) => (this[key] as List<Object?>?)?.map((e) => read(e as Json)).toList();
  List<T> list<T>(String key, T Function(Json) read) => optList(key, read) ?? [];
  List<String> texts(String key) => (this[key] as List<Object?>? ?? []).cast<String>().toList();
}

class PartType {
  final String name, type;
  PartType(Json j) : name = j.text('name'), type = j.text('type');
}

class Choice {
  final String tag;
  final List<PartType> parts;
  Choice(Json j) : tag = j.text('tag'), parts = j.list('parts', PartType.new);
}

class TypeDecl {
  final String name, file;
  final String? platform;

  /// A range type's item type, and a list type's.
  final String? range, list;
  final bool isSet, isMap, nonEmpty;

  /// The primitive it is stored as: int, long or string.
  final String? stored;
  final List<PartType>? parts;
  final List<Choice>? choices;

  /// The first value of a type with a range and the one just after its last, as decimal text.
  final ({String from, String until})? limits;
  TypeDecl(Json j)
    : name = j.text('name'),
      file = j.text('file'),
      platform = j['platform'] as String?,
      range = j['range'] as String?,
      list = j['list'] as String?,
      isSet = j['set'] == true,
      isMap = j['map'] == true,
      nonEmpty = j['nonEmpty'] == true,
      stored = j['stored'] as String?,
      parts = j.optList('parts', PartType.new),
      choices = j.optList('choices', Choice.new),
      limits = j.opt('limits', (l) => (from: l.text('from'), until: l.text('until')));

  /// Whether it has choices and none has parts, so that it is an `enum`.
  bool get isEnum => choices != null && choices!.every((c) => c.parts.isEmpty);
}

class Field {
  final String name;
  final Expr value;
  Field(Json j) : name = j.text('name'), value = Expr(j['value'] as Json);
}

/// A value: exactly one of its kinds, with its type.
class Expr {
  final String type;

  /// A number of either width, as decimal text.
  final String? digits, doubleBits;
  final String? text, tag, ref, kind, part, call, compare, apply;
  final List<Field>? parts;
  final Expr? of, left, right, start, end, append, item, convert;
  final List<Expr>? list;
  final List<Expr> arguments;
  final int line, column;
  Expr(Json j)
    : type = j.text('type'),
      doubleBits = j['double'] as String?,
      digits = j['long'] as String? ?? (j['number'] as int?)?.toString(),
      text = j['text'] as String?,
      tag = j['tag'] as String?,
      ref = j['ref'] as String?,
      kind = j['kind'] as String?,
      part = j['part'] as String?,
      call = j['call'] as String?,
      compare = j['compare'] as String?,
      apply = j['apply'] as String?,
      parts = j.optList('parts', Field.new),
      of = j.opt('of', Expr.new),
      left = j.opt('left', Expr.new),
      right = j.opt('right', Expr.new),
      start = j.opt('start', Expr.new),
      end = j.opt('end', Expr.new),
      append = j.opt('append', Expr.new),
      item = j.opt('item', Expr.new),
      convert = j.opt('convert', Expr.new),
      list = j.optList('list', Expr.new),
      arguments = j.list('arguments', Expr.new),
      line = (j['at'] as Json?)?['line'] as int? ?? 0,
      column = (j['at'] as Json?)?['column'] as int? ?? 0;

  /// The name of the local or parameter it is, if it is one.
  String? get local => kind == 'value' ? null : ref;

  /// Whether it reads the local [name], or, given [part], that part of it.
  bool reads(String name, [String? part]) {
    if (part == null ? local == name : this.part == part && of?.local == name) return true;
    return [of, left, right, start, end, append, item, convert].nonNulls.any((e) => e.reads(name, part)) ||
        (parts ?? const []).any((f) => f.value.reads(name, part)) ||
        (list ?? const []).any((e) => e.reads(name, part)) ||
        arguments.any((e) => e.reads(name, part));
  }
}

class Operation {
  final String type, file, op, left, right;

  /// What a defined one computes; a primitive one has none.
  final Expr? body;
  Operation(Json j)
    : type = j.text('type'),
      file = j.text('file'),
      op = j.text('op'),
      left = j.text('left'),
      right = j.text('right'),
      body = j.opt('body', Expr.new);
}

class Arm {
  final String tag;
  final List<Step> steps;
  final Expr result;
  Arm(Json j) : tag = j.text('tag'), steps = j.list('steps', Step.new), result = Expr(j['result'] as Json);

  bool reads(String name, [String? part]) => steps.any((s) => s.reads(name, part)) || result.reads(name, part);
}

/// A step: a value, a call to a contract's operation, a match or a fold; in a
/// test, also an answer, a call with what it [returns].
class Step {
  final String? binding;
  final String type, contract, operation, item, accumulator;
  final Expr? value, subject, over, initial, result, returns;
  final List<Expr> arguments;
  final List<Arm> arms;
  final List<Step> steps;
  Step(Json j)
    : binding = j['let'] as String?,
      type = j.text('type'),
      contract = j.text('contract'),
      operation = j.text('operation'),
      item = j.text('item'),
      accumulator = j.text('accumulator'),
      value = j.opt('value', Expr.new),
      subject = j.opt('match', Expr.new),
      over = j.opt('for', Expr.new),
      initial = j.opt('initial', Expr.new),
      result = j.opt('result', Expr.new),
      returns = j.opt('returns', Expr.new),
      arguments = j.list('arguments', Expr.new),
      arms = j.list('arms', Arm.new),
      steps = j.list('steps', Step.new);

  bool get isCall => value == null && subject == null && over == null;

  bool reads(String name, [String? part]) =>
      [value, subject, over, initial, result].nonNulls.any((e) => e.reads(name, part)) ||
      arguments.any((e) => e.reads(name, part)) ||
      steps.any((s) => s.reads(name, part)) ||
      arms.any((a) => a.reads(name, part));
}

/// A promise: a comparison of two terms, or two promises joined by `and` or `or`.
class Promise {
  final String compare;
  final Term? left, right;
  final List<Promise> and, or;
  Promise(Json j)
    : compare = j.text('compare'),
      left = j.opt('left', Term.read),
      right = j.opt('right', Term.read),
      and = j.list('and', Promise.new),
      or = j.list('or', Promise.new);
}

/// A value a promise reads.
sealed class Term {
  static Term read(Json j) => switch (j) {
    {'param': final String name} => ParamTerm(name, j.texts('parts')),
    {'query': final String name} => QueryTerm(name, j.list('arguments', read)),
    {'tag': final String tag} => TagTerm(tag, j.text('type'), {for (final p in j.list('parts', (p) => p)) p.text('name'): read(p['value'] as Json)}),
    {'number': final Object number} => NumberTerm('$number'),
    _ => TextTerm(j.text('text')),
  };
}

class ParamTerm extends Term {
  final String name;
  final List<String> parts;
  ParamTerm(this.name, this.parts);
}

class QueryTerm extends Term {
  final String name;
  final List<Term> arguments;
  QueryTerm(this.name, this.arguments);
}

class TagTerm extends Term {
  final String tag, type;
  final Map<String, Term> parts;
  TagTerm(this.tag, this.type, this.parts);
}

class NumberTerm extends Term {
  final String digits;
  NumberTerm(this.digits);
}

class TextTerm extends Term {
  final String text;
  TextTerm(this.text);
}

class ContractOp {
  final String name, returns;
  final List<PartType> params;
  final List<Promise> promises;
  final List<String> assumes;
  ContractOp(Json j)
    : name = j.text('name'),
      returns = j.text('returns'),
      params = j.list('params', PartType.new),
      promises = j.list('promises', Promise.new),
      assumes = j.texts('assumes');
}

class Contract {
  final String name, file;
  final List<ContractOp> operations;
  Contract(Json j) : name = j.text('name'), file = j.text('file'), operations = j.list('operations', ContractOp.new);
}

class ValueDecl {
  final String name, file, type;
  final Expr value;
  ValueDecl(Json j) : name = j.text('name'), file = j.text('file'), type = j.text('type'), value = Expr(j['value'] as Json);
}

class Fn {
  final String name, result, file;
  final bool entry;

  /// Whether it is a type's function, `Money.doubled`: a method of its first parameter.
  final bool method;
  final int line;
  final List<PartType> params;
  final List<String> needs;
  final List<Step> steps;
  final Expr returnValue;
  Fn(Json j)
    : name = j.text('name'),
      result = j.text('result'),
      file = j.text('file'),
      entry = j.flag('entry'),
      method = j.flag('method'),
      line = (j['at'] as Json?)?['line'] as int? ?? 0,
      params = j.list('params', PartType.new),
      needs = j.texts('needs'),
      steps = j.list('steps', Step.new),
      returnValue = Expr(j['returnValue'] as Json);

  /// The type a method is of, and its own name.
  String get owner => method ? name.substring(0, name.indexOf('.')) : '';
  String get ownName => name.substring(name.indexOf('.') + 1);
}

class Test {
  final String name;
  final List<Step> steps;
  final Expr call;
  Test(Json j) : name = j.text('name'), steps = j.list('steps', Step.new), call = Expr(j['call'] as Json);
}

class Program {
  final String source;
  final List<String> files;
  final List<TypeDecl> types;
  final List<Operation> operations;
  final List<Contract> contracts;
  final List<ValueDecl> values;
  final List<Fn> functions;
  final List<Test> tests;
  Program(Json j)
    : source = j.text('source'),
      files = j.list('files', (f) => f.text('name')),
      types = j.list('types', TypeDecl.new),
      operations = j.list('operations', Operation.new),
      contracts = j.list('contracts', Contract.new),
      values = j.list('values', ValueDecl.new),
      functions = j.list('functions', Fn.new),
      tests = j.list('tests', Test.new);

  /// The program's `main`, if it has one.
  Fn? get main => functions.where((f) => f.entry && f.name == 'main').firstOrNull;
}

Program readProgram(String text) {
  try {
    final json = jsonDecode(text) as Json;
    if (json['version'] != irVersion) {
      throw TargetException('IR version "${json['version']}" is not one buttermilk-dart reads: it reads "$irVersion"');
    }
    return Program(json);
  } on FormatException catch (error) {
    throw TargetException('not an IR file: ${error.message}');
  } on TypeError catch (error) {
    throw TargetException('not an IR file: $error');
  }
}
