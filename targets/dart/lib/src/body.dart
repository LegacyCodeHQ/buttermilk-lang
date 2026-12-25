// Values and steps as Dart: what a function, an operation, a top-level value or a
// test computes. A match and a fold are statements, so each step is written to put
// its value where it is wanted.
import 'context.dart';
import 'ir.dart';
import 'names.dart';

/// Where a step's value goes.
sealed class Destination {
  const Destination();
}

/// A new constant: `final Type name = …`.
class Constant extends Destination {
  final String type, name;
  const Constant(this.type, this.name);
}

/// A variable or a constant already declared: `name = …`.
class Variable extends Destination {
  final String name;
  const Variable(this.name);
}

/// The function's result: `return …`.
class Result extends Destination {
  const Result();
}

/// Nowhere. It is still computed: a division by zero must stop.
class Nowhere extends Destination {
  const Nowhere();
}

/// Dart code for a value: [atom] when a member or an operator can follow it without
/// parentheses.
class Code {
  final String text;
  final bool atom;
  const Code(this.text, {this.atom = true});

  String get wrapped => atom ? text : '($text)';
}

class Body {
  final Context cx;

  /// What names from generated/ start with: nothing inside it, its import's prefix,
  /// `$p.`, outside.
  final String prefix;

  /// The type the code is inside, whose members would hide the library's names.
  final String? owner;

  /// The Dart name of each local in scope.
  Map<String, String> _locals = {};

  /// Inside a match's arm, each part of the matched value it reads, by the constant
  /// that holds it.
  Map<String, Map<String, String>> _parts = {};
  Set<String> _taken;

  /// Each contract the function needs, by the name of its parameter.
  final Map<String, String> _needs = {};

  Body(this.cx, {this.prefix = '', this.owner}) : _taken = {...keywords, ...cx.globalNames};

  String type(String name) => switch (name) {
    'any' => '${prefix}Show',
    'unit' => 'void',
    'int' || 'long' => 'int',
    _ => prefix + cx.type(name),
  };

  /// A name of the library's own, through the library where a member of the type the
  /// code is inside would hide it.
  String _global(String name) => owner != null && cx.isMember(name, owner!) ? '\$program.$name' : prefix + name;

  /// A new name in this scope, for what the target itself declares.
  String fresh(String candidate) {
    final name = free(candidate, _taken);
    _taken.add(name);
    return name;
  }

  /// Declares a local, and gives its Dart name.
  String declare(String name) {
    final dart = fresh(name);
    bind(name, dart);
    return dart;
  }

  void bind(String name, String dart) {
    _locals[name] = dart;
    _parts.remove(name);
  }

  String declareNeed(String contract) => _needs[contract] = fresh(lowerFirst(contract));

  /// Writes a block in braces: what it declares is out of scope after it.
  List<String> _scoped(List<String> Function() write) {
    final (locals, parts, taken) = (_locals, _parts, _taken);
    _locals = {...locals};
    _parts = {...parts};
    _taken = {...taken};
    final lines = write();
    _locals = locals;
    _parts = parts;
    _taken = taken;
    return indented(lines);
  }

  String local(String name) => _locals[name] ?? name;

  Code value(Expr e) {
    if (e.ref case final name?) return Code(e.kind == 'value' ? _global(cx.value(name)) : local(name));
    if ((e.part, e.of) case (final part?, final of?)) {
      if (_parts[of.local]?[part] case final constant?) return Code(constant);
      final base = value(of).wrapped;
      if (cx.types[of.type]?.list != null) {
        if (part == '#list length') return Code('${type(e.type)}($base.items.length)');
        return Code('$base.items[0]');
      }
      return Code('$base.${cx.part(of.type, part)}');
    }
    if (e.doubleBits case final bits?) {
      final hex = BigInt.parse(bits).toRadixString(16);
      return Code('${type(e.type)}(${prefix}\$doubleFromBits(0x$hex))');
    }
    if (e.digits case final digits?) {
      return isPrimitive(e.type) ? Code(digits, atom: !digits.startsWith('-')) : Code('${type(e.type)}($digits)');
    }
    if (e.convert case final of?) {
      if (cx.types[e.type]?.list != null) return Code('${type(e.type)}(${value(of).wrapped}.items)');
      return Code('${type(e.type)}(${_number(of).text})');
    }
    if (e.text case final text?) return Code('${type(e.type)}(${literal(text)})');
    if (e.tag case final tag?) return choice(e.type, tag, {for (final f in e.parts ?? const <Field>[]) f.name: value(f.value).text});
    if (e.parts case final parts?) {
      return Code('${type(e.type)}(${[for (final f in parts) '${cx.part(e.type, f.name)}: ${value(f.value).text}'].join(', ')})');
    }
    if ((e.call, e.left, e.right) case (final op?, final left?, final right?)) {
      if (isPrimitive(e.type)) return Code(arithmetic(op, _number(left).wrapped, _number(right).wrapped, e.type, prefix));
      return Code('${value(left).wrapped} ${dartOperator(op)} ${value(right).wrapped}', atom: false);
    }
    if (e.compare != null) {
      return Code('${_comparison(e)} ? ${choice(e.type, 'holds', const {}).text} : ${choice(e.type, 'fails', const {}).text}', atom: false);
    }
    if (e.apply case final name?) {
      final given = [for (final a in e.arguments) value(a)];
      final f = cx.functions[name];
      if (f != null && f.method) return Code('${given.first.wrapped}.${cx.method(f)}(${given.skip(1).map((c) => c.text).join(', ')})');
      return Code('${_global(cx.function(name))}(${given.map((c) => c.text).join(', ')})');
    }
    if (e.list case final items?) return Code('${type(e.type)}([${items.map((i) => value(i).text).join(', ')}])');
    if ((e.append, e.item) case (final list?, final item?)) return Code('${value(list).wrapped}.appending(${value(item).text})');
    if ((e.start, e.end) case (final start?, final end?)) {
      return Code('${type(e.type)}.checked(${value(start).text}, ${value(end).text}, line: ${e.line}, column: ${e.column})');
    }
    throw TargetException('a value of no known kind, of type ${e.type}');
  }

  /// A choice with its parts, each already written.
  Code choice(String type, String tag, Map<String, String> parts) {
    final name = '${this.type(type)}.${cx.choice(type, tag)}';
    if (cx.types[type]?.isEnum ?? false) return Code(name);
    return Code('$name(${[for (final MapEntry(:key, :value) in parts.entries) '${cx.choicePart(type, key)}: $value'].join(', ')})');
  }

  String _comparison(Expr e) {
    final left = e.left!, right = e.right!;
    if (cx.types[left.type]?.list != null) {
      return '${value(left).wrapped}.items.isEmpty && ${value(right).wrapped}.items.isEmpty';
    }
    return '${value(left).wrapped} ${e.compare} ${value(right).wrapped}';
  }

  /// A value as the number it is stored as, where a primitive is expected.
  Code _number(Expr e) {
    final code = value(e);
    return isPrimitive(e.type) ? code : Code('${code.wrapped}.value');
  }

  List<String> _put(String value, Destination to) => switch (to) {
    Constant(:final type, :final name) => ['final $type $name = $value;'],
    // A variable assigned to itself does not change.
    Variable(:final name) => value == name ? const [] : ['$name = $value;'],
    Result() => ['return $value;'],
    Nowhere() => ['$value;'],
  };

  /// A block's steps, then the value it ends with, put where it is wanted.
  List<String> block(List<Step> steps, Expr result, Destination to) {
    final lines = <String>[];
    for (final (i, s) in steps.indexed) {
      final name = s.binding;
      // A last step that names the result is the result: it needs no name. An answer
      // to check does.
      if (i == steps.length - 1 && name != null && result.local == name && !_isCheckedAnswer(s)) return lines..addAll(_step(s, to));
      lines.addAll(_bound(s, name != null && (steps.skip(i + 1).any((t) => t.reads(name)) || result.reads(name))));
    }
    return lines..addAll(_put(value(result).text, to));
  }

  bool _isCheckedAnswer(Step s) => s.isCall && cx.guarded.contains(s.type);

  /// A step as statements that bind its value, when anything reads it.
  List<String> _bound(Step s, bool used) {
    final checked = _isCheckedAnswer(s);
    if (!used && !checked) return _step(s, const Nowhere());
    final name = s.binding ?? '_';
    // The step cannot read its own name, so it is written before it is bound.
    final dart = fresh(name == '_' ? r'$answer' : name);
    final lines = _step(s, Constant(type(s.type), dart));
    bind(name, dart);
    return [
      ...lines,
      // An answer the platform hands back is checked where it comes in.
      if (checked) '$prefix${cx.check(s.type)}($dart, ${literal('${s.contract}.${s.operation}')});',
    ];
  }

  List<String> _step(Step s, Destination to) {
    if (s.over case final over?) return _fold(s, over, to);
    if (s.subject case final subject?) return _match(s, subject, to);
    if (s.value case final e?) return _put((isPrimitive(s.type) ? _number(e) : value(e)).text, to);
    return _put('${_needs[s.contract]}.${cx.operation(s.contract, s.operation)}(${s.arguments.map((a) => value(a).text).join(', ')})', to);
  }

  /// A match: on a comparison, an `if`; otherwise a `switch`, whose cases bind each
  /// part the arm reads. A constant is declared first, and assigned once by
  /// whichever branch runs.
  List<String> _match(Step s, Expr subject, Destination to) {
    final each = to is Constant ? Variable(to.name) : to;
    final lines = [if (to is Constant) 'final ${to.type} ${to.name};'];
    if (subject.compare != null) {
      List<String> branch(String tag) => [
        for (final arm in s.arms.where((a) => a.tag == tag)) ..._scoped(() => block(arm.steps, arm.result, each)),
      ];
      final test = _comparison(subject), holds = branch('holds'), fails = branch('fails');
      if (holds.isEmpty && fails.isNotEmpty) return lines..addAll(['if (!($test)) {', ...fails, '}']);
      return lines..addAll(['if ($test) {', ...holds, if (fails.isNotEmpty) ...['} else {', ...fails], '}']);
    }
    final declared = cx.types[subject.type]!;
    final name = subject.local;
    lines.add('switch (${value(subject).text}) {');
    for (final arm in s.arms) {
      final patterns = <String>[];
      final body = _scoped(() {
        if (name != null) {
          // A part that a match around this one already bound is read from there.
          final known = {...?_parts[name]};
          for (final p in declared.choices!.firstWhere((c) => c.tag == arm.tag).parts) {
            if (known.containsKey(p.name) || !arm.reads(name, p.name)) continue;
            final field = cx.choicePart(subject.type, p.name), constant = fresh(field);
            known[p.name] = constant;
            patterns.add(field == constant ? ':final $field' : '$field: final $constant');
          }
          _parts[name] = known;
        }
        return block(arm.steps, arm.result, each);
      });
      final pattern =
          declared.isEnum
              ? '${type(subject.type)}.${cx.choice(subject.type, arm.tag)}'
              : '$prefix${cx.choiceClass(subject.type, arm.tag)}(${patterns.join(', ')})';
      lines.addAll(['  case $pattern:', ...indented(body.isEmpty ? ['  break;'] : body)]);
    }
    return lines..add('}');
  }

  /// A fold: a loop over one variable, the accumulator.
  List<String> _fold(Step s, Expr over, Destination to) {
    final start = value(s.initial!).text;
    final itemUsed = s.steps.any((t) => t.reads(s.item)) || s.result!.reads(s.item);
    final item = cx.types[over.type]!.range;
    final lines = <String>[];
    var collection = value(over).wrapped;
    if (item != null && over.ref == null) {
      final range = fresh(r'$range');
      lines.add('final $range = $collection;');
      collection = range;
    }
    // What the accumulator was called before the loop comes back after it.
    final (locals, parts) = ({..._locals}, {..._parts});
    final state = declare(s.accumulator);
    lines.add('var $state = $start;');
    var head = '';
    final body = _scoped(() {
      final first = <String>[];
      if (item != null) {
        final cursor = fresh(r'$cursor');
        head = 'for (var $cursor = $collection.start.value; $cursor < $collection.end.value; $cursor++) {';
        if (itemUsed) first.add('final ${declare(s.item)} = ${type(item)}($cursor);');
      } else {
        head = 'for (final ${itemUsed ? declare(s.item) : '_'} in $collection.items) {';
      }
      return [...first, ...block(s.steps, s.result!, Variable(state))];
    });
    lines.addAll([head, ...body, '}']);
    _locals = locals;
    _parts = parts;
    return lines..addAll(_put(state, to));
  }
}

/// Dart's operator for an operation: `/` gives a `double`, so a division is `~/`.
String dartOperator(String op) => op == '/' ? '~/' : op;

/// An operation on two numbers, which wraps at the width of the primitive [stored],
/// as Java's `int` and `long` do. Dart's own `int` has a `long`'s.
String arithmetic(String op, String left, String right, String stored, [String prefix = '']) {
  final result = op == '/' ? '$prefix\$divided($left, $right)' : '($left $op $right)';
  return stored == 'int' ? '$result.toSigned(32)' : result;
}
