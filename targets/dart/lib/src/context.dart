// What every file the target writes needs to know of the program: the Dart name of
// each thing Buttermilk declares, and which types hold a value with a range.
import 'ir.dart';
import 'names.dart';

class Context {
  final Program program;
  final Map<String, TypeDecl> types;
  final Map<String, Contract> contracts;
  final Map<String, Fn> functions;

  /// The packages: `points`, `points_tests`, `points_agent`.
  late final String package, tests, agent;

  final Names _types = Names(reservedTypes);

  /// The library's functions and values, which share one namespace. `main` is Dart's.
  final Names _globals = Names({'main', 'override'});

  /// Each type's parts, choices and methods: what is in scope inside it.
  final Map<String, Names> _members = {};
  final Map<String, Names> _operations = {};

  /// The types whose values hold, at any depth, a value of a type with a range.
  late final Set<String> guarded = _findGuarded();

  Context(this.program)
    : types = {for (final t in program.types) t.name: t},
      contracts = {for (final c in program.contracts) c.name: c},
      functions = {for (final f in program.functions) f.name: f} {
    final file = program.source.split('/').last;
    final stem = file.endsWith('.bm') ? file.substring(0, file.length - 3) : file;
    package = free(stem, keywords);
    tests = '${stem}_tests';
    agent = '${stem}_agent';

    for (final t in program.types) {
      _types.name(t.name);
    }
    for (final c in program.contracts) {
      _types.name(c.name);
    }
    // Each choice's class, after every name the program gives.
    for (final t in program.types.where((t) => !t.isEnum)) {
      for (final c in t.choices ?? const <Choice>[]) {
        _types.name('${t.name}.${c.tag}', type(t.name) + upperFirst(c.tag));
      }
    }

    // Entry points first: they are what an application calls.
    for (final f in program.functions.where((f) => f.entry)) {
      _globals.name('fn ${f.name}', f.name);
    }
    for (final f in program.functions.where((f) => !f.entry && !f.method)) {
      _globals.name('fn ${f.name}', f.name);
    }
    for (final v in program.values) {
      _globals.name('value ${v.name}', v.name);
    }

    for (final t in program.types) {
      final space = Names({'show', 'value', 'items', 'values', 'index', 'appending', 'checked', 'compareTo', 'hashCode', 'runtimeType', 'toString', 'noSuchMethod'});
      if (t.range != null) {
        space.name('start');
        space.name('end');
      }
      for (final p in t.parts ?? const <PartType>[]) {
        space.name(p.name);
      }
      for (final c in t.choices ?? const <Choice>[]) {
        space.name('choice ${c.tag}', c.tag);
        // A choice's class has its type's methods, so no part takes the name of one.
        for (final p in c.parts) {
          space.name('part ${p.name}', p.name);
        }
      }
      _members[t.name] = space;
    }
    for (final f in program.functions.where((f) => f.method)) {
      _members[f.owner]?.name('fn ${f.ownName}', f.ownName);
    }
    for (final c in program.contracts) {
      final space = Names({'hashCode', 'runtimeType', 'toString', 'noSuchMethod'});
      for (final o in c.operations) {
        space.name(o.name);
      }
      _operations[c.name] = space;
    }
  }

  /// Every name the library declares that a local would hide.
  Set<String> get globalNames => _globals.taken;

  /// A type's or a contract's name.
  String type(String name) => _types[name] ?? name;
  String function(String name) => _globals['fn $name'] ?? name;
  String value(String name) => _globals['value $name'] ?? name;
  String check(String type) => '\$check$type';
  String method(Fn f) => _members[f.owner]?['fn ${f.ownName}'] ?? f.ownName;

  /// A part of a type with parts, or an end of a range.
  String part(String type, String part) => _members[type]?[part] ?? part;
  String choice(String type, String tag) => _members[type]?['choice $tag'] ?? tag;
  String choiceClass(String type, String tag) => _types['$type.$tag'] ?? tag;
  String choicePart(String type, String part) => _members[type]?['part $part'] ?? part;
  String operation(String contract, String name) => _operations[contract]?[name] ?? name;

  /// Whether [name] means something of its own inside the type [owner].
  bool isMember(String name, String owner) => _members[owner]?.taken.contains(name) ?? false;

  /// A contract's implementation, and its file.
  String implementation(String contract) => '${contract}Impl';
  String implementationFile(String contract) => '${snake('${contract}Impl')}.dart';

  /// What names the package where it is imported, which no operation of a contract
  /// may hide.
  String get prefix => free(package, {for (final c in program.contracts) ..._operations[c.name]!.taken});

  Set<String> _findGuarded() {
    final guarded = {
      for (final t in program.types)
        if (t.limits != null || t.isSet || t.isMap) t.name,
    };
    for (var changed = true; changed;) {
      changed = false;
      for (final t in program.types.where((t) => !guarded.contains(t.name))) {
        final inside = [
          for (final p in t.parts ?? const <PartType>[]) p.type,
          for (final c in t.choices ?? const <Choice>[])
            for (final p in c.parts) p.type,
          if (t.range case final item?) item,
          if (t.list case final item?) item,
        ];
        if (inside.any(guarded.contains)) changed = guarded.add(t.name);
      }
    }
    return guarded;
  }
}

/// Whether a type is a primitive itself, as inside a conversion (notebook:
/// reference/conversions).
bool isPrimitive(String type) => type == 'int' || type == 'long';
