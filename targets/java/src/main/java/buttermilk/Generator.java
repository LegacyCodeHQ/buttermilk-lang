package buttermilk;

import buttermilk.Ir.Arm;
import buttermilk.Ir.Choice;
import buttermilk.Ir.Contract;
import buttermilk.Ir.ContractOp;
import buttermilk.Ir.Expr;
import buttermilk.Ir.Field;
import buttermilk.Ir.Function;
import buttermilk.Ir.Operation;
import buttermilk.Ir.Param;
import buttermilk.Ir.PartType;
import buttermilk.Ir.Program;
import buttermilk.Ir.Step;
import buttermilk.Ir.TypeDecl;
import buttermilk.Ir.ValueDecl;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

/**
 * Writes the Java program for an IR (notebook: targets/java), into two folders
 * (notebook: targets, Generated and agent code): generated/, one file for each type, as
 * Java has it, Program.java, Meters.java, Console.java, Show.java; and agent/, a
 * placeholder for each contract's implementation, `ConsoleImpl`, and each entry point's
 * wiring, `Main`, `Handle`, which the agent then owns.
 */
final class Generator {
  private record Reference(String kind, String name) {}

  private Map<Reference, String> refinements = Map.of();
  /** The IR version this target reads. */
  static final String VERSION = "0.0.0";

  /** Names Java takes for a value, parameter or part, and names the program needs. */
  private static final Set<String> RESERVED =
      Set.of(
          "abstract", "assert", "boolean", "break", "byte", "case", "catch", "char", "class",
          "const", "continue", "default", "do", "double", "else", "enum", "extends", "final",
          "finally", "float", "for", "goto", "if", "implements", "import", "instanceof", "int",
          "interface", "long", "native", "new", "package", "private", "protected", "public",
          "return", "short", "static", "strictfp", "super", "switch", "synchronized", "this",
          "throw", "throws", "transient", "try", "void", "volatile", "while", "true", "false",
          "null", "var", "yield", "record", "sealed", "permits", "when",
          // Methods every record has, which a part's accessor would override.
          "toString", "hashCode", "equals", "getClass", "notify", "notifyAll", "wait", "clone",
          "finalize",
          // The program's own names.
          "main", "args", "java", "show",
          // tests/TestRunner.java names generated/ by its package.
          "generated", "answers");

  /** Thrown for an IR this target does not read. */
  static final class Refused extends Exception {
    private static final long serialVersionUID = 1L;

    Refused(String message) {
      super(message);
    }
  }

  private final Program program;
  /** What a name from generated/ starts with: nothing inside it, `generated.` in tests/. */
  private String pkg = "";
  private final Map<String, TypeDecl> types = new HashMap<>();
  private final Set<String> typeNames = new HashSet<>();
  /** Names the program takes for a value: each contract's parameter of `main`. */
  private final Set<String> reserved = new HashSet<>(RESERVED);
  /**
   * Type names the program writes itself: `Program`, `Show`, each implementation, and
   * each entry point's class in agent/, `Main`, `Handle`.
   */
  private final Set<String> reservedTypes = new HashSet<>(Set.of("Program", "Show"));
  /** The class of each top-level value's and function's file: `Shop` for `shop.bm`. */
  private final Map<String, String> owners = new HashMap<>();
  /** The class being written, whose own values and functions need no class before them. */
  private String current = "";

  /**
   * The class a `.bm` file's values and functions are in, named after the file:
   * `Shop` for `shop.bm`, `StdLists` for `std.lists`; `Program` when the IR names no
   * files. One named like a type, a contract, `Show`, an implementation or an entry
   * point's class in agent/ gets `_` after it: `money.bm`, declaring `Money`, is
   * `Money_`.
   */
  private String fileClass(String file) {
    if (program.files() == null || program.files().isEmpty()) {
      return "Program";
    }
    StringBuilder b = new StringBuilder();
    for (String part : file.split("[._]")) {
      if (!part.isEmpty()) {
        b.append(Character.toUpperCase(part.charAt(0))).append(part.substring(1));
      }
    }
    String name = b.toString();
    while (typeNames.contains(name) || reservedTypes.contains(name)) {
      name += "_";
    }
    return name;
  }

  /** The class a top-level value or function is in. */
  private String owner(String name) {
    return owners.getOrDefault(name, "Program");
  }

  private Generator(Program program) {
    this.program = program;
    reservedTypes.add("BoundaryError");
    for (Contract c : program.contracts()) {
      reservedTypes.add(c.name() + "Impl");
    }
    for (Function f : program.functions()) {
      if (f.entry()) {
        reservedTypes.add(className(f.name()));
      }
    }
    for (Contract c : program.contracts()) {
      reserved.add(needName(c.name()));
    }
    for (TypeDecl t : program.types()) {
      types.put(t.name(), t);
      typeNames.add(typeName(t.name()));
    }
    for (Contract c : program.contracts()) {
      typeNames.add(typeName(c.name()));
    }
    for (ValueDecl v : program.values()) {
      owners.put(v.name(), fileClass(v.file()));
    }
    findGuarded();
    for (Function f : program.functions()) {
      owners.put(f.name(), fileClass(f.file()));
    }
  }

  /** The types whose values hold, at any depth, a value of a type with a range. */
  private final Set<String> guarded = new HashSet<>();

  private void findGuarded() {
    for (TypeDecl t : program.types()) {
      if (t.limits() != null || Boolean.TRUE.equals(t.set()) || Boolean.TRUE.equals(t.map())) {
        guarded.add(t.name());
      }
    }
    for (boolean changed = true; changed; ) {
      changed = false;
      for (TypeDecl t : program.types()) {
        if (!guarded.contains(t.name()) && inside(t).stream().anyMatch(n -> guarded.contains(n) && types.containsKey(n))) {
          guarded.add(t.name());
          changed = true;
        }
      }
    }
  }

  private static List<String> inside(TypeDecl t) {
    List<String> names = new ArrayList<>();
    if (t.parts() != null) {
      t.parts().forEach(q -> names.add(q.type()));
    }
    if (t.choices() != null) {
      t.choices().forEach(c -> c.parts().forEach(q -> names.add(q.type())));
    }
    if (t.list() != null) {
      names.add(t.list());
    }
    if (t.range() != null) {
      names.add(t.range());
    }
    return names;
  }

  /** What a value outside its type's range throws: the message says where it came in. */
  private static final String BOUNDARY_ERROR =
      "/** A value the platform handed in is outside its type's range: the message says where it came in. */\n"
          + "public final class BoundaryError extends java.lang.RuntimeException {\n"
          + "  private static final long serialVersionUID = 1L;\n\n"
          + "  public BoundaryError(java.lang.String message) {\n"
          + "    super(message);\n"
          + "  }\n"
          + "}\n";

  /** A check of a guarded type's value at the boundary, by the path it is at: `Minute.bmCheck_(v, where)`. */
  private String check(String typ, String value, String where) {
    return typeName(typ) + ".bmCheck_(" + value + ", " + where + ");";
  }

  /** A guarded type's check, a static method of the type: each value with a range inside it. */
  private String checkMethod(TypeDecl t, String indent) {
    List<String> body = new ArrayList<>();
    if (t.stored() != null && t.limits() != null) {
      boolean wide = t.stored().equals("long");
      java.math.BigInteger from = new java.math.BigInteger(t.limits().from());
      java.math.BigInteger until = new java.math.BigInteger(t.limits().until());
      java.math.BigInteger lowest = java.math.BigInteger.valueOf(wide ? Long.MIN_VALUE : Integer.MIN_VALUE);
      java.math.BigInteger highest = java.math.BigInteger.valueOf(wide ? Long.MAX_VALUE : Integer.MAX_VALUE);
      String suffix = wide ? "L" : "";
      // A comparison that can never fail is left out: its literal may not fit the type.
      List<String> outside = new ArrayList<>();
      if (from.compareTo(lowest) > 0) {
        outside.add("v.value() < " + from + suffix);
      }
      if (until.compareTo(highest) <= 0) {
        outside.add("v.value() >= " + until + suffix);
      }
      if (!outside.isEmpty()) {
        body.add("if (" + String.join(" || ", outside) + ") {");
        body.add("  throw new BoundaryError(where + \": \" + v.value() + \" is outside " + t.name() + "'s range "
            + t.limits().from() + "..<" + t.limits().until() + "\");");
        body.add("}");
      }
    } else if (t.parts() != null) {
      for (PartType q : t.parts()) {
        if (guarded.contains(q.type())) {
          body.add(check(q.type(), "v." + name(q.name()) + "()", "where + \"." + q.name() + "\""));
        }
      }
    } else if (t.choices() != null) {
      for (Choice c : t.choices()) {
        List<String> checks = new ArrayList<>();
        for (PartType q : c.parts()) {
          if (guarded.contains(q.type())) {
            checks.add("  " + check(q.type(), "c." + name(q.name()) + "()", "where + \"." + q.name() + "\""));
          }
        }
        if (!checks.isEmpty()) {
          body.add("if (v instanceof " + choiceRecord(t.name(), c.tag()) + " c) {");
          body.addAll(checks);
          body.add("}");
        }
      }
    } else if (t.list() != null) {
      if (Boolean.TRUE.equals(t.map())) {
        body.add("if (v.value().stream().map(entry -> entry.key()).distinct().count() != v.value().size()) "
            + "throw new BoundaryError(where + \": duplicate map key\");");
      }
      if (Boolean.TRUE.equals(t.set())) {
        if (Boolean.TRUE.equals(t.nonEmpty())) {
          body.add("if (v.value().isEmpty()) throw new BoundaryError(where + \": expected a nonempty set\");");
        }
        body.add("if (new java.util.HashSet<>(v.value()).size() != v.value().size()) "
            + "throw new BoundaryError(where + \": duplicate set member\");");
      }
      if (t.limits() != null) {
        List<String> outside = new ArrayList<>();
        java.math.BigInteger from = new java.math.BigInteger(t.limits().from());
        java.math.BigInteger until = new java.math.BigInteger(t.limits().until());
        java.math.BigInteger largestList = java.math.BigInteger.valueOf(Integer.MAX_VALUE);
        if (from.compareTo(largestList) > 0) {
          outside.add("true");
        } else if (from.signum() > 0) {
          outside.add("length < " + from);
        }
        if (until.compareTo(largestList) <= 0) {
          outside.add("length >= " + until);
        }
        if (!outside.isEmpty()) {
          body.add("int length = v.value().size();");
          body.add("if (" + String.join(" || ", outside) + ") {");
          body.add("  throw new BoundaryError(where + \": length \" + length + \" is outside "
              + t.name() + "'s range " + from + "..<" + until + "\");");
          body.add("}");
        }
      }
      if (guarded.contains(t.list())) {
        body.add("for (int i = 0; i < v.value().size(); i++) {");
        body.add("  " + check(t.list(), "v.value().get(i)", "where + \"[\" + i + \"]\""));
        body.add("}");
      }
    } else if (t.range() != null) {
      body.add(check(t.range(), "v.start()", "where + \".start\""));
      body.add(check(t.range(), "v.end()", "where + \".end\""));
    }
    StringBuilder b = new StringBuilder(indent + "static void bmCheck_(" + typeName(t.name()) + " v, java.lang.String where) {\n");
    for (String line : body) {
      b.append(indent).append("  ").append(line).append("\n");
    }
    return b.append(indent).append("}\n").toString();
  }

  /** The Java program for the IR: each file's name, then its text, in order. */
  static Map<String, String> generate(Program program) throws Refused {
    if (!VERSION.equals(program.version())) {
      throw new Refused(
          "IR version \"" + program.version() + "\" is not one buttermilk-java reads: it reads \""
              + VERSION + "\"");
    }
    return new Generator(program).write();
  }

  /** An entry point's method in generated.Program: `main` keeps its name, as Java's own `main` is the runner's. */
  private String entryName(String fn) {
    return fn.equals("main") ? "main" : name(fn);
  }

  /** An entry point's class in agent/: `main` is `Main`, `handle` is `Handle`. */
  private static String className(String function) {
    return Character.toUpperCase(function.charAt(0)) + function.substring(1);
  }

  /** agent/: each file's name, then its first text, a placeholder where the agent writes. */
  static Map<String, String> agentFiles(Program program) throws Refused {
    generate(program);
    return new Generator(program).writeAgent();
  }

  /** A value's, parameter's or part's name: `_` after a reserved one, until it is free. */
  private String name(String name) {
    while (reserved.contains(name)) {
      name += "_";
    }
    return name;
  }

  /** A type's or contract's name: `_` after one the program writes itself, `Main_`. */
  private String typeName(String name) {
    while (reservedTypes.contains(name)) {
      name += "_";
    }
    return name;
  }

  /** The parameter of `main` for a contract it needs: `Console` is `console`. */
  private static String needName(String contract) {
    return Character.toLowerCase(contract.charAt(0)) + contract.substring(1);
  }

  /** A contract's implementation, which an agent writes: `ConsoleImpl`. */
  private String implName(String contract) {
    return typeName(contract) + "Impl";
  }

  /**
   * A choice's record, nested in its type: `circle` becomes `Circle`, with `_` after it
   * while that names a type, which the nested record would hide inside the interface.
   */
  private String choiceRecord(String typ, String tag) {
    String record = Character.toUpperCase(tag.charAt(0)) + tag.substring(1);
    while (typeNames.contains(record) || record.equals(typeName(typ))) {
      record += "_";
    }
    return record;
  }

  /** A type as Java writes it where a value of it is stored: `int`, or the type's name. */
  /** Text as a Java string literal. */
  static String javaString(String text) {
    StringBuilder b = new StringBuilder("\"");
    for (int i = 0; i < text.length(); i++) {
      char c = text.charAt(i);
      switch (c) {
        case '"' -> b.append("\\\"");
        case '\\' -> b.append("\\\\");
        case '\n' -> b.append("\\n");
        case '\t' -> b.append("\\t");
        case '\r' -> b.append("\\r");
        default -> {
          if (c < 0x20) {
            b.append(String.format("\\u%04x", (int) c));
          } else {
            b.append(c);
          }
        }
      }
    }
    return b.append('"').toString();
  }

  private String javaType(String typ) {
    return isPrimitive(typ) ? typ : typeName(typ);
  }

  /** Whether a type is a primitive itself, `int` or `long`, as inside a conversion (notebook: reference/conversions). */
  private static boolean isPrimitive(String typ) {
    return typ.equals("int") || typ.equals("long");
  }

  private static String method(String op) {
    return switch (op) {
      case "+" -> "plus";
      case "/" -> "divide";
      case "*" -> "times";
      default -> "minus";
    };
  }

  private String param(String name, String side) {
    return name.equals("_") ? "_" + side : name(name);
  }

  // ---- Values ----

  /** Where a value is written: inside Program, or inside a record's operation. */
  private enum Place {
    MAIN,
    OPERATION
  }

  private String arguments(List<PartType> declared, List<Field> given, Place place) {
    List<String> args = new ArrayList<>();
    for (PartType p : declared) {
      for (Field f : given) {
        if (f.name().equals(p.name())) {
          args.add(expr(f.value(), place));
        }
      }
    }
    return String.join(", ", args);
  }

  /** A number as the primitive it is stored as: a value of a named type is unwrapped where the primitive is expected. */
  private String integerOperand(Expr operand, String rendered) {
    return isPrimitive(operand.type()) ? rendered : rendered + ".value()";
  }

  private String expr(Expr e, Place place) {
    if (e.number() != null) {
      return e.type().equals("int") ? e.number().toString() : "new " + pkg + typeName(e.type()) + "(" + e.number() + ")";
    }
    if (e.doubleBits() != null) {
      long bits = Long.parseUnsignedLong(e.doubleBits());
      return "new " + pkg + typeName(e.type()) + "(java.lang.Double.longBitsToDouble(" + bits + "L))";
    }
    if (e.longValue() != null) {
      return e.type().equals("long") ? e.longValue() + "L" : "new " + pkg + typeName(e.type()) + "(" + e.longValue() + "L)";
    }
    if (e.convert() != null) {
      String source = expr(e.convert(), place);
      TypeDecl destination = types.get(e.type());
      String value = destination != null && destination.list() != null
          ? source + ".value()" : integerOperand(e.convert(), source);
      return "new " + pkg + typeName(e.type()) + "(" + value + ")";
    }
    if (e.text() != null) {
      return "new " + pkg + typeName(e.type()) + "(" + javaString(e.text()) + ")";
    }
    if (e.tag() != null) {
      Choice c = choice(e.type(), e.tag());
      List<Field> given = e.parts() == null ? List.of() : e.parts();
      return "new " + pkg + typeName(e.type()) + "." + choiceRecord(e.type(), e.tag()) + "("
          + arguments(c.parts(), given, place) + ")";
    }
    if (e.parts() != null) {
      return "new " + pkg + typeName(e.type()) + "(" + arguments(types.get(e.type()).parts(), e.parts(), place) + ")";
    }
    if (e.ref() != null) {
      String refined = refinements.get(new Reference(e.kind(), e.ref()));
      if (refined != null) {
        return refined;
      }
      if (e.kind().equals("value") && (place == Place.OPERATION || !owner(e.ref()).equals(current))) {
        return pkg + owner(e.ref()) + "." + name(e.ref());
      }
      return name(e.ref());
    }
    if (e.append() != null) {
      return "new " + pkg + typeName(e.type()) + "(" + pkg + "Show.appendItem("
          + expr(e.append(), place) + ".value(), " + expr(e.item(), place) + "))";
    }
    if (e.range() != null) {
      return pkg + "Show.range(" + expr(e.start(), place) + ", " + expr(e.end(), place)
          + ", " + e.at().line() + ", " + e.at().column() + ", "
          + pkg + typeName(e.start().type()) + "::value, " + pkg + typeName(e.type()) + "::new)";
    }
    if (e.compare() != null) {
      String left = expr(e.left(), place);
      String right = expr(e.right(), place);
      boolean list = types.get(e.left().type()) != null && types.get(e.left().type()).list() != null;
      String test = list ? left + ".value().isEmpty() && " + right + ".value().isEmpty()" : switch (e.compare()) {
        case "==" -> left + ".equals(" + right + ")";
        case "!=" -> "!" + left + ".equals(" + right + ")";
        default -> integerOperand(e.left(), left) + " " + e.compare() + " " + integerOperand(e.right(), right);
      };
      String type = pkg + typeName(e.type()) + ".";
      return "(" + test + " ? new " + type + choiceRecord(e.type(), "holds") + "()"
          + " : new " + type + choiceRecord(e.type(), "fails") + "())";
    }
    if (e.apply() != null) {
      List<String> args = new ArrayList<>();
      for (Expr a : e.arguments()) {
        args.add(expr(a, place));
      }
      if (e.apply().contains(".")) {
        return args.get(0) + "." + methodName(e.apply()) + "(" + String.join(", ", args.subList(1, args.size())) + ")";
      }
      return (place == Place.OPERATION || !owner(e.apply()).equals(current) ? pkg + owner(e.apply()) + "." : "")
          + name(e.apply()) + "(" + String.join(", ", args) + ")";
    }
    if (e.part() != null) {
      if (e.part().equals("#list length")) {
        return "new " + pkg + typeName(e.type()) + "(" + expr(e.of(), place) + ".value().size())";
      }
      TypeDecl of = types.get(e.of().type());
      if (of != null && of.list() != null) {
        return expr(e.of(), place) + ".value().get(0)";
      }
      return expr(e.of(), place) + "." + name(e.part()) + "()";
    }
    if (e.list() != null) {
      List<String> items = new ArrayList<>();
      for (Expr item : e.list()) {
        items.add(expr(item, place));
      }
      return "new " + pkg + typeName(e.type()) + "(java.util.List.of(" + String.join(", ", items) + "))";
    }
    String left = expr(e.left(), place);
    String right = expr(e.right(), place);
    if (isPrimitive(e.type())) {
      // Java's int and long wrap and truncate as Buttermilk's do.
      return "(" + integerOperand(e.left(), left) + " " + e.call() + " " + integerOperand(e.right(), right) + ")";
    }
    return left + "." + method(e.call()) + "(" + right + ")";
  }

  private Choice choice(String typ, String tag) {
    for (Choice c : types.get(typ).choices()) {
      if (c.tag().equals(tag)) {
        return c;
      }
    }
    throw new IllegalStateException("no choice " + tag + " in " + typ);
  }

  // ---- Types and operations ----

  private String components(List<PartType> parts) {
    List<String> cs = new ArrayList<>();
    for (PartType p : parts) {
      cs.add(javaType(p.type()) + " " + name(p.name()));
    }
    return String.join(", ", cs);
  }

  private String operation(Operation o, String indent) {
    String t = typeName(o.type());
    String m = method(o.op());
    if (o.primitive()) {
      return indent + t + " " + m + "(" + t + " right) {\n"
          + indent + "  return new " + t + "(value " + o.op() + " right.value());\n"
          + indent + "}\n";
    }
    String rightParam = param(o.right(), "right");
    String leftParam = param(o.left(), "left");
    return indent + t + " " + m + "(" + t + " " + rightParam + ") {\n"
        + indent + "  final " + t + " " + leftParam + " = this;\n"
        + indent + "  return " + expr(o.body(), Place.OPERATION) + ";\n"
        + indent + "}\n";
  }

  /**
   * A type's function, `Money.doubled`, as a method of its record: `doubled`. One named
   * like a record's own method, `value`, `plus` or `minus`, gets `_` after it.
   */
  private String methodName(String key) {
    String m = key.substring(key.indexOf('.') + 1);
    return m.equals("value") || m.equals("plus") || m.equals("minus") || m.equals("divide") || m.equals("times") ? m + "_" : name(m);
  }

  /** A type's function as a method of its type, its first parameter `this`. */
  private String typeMethod(Function f, String indent) {
    PartType self = f.params().get(0);
    List<String> params = new ArrayList<>();
    for (PartType p : f.params().subList(1, f.params().size())) {
      params.add(javaType(p.type()) + " " + name(p.name()));
    }
    StringBuilder b = new StringBuilder(indent + javaType(f.result()) + " " + methodName(f.name()) + "(")
        .append(String.join(", ", params)).append(") {\n")
        .append(indent).append("  final ").append(javaType(self.type())).append(" ").append(name(self.name()))
        .append(" = this;\n");
    appendSteps(b, f.steps(), indent + "  ", Place.OPERATION);
    return b.append(indent).append("  return ").append(expr(f.returnValue(), Place.OPERATION)).append(";\n")
        .append(indent).append("}\n").toString();
  }

  private String operations(TypeDecl t, String indent, boolean inInterface) {
    StringBuilder b = new StringBuilder();
    for (Function f : program.functions()) {
      if (f.method() && f.name().startsWith(t.name() + ".")) {
        b.append(inInterface
            ? typeMethod(f, indent).replaceFirst("^" + indent, indent + "default ")
            : typeMethod(f, indent).replaceFirst("^" + indent, indent + "public "));
      }
    }
    for (Operation o : program.operations()) {
      if (o.type().equals(t.name()) && (o.op().equals("+") || o.op().equals("-") || o.op().equals("/") || o.op().equals("*"))) {
        b.append(inInterface
            ? operation(o, indent).replaceFirst("^" + indent, indent + "default ")
            : operation(o, indent).replaceFirst("^" + indent, indent + "public "));
      }
    }
    return b.toString();
  }

  private String typeDecl(TypeDecl t) {
    String n = typeName(t.name());
    String checked = guarded.contains(t.name()) ? checkMethod(t, "  ") : "";
    if (t.choices() != null) {
      StringBuilder b = new StringBuilder("public sealed interface " + n + " {\n");
      for (Choice c : t.choices()) {
        b.append("  record ").append(choiceRecord(t.name(), c.tag())).append("(")
            .append(components(c.parts())).append(") implements ").append(n).append(" {}\n");
      }
      String ops = joined(operations(t, "  ", true), checked);
      if (!ops.isEmpty()) {
        b.append("\n").append(ops);
      }
      return b.append("}\n").toString();
    }
    if (t.list() != null) {
      String ops = joined(operations(t, "  ", false), checked);
      String header = "public record " + n + "(java.util.List<" + javaType(t.list()) + "> value)";
      return ops.isEmpty() ? header + " {}\n" : header + " {\n" + ops + "}\n";
    }
    if (t.range() != null) {
      String item = javaType(t.range());
      String header = "public record " + n + "(" + item + " start, " + item + " end)";
      String ops = joined(operations(t, "  ", false), checked);
      return ops.isEmpty() ? header + " {}\n" : header + " {\n" + ops + "}\n";
    }
    String stored = t.stored() == null ? null
        : t.stored().equals("string") ? "java.lang.String" : t.stored().equals("long") ? "long" : t.stored().equals("double") ? "double" : javaType(t.stored());
    String header = "public record " + n + "(" + (stored != null ? stored + " value" : components(t.parts())) + ")";
    String ops = joined(operations(t, "  ", false), checked);
    return ops.isEmpty() ? header + " {}\n" : header + " {\n" + ops + "}\n";
  }

  /** A type's operations, then its check, a blank line between them. */
  private static String joined(String ops, String checked) {
    return ops.isEmpty() || checked.isEmpty() ? ops + checked : ops + "\n" + checked;
  }

  // ---- Show ----

  /** A Java expression giving `circle(radius = …)` for v, a value of a record with these parts. */
  private String shown(String prefix, List<PartType> parts) {
    if (parts.isEmpty()) {
      return "\"" + prefix + "\"";
    }
    List<String> pieces = new ArrayList<>();
    for (PartType p : parts) {
      pieces.add(p.name() + " = \" + show(v." + name(p.name()) + "()) + \"");
    }
    return "\"" + prefix + "(" + String.join(", ", pieces) + ")\"";
  }

  /**
   * `Show`, which writes a value as Buttermilk does, 3, (x = 0, y = 0), dot: an
   * implementation may use it.
   */
  private String show() {
    StringBuilder b = new StringBuilder();
    b.append("public final class Show {\n  private Show() {}\n\n")
        .append("  public static java.lang.String show(java.lang.Object value) {\n")
        .append("    return switch (value) {\n")
        .append("      case java.lang.Integer v -> java.lang.String.valueOf(v);\n")
        .append("      case java.lang.Long v -> java.lang.String.valueOf(v);\n");
    for (TypeDecl t : program.types()) {
      String n = typeName(t.name());
      if (t.stored() != null && t.stored().equals("string")) {
        b.append("      case ").append(n).append(" v -> showText(v.value());\n");
      } else if ("double".equals(t.stored())) {
        b.append("      case ").append(n).append(" v -> \"double(\\\"\" + java.lang.Long.toUnsignedString(java.lang.Double.doubleToRawLongBits(v.value())) + \"\\\")\";\n");
      } else if (t.stored() != null) {
        b.append("      case ").append(n).append(" v -> show(v.value());\n");
      } else if (t.range() != null) {
        b.append("      case ").append(n).append(" v -> \"(start = \" + show(v.start()) + \", end = \" + show(v.end()) + \")\";\n");
      } else if (t.list() != null) {
        b.append("      case ").append(n).append(" v -> \"[\" + v.value().stream().map(Show::show)")
            .append(".collect(java.util.stream.Collectors.joining(\", \")) + \"]\";\n");
      } else if (t.choices() != null) {
        for (Choice c : t.choices()) {
          b.append("      case ").append(n).append(".").append(choiceRecord(t.name(), c.tag()))
              .append(" v -> ").append(shown(c.tag(), c.parts())).append(";\n");
        }
      } else {
        b.append("      case ").append(n).append(" v -> ").append(shown("", t.parts())).append(";\n");
      }
    }
    b.append("      default -> throw new java.lang.IllegalArgumentException(\"no way to show \" + value);\n")
        .append("    };\n  }\n\n")
        .append("  public static <T, R> R range(T start, T end, int line, int column,\n")
        .append("      java.util.function.ToLongFunction<T> number, java.util.function.BiFunction<T, T, R> construct) {\n")
        .append("    long a = number.applyAsLong(start);\n    long b = number.applyAsLong(end);\n")
        .append("    if (a > b) throw new java.lang.IllegalArgumentException(\"line \" + line + \", column \" + column\n")
        .append("        + \": cannot create range: start \" + a + \" is greater than end \" + b);\n")
        .append("    return construct.apply(start, end);\n  }\n\n");
    if (program.operations().stream().anyMatch(operation -> operation.op().equals("append"))) {
      b.append("  public static <T> java.util.List<T> appendItem(java.util.List<T> items, T item) {\n")
          .append("    var result = new java.util.ArrayList<T>(items.size() + 1);\n")
          .append("    result.addAll(items);\n")
          .append("    result.add(item);\n")
          .append("    return java.util.Collections.unmodifiableList(result);\n")
          .append("  }\n\n");
    }
    return b
        .append("  /** Text as a literal writes it: a quote, a backslash, a line break and a tab escaped. */\n")
        .append("  static java.lang.String showText(java.lang.String s) {\n")
        .append("    return \"\\\"\" + s.replace(\"\\\\\", \"\\\\\\\\\").replace(\"\\\"\", \"\\\\\\\"\")\n")
        .append("        .replace(\"\\n\", \"\\\\n\").replace(\"\\t\", \"\\\\t\") + \"\\\"\";\n")
        .append("  }\n}\n")
        .toString();
  }

  /** A function that is no entry point, as a static method of `Program`. */
  private String function(Function f) {
    List<String> params = new ArrayList<>();
    for (PartType p : f.params()) {
      params.add(javaType(p.type()) + " " + name(p.name()));
    }
    StringBuilder b = new StringBuilder("  public static " + javaType(f.result()) + " " + name(f.name()) + "(");
    b.append(String.join(", ", params)).append(") {\n");
    appendSteps(b, f.steps(), "    ", Place.MAIN);
    return b.append("    return ").append(expr(f.returnValue(), Place.MAIN)).append(";\n  }\n").toString();
  }

  /** A term of a promise as Buttermilk writes it. */
  static String termText(Ir.PromiseTerm t) {
    if (t.param() != null) {
      StringBuilder b = new StringBuilder(t.param());
      if (t.parts() != null) {
        t.parts().forEach(part -> b.append(".").append(part.asText()));
      }
      return b.toString();
    }
    if (t.query() != null) {
      List<String> args = new ArrayList<>();
      for (Ir.PromiseTerm a : t.arguments()) {
        args.add(termText(a));
      }
      return t.query() + "(" + String.join(", ", args) + ")";
    }
    if (t.tag() != null) {
      List<String> parts = new ArrayList<>();
      if (t.parts() != null) {
        t.parts().forEach(part -> parts.add(part.get("name").asText() + " = "
            + termText(new com.fasterxml.jackson.databind.ObjectMapper().convertValue(part.get("value"), Ir.PromiseTerm.class))));
      }
      return parts.isEmpty() ? t.tag() : t.tag() + "(" + String.join(", ", parts) + ")";
    }
    if (t.number() != null) {
      return t.number();
    }
    return javaString(t.text());
  }

  /** A promise as Buttermilk writes it. */
  static String promiseText(Ir.Promise p) {
    if (p.and() != null) {
      return promiseText(p.and().get(0)) + " and " + promiseText(p.and().get(1));
    }
    if (p.or() != null) {
      return promiseText(p.or().get(0)) + " or " + promiseText(p.or().get(1));
    }
    return termText(p.left()) + " " + p.compare() + " " + termText(p.right());
  }

  /** What an operation promises and assumes, as a doc comment for its implementation. */
  private static String promisesComment(ContractOp o) {
    if (o.promises().isEmpty() && o.assumes().isEmpty()) {
      return "";
    }
    StringBuilder b = new StringBuilder("  /**\n");
    for (Ir.Promise p : o.promises()) {
      b.append("   * Promises: once it has run, ").append(promiseText(p)).append(". Its tests check this.\n");
    }
    for (String a : o.assumes()) {
      b.append("   * Assumes: ").append(a).append(". Nothing can check this; a reviewer reads the implementation for it.\n");
    }
    return b.append("   */\n").toString();
  }

  /** How long a sequence of earlier calls the promises' tests try, and how many trials each promise gets at most. */
  private static final int PROMISE_DEPTH = 2;
  private static final int PROMISE_TRIALS = 20000;

  /** Sample values of a type, as Java expressions: each choice, a few of each other type. */
  private List<String> samples(String type, int depth) {
    List<String> out = new ArrayList<>();
    if (depth > 3) {
      return out;
    }
    TypeDecl t = types.get(type);
    if (t == null) {
      return out;
    }
    String cls = "generated." + typeName(type);
    if (t.choices() != null && !t.choices().isEmpty()) {
      for (Choice c : t.choices()) {
        for (List<String> args : combos(c.parts(), depth)) {
          out.add("new " + cls + "." + choiceRecord(type, c.tag()) + "(" + String.join(", ", args) + ")");
        }
      }
    } else if (t.parts() != null && !t.parts().isEmpty()) {
      for (List<String> args : combos(t.parts(), depth)) {
        out.add("new " + cls + "(" + String.join(", ", args) + ")");
      }
    } else if (t.list() != null) {
      if (!Boolean.TRUE.equals(t.nonEmpty())) {
        out.add("new " + cls + "(java.util.List.of())");
      }
      List<String> items = samples(t.list(), depth + 1);
      if (!items.isEmpty()) {
        out.add("new " + cls + "(java.util.List.of(" + items.get(0) + "))");
      }
    } else if (t.stored() != null) {
      String suffix = t.stored().equals("long") ? "L" : "";
      if (t.stored().equals("string")) {
        out.add("new " + cls + "(\"a\")");
        out.add("new " + cls + "(\"b\")");
      } else if (t.limits() != null) {
        java.math.BigInteger from = new java.math.BigInteger(t.limits().from());
        out.add("new " + cls + "(" + from + suffix + ")");
        if (new java.math.BigInteger(t.limits().until()).compareTo(from.add(java.math.BigInteger.ONE)) > 0) {
          out.add("new " + cls + "(" + from.add(java.math.BigInteger.ONE) + suffix + ")");
        }
      } else if (t.stored().equals("int") || t.stored().equals("long")) {
        out.add("new " + cls + "(0" + suffix + ")");
        out.add("new " + cls + "(1" + suffix + ")");
      }
    }
    return out;
  }

  /** Each combination of sample values of parts, in their order, at most four. */
  private List<List<String>> combos(List<PartType> parts, int depth) {
    List<List<String>> acc = new ArrayList<>();
    acc.add(List.of());
    for (PartType part : parts) {
      List<String> values = samples(part.type(), depth + 1);
      List<List<String>> next = new ArrayList<>();
      for (List<String> a : acc) {
        for (String v : values.subList(0, Math.min(2, values.size()))) {
          List<String> b = new ArrayList<>(a);
          b.add(v);
          next.add(b);
        }
      }
      acc = next.subList(0, Math.min(4, next.size()));
    }
    return acc;
  }

  /** Every combination of sample arguments for an operation's parameters, at most eight. */
  private List<List<String>> argumentSets(List<Param> params) {
    List<List<String>> acc = new ArrayList<>();
    acc.add(List.of());
    for (Param q : params) {
      List<String> values = q.type().equals("any") ? List.of("(java.lang.Object) 0") : samples(q.type(), 0);
      List<List<String>> next = new ArrayList<>();
      for (List<String> a : acc) {
        for (String v : values) {
          List<String> b = new ArrayList<>(a);
          b.add(v);
          next.add(b);
        }
      }
      acc = next.subList(0, Math.min(8, next.size()));
    }
    return acc;
  }

  /** A term of a promise as Java, reading the operation's arguments and asking the implementation's queries. */
  private String termCode(Ir.PromiseTerm t) {
    if (t.param() != null) {
      StringBuilder b = new StringBuilder(name(t.param()));
      if (t.parts() != null) {
        t.parts().forEach(part -> b.append(".").append(name(part.asText())).append("()"));
      }
      return b.toString();
    }
    if (t.query() != null) {
      List<String> args = new ArrayList<>();
      for (Ir.PromiseTerm a : t.arguments()) {
        args.add(termCode(a));
      }
      return "ask(seen, \"" + t.query() + "\", java.util.List.<java.lang.Object>of(" + String.join(", ", args) + "), () -> impl."
          + name(t.query()) + "(" + String.join(", ", args) + "))";
    }
    if (t.tag() != null) {
      Map<String, String> given = new HashMap<>();
      if (t.parts() != null) {
        t.parts().forEach(part -> given.put(part.get("name").asText(),
            termCode(new com.fasterxml.jackson.databind.ObjectMapper().convertValue(part.get("value"), Ir.PromiseTerm.class))));
      }
      List<String> args = new ArrayList<>();
      for (PartType p : choice(t.type(), t.tag()).parts()) {
        args.add(given.get(p.name()));
      }
      return "new generated." + typeName(t.type()) + "." + choiceRecord(t.type(), t.tag()) + "(" + String.join(", ", args) + ")";
    }
    if (t.number() != null) {
      return t.number();
    }
    return javaString(t.text());
  }

  /** A promise as a Java condition. */
  private String conditionCode(Ir.Promise c) {
    if (c.and() != null) {
      return "(" + conditionCode(c.and().get(0)) + " && " + conditionCode(c.and().get(1)) + ")";
    }
    if (c.or() != null) {
      return "(" + conditionCode(c.or().get(0)) + " || " + conditionCode(c.or().get(1)) + ")";
    }
    String l = termCode(c.left()), r = termCode(c.right());
    return switch (c.compare()) {
      case "==" -> "same(" + l + ", " + r + ")";
      case "!=" -> "!same(" + l + ", " + r + ")";
      default -> "(num(" + l + ") " + c.compare() + " num(" + r + "))";
    };
  }

  /** A call as the promises' tests write it: Buttermilk's name, then each value shown. */
  private static String callText(String operation, List<String> args) {
    List<String> shown = new ArrayList<>();
    for (String a : args) {
      shown.add("generated.Show.show(" + a + ")");
    }
    return "\"" + operation + "(\" + " + (shown.isEmpty() ? "\"\"" : String.join(" + \", \" + ", shown)) + " + \")\"";
  }

  /**
   * agent/PromiseTests.java: each promise of each platform's operation, checked against
   * the agent's implementation (notebook: reference/promises), rewritten on every run.
   * For each promise it tries every sequence of earlier calls to the platform, shortest
   * first, then the operation with each sample of its arguments, and reads the promise
   * through the queries; the first sequence that breaks it is the shortest, and is
   * reported, blaming the implementation. Empty when nothing promises anything.
   */
  static String promiseTests(Program program) throws Refused {
    Generator g = new Generator(program);
    List<String> blocks = new ArrayList<>();
    for (Contract c : program.contracts()) {
      String iface = "generated." + g.typeName(c.name());
      List<String> steps = new ArrayList<>();
      List<String> promised = new ArrayList<>();
      for (ContractOp o : c.operations()) {
        for (List<String> args : g.argumentSets(o.params())) {
          steps.add("        new Step<" + iface + ">(" + callText(o.name(), args) + ", impl -> impl." + g.name(o.name())
              + "(" + String.join(", ", args) + "))");
        }
        for (Ir.Promise pr : o.promises()) {
          List<String> targets = new ArrayList<>();
          for (List<String> args : g.argumentSets(o.params())) {
            StringBuilder binds = new StringBuilder();
            for (int i = 0; i < args.size(); i++) {
              Param q = o.params().get(i);
              String type = q.type().equals("any") ? "java.lang.Object" : "generated." + g.typeName(q.type());
              binds.append("final ").append(type).append(" ").append(g.name(q.name())).append(" = ").append(args.get(i)).append("; ");
            }
            targets.add("            new Target<" + iface + ">(" + callText(o.name(), args) + ", impl -> impl." + g.name(o.name())
                + "(" + String.join(", ", args) + "), (impl, seen) -> { " + binds + "return " + g.conditionCode(pr) + "; })");
          }
          if (!targets.isEmpty()) {
            promised.add("        new Promised<" + iface + ">(\"" + o.name() + "\", \"" + g.name(o.name()) + "\", "
                + javaString(promiseText(pr)) + ", java.util.List.of(\n" + String.join(",\n", targets) + "))");
          }
        }
      }
      if (promised.isEmpty()) {
        continue;
      }
      blocks.add("    broken += check(\"" + c.name() + "\", \"agent/" + g.implName(c.name()) + ".java\", \"" + g.implName(c.name())
          + "\", " + g.implName(c.name()) + "::new, java.util.List.of(\n" + String.join(",\n", steps) + "), java.util.List.of(\n"
          + String.join(",\n", promised) + "));");
    }
    if (blocks.isEmpty()) {
      return "";
    }
    return "// Generated by buttermilk-java from " + program.source() + ". Rewritten on every run: do not edit.\n"
        + "// Checks what each platform's operation promises against the implementation in this\n"
        + "// package (notebook: reference/promises): run agent.PromiseTests. It runs the\n"
        + "// implementation itself.\npackage agent;\n\n"
        + "final class PromiseTests {\n"
        + "  private PromiseTests() {}\n\n"
        + "  private record Step<I>(java.lang.String text, java.util.function.Consumer<I> run) {}\n\n"
        + "  private interface Holds<I> {\n    boolean test(I impl, java.util.List<java.lang.String> seen);\n  }\n\n"
        + "  private record Target<I>(java.lang.String text, java.util.function.Consumer<I> run, Holds<I> holds) {}\n\n"
        + "  private record Promised<I>(java.lang.String operation, java.lang.String method, java.lang.String promise,\n"
        + "      java.util.List<Target<I>> targets) {}\n\n"
        + "  private static int checked;\n\n"
        + "  private static boolean same(java.lang.Object a, java.lang.Object b) {\n"
        + "    return generated.Show.show(a).equals(generated.Show.show(b));\n  }\n\n"
        + "  private static double num(java.lang.Object v) {\n    return java.lang.Double.parseDouble(generated.Show.show(v));\n  }\n\n"
        + "  /** Asks a query, noting what it answered. */\n"
        + "  private static <T> T ask(java.util.List<java.lang.String> seen, java.lang.String query, java.util.List<java.lang.Object> args,\n"
        + "      java.util.function.Supplier<T> answer) {\n"
        + "    T value = answer.get();\n"
        + "    java.util.List<java.lang.String> shown = new java.util.ArrayList<>();\n"
        + "    for (java.lang.Object a : args) {\n      shown.add(generated.Show.show(a));\n    }\n"
        + "    seen.add(query + \"(\" + java.lang.String.join(\", \", shown) + \") -> \" + generated.Show.show(value));\n"
        + "    return value;\n  }\n\n"
        + "  /** Every sequence of steps of each length up to depth, shortest first. */\n"
        + "  private static <T> java.util.List<java.util.List<T>> sequences(java.util.List<T> steps, int depth) {\n"
        + "    java.util.List<java.util.List<T>> all = new java.util.ArrayList<>();\n"
        + "    java.util.List<java.util.List<T>> level = new java.util.ArrayList<>();\n"
        + "    level.add(java.util.List.of());\n"
        + "    for (int length = 0; length <= depth; length++) {\n"
        + "      all.addAll(level);\n"
        + "      java.util.List<java.util.List<T>> next = new java.util.ArrayList<>();\n"
        + "      for (java.util.List<T> s : level) {\n"
        + "        for (T step : steps) {\n"
        + "          java.util.List<T> longer = new java.util.ArrayList<>(s);\n          longer.add(step);\n          next.add(longer);\n"
        + "        }\n      }\n      level = next;\n    }\n    return all;\n  }\n\n"
        + "  private static <I> int check(java.lang.String platform, java.lang.String file, java.lang.String impl,\n"
        + "      java.util.function.Supplier<I> make, java.util.List<Step<I>> steps, java.util.List<Promised<I>> promises) {\n"
        + "    int broken = 0;\n"
        + "    for (Promised<I> p : promises) {\n"
        + "      int trials = 0;\n"
        + "      search:\n"
        + "      for (java.util.List<Step<I>> before : sequences(steps, " + PROMISE_DEPTH + ")) {\n"
        + "        for (Target<I> t : p.targets()) {\n"
        + "          if (trials++ >= " + PROMISE_TRIALS + ") {\n            break search;\n          }\n"
        + "          java.util.List<java.lang.String> seen = new java.util.ArrayList<>();\n"
        + "          java.lang.String failure = null;\n"
        + "          try {\n"
        + "            I instance = make.get();\n"
        + "            for (Step<I> s : before) {\n              s.run().accept(instance);\n            }\n"
        + "            t.run().accept(instance);\n"
        + "            if (!t.holds().test(instance, seen)) {\n              failure = \"it does not hold\";\n            }\n"
        + "          } catch (java.lang.RuntimeException e) {\n"
        + "            failure = \"the implementation threw: \" + e.getMessage();\n          }\n"
        + "          if (failure != null) {\n"
        + "            broken++;\n"
        + "            java.lang.StringBuilder b = new java.lang.StringBuilder();\n"
        + "            b.append(\"PromiseBroken: \").append(platform).append(\".\").append(p.operation()).append(\" broke its promise\\n\");\n"
        + "            b.append(\"  promise: once it has run, \").append(p.promise()).append(\"\\n\");\n"
        + "            b.append(\"  blaming: the implementation, \").append(file).append(\" (\").append(impl).append(\".\")"
        + ".append(p.method()).append(\")\\n\");\n"
        + "            b.append(\"  calls:\\n\");\n"
        + "            for (int i = 0; i < before.size(); i++) {\n"
        + "              b.append(\"    \").append(i + 1).append(\". \").append(before.get(i).text()).append(\"\\n\");\n            }\n"
        + "            b.append(\"    \").append(before.size() + 1).append(\". \").append(t.text()).append(\"\\n\");\n"
        + "            if (!seen.isEmpty()) {\n"
        + "              b.append(\"  then:\\n\");\n"
        + "              for (java.lang.String s : seen) {\n                b.append(\"    \").append(s).append(\"\\n\");\n              }\n            }\n"
        + "            b.append(\"  so: \").append(failure).append(\"\\n\");\n"
        + "            b.append(\"  (assuming the promise is right; if it cannot be kept, tell whoever wrote it)\");\n"
        + "            java.lang.System.out.println(b);\n"
        + "            break search;\n"
        + "          }\n        }\n      }\n      checked++;\n    }\n    return broken;\n  }\n\n"
        + "  public static void main(java.lang.String[] args) {\n"
        + "    int broken = 0;\n"
        + String.join("\n", blocks) + "\n"
        + "    if (broken > 0) {\n      java.lang.System.exit(1);\n    }\n"
        + "    java.lang.System.out.println(\"every promise holds: \" + checked + \" checked\");\n"
        + "  }\n}\n";
  }

  /**
   * review.md: each operation's assumptions, which nothing can check, with the file and
   * method of the agent's implementation a reviewer reads; empty when no operation assumes
   * anything.
   */
  static String reviewFile(Program program) throws Refused {
    Generator g = new Generator(program);
    List<String> items = new ArrayList<>();
    for (Contract c : program.contracts()) {
      for (ContractOp o : c.operations()) {
        for (String a : o.assumes()) {
          items.add("## " + c.name() + "." + o.name() + "\n\n- read: `agent/" + g.implName(c.name()) + ".java`, method `"
              + g.name(o.name()) + "` of `" + g.implName(c.name()) + "`\n- check that it holds: " + a + "\n");
        }
      }
    }
    if (items.isEmpty()) {
      return "";
    }
    return "# Review\n\nWritten by buttermilk-java from " + program.source() + " on every run. Each item is an assumption of a "
        + "platform's operation that nothing can check: read the implementation it names and confirm it holds. "
        + "Everything else is checked by the verifier, the promises' tests or the tests' snapshots.\n\n"
        + String.join("\n", items);
  }

  /** A contract as an interface: `any` is `java.lang.Object`. */
  private String contract(Contract c) {
    StringBuilder b = new StringBuilder("public interface " + typeName(c.name()) + " {\n");
    for (ContractOp o : c.operations()) {
      b.append(promisesComment(o));
      List<String> ps = new ArrayList<>();
      for (Param p : o.params()) {
        ps.add((p.type().equals("any") ? "java.lang.Object" : javaType(p.type())) + " " + name(p.name()));
      }
      b.append("  ").append(returned(o.returns())).append(" ").append(name(o.name())).append("(")
          .append(String.join(", ", ps)).append(");\n");
    }
    return b.append("}\n").toString();
  }

  // ---- The program ----

  /** An entry point, as a static method of `Program`: its contracts, then its parameters. */
  private String entry(Function f) {
    List<String> params = new ArrayList<>();
    for (String n : f.needs()) {
      params.add(typeName(n) + " " + needName(n));
    }
    for (PartType p : f.params()) {
      params.add(javaType(p.type()) + " " + name(p.name()));
    }
    // `main` keeps its name: values named `main` get `_`, and Java tells this `main`
    // from the one that starts a program by its parameters.
    String method = entryName(f.name());
    StringBuilder b = new StringBuilder("  public static " + javaType(f.result()) + " " + method + "(");
    b.append(String.join(", ", params)).append(") {\n");
    // What the platform hands in is checked before anything else runs.
    for (PartType p : f.params()) {
      if (guarded.contains(p.type())) {
        b.append("    ").append(check(p.type(), name(p.name()), javaString(f.name() + ": " + p.name()))).append("\n");
      }
    }
    appendSteps(b, f.steps(), "    ", Place.MAIN);
    return b.append("    return ").append(expr(f.returnValue(), Place.MAIN)).append(";\n  }\n").toString();
  }

  private void appendSteps(StringBuilder out, List<Step> steps, String indent, Place place) {
    for (Step step : steps) {
      if (step.collection() != null) {
        appendFold(out, step, indent, place);
      } else if (step.match() != null) {
        appendMatch(out, step, indent, place);
      } else if (step.value() != null) {
        String value = expr(step.value(), place);
        out.append(indent).append("final ").append(javaType(step.type())).append(" ").append(name(step.let()))
            .append(" = ").append(isPrimitive(step.type()) ? integerOperand(step.value(), value) : value).append(";\n");
      } else {
        List<String> args = new ArrayList<>();
        for (Expr argument : step.arguments()) {
          args.add(expr(argument, place));
        }
        out.append(indent);
        if (step.let() != null && !step.let().equals("_")) {
          out.append("final ").append(javaType(step.type())).append(" ").append(name(step.let())).append(" = ");
        }
        out.append(needName(step.contract())).append(".").append(name(step.operation()))
            .append("(").append(String.join(", ", args)).append(");\n");
        // An answer the platform hands back is checked where it comes in.
        if (step.let() != null && !step.let().equals("_") && guarded.contains(step.type())) {
          out.append(indent).append(check(step.type(), name(step.let()), javaString(step.contract() + "." + step.operation())))
              .append("\n");
        }
      }
    }
  }

  private void appendFold(StringBuilder out, Step step, String indent, Place place) {
    Expr collection = step.collection();
    String binding = name(step.let());
    String values = "_collection_" + binding;
    String state = "_state_" + binding;
    String cursor = "_cursor_" + binding;
    String item = name(step.item());
    String itemType = javaType(step.itemType());
    out.append(indent).append("final ").append(javaType(collection.type())).append(" ").append(values)
        .append(" = ").append(expr(collection, place)).append(";\n")
        .append(indent).append(javaType(step.type())).append(" ").append(state)
        .append(" = ").append(expr(step.initial(), place)).append(";\n");
    if (types.get(collection.type()).range() == null) {
      out.append(indent).append("for (").append(itemType).append(" ").append(item).append(" : ")
          .append(values).append(".value()) {\n");
    } else {
      String storage = types.get(step.itemType()).stored();
      out.append(indent).append("for (").append(storage).append(" ").append(cursor)
          .append(" = ").append(values).append(".start().value(); ").append(cursor).append(" < ")
          .append(values).append(".end().value(); ").append(cursor).append("++) {\n")
          .append(indent).append("  final ").append(itemType).append(" ").append(item)
          .append(" = new ").append(itemType).append("(").append(cursor).append(");\n");
    }
    out.append(indent).append("  final ").append(javaType(step.type())).append(" ").append(name(step.accumulator()))
        .append(" = ").append(state).append(";\n");
    appendSteps(out, step.steps(), indent + "  ", place);
    out.append(indent).append("  ").append(state).append(" = ").append(expr(step.result(), place)).append(";\n")
        .append(indent).append("}\n")
        .append(indent).append("final ").append(javaType(step.type())).append(" ").append(binding)
        .append(" = ").append(state).append(";\n");
  }

  private void appendMatch(StringBuilder out, Step step, String indent, Place place) {
    Expr subject = step.match();
    String binding = name(step.let());
    String subjectName = "_subject_" + binding;
    String matched = "_matched_" + binding;
    out.append(indent).append("final ").append(javaType(subject.type())).append(" ").append(subjectName)
        .append(" = ").append(expr(subject, place)).append(";\n")
        .append(indent).append("final ").append(javaType(step.type())).append(" ").append(binding)
        .append(" = switch (").append(subjectName).append(") {\n");
    Map<Reference, String> outer = refinements;
    if (subject.ref() != null) {
      refinements = new HashMap<>(outer);
      refinements.put(new Reference(subject.kind(), subject.ref()), matched);
    }
    try {
      for (Arm arm : step.arms()) {
        out.append(indent).append("  case ").append(javaType(subject.type())).append(".")
            .append(choiceRecord(subject.type(), arm.tag())).append(" ").append(matched).append(" -> {\n");
        appendSteps(out, arm.steps(), indent + "    ", place);
        out.append(indent).append("    yield ").append(expr(arm.result(), place)).append(";\n")
            .append(indent).append("  }\n");
      }
    } finally {
      refinements = outer;
    }
    out.append(indent).append("};\n");
  }

  private Map<String, String> write() {
    String header =
        "// Generated by buttermilk-java from " + program.source() + ". Rewritten on every run: do not edit.\n\n"
            + "package generated;\n\n";
    Map<String, String> files = new LinkedHashMap<>();
    List<String> classes = new ArrayList<>();
    if (program.files() == null || program.files().isEmpty()) {
      classes.add("Program");
    } else {
      for (Ir.FileInfo f : program.files()) {
        classes.add(fileClass(f.name()));
      }
    }
    for (String cls : classes) {
      current = cls;
      StringBuilder b = new StringBuilder(header);
      b.append("public final class ").append(cls).append(" {\n  private ").append(cls).append("() {}\n\n");
      boolean any = false;
      for (ValueDecl v : program.values()) {
        if (owner(v.name()).equals(cls)) {
          b.append("  public static final ").append(javaType(v.type())).append(" ").append(name(v.name()))
              .append(" = ").append(expr(v.value(), Place.MAIN)).append(";\n");
          any = true;
        }
      }
      if (any) {
        b.append("\n");
      }
      List<String> methods = new ArrayList<>();
      for (Function f : program.functions()) {
        if (!f.method() && owner(f.name()).equals(cls)) {
          methods.add(f.entry() ? entry(f) : function(f));
        }
      }
      b.append(String.join("\n", methods)).append("}\n");
      files.put(cls + ".java", b.toString());
    }
    current = "";
    for (TypeDecl t : program.types()) {
      files.put(typeName(t.name()) + ".java", header + typeDecl(t));
    }
    for (Contract c : program.contracts()) {
      files.put(typeName(c.name()) + ".java", header + contract(c));
    }
    files.put("Show.java", header + show());
    if (!guarded.isEmpty()) {
      files.put("BoundaryError.java", header + BOUNDARY_ERROR);
    }
    return files;
  }

  /**
   * tests/TestRunner.java: a recorder for each contract, then a runner that runs `main`
   * with them, then each test, printing what the reference prints (notebook:
   * reference/tests). It names what generated/ declares by its package,
   * `generated.Meters`, and each test's values are in a method of their own, so no
   * name of the runner meets one of the program's.
   */
  static String testRunner(Program program) throws Refused {
    generate(program);
    return new Generator(program).writeTests();
  }

  /** What an operation returns: `void` for `unit`, or a declared type. */
  private String returned(String type) {
    return type.equals("unit") ? "void" : javaType(type);
  }

  /** A type as tests/ names it. */
  private String qualified(String type) {
    return type.equals("int") ? "int" : "generated." + typeName(type);
  }

  private String writeTests() {
    pkg = "generated.";
    StringBuilder b = new StringBuilder("// Generated by buttermilk-java from " + program.source()
        + ". Rewritten on every run: do not edit.\n"
        + "// Runs each test, recording each call to a contract (notebook: reference/tests).\n"
        + "package tests;\n\n"
        + "public final class TestRunner {\n  private TestRunner() {}\n");
    b.append("  static String key(String call) { return call.replace(\"double(\\\"9223372036854775808\\\")\", \"double(\\\"0\\\")\"); }\n");
    for (Contract c : program.contracts()) {
      b.append("\n  static final class ").append(c.name()).append("Recorder implements generated.")
          .append(typeName(c.name())).append(" {\n")
          .append("    final java.util.Map<java.lang.String, java.lang.Object> answers;\n\n")
          .append("    ").append(c.name()).append("Recorder(java.util.Map<java.lang.String, java.lang.Object> answers) {\n")
          .append("      this.answers = answers;\n    }\n\n");
      for (ContractOp o : c.operations()) {
        List<String> ps = new ArrayList<>();
        List<String> shown = new ArrayList<>();
        for (Param p : o.params()) {
          ps.add((p.type().equals("any") ? "java.lang.Object" : qualified(p.type())) + " " + name(p.name()));
          shown.add("generated.Show.show(" + name(p.name()) + ")");
        }
        String args = shown.isEmpty() ? " + " : " + " + String.join(" + \", \" + ", shown) + " + ";
        String result = o.returns().equals("unit") ? "void" : qualified(o.returns());
        b.append("    @Override\n    public ").append(result).append(" ").append(name(o.name())).append("(")
            .append(String.join(", ", ps)).append(") {\n")
            .append("      final java.lang.String call = \"").append(c.name()).append(".")
            .append(o.name()).append("(\"").append(args).append("\")\";\n")
            .append("      java.lang.System.out.println(\"  \" + call);\n");
        if (!o.returns().equals("unit")) {
          b.append("      if (!answers.containsKey(key(call))) {\n")
              .append("        throw new java.lang.IllegalStateException(call + \" has no answer\");\n      }\n")
              .append("      return (").append(result).append(") answers.get(key(call));\n");
        }
        b.append("    }\n");
      }
      b.append("  }\n");
    }
    StringBuilder methods = new StringBuilder();
    StringBuilder runs = new StringBuilder();
    if (program.tests() != null) {
      for (Ir.Test t : program.tests()) {
        Expr call = t.call();
        if (call == null || call.apply() == null) {
          continue;
        }
        Function g = null;
        for (Function f : program.functions()) {
          if (f.name().equals(call.apply())) {
            g = f;
          }
        }
        if (g == null) {
          continue;
        }
        methods.append("\n    static java.lang.Object[] ").append(name(t.name()))
            .append("(java.util.Map<java.lang.String, java.lang.Object> answers) {\n");
        for (Step s : t.steps()) {
          if (s.value() != null) {
            methods.append("      final ").append(qualified(s.type())).append(" ").append(name(s.let()))
                .append(" = ").append(expr(s.value(), Place.OPERATION)).append(";\n");
          } else if (s.returns() != null) {
            List<String> shown = new ArrayList<>();
            for (Expr a : s.arguments()) {
              shown.add("generated.Show.show(" + expr(a, Place.OPERATION) + ")");
            }
            String args = shown.isEmpty() ? " + " : " + " + String.join(" + \", \" + ", shown) + " + ";
            methods.append("      answers.put(key(\"").append(s.contract()).append(".").append(s.operation())
                .append("(\"").append(args).append("\")\"), ").append(expr(s.returns(), Place.OPERATION))
                .append(");\n");
          }
        }
        List<String> values = new ArrayList<>();
        for (Expr a : call.arguments()) {
          values.add(expr(a, Place.OPERATION));
        }
        methods.append("      return new java.lang.Object[] {").append(String.join(", ", values)).append("};\n    }\n");
        List<String> given = new ArrayList<>();
        for (String n : g.needs()) {
          given.add("new " + n + "Recorder(answers)");
        }
        for (int i = 0; i < g.params().size(); i++) {
          given.add("(" + qualified(g.params().get(i).type()) + ") values[" + i + "]");
        }
        runs.append("    record(").append(javaString(t.name())).append(", ").append(javaString(call.apply()))
            .append(", Tests::").append(name(t.name())).append(", (answers, values) -> generated.")
            .append(owner(g.name())).append(".").append(entryName(g.name())).append("(").append(String.join(", ", given)).append("));\n");
      }
    }
    if (methods.length() > 0) {
      b.append("\n  /** Each test's values for its entry point. */\n  static final class Tests {\n    private Tests() {}\n")
          .append(methods).append("  }\n");
    }
    b.append("\n  /** Runs a test's entry point with its values, recording the call, each call to a contract, and what it returns. */\n")
        .append("  static void record(java.lang.String test, java.lang.String entry,\n")
        .append("      java.util.function.Function<java.util.Map<java.lang.String, java.lang.Object>, java.lang.Object[]> given,\n")
        .append("      java.util.function.BiFunction<java.util.Map<java.lang.String, java.lang.Object>, java.lang.Object[], java.lang.Object> run) {\n")
        .append("    final java.util.Map<java.lang.String, java.lang.Object> answers = new java.util.HashMap<>();\n")
        .append("    final java.lang.Object[] values = given.apply(answers);\n")
        .append("    java.lang.System.out.println(\"test \" + test);\n")
        .append("    final java.util.List<java.lang.String> shown = new java.util.ArrayList<>();\n")
        .append("    for (final java.lang.Object value : values) {\n      shown.add(generated.Show.show(value));\n    }\n")
        .append("    java.lang.System.out.println(\"  \" + entry + \"(\" + java.lang.String.join(\", \", shown) + \")\");\n")
        .append("    final java.lang.Object result = run.apply(answers, values);\n")
        .append("    java.lang.System.out.println(\"  returns \" + generated.Show.show(result));\n  }\n");
    b.append("\n  public static void main(java.lang.String[] args) {\n").append(runs).append("  }\n}\n");
    pkg = "";
    return b.toString();
  }

  /** The header of a file in agent/: who wrote it, who owns it now, and what to write. */
  private String owned(String what) {
    return "// Written by buttermilk-java from " + program.source() + ", once: yours from now on.\n// "
        + what + "\npackage agent;\n\nimport generated.*;\n\n";
  }

  private String platform(String type) {
    TypeDecl t = types.get(type);
    return t == null || t.platform() == null ? "" : t.platform();
  }

  /**
   * agent/Main.java: the program's start, filled in. It calls {@code Program.main} with
   * each contract's implementation and the process's arguments, and exits with what it
   * returns; the agent writes only the two conversions, from the arguments to main's
   * parameter and from its exit code to the process's.
   */
  private String mainFile(Function f) {
    List<String> conversions = new ArrayList<>();
    List<String> given = new ArrayList<>();
    for (String n : f.needs()) {
      given.add("new " + implName(n) + "()");
    }
    if (!f.params().isEmpty()) {
      String t = f.params().get(0).type();
      conversions.add("  static " + javaType(t) + " to" + t + "(java.lang.String[] incoming) {\n"
          + "    throw new java.lang.UnsupportedOperationException(\"to" + t + " is not written yet\");\n  }\n");
      given.add("to" + t + "(args)");
    }
    conversions.add("  static int from" + f.result() + "(" + javaType(f.result()) + " " + name(needName(f.result())) + ") {\n"
        + "    throw new java.lang.UnsupportedOperationException(\"from" + f.result() + " is not written yet\");\n  }\n");
    String cls = className(f.name());
    return owned("It starts the program: " + owner(f.name()) + ".main (" + program.source() + ", line " + f.at().line()
            + ") gets each contract's implementation and the process's arguments, and its exit code is the process's."
            + " Write the conversions.")
        + "final class " + cls + " {\n  private " + cls + "() {}\n\n" + String.join("\n", conversions)
        + "\n  public static void main(java.lang.String[] args) {\n"
        + "    java.lang.System.exit(from" + f.result() + "(" + owner(f.name()) + ".main(" + String.join(", ", given) + ")));\n  }\n}\n";
  }

  private Map<String, String> writeAgent() {
    Map<String, String> files = new LinkedHashMap<>();
    for (Contract c : program.contracts()) {
      List<String> ops = new ArrayList<>();
      for (ContractOp o : c.operations()) {
        List<String> ps = new ArrayList<>();
        for (Param p : o.params()) {
          ps.add((p.type().equals("any") ? "java.lang.Object" : javaType(p.type())) + " " + name(p.name()));
        }
        ops.add("  @Override\n  public " + returned(o.returns()) + " " + name(o.name()) + "(" + String.join(", ", ps) + ") {\n"
            + "    throw new java.lang.UnsupportedOperationException(\"" + c.name() + "." + o.name()
            + " is not written yet\");\n  }\n");
      }
      files.put(implName(c.name()) + ".java",
          owned("Implement the contract `" + c.name() + "`: Buttermilk calls it, and you decide what it does."
              + (c.operations().stream().anyMatch(o -> !o.promises().isEmpty() || !o.assumes().isEmpty())
                  ? " Keep what each operation promises and assumes: its interface says what." : ""))
              + "final class " + implName(c.name()) + " implements " + typeName(c.name()) + " {\n"
              + String.join("\n", ops) + "}\n");
    }
    for (Function f : program.functions()) {
      if (!f.entry()) {
        continue;
      }
      if (f.name().equals("main")) {
        files.put(className(f.name()) + ".java", mainFile(f));
        continue;
      }
      List<String> conversions = new ArrayList<>();
      for (PartType p : f.params()) {
        String d = platform(p.type());
        if (d.equals("in") || d.equals("in out")) {
          conversions.add("  static " + javaType(p.type()) + " to" + p.type() + "(java.lang.Object incoming) {\n"
              + "    throw new java.lang.UnsupportedOperationException(\"to" + p.type() + " is not written yet\");\n  }\n");
        }
      }
      String d = platform(f.result());
      if (d.equals("out") || d.equals("in out")) {
        conversions.add("  static java.lang.Object from" + f.result() + "(" + javaType(f.result()) + " "
            + name(needName(f.result())) + ") {\n"
            + "    throw new java.lang.UnsupportedOperationException(\"from" + f.result() + " is not written yet\");\n  }\n");
      }
      String cls = className(f.name());
      files.put(cls + ".java",
          owned("Call generated." + owner(f.name()) + "." + entryName(f.name()) + " (" + program.source() + ", line " + f.at().line()
              + ") from your platform: turn what comes in into its parameters, and what it returns into what goes out.")
              + "final class " + cls + " {\n  private " + cls + "() {}\n"
              + (conversions.isEmpty() ? "" : "\n" + String.join("\n", conversions)) + "}\n");
    }
    return files;
  }
}
