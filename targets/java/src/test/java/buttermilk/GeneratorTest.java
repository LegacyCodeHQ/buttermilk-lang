package buttermilk;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import com.fasterxml.jackson.databind.ObjectMapper;
import java.util.List;
import org.junit.jupiter.api.Test;

/**
 * Tests for buttermilk-java (notebook: targets/java): what it writes from a given IR.
 * Running what it writes is check.sh, against the reference.
 */
class GeneratorTest {
  private static final String METERS =
      """
      {"name": "Meters", "builtin": false, "stored": "int"},
      {"name": "ExitCode", "builtin": true, "stored": "int"}""";

  private static final String CONSOLE =
      """
      {"name": "Console", "operations": [
        {"name": "print", "params": [{"name": "value", "type": "any"}], "returns": "unit"}]}""";

  private static Ir.Program program(String types, String operations, String values, String main)
      throws Exception {
    return program(types, operations, "", values, main);
  }

  private static Ir.Program program(
      String types, String operations, String contracts, String values, String main)
      throws Exception {
    String json =
        "{\"version\": \"0.0.0\", \"source\": \"points.bm\", \"types\": [" + types
            + "], \"operations\": [" + operations + "], \"contracts\": [" + contracts
            + "], \"values\": [" + values + "], \"functions\": [" + mainFunction(main) + "]}";
    return new ObjectMapper().readValue(json, Ir.Program.class);
  }

  /** `main` as a function, from its needs, steps and exit code. */
  private static String mainFunction(String main) {
    return "{\"name\": \"main\", \"entry\": true, \"at\": {\"line\": 1, \"column\": 7}, \"params\": [], "
        + "\"result\": \"ExitCode\", " + main.strip().substring(1).replace("\"exitCode\"", "\"returnValue\"");
  }

  private static final String RETURN_ZERO =
      "{\"needs\": [], \"steps\": [], \"exitCode\": {\"type\": \"ExitCode\", \"number\": 0}}";

  /** Every generated file, one after another. */
  private static String all(java.util.Map<String, String> files) {
    return String.join("", files.values());
  }

  private static void contains(String src, String... wants) {
    for (String want : wants) {
      assertTrue(src.contains(want), () -> "missing\n" + want + "\nin:\n" + src);
    }
  }

  @Test
  void matchNarrowsTheSubjectInItsArm() throws Exception {
    String json = """
        {"version":"0.0.0","source":"match.bm",
         "types":[{"name":"Amount","stored":"int"},{"name":"Mode","choices":[
           {"tag":"enabled","parts":[{"name":"amount","type":"Amount"}]},{"tag":"disabled","parts":[]}]}],
         "operations":[],"values":[],
         "contracts":[{"name":"Console","operations":[
             {"name":"print","params":[{"name":"value","type":"any"}],"returns":"unit"}]}],
         "functions":[{"name":"amount","entry":true,"params":[{"name":"mode","type":"Mode"}],
           "result":"Amount","needs":["Console"],
           "steps":[{"let":"selected","type":"Amount","match":{"ref":"mode","kind":"param","type":"Mode"},
             "arms":[{"tag":"enabled","steps":[{"contract":"Console","operation":"print","arguments":[
                       {"part":"amount","of":{"ref":"mode","kind":"param","type":"Mode"},"type":"Amount"}]}],
                     "result":{"part":"amount","of":{"ref":"mode","kind":"param","type":"Mode"},"type":"Amount"}},
                     {"tag":"disabled","steps":[],"result":{"number":0,"type":"Amount"}}]}],
           "returnValue":{"ref":"selected","kind":"local","type":"Amount"}}]}
        """;
    String source = all(Generator.generate(new ObjectMapper().readValue(json, Ir.Program.class)));
    contains(source, "final Mode _subject_selected = mode;", "switch (_subject_selected)",
        "case Mode.Enabled _matched_selected ->", "console.print(_matched_selected.amount());",
        "yield _matched_selected.amount();", "case Mode.Disabled _matched_selected ->", "return selected;");
  }

  @Test
  void typesOperationsValuesAndMain() throws Exception {
    String src =
        all(Generator.generate(
            program(
                METERS,
                "{\"type\": \"Meters\", \"op\": \"+\", \"primitive\": true}",
                CONSOLE,
                """
                {"name": "a", "type": "Meters", "value": {"type": "Meters", "number": 3}},
                {"name": "b", "type": "Meters", "value": {"type": "Meters", "kind": "primitive", "call": "+",
                  "left": {"type": "Meters", "ref": "a", "kind": "value"},
                  "right": {"type": "Meters", "number": 4}}}""",
                """
                {"needs": ["Console"],
                 "steps": [{"contract": "Console", "operation": "print",
                            "arguments": [{"type": "Meters", "ref": "b", "kind": "value"}]}],
                 "exitCode": {"type": "ExitCode", "number": 0}}""")));
    contains(
        src,
        "// Generated by buttermilk-java from points.bm. Rewritten on every run: do not edit.\n\n"
            + "package generated;\n\npublic final class Program {\n  private Program() {}\n\n",
        "// Generated by buttermilk-java from points.bm. Rewritten on every run: do not edit.\n\n"
            + "package generated;\n\npublic record Meters(int value) {",
        "  public static final Meters a = new Meters(3);\n  public static final Meters b = a.plus(new Meters(4));\n",
        "  public static ExitCode main(Console console) {\n    console.print(b);\n    return new ExitCode(0);\n  }\n",
        "record Meters(int value) {\n  public Meters plus(Meters right) {\n    return new Meters(value + right.value());\n  }\n}\n",
        "record ExitCode(int value) {}\n",
        "interface Console {\n  void print(java.lang.Object value);\n}\n",
        "final class Show {\n");
  }

  @Test
  void aNumberBeforeAMethodIsWrapped() throws Exception {
    String src =
        all(Generator.generate(
            program(
                METERS,
                "{\"type\": \"Meters\", \"op\": \"-\", \"primitive\": true}",
                """
                {"name": "a", "type": "Meters", "value": {"type": "Meters", "kind": "primitive", "call": "-",
                  "left": {"type": "Meters", "number": -1}, "right": {"type": "Meters", "number": 2}}}""",
                RETURN_ZERO)));
    contains(src, "static final Meters a = new Meters(-1).minus(new Meters(2));");
  }

  @Test
  void partsChoicesAndADefinedOperation() throws Exception {
    String src =
        all(Generator.generate(
            program(
                METERS
                    + """
                    , {"name": "Point", "builtin": false, "parts": [{"name": "x", "type": "Meters"}, {"name": "y", "type": "Meters"}]},
                    {"name": "Shape", "builtin": false, "choices": [
                      {"tag": "circle", "parts": [{"name": "radius", "type": "Meters"}]},
                      {"tag": "dot", "parts": []}]}""",
                """
                {"type": "Meters", "op": "+", "primitive": true},
                {"type": "Point", "op": "+", "primitive": false, "left": "p", "right": "q",
                 "body": {"type": "Point", "parts": [
                   {"name": "y", "value": {"type": "Meters", "part": "y", "of": {"type": "Point", "ref": "p", "kind": "param"}}},
                   {"name": "x", "value": {"type": "Meters", "kind": "primitive", "call": "+",
                     "left": {"type": "Meters", "part": "x", "of": {"type": "Point", "ref": "p", "kind": "param"}},
                     "right": {"type": "Meters", "part": "x", "of": {"type": "Point", "ref": "q", "kind": "param"}}}}]}}""",
                """
                {"name": "s", "type": "Shape", "value": {"type": "Shape", "tag": "circle",
                  "parts": [{"name": "radius", "value": {"type": "Meters", "number": 5}}]}},
                {"name": "d", "type": "Shape", "value": {"type": "Shape", "tag": "dot"}}""",
                RETURN_ZERO)));
    contains(
        src,
        "record Point(Meters x, Meters y) {\n  public Point plus(Point q) {\n    final Point p = this;\n"
            + "    return new Point(p.x().plus(q.x()), p.y());\n  }\n}\n",
        "sealed interface Shape {\n  record Circle(Meters radius) implements Shape {}\n"
            + "  record Dot() implements Shape {}\n}\n",
        "static final Shape s = new Shape.Circle(new Meters(5));",
        "static final Shape d = new Shape.Dot();");
  }

  @Test
  void anOperationReadsATopLevelValueThroughProgram() throws Exception {
    String src =
        all(Generator.generate(
            program(
                METERS
                    + ", {\"name\": \"Box\", \"builtin\": false, \"parts\": [{\"name\": \"size\", \"type\": \"Meters\"}]}",
                """
                {"type": "Meters", "op": "+", "primitive": true},
                {"type": "Box", "op": "+", "primitive": false, "left": "a", "right": "b",
                 "body": {"type": "Box", "parts": [{"name": "size", "value": {"type": "Meters", "kind": "primitive", "call": "+",
                   "left": {"type": "Meters", "part": "size", "of": {"type": "Box", "ref": "a", "kind": "param"}},
                   "right": {"type": "Meters", "ref": "one", "kind": "value"}}}]}}""",
                "{\"name\": \"one\", \"type\": \"Meters\", \"value\": {\"type\": \"Meters\", \"number\": 1}}",
                RETURN_ZERO)));
    contains(src, "return new Box(a.size().plus(Program.one));");
  }

  @Test
  void namesJavaTakesGetAnUnderscore() throws Exception {
    String src =
        all(Generator.generate(
            program(
                METERS
                    + """
                    , {"name": "Box", "builtin": false, "parts": [{"name": "new", "type": "Meters"}, {"name": "hashCode", "type": "Meters"}]},
                    {"name": "Main", "builtin": false, "stored": "int"}""",
                "",
                """
                {"name": "args", "type": "Meters", "value": {"type": "Meters", "number": 1}},
                {"name": "class", "type": "Box", "value": {"type": "Box", "parts": [
                  {"name": "new", "value": {"type": "Meters", "ref": "args", "kind": "value"}},
                  {"name": "hashCode", "value": {"type": "Meters", "number": 2}}]}},
                {"name": "m", "type": "Main", "value": {"type": "Main", "number": 3}},
                {"name": "n", "type": "Meters", "value": {"type": "Meters", "part": "new", "of": {"type": "Box", "ref": "class", "kind": "value"}}}""",
                RETURN_ZERO)));
    contains(
        src,
        "static final Meters args_ = new Meters(1);",
        "static final Box class_ = new Box(args_, new Meters(2));",
        "static final Main_ m = new Main_(3);",
        "static final Meters n = class_.new_();",
        "record Box(Meters new_, Meters hashCode_) {}",
        "record Main_(int value) {}");
  }

  @Test
  void aChoiceNamedLikeATypeGetsAnUnderscore() throws Exception {
    String src =
        all(Generator.generate(
            program(
                METERS
                    + """
                    , {"name": "Length", "builtin": false, "choices": [
                      {"tag": "meters", "parts": [{"name": "size", "type": "Meters"}]},
                      {"tag": "length", "parts": []}]}""",
                "",
                "",
                RETURN_ZERO)));
    contains(
        src,
        "  record Meters_(Meters size) implements Length {}\n",
        "  record Length_() implements Length {}\n");
  }

  @Test
  void aParameterNamedUnderscore() throws Exception {
    String src =
        all(Generator.generate(
            program(
                METERS
                    + ", {\"name\": \"Box\", \"builtin\": false, \"parts\": [{\"name\": \"size\", \"type\": \"Meters\"}]}",
                """
                {"type": "Box", "op": "+", "primitive": false, "left": "a", "right": "_",
                 "body": {"type": "Box", "ref": "a", "kind": "param"}}""",
                "",
                RETURN_ZERO)));
    contains(src, "  public Box plus(Box _right) {\n    final Box a = this;\n    return a;\n  }\n");
  }

  @Test
  void showWritesValuesAsTheReference() throws Exception {
    String src =
        all(Generator.generate(
            program(
                METERS
                    + """
                    , {"name": "Point", "builtin": false, "parts": [{"name": "x", "type": "Meters"}, {"name": "y", "type": "Meters"}]},
                    {"name": "Shape", "builtin": false, "choices": [
                      {"tag": "circle", "parts": [{"name": "radius", "type": "Meters"}]},
                      {"tag": "dot", "parts": []}]}""",
                "",
                "",
                RETURN_ZERO)));
    contains(
        src,
        "public final class Show {\n  private Show() {}\n\n  public static java.lang.String show(java.lang.Object value) {\n",
        "      case Meters v -> show(v.value());\n",
        "      case Point v -> \"(x = \" + show(v.x()) + \", y = \" + show(v.y()) + \")\";\n",
        "      case Shape.Circle v -> \"circle(radius = \" + show(v.radius()) + \")\";\n",
        "      case Shape.Dot v -> \"dot\";\n");
  }

  @Test
  void aContractIsAnInterfaceAndItsImplementationIsGiven() throws Exception {
    String src =
        all(Generator.generate(
            program(
                METERS + ", {\"name\": \"LogImpl\", \"builtin\": false, \"stored\": \"int\"}",
                "",
                """
                {"name": "Log", "operations": [
                  {"name": "write", "params": [{"name": "size", "type": "Meters"}, {"name": "new", "type": "any"}], "returns": "unit"},
                  {"name": "flush", "params": [], "returns": "unit"}]}""",
                """
                {"name": "a", "type": "Meters", "value": {"type": "Meters", "number": 1}},
                {"name": "log", "type": "Meters", "value": {"type": "Meters", "number": 2}}""",
                """
                {"needs": ["Log"],
                 "steps": [{"contract": "Log", "operation": "write", "arguments": [
                              {"type": "Meters", "ref": "a", "kind": "value"},
                              {"type": "Meters", "ref": "log", "kind": "value"}]},
                           {"contract": "Log", "operation": "flush", "arguments": []}],
                 "exitCode": {"type": "ExitCode", "number": 0}}""")));
    contains(
        src,
        "interface Log {\n  void write(Meters size, java.lang.Object new_);\n  void flush();\n}\n",
        "  public static final Meters log_ = new Meters(2);\n",
        "  public static ExitCode main(Log log) {\n    log.write(a, log_);\n    log.flush();\n",
        "record LogImpl_(int value) {}\n");
  }

  @Test
  void textIsARecordOfAStringWithJavaEscapes() throws Exception {
    String src =
        all(Generator.generate(
            program(
                METERS + ", {\"name\": \"Body\", \"builtin\": false, \"stored\": \"string\"}",
                "",
                "{\"name\": \"a\", \"type\": \"Body\", \"value\": {\"type\": \"Body\", \"text\": \"say \\\"hi\\\"\\n\"}}",
                RETURN_ZERO)));
    contains(
        src,
        "record Body(java.lang.String value) {}",
        "static final Body a = new Body(\"say \\\"hi\\\"\\n\");",
        "      case Body v -> showText(v.value());\n",
        "  static java.lang.String showText(java.lang.String s) {\n");
  }

  @Test
  void aFunctionIsAStaticMethodOfProgram() throws Exception {
    String json =
        """
        {"version": "0.0.0", "source": "f.bm", "contracts": [], "operations": [
           {"type": "Meters", "op": "+", "primitive": true}],
         "types": [{"name": "Meters", "builtin": false, "stored": "int"},
                   {"name": "ExitCode", "builtin": true, "stored": "int"}],
         "values": [{"name": "a", "type": "Meters",
                     "value": {"apply": "twice", "arguments": [{"type": "Meters", "number": 2}], "type": "Meters"}}],
         "functions": [{"name": "twice", "entry": false, "params": [{"name": "length", "type": "Meters"}],
                        "result": "Meters", "needs": [],
                        "steps": [{"let": "new", "type": "Meters", "value": {"ref": "length", "kind": "param", "type": "Meters"}}],
                        "returnValue": {"call": "+", "kind": "primitive", "type": "Meters",
                          "left": {"ref": "new", "kind": "local", "type": "Meters"},
                          "right": {"ref": "length", "kind": "param", "type": "Meters"}}},
                       {"name": "main", "entry": true, "params": [], "result": "ExitCode", "needs": [], "steps": [],
                        "returnValue": {"type": "ExitCode", "number": 0}}],
         "main": {"needs": [], "steps": [], "exitCode": {"type": "ExitCode", "number": 0}}}""";
    String src = all(Generator.generate(new ObjectMapper().readValue(json, Ir.Program.class)));
    contains(
        src,
        "  public static Meters twice(Meters length) {\n    final Meters new_ = length;\n    return new_.plus(length);\n  }\n",
        "  public static final Meters a = twice(new Meters(2));\n");
  }

  @Test
  void eachTypeHasAFileOfItsOwn() throws Exception {
    java.util.Map<String, String> files = Generator.generate(program(METERS, "", CONSOLE, "", RETURN_ZERO));
    assertEquals(
        List.of("Program.java", "Meters.java", "ExitCode.java", "Console.java", "Show.java"),
        List.copyOf(files.keySet()));
  }

  @Test
  void agentGetsMainFilledInButItsConversionsAndAPlaceholderForEachContractAndEntryPoint() throws Exception {
    String json =
        """
        {"version": "0.0.0", "source": "echo.bm", "operations": [], "values": [],
         "contracts": [%s],
         "types": [{"name": "Meters", "builtin": false, "stored": "int"},
                   {"name": "ExitCode", "builtin": true, "stored": "int"},
                   {"name": "Request", "builtin": false, "platform": "in", "parts": [{"name": "size", "type": "Meters"}]},
                   {"name": "Reply", "builtin": false, "platform": "out", "parts": [{"name": "size", "type": "Meters"}]}],
         "functions": [
           {"name": "handle", "entry": true, "at": {"line": 7, "column": 10}, "params": [{"name": "request", "type": "Request"}],
            "result": "Reply", "needs": [], "steps": [],
            "returnValue": {"type": "Reply", "parts": [{"name": "size", "value":
              {"type": "Meters", "part": "size", "of": {"type": "Request", "ref": "request", "kind": "param"}}}]}},
           {"name": "main", "entry": true, "at": {"line": 9, "column": 10}, "params": [], "result": "ExitCode",
            "needs": ["Console"], "steps": [], "returnValue": {"type": "ExitCode", "number": 0}}]}"""
            .formatted(CONSOLE);
    Ir.Program p = new ObjectMapper().readValue(json, Ir.Program.class);
    contains(all(Generator.generate(p)),
        "  public static Reply handle(Request request) {\n    return new Reply(request.size());\n  }\n",
        "record Request(Meters size) {}");
    java.util.Map<String, String> files = Generator.agentFiles(p);
    assertEquals(List.of("ConsoleImpl.java", "Handle.java", "Main.java"), List.copyOf(files.keySet()));
    contains(files.get("Main.java"),
        "// Written by buttermilk-java from echo.bm, once: yours from now on.\n",
        "Program.main (echo.bm, line 9)",
        "package agent;\n\nimport generated.*;\n\nfinal class Main {",
        "  static int fromExitCode(ExitCode exitCode) {\n",
        "    java.lang.System.exit(fromExitCode(Program.main(new ConsoleImpl())));\n");
    contains(files.get("ConsoleImpl.java"),
        "final class ConsoleImpl implements Console {\n",
        "    throw new java.lang.UnsupportedOperationException(\"Console.print is not written yet\");\n");
    contains(files.get("Handle.java"),
        "(echo.bm, line 7)",
        "  static Request toRequest(java.lang.Object incoming) {\n",
        "  static java.lang.Object fromReply(Reply reply) {\n");
  }

  @Test
  void testsRunEachTest() throws Exception {
    String json =
        """
        {"version": "0.0.0", "source": "echo.bm", "operations": [],
         "values": [{"name": "one", "type": "Meters", "value": {"type": "Meters", "number": 1}}],
         "contracts": [%s],
         "types": [{"name": "Meters", "builtin": false, "stored": "int"},
                   {"name": "ExitCode", "builtin": true, "stored": "int"},
                   {"name": "Request", "builtin": false, "platform": "in", "parts": [{"name": "size", "type": "Meters"}]}],
         "functions": [
           {"name": "handle", "entry": true, "at": {"line": 7, "column": 10}, "params": [{"name": "request", "type": "Request"}],
            "result": "Meters", "needs": ["Console"], "steps": [],
            "returnValue": {"type": "Meters", "part": "size", "of": {"type": "Request", "ref": "request", "kind": "param"}}},
           {"name": "main", "entry": true, "at": {"line": 9, "column": 10}, "params": [], "result": "ExitCode",
            "needs": ["Console"], "steps": [], "returnValue": {"type": "ExitCode", "number": 0}}],
         "tests": [{"name": "small", "steps": [],
           "call": {"apply": "handle", "type": "Meters", "arguments": [
             {"type": "Request", "parts": [{"name": "size", "value": {"type": "Meters", "ref": "one", "kind": "value"}}]}]}}]}"""
            .formatted(CONSOLE);
    String out = Generator.testRunner(new ObjectMapper().readValue(json, Ir.Program.class));
    contains(out,
        "package tests;\n\npublic final class TestRunner {\n",
        "  static final class ConsoleRecorder implements generated.Console {\n",
        "      final java.lang.String call = \"Console.print(\" + generated.Show.show(value) + \")\";\n",
        "      java.lang.System.out.println(\"  \" + call);\n",
        "    static java.lang.Object[] small(java.util.Map<java.lang.String, java.lang.Object> answers) {\n      return new java.lang.Object[] {new generated.Request(generated.Program.one)};\n    }\n",
        "    record(\"small\", \"handle\", Tests::small, (answers, values) -> generated.Program.handle("
            + "new ConsoleRecorder(answers), (generated.Request) values[0]));\n");
  }

  @Test
  void refusesAnotherVersion() throws Exception {
    String json =
        "{\"version\": \"-50\", \"source\": \"a.bm\", \"types\": [], \"operations\": [], \"values\": []}";
    Ir.Program old = new ObjectMapper().readValue(json, Ir.Program.class);
    Generator.Refused e = assertThrows(Generator.Refused.class, () -> Generator.generate(old));
    assertEquals("IR version \"-50\" is not one buttermilk-java reads: it reads \"0.0.0\"", e.getMessage());
  }

  private static final String RANGED =
      """
      {"version": "0.0.0", "source": "minutes.bm",
       "types": [
         {"name": "Minute", "builtin": false, "stored": "int", "limits": {"from": "0", "until": "UNTIL"}},
         {"name": "Offset", "builtin": false, "stored": "long", "limits": {"from": "-10", "until": "10"}},
         {"name": "Now", "builtin": false, "platform": "in",
          "parts": [{"name": "minute", "type": "Minute"}, {"name": "offset", "type": "Offset"}]}],
       "operations": [],
       "contracts": [{"name": "Store", "operations": [{"name": "previous", "params": [], "returns": "Minute"}]}],
       "values": [],
       "functions": [{"name": "half", "entry": true, "at": {"line": 1, "column": 1},
         "params": [{"name": "now", "type": "Now"}], "result": "Minute", "needs": ["Store"],
         "steps": [{"let": "before", "type": "Minute", "at": {"line": 2, "column": 3},
                    "contract": "Store", "operation": "previous", "arguments": []}],
         "returnValue": {"ref": "before", "kind": "local", "type": "Minute"}}]}""";

  private static java.util.Map<String, String> ranged(String until) throws Exception {
    return Generator.generate(new ObjectMapper().readValue(RANGED.replace("UNTIL", until), Ir.Program.class));
  }

  @Test
  void aRangedValueIsCheckedWhereThePlatformHandsItIn() throws Exception {
    java.util.Map<String, String> files = ranged("60");
    String src = all(files);
    contains(src, "Now.bmCheck_(now, \"half: now\");", "Minute.bmCheck_(before, \"Store.previous\");",
        "if (v.value() < 0 || v.value() >= 60) {", "if (v.value() < -10L || v.value() >= 10L) {",
        "public final class BoundaryError extends java.lang.RuntimeException");
    java.nio.file.Path dir = java.nio.file.Files.createTempDirectory("ranged");
    java.nio.file.Path generated = java.nio.file.Files.createDirectories(dir.resolve("generated"));
    for (var file : files.entrySet()) {
      java.nio.file.Files.writeString(generated.resolve(file.getKey()), file.getValue());
    }
    java.nio.file.Files.writeString(generated.resolve("Probe.java"), """
        package generated;

        public final class Probe {
          static java.lang.String run(int answer, int minute, long offset) {
            try {
              Store store = () -> new Minute(answer);
              return java.lang.String.valueOf(Program.half(store, new Now(new Minute(minute), new Offset(offset))).value());
            } catch (BoundaryError e) {
              return e.getMessage();
            }
          }

          public static java.util.List<java.lang.String> all() {
            return java.util.List.of(run(45, 0, -10), run(59, 59, 9), run(45, 60, 0), run(45, -1, 0),
                run(45, 5, 10), run(75, 5, 0));
          }
        }
        """);
    java.util.List<java.lang.String> sources = new java.util.ArrayList<>();
    try (var paths = java.nio.file.Files.list(generated)) {
      paths.forEach(path -> sources.add(path.toString()));
    }
    java.nio.file.Path classes = java.nio.file.Files.createDirectories(dir.resolve("classes"));
    java.util.List<java.lang.String> arguments = new java.util.ArrayList<>(List.of("-d", classes.toString()));
    arguments.addAll(sources);
    assertEquals(0, javax.tools.ToolProvider.getSystemJavaCompiler().run(null, null, null, arguments.toArray(new java.lang.String[0])));
    try (var loader = new java.net.URLClassLoader(new java.net.URL[] {classes.toUri().toURL()})) {
      Object outcomes = loader.loadClass("generated.Probe").getMethod("all").invoke(null);
      assertEquals(List.of("45", "59",
          "half: now.minute: 60 is outside Minute's range 0..<60",
          "half: now.minute: -1 is outside Minute's range 0..<60",
          "half: now.offset: 10 is outside Offset's range -10..<10",
          "Store.previous: 75 is outside Minute's range 0..<60"), outcomes);
    }
  }

  @Test
  void aComparisonThatCannotFailIsLeftOut() throws Exception {
    String src = all(ranged("2147483648"));
    contains(src, "if (v.value() < 0) {");
    assertTrue(!src.contains("2147483648)"), () -> "an upper limit past int is compared:\n" + src);
  }

  @Test
  void aProgramWithoutARangeWritesNoChecks() throws Exception {
    String src = all(Generator.generate(program(METERS, "", "", RETURN_ZERO)));
    assertTrue(!src.contains("BoundaryError") && !src.contains("bmCheck_"), () -> src);
  }
}
