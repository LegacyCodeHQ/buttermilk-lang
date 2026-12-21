import com.sun.source.tree.ClassTree;
import com.sun.source.tree.MethodTree;
import com.sun.source.util.JavacTask;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import javax.tools.Diagnostic;
import javax.tools.DiagnosticCollector;
import javax.tools.JavaFileObject;
import javax.tools.ToolProvider;

/** Compares parsed methods with the IR-derived reference methods. */
public final class MatchCheck {
  private static String method(Path file, String name) throws IOException {
    var compiler = ToolProvider.getSystemJavaCompiler();
    var diagnostics = new DiagnosticCollector<JavaFileObject>();
    try (var manager = compiler.getStandardFileManager(diagnostics, null, null)) {
      var task = (JavacTask) compiler.getTask(null, manager, diagnostics, List.of("-proc:none"), null,
          manager.getJavaFileObjects(file));
      MethodTree found = null;
      for (var source : task.parse()) {
        for (var declaration : source.getTypeDecls()) {
          if (declaration instanceof ClassTree cls) {
            for (var member : cls.getMembers()) {
              if (member instanceof MethodTree candidate && candidate.getName().contentEquals(name)) {
                if (found != null) throw new IOException(file + ": duplicate method " + name);
                found = candidate;
              }
            }
          }
        }
      }
      for (var diagnostic : diagnostics.getDiagnostics()) {
        if (diagnostic.getKind() == Diagnostic.Kind.ERROR) throw new IOException(diagnostic.toString());
      }
      if (found == null || found.getBody() == null) throw new IOException(file + ": missing method " + name);
      return found.toString();
    }
  }

  public static void main(String[] args) throws IOException {
    if (args.length != 2) throw new IOException("usage: MatchCheck <generated directory> <reference directory>");
    var generated = Path.of(args[0]);
    var references = Path.of(args[1]);
    var rows = Files.readAllLines(references.resolve("manifest"));
    for (String row : rows) {
      var fields = row.split("\t", -1);
      var name = fields[1];
      var source = method(generated.resolve(fields[0]), name);
      var reference = method(references.resolve(fields[2]), name);
      if (!source.equals(reference)) throw new IOException(fields[0] + ":" + name + " differs from IR");
    }
    if (!rows.isEmpty()) System.out.println("checked " + rows.size() + " emitted Java declarations against IR");
  }
}
