package buttermilk;

import com.fasterxml.jackson.core.JacksonException;
import com.fasterxml.jackson.databind.ObjectMapper;
import java.io.IOException;
import java.io.InputStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;

/**
 * buttermilk-java: the Java target (notebook: targets/java).
 *
 * <p>Reads the IR `buttermilk ir` writes (targets/ir.schema.json) and writes Main.java, a
 * program that runs `main`, gives it a console, and exits with its exit code.
 *
 * <p>Usage: buttermilk-java [--test] &lt;file.json&gt; (or the IR on standard input)
 *
 * <p>With --test, the program's console prints each value in the reference's format, (x =
 * 0, y = 0), so a check can compare it with the reference; without it, Java's own,
 * Point[x=0, y=0]. Only the console differs: everything before the marker is the same.
 */
public final class ButtermilkJava {
  private ButtermilkJava() {}

  public static void main(String[] args) {
    boolean test = false;
    List<String> paths = new ArrayList<>();
    for (String a : args) {
      if (a.equals("--test")) {
        test = true;
      } else {
        paths.add(a);
      }
    }
    try {
      System.out.print(run(test, paths));
    } catch (Generator.Refused | IOException e) {
      System.err.println("error: " + e.getMessage());
      System.exit(1);
    }
  }

  private static String run(boolean test, List<String> paths)
      throws IOException, Generator.Refused {
    if (paths.size() > 1) {
      throw new Generator.Refused("usage: buttermilk-java [--test] <file.json>");
    }
    Ir.Program program;
    try (InputStream in =
        paths.isEmpty() ? System.in : Files.newInputStream(Path.of(paths.get(0)))) {
      program = new ObjectMapper().readValue(in, Ir.Program.class);
    } catch (JacksonException e) {
      throw new Generator.Refused("not an IR file: " + e.getOriginalMessage());
    }
    return Generator.generate(program, test);
  }
}
