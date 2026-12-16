package buttermilk;

import com.fasterxml.jackson.core.JacksonException;
import com.fasterxml.jackson.databind.ObjectMapper;
import java.io.IOException;
import java.io.InputStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;

/**
 * buttermilk-java: the Java target (notebook: targets/java).
 *
 * <p>Reads the IR `buttermilk ir` writes (targets/ir.schema.json) and writes, into a
 * directory, a program that runs `main`, gives it each contract's implementation,
 * `ConsoleImpl`, and exits with its exit code: Main.java, and a file for each type.
 *
 * <p>Usage: buttermilk-java &lt;file.json&gt; &lt;directory&gt;
 */
public final class ButtermilkJava {
  private ButtermilkJava() {}

  public static void main(String[] args) {
    try {
      run(List.of(args));
    } catch (Generator.Refused | IOException e) {
      System.err.println("error: " + e.getMessage());
      System.exit(1);
    }
  }

  private static void run(List<String> args) throws IOException, Generator.Refused {
    if (args.size() != 2) {
      throw new Generator.Refused("usage: buttermilk-java <file.json> <directory>");
    }
    Ir.Program program;
    try (InputStream in = Files.newInputStream(Path.of(args.get(0)))) {
      program = new ObjectMapper().readValue(in, Ir.Program.class);
    } catch (JacksonException e) {
      throw new Generator.Refused("not an IR file: " + e.getOriginalMessage());
    }
    Path dir = Path.of(args.get(1));
    Files.createDirectories(dir);
    for (Map.Entry<String, String> file : Generator.generate(program).entrySet()) {
      Files.writeString(dir.resolve(file.getKey()), file.getValue());
    }
  }
}
