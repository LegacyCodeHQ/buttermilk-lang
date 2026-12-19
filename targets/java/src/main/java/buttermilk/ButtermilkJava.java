package buttermilk;

import com.fasterxml.jackson.core.JacksonException;
import com.fasterxml.jackson.databind.ObjectMapper;
import java.io.IOException;
import java.io.InputStream;
import java.nio.file.FileVisitResult;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.SimpleFileVisitor;
import java.nio.file.attribute.BasicFileAttributes;
import java.util.List;
import java.util.Map;

/**
 * buttermilk-java: the Java target (notebook: targets/java).
 *
 * <p>Reads the IR `buttermilk ir` writes (targets/ir.schema.json) and writes, into a
 * directory, generated/, rewritten on every run, and agent/, where it adds a file only
 * when none is (notebook: targets, Generated and agent code).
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
    Map<String, String> generated = Generator.generate(program);
    Map<String, String> agent = Generator.agentFiles(program);
    String tests = Generator.testRunner(program);
    Path dir = Path.of(args.get(1));
    delete(dir.resolve("generated"));
    Files.createDirectories(dir.resolve("generated"));
    Files.createDirectories(dir.resolve("agent"));
    for (Map.Entry<String, String> file : generated.entrySet()) {
      Files.writeString(dir.resolve("generated").resolve(file.getKey()), file.getValue());
    }
    delete(dir.resolve("tests"));
    Files.createDirectories(dir.resolve("tests"));
    Files.writeString(dir.resolve("tests").resolve("TestRunner.java"), tests);
    for (Map.Entry<String, String> file : agent.entrySet()) {
      Path path = dir.resolve("agent").resolve(file.getKey());
      if (!Files.exists(path)) {
        Files.writeString(path, file.getValue());
      }
    }
    String promises = Generator.promiseTests(program);
    if (promises.isEmpty()) {
      Files.deleteIfExists(dir.resolve("agent").resolve("PromiseTests.java"));
    } else {
      Files.writeString(dir.resolve("agent").resolve("PromiseTests.java"), promises);
    }
    String review = Generator.reviewFile(program);
    if (review.isEmpty()) {
      Files.deleteIfExists(dir.resolve("review.md"));
    } else {
      Files.writeString(dir.resolve("review.md"), review);
    }
  }

  /** Deletes a folder and all it holds, if it is there. */
  private static void delete(Path dir) throws IOException {
    if (!Files.exists(dir)) {
      return;
    }
    Files.walkFileTree(dir, new SimpleFileVisitor<>() {
      @Override
      public FileVisitResult visitFile(Path file, BasicFileAttributes attrs) throws IOException {
        Files.delete(file);
        return FileVisitResult.CONTINUE;
      }

      @Override
      public FileVisitResult postVisitDirectory(Path d, IOException e) throws IOException {
        Files.delete(d);
        return FileVisitResult.CONTINUE;
      }
    });
  }
}
