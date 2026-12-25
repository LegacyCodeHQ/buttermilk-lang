package buttermilk;

import com.fasterxml.jackson.annotation.JsonIgnoreProperties;
import java.util.List;

/**
 * The IR `buttermilk ir` writes (targets/ir.schema.json), as far as buttermilk-java
 * reads it. Positions (`at`) are not read.
 */
final class Ir {
  private Ir() {}

  @JsonIgnoreProperties(ignoreUnknown = true)
  record Program(
      String version,
      String source,
      List<FileInfo> files,
      List<TypeDecl> types,
      List<Operation> operations,
      List<Contract> contracts,
      List<ValueDecl> values,
      List<Function> functions,
      List<Test> tests) {}

  /** One of the program's files, by the name it is imported by. */
  @JsonIgnoreProperties(ignoreUnknown = true)
  record FileInfo(String name) {}

  /** A test: its values, then its call to an entry point. */
  @JsonIgnoreProperties(ignoreUnknown = true)
  record Test(String name, List<Step> steps, Expr call) {}

  /** A function: an entry point, or one with parameters and a body of values. */
  @JsonIgnoreProperties(ignoreUnknown = true)
  record Function(
      String name,
      boolean entry,
      At at,
      List<PartType> params,
      String result,
      List<String> needs,
      List<Step> steps,
      Expr returnValue,
      boolean method,
      String file) {}

  @JsonIgnoreProperties(ignoreUnknown = true)
  record Param(String name, String type) {}

  /**
   * An operation of a contract: its parameters, each `any` or a declared type; what it
   * promises once it has run, and what it assumes, which a reviewer verifies (notebook:
   * reference/promises).
   */
  @JsonIgnoreProperties(ignoreUnknown = true)
  record ContractOp(String name, List<Param> params, String returns, List<Promise> promises, List<String> assumes) {
    ContractOp {
      promises = promises == null ? List.of() : promises;
      assumes = assumes == null ? List.of() : assumes;
    }
  }

  /** What a promise says: a comparison of two terms, or two promises joined by `and` or `or`. */
  @JsonIgnoreProperties(ignoreUnknown = true)
  record Promise(String compare, PromiseTerm left, PromiseTerm right, List<Promise> and, List<Promise> or) {}

  /**
   * A value a promise reads: a parameter and its parts, a query and its arguments, a tag
   * of a type with its parts, a number or text; `parts` is names for a parameter and
   * named values for a tag.
   */
  @JsonIgnoreProperties(ignoreUnknown = true)
  record PromiseTerm(
      String param,
      String query,
      List<PromiseTerm> arguments,
      String tag,
      String type,
      com.fasterxml.jackson.databind.JsonNode parts,
      String number,
      String text) {}

  @JsonIgnoreProperties(ignoreUnknown = true)
  record Contract(String name, List<ContractOp> operations, String file) {}

  @JsonIgnoreProperties(ignoreUnknown = true)
  record PartType(String name, String type) {}

  @JsonIgnoreProperties(ignoreUnknown = true)
  record Choice(String tag, List<PartType> parts) {}

  /** Exactly one of stored, parts or choices. */
  @JsonIgnoreProperties(ignoreUnknown = true)
  record TypeDecl(
      String name,
      boolean builtin,
      String range,
      String stored,
      List<PartType> parts,
      List<Choice> choices,
      String platform,
      String list,
      Boolean nonEmpty,
      Boolean set,
      Boolean map,
      String file,
      Limits limits) {}

  /** A type's range: its first value and the value after its last, as decimal text. */
  @JsonIgnoreProperties(ignoreUnknown = true)
  record Limits(String from, String until) {}

  @JsonIgnoreProperties(ignoreUnknown = true)
  record Field(String name, Expr value) {}

  /** A value: exactly one of number, text, tag (with parts), parts, ref, part, call, apply or convert. */
  @JsonIgnoreProperties(ignoreUnknown = true)
  record Expr(
      String type,
      Long number,
      @com.fasterxml.jackson.annotation.JsonProperty("double") String doubleBits,
      @com.fasterxml.jackson.annotation.JsonProperty("long") Long longValue,
      String text,
      String tag,
      List<Field> parts,
      String ref,
      String kind,
      String part,
      Expr of,
      String call,
      String range,
      Expr start,
      Expr end,
      At at,
      String compare,
      Expr left,
      Expr right,
      String apply,
      List<Expr> arguments,
      List<Expr> list,
      Expr append,
      Expr item,
      Expr convert) {}

  /** Primitive, or defined with a left and right parameter and a body. */
  @JsonIgnoreProperties(ignoreUnknown = true)
  record Operation(
      String type, String op, boolean primitive, String left, String right, Expr body, String file) {}

  @JsonIgnoreProperties(ignoreUnknown = true)
  record ValueDecl(String name, String type, Expr value, String file) {}

  /** A let (with type and value) or a call (with contract, operation, arguments). */
  @JsonIgnoreProperties(ignoreUnknown = true)
  record Step(
      String let,
      String type,
      Expr value,
      String contract,
      String operation,
      List<Expr> arguments,
      Expr returns,
      Expr match,
      List<Arm> arms,
      @com.fasterxml.jackson.annotation.JsonProperty("for") Expr collection,
      String item,
      String itemType,
      String accumulator,
      Expr initial,
      List<Step> steps,
      Expr result) {}

  @JsonIgnoreProperties(ignoreUnknown = true)
  record Arm(String tag, List<Step> steps, Expr result) {}

  /** Where a declaration is, in the `.bm` file. */
  @JsonIgnoreProperties(ignoreUnknown = true)
  record At(int line, int column) {}
}
