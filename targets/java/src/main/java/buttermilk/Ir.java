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
      List<TypeDecl> types,
      List<Operation> operations,
      List<Contract> contracts,
      List<ValueDecl> values,
      MainDecl main) {}

  @JsonIgnoreProperties(ignoreUnknown = true)
  record Param(String name, String type) {}

  /** An operation of a contract: its parameters, each `any` or a declared type. */
  @JsonIgnoreProperties(ignoreUnknown = true)
  record ContractOp(String name, List<Param> params, String returns) {}

  @JsonIgnoreProperties(ignoreUnknown = true)
  record Contract(String name, List<ContractOp> operations) {}

  @JsonIgnoreProperties(ignoreUnknown = true)
  record PartType(String name, String type) {}

  @JsonIgnoreProperties(ignoreUnknown = true)
  record Choice(String tag, List<PartType> parts) {}

  /** Exactly one of stored, parts or choices. */
  @JsonIgnoreProperties(ignoreUnknown = true)
  record TypeDecl(
      String name, boolean builtin, String stored, List<PartType> parts, List<Choice> choices) {}

  @JsonIgnoreProperties(ignoreUnknown = true)
  record Field(String name, Expr value) {}

  /** A value: exactly one of number, text, tag (with parts), parts, ref, part or call. */
  @JsonIgnoreProperties(ignoreUnknown = true)
  record Expr(
      String type,
      Long number,
      String text,
      String tag,
      List<Field> parts,
      String ref,
      String kind,
      String part,
      Expr of,
      String call,
      Expr left,
      Expr right) {}

  /** Primitive, or defined with a left and right parameter and a body. */
  @JsonIgnoreProperties(ignoreUnknown = true)
  record Operation(
      String type, String op, boolean primitive, String left, String right, Expr body) {}

  @JsonIgnoreProperties(ignoreUnknown = true)
  record ValueDecl(String name, String type, Expr value) {}

  /** A let (with type and value) or a call (with contract, operation, arguments). */
  @JsonIgnoreProperties(ignoreUnknown = true)
  record Step(
      String let,
      String type,
      Expr value,
      String contract,
      String operation,
      List<Expr> arguments) {}

  @JsonIgnoreProperties(ignoreUnknown = true)
  record MainDecl(List<String> needs, List<Step> steps, Expr exitCode) {}
}
