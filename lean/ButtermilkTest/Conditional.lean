import ButtermilkText.Parse

namespace ButtermilkTest.Conditional

open Buttermilk

private def source : String :=
  "type CommitSha: string\nop CommitSha: ==, !=\n" ++
  "entry fn select(left: CommitSha, right: CommitSha): CommitSha {\n" ++
  "  return if left != right { left } else if right == \"new\" { right } else { left }\n}\n"

#guard ((ButtermilkText.readCst source).toOption.map (·.write)) == some source
#guard match ButtermilkText.parseProgram source with
  | .ok file =>
    match file.fns with
    | [{ returnValue := .ifValue first _ _ _ yes no _, .. }] =>
      first.op == .notEqual && yes.steps.isSome && no.steps.isNone &&
        match no.result with
        | .ifValue second _ _ _ _ alternative _ => second.op == .equal && alternative.steps.isSome
        | _ => false
    | _ => false
  | .error _ => false
#guard (ButtermilkText.parseProgram (source.replace " else { left }" "")).isOk == false

end ButtermilkTest.Conditional
