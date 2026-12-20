import ButtermilkText
import Buttermilk.Symbolic
open Buttermilk Buttermilk.IR Buttermilk.Symbolic

private def program : Program :=
  { source := "test", functions := [], values := [], contracts := [], operations := [], types := [] }

private def checkExpr (e : Expr) : Bool :=
  match expr program {} 20 [("p", .text "arbitrary")] e with
  | .ok v => v.val == .text "arbitrary"
  | .error _ => false

#guard checkExpr (.ref .param "p" "Payload")
#guard !checkExpr (.text "arbitrary" "Payload")
#guard !checkExpr (.part (.ref .param "p" "Payload") "unseen" "Payload")

private def verifyExample (rows : String) : Bool :=
  match ButtermilkText.readProgram "type State: active | done
let first: State = active
entry fn keep(s: State): State {
  return s
}
entry fn begin(): State {
  return first
}
" [] with
  | .error _ => false
  | .ok file => file.errors.isEmpty && (ButtermilkText.Equations.verify file.forIR rows).isOk

#guard verifyExample r#"[["shape","State","active|done"],["value","first","active"],["prove","id","keep",["$x"],"$x"]]"#
#guard !verifyExample r#"[["prove","bad","keep",["$x"],"$y"]]"#
#guard !verifyExample r#"[["value","first","done"],["prove","id","keep",["$x"],"$x"]]"#
#guard !verifyExample r#"[["shape","State","active"],["prove","id","keep",["$x"],"$x"]]"#
#guard !verifyExample r#"[["prove","missing call","keep",["$x"],"$x",["answer","S","get",[],"$x"]]]"#

private def verifyEffect (rows : String) : Bool :=
  match ButtermilkText.readProgram "type State: active | done
platform Service {
  fn get(s: State): State
}
fn helper(s: State): State {
  return s
}
entry fn read(s: State): State needs { Service } {
  let reply: State = Service.get(s)
  return helper(reply)
}
" [] with
  | .error _ => false
  | .ok file => file.errors.isEmpty && (ButtermilkText.Equations.verify file.forIR rows).isOk

#guard verifyEffect r#"[["prove","when","read",["$x"],"$out",["answer","Service","get",["$x"],"$r"],["given","helper",["$r"],"$out"]]]"#
#guard !verifyEffect r#"[["prove","wrong input","read",["$x"],"$out",["answer","Service","get",["$x"],"$r"],["given","helper",["$x"],"$out"]]]"#
#guard !verifyEffect r#"[["prove","wrong answer","read",["$x"],"$r",["answer","Service","get",["$other"],"$r"]]]"#
