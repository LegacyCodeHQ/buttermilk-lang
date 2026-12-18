import Buttermilk.Eval

/-! Source execution with ordered calls, independent of the generated IR. -/

namespace Buttermilk.Source

abbrev Env := List (String × Result)

mutual
/-- Evaluating a value produces the calls made while obtaining its result. -/
inductive RunValue (file : File) (answers : List Answer) : Env → Value → String → List Call → Result → Prop where
  | number : RunValue file answers env (.number digits position) type [] (.number digits.toInt!)
  | text : RunValue file answers env (.text text position) type [] (.text text)
  | parts :
      RunFields file answers env fields (file.partTypes type) calls results →
      RunValue file answers env (.parts fields position) type calls (.parts results)
  | tag :
      RunFields file answers env fields (file.choicePartTypes type name.text) calls results →
      RunValue file answers env (.tag name fields) type calls (.tag name.text results)
  | tagAlone {name : Name} :
      choiceOf? file type name.text = some choice →
      RunValue file answers env (.path name []) type [] (.tag name.text [])
  | path :
      (parts = [] → choiceOf? file type head.text = none) →
      ReadName file answers env head value → value.project parts = some result →
      RunValue file answers env (.path head parts) type [] result
  | primitive {decl : TypeDecl} {op : OpSym} :
      file.typeNamed? type = some decl → decl.body = .stored representation →
      RunValue file answers env left type aCalls (.number a) →
      RunValue file answers env right type bCalls (.number b) →
      RunValue file answers env (.binary op left right) type (aCalls ++ bCalls)
        (.number (match op.op with | .plus => a + b | .minus => a - b | _ => a))
  | defined {op : OpSym} {l r : Name} :
      file.definedOp? type op.op = some (l, r, body) →
      RunValue file answers env left type aCalls a →
      RunValue file answers env right type bCalls b →
      RunValue file answers [(l.text, a), (r.text, b)] body type [] result →
      RunValue file answers env (.binary op left right) type (aCalls ++ bCalls) result
  | list :
      RunArgs file answers env items (List.replicate items.length ((file.listItem? type).getD "")) calls results →
      RunValue file answers env (.list items position) type calls (.list results)
  | call {name : Name} {f : FnDecl} :
      file.fnNamed? name.text = some f →
      RunArgs file answers env args (f.params.map (·.type.text)) calls results →
      RunBody file answers (bindParams f.params results) f.steps f.returnValue f.result.text [] result →
      RunValue file answers env (.call name args) type calls result
  | method {name : Name} {f : FnDecl} :
      file.fnNamed? (methodKey receiver name.text) = some f → f.params ≠ [] →
      RunValue file answers env target receiver recvCalls recv →
      RunArgs file answers env args ((f.params.drop 1).map (·.type.text)) argCalls results →
      RunBody file answers (bindParams f.params (recv :: results)) f.steps f.returnValue f.result.text [] result →
      RunValue file answers env (.method target name args receiver) type (recvCalls ++ argCalls) result
  | matchValue {arms : List (MatchArm Value)} {arm : MatchArm Value} :
      ReadName file answers env subject (.tag tag fields) →
      arms.find? (fun arm => arm.tag.text == tag) = some arm →
      RunBody file answers env (arm.steps.getD []) arm.result type calls result →
      RunValue file answers env (.matchValue subject arms position) type calls result

/-- A name reads its local binding, or a top-level value in an empty scope. -/
inductive ReadName (file : File) (answers : List Answer) : Env → Name → Result → Prop where
  | local {env : Env} {head : Name} : env.lookup head.text = some result → ReadName file answers env head result
  | global {env : Env} {head : Name} {decl : ValueDecl} :
      env.lookup head.text = none → file.values.find? (·.name.text == head.text) = some decl →
      RunValue file answers [] decl.value decl.type.text [] result →
      ReadName file answers env head result

/-- Values in positional order, with their concatenated calls. -/
inductive RunArgs (file : File) (answers : List Answer) : Env →
    List Value → List String → List Call → List Result → Prop where
  | nil : RunArgs file answers env [] [] [] []
  | cons :
      RunValue file answers env value type firstCalls result →
      RunArgs file answers env values types restCalls results →
      RunArgs file answers env (value :: values) (type :: types) (firstCalls ++ restCalls) (result :: results)

/-- Record and choice fields in written order. -/
inductive RunFields (file : File) (answers : List Answer) : Env →
    List (Name × Value) → List String → List Call → List (String × Result) → Prop where
  | nil : RunFields file answers env [] types [] []
  | cons :
      RunValue file answers env value type firstCalls result →
      RunFields file answers env fields types restCalls results →
      RunFields file answers env ((name, value) :: fields) (type :: types) (firstCalls ++ restCalls)
        ((name.text, result) :: results)

/-- Arguments sent to a platform are paths, and reading them emits no calls. -/
inductive ReadArgs (file : File) (answers : List Answer) : Env → List Value → List Result → Prop where
  | nil : ReadArgs file answers env [] []
  | cons :
      ReadName file answers env head value → value.project parts = some result →
      ReadArgs file answers env rest results → ReadArgs file answers env (.path head parts :: rest) (result :: results)

/-- Run the steps in a function or an arm, then evaluate its final value. -/
inductive RunBody (file : File) (answers : List Answer) :
    Env → List Step → Value → String → List Call → Result → Prop where
  | ret :
      RunValue file answers env ret type calls result →
      RunBody file answers env [] ret type calls result
  | bind {name : Name} :
      ValidLowerName name.text →
      RunValue file answers env value t.text firstCalls bound →
      RunBody file answers ((name.text, bound) :: env) steps ret type restCalls result →
      RunBody file answers env (.bind name t value :: steps) ret type (firstCalls ++ restCalls) result
  | call :
      ReadArgs file answers env arguments args →
      RunBody file answers env steps ret type calls result →
      RunBody file answers env (.call contract operation arguments :: steps) ret type
        (⟨contract.text, operation.text, args⟩ :: calls) result
  | ask {contract operation name : Name} :
      (name.text = "_" ∨ ValidLowerName name.text) →
      ReadArgs file answers env arguments args →
      answers.find? (·.call == ⟨contract.text, operation.text, args⟩) =
        some ⟨⟨contract.text, operation.text, args⟩, bound⟩ →
      RunBody file answers ((name.text, bound) :: env) steps ret type calls result →
      RunBody file answers env (.ask name t contract operation arguments :: steps) ret type
        (⟨contract.text, operation.text, args⟩ :: calls) result
end

end Buttermilk.Source
