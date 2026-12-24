import Buttermilk.Eval

/-! Source execution with ordered calls, independent of the generated IR.

Depth bounds visits to top-level values, defined operations, and called
functions. Evaluating operands, steps, and match arms within the current
function uses the same depth. A finite test run can have any depth.
-/

namespace Buttermilk.Source

abbrev Env := List (String × Result)

mutual
/-- Evaluating a value produces the calls made while obtaining its result. -/
inductive RunValue (file : File) (answers : List Answer) : Nat → Env → Value → String → List Call → Result → Prop where
  | number : RunValue file answers depth env (.number digits position) type [] (.number digits.toInt!)
  | decimal : RunValue file answers depth env (.decimal text position) type [] (.decimal (decimalBits text))
  | text : RunValue file answers depth env (.text text position) type [] (.text text)
  | parts :
      RunFields file answers depth env fields (file.partTypes type) calls results →
      RunValue file answers depth env (.parts fields position) type calls (.parts results)
  | tag :
      RunFields file answers depth env fields (file.choicePartTypes type name.text) calls results →
      RunValue file answers depth env (.tag name fields) type calls (.tag name.text results)
  | tagAlone {name : Name} :
      choiceOf? file type name.text = some choice →
      RunValue file answers depth env (.path name []) type [] (.tag name.text [])
  | path :
      (parts = [] → choiceOf? file type head.text = none) →
      ReadName file answers depth env head value → value.project parts = some result →
      RunValue file answers depth env (.path head parts) type [] result
  | primitive {decl : TypeDecl} {op : OpSym} :
      file.typeNamed? type = some decl → decl.body = .stored representation →
      RunValue file answers depth env left type aCalls (.number a) →
      RunValue file answers depth env right type bCalls (.number b) →
      op.op.canEvaluate b = true →
      RunValue file answers depth env (.binary op left right) type (aCalls ++ bCalls)
        (.number (op.op.arithmetic (file.isLong type) a b))
  | unwrapped {op : OpSym} :
      (type == "int" || type == "long") = true → file.typeNamed? type = none →
      file.definedOp? type op.op = none →
      RunValue file answers depth env left type aCalls (.number a) →
      RunValue file answers depth env right type bCalls (.number b) →
      op.op.canEvaluate b = true →
      RunValue file answers depth env (.binary op left right) type (aCalls ++ bCalls)
        (.number (op.op.arithmetic (file.isLong type) a b))
  | convert {target : Name} {decl : TypeDecl} :
      file.typeNamed? target.text = some decl → decl.body = .stored representation →
      RunValue file answers depth env value representation.text calls (.number n) → decl.admits n = true →
      RunValue file answers depth env (.convert target value) type calls (.number n)
  | defined {op : OpSym} {l r : Name} :
      file.definedOp? type op.op = some (l, r, body) →
      RunValue file answers (depth + 1) env left type aCalls a →
      RunValue file answers (depth + 1) env right type bCalls b →
      RunValue file answers depth [(l.text, a), (r.text, b)] body type [] result →
      RunValue file answers (depth + 1) env (.binary op left right) type (aCalls ++ bCalls) result
  | range :
      file.rangeItem? type = some item → a ≤ b →
      RunValue file answers depth env start item leftCalls (.number a) →
      RunValue file answers depth env upper item rightCalls (.number b) →
      RunValue file answers depth env (.range start upper position) type (leftCalls ++ rightCalls) (rangeResult a b)
  | list :
      RunArgs file answers depth env items (List.replicate items.length ((file.listItem? type).getD "")) calls results →
      RunValue file answers depth env (.list items position) type calls (.list results)
  | call {name : Name} {f : FnDecl} :
      file.fnNamed? name.text = some f →
      RunArgs file answers (depth + 1) env args (f.params.map (·.type.text)) calls results →
      RunBody file answers depth (bindParams f.params results) f.steps f.returnValue f.result.text [] result →
      RunValue file answers (depth + 1) env (.call name args) type calls result
  | listAppend :
      RunValue file answers depth env target receiver firstCalls (.list items) →
      RunValue file answers depth env item ((file.listItem? receiver).getD "") lastCalls last →
      RunValue file answers depth env (.listAppend target item methodName receiver) type
        (firstCalls ++ lastCalls) (.list (appendItem items last))
  | method {name : Name} {f : FnDecl} :
      file.fnNamed? (methodKey receiver name.text) = some f → f.params ≠ [] →
      RunValue file answers (depth + 1) env target receiver recvCalls recv →
      RunArgs file answers (depth + 1) env args ((f.params.drop 1).map (·.type.text)) argCalls results →
      RunBody file answers depth (bindParams f.params (recv :: results)) f.steps f.returnValue f.result.text [] result →
      RunValue file answers (depth + 1) env (.method target name args receiver) type (recvCalls ++ argCalls) result
  | matchValue {arms : List (MatchArm Value)} {arm : MatchArm Value} :
      ReadName file answers depth env subject (.tag tag fields) →
      arms.find? (fun arm => arm.tag.text == tag) = some arm →
      RunBody file answers depth env (arm.steps.getD []) arm.result type calls result →
      RunValue file answers depth env (.matchValue subject [] arms position) type calls result

  | forValue {item accumulator : Name} {body : ConditionalBranch Value} :
      ValidLowerName item.text → ValidLowerName accumulator.text →
      RunValue file answers depth env collection collectionType collectionCalls values →
      ForCursor.ofResult values = some cursor →
      RunValue file answers depth env initial type initialCalls state →
      RunFor file answers depth env item.text accumulator.text body type cursor state calls result →
      RunValue file answers depth env (.forValue item collection collectionType accumulator initial body position) type
        ((collectionCalls ++ initialCalls) ++ calls) result

  | ifValue {op : OpSym} {yes no : ConditionalBranch Value} :
      RunValue file answers depth env left operandType leftCalls a →
      RunValue file answers depth env right operandType rightCalls b →
      (let branch := if op.op.test a b then yes else no
       RunBody file answers depth env (branch.steps.getD []) branch.result type branchCalls result) →
      RunValue file answers depth env (.ifValue op left right operandType yes no position) type
        (leftCalls ++ rightCalls ++ branchCalls) result

/-- A name reads its local binding, or a top-level value in an empty scope. -/
inductive ReadName (file : File) (answers : List Answer) : Nat → Env → Name → Result → Prop where
  | local {env : Env} {head : Name} : env.lookup head.text = some result → ReadName file answers depth env head result
  | global {env : Env} {head : Name} {decl : ValueDecl} :
      env.lookup head.text = none → file.values.find? (·.name.text == head.text) = some decl →
      RunValue file answers depth [] decl.value decl.type.text [] result →
      ReadName file answers (depth + 1) env head result

/-- Values in positional order, with their concatenated calls. -/
inductive RunArgs (file : File) (answers : List Answer) : Nat → Env →
    List Value → List String → List Call → List Result → Prop where
  | nil : RunArgs file answers depth env [] [] [] []
  | cons :
      RunValue file answers depth env value type firstCalls result →
      RunArgs file answers depth env values types restCalls results →
      RunArgs file answers depth env (value :: values) (type :: types) (firstCalls ++ restCalls) (result :: results)

/-- Record and choice fields in written order. -/
inductive RunFields (file : File) (answers : List Answer) : Nat → Env →
    List (Name × Value) → List String → List Call → List (String × Result) → Prop where
  | nil : RunFields file answers depth env [] types [] []
  | cons :
      RunValue file answers depth env value type firstCalls result →
      RunFields file answers depth env fields types restCalls results →
      RunFields file answers depth env ((name, value) :: fields) (type :: types) (firstCalls ++ restCalls)
        ((name.text, result) :: results)

/-- Arguments sent to a platform are paths, and reading them emits no calls. -/
inductive ReadArgs (file : File) (answers : List Answer) : Nat → Env → List Value → List Result → Prop where
  | nil : ReadArgs file answers depth env [] []
  | cons :
      ReadName file answers depth env head value → value.project parts = some result →
      ReadArgs file answers depth env rest results → ReadArgs file answers depth env (.path head parts :: rest) (result :: results)

/-- Run the steps in a function or an arm, then evaluate its final value. -/
inductive RunBody (file : File) (answers : List Answer) : Nat → Env → List Step → Value → String → List Call → Result → Prop where
  | ret :
      RunValue file answers depth env ret type calls result →
      RunBody file answers depth env [] ret type calls result
  | bind {name : Name} :
      ValidLowerName name.text →
      RunValue file answers depth env value t.text firstCalls bound →
      RunBody file answers depth ((name.text, bound) :: env) steps ret type restCalls result →
      RunBody file answers depth env (.bind name t value :: steps) ret type (firstCalls ++ restCalls) result
  | call :
      ReadArgs file answers depth env arguments args →
      RunBody file answers depth env steps ret type calls result →
      RunBody file answers depth env (.call contract operation arguments :: steps) ret type
        (⟨contract.text, operation.text, args⟩ :: calls) result
  | ask {contract operation name : Name} :
      (name.text = "_" ∨ ValidLowerName name.text) →
      ReadArgs file answers depth env arguments args →
      answers.find? (·.call == ⟨contract.text, operation.text, args.map Result.answerKey⟩) =
        some ⟨⟨contract.text, operation.text, args.map Result.answerKey⟩, bound⟩ →
      RunBody file answers depth ((name.text, bound) :: env) steps ret type calls result →
      RunBody file answers depth env (.ask name t contract operation arguments :: steps) ret type
        (⟨contract.text, operation.text, args⟩ :: calls) result

/-- Each item starts with the current accumulator and the original surrounding scope. -/
inductive RunFor (file : File) (answers : List Answer) : Nat → Env → String → String →
    ConditionalBranch Value → String → ForCursor → Result → List Call → Result → Prop where
  | done : cursor.advance = none → RunFor file answers depth env item accumulator body type cursor state [] state
  | next :
      cursor.advance = some (value, rest) →
      RunBody file answers depth ((accumulator, state) :: (item, value) :: env)
        (body.steps.getD []) body.result type firstCalls nextState →
      RunFor file answers depth env item accumulator body type rest nextState moreCalls final →
      RunFor file answers depth env item accumulator body type cursor state (firstCalls ++ moreCalls) final

end

/-- A positional argument interpretation produces one value of each parameter type. -/
theorem RunArgs.resultLength :
    ∀ {values types calls results}, RunArgs file answers depth env values types calls results →
      types.length = results.length
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons _ rest => congrArg Nat.succ (RunArgs.resultLength rest)
termination_by structural _ _ _ _ run => run

/-- Test answers evaluate typed arguments as values and `any` arguments as names. -/
inductive RunAnswerArgs (file : File) (answers : List Answer) (depth : Nat) (env : Env) :
    List Value → List ParamDecl → List Result → Prop where
  | nil : RunAnswerArgs file answers depth env [] [] []
  | any {param : ParamDecl} :
      param.type.text = "any" → ReadName file answers depth env head base →
      base.project parts = some result →
      RunAnswerArgs file answers depth env values params results →
      RunAnswerArgs file answers depth env (.path head parts :: values) (param :: params) (result :: results)
  | typed {param : ParamDecl} :
      param.type.text ≠ "any" → RunValue file answers depth env value param.type.text [] result →
      RunAnswerArgs file answers depth env values params results →
      RunAnswerArgs file answers depth env (value :: values) (param :: params) (result :: results)

/-- Running a test gives the entry point its parameters and the supplied answers,
then records its calls and result. Test setup itself makes no calls. -/
inductive RunTestLines (file : File) (depth : Nat) :
    List Answer → Env → List TestLine → TestRecord → Prop where
  | bind {name t : Name} :
      ValidLowerName name.text → RunValue file answers depth env value t.text [] bound →
      RunTestLines file depth answers ((name.text, bound) :: env) lines out →
      RunTestLines file depth answers env (.bind name t value :: lines) out
  | answer {contract operation : Name} {c : ContractDecl} {o : ContractOpDecl} :
      file.contractNamed? contract.text = some c → c.opNamed? operation.text = some o →
      RunAnswerArgs file answers depth env arguments o.params args →
      RunValue file answers depth env value o.result.text [] result →
      RunTestLines file depth (answers ++ [⟨⟨contract.text, operation.text, args.map Result.answerKey⟩, result⟩]) env lines out →
      RunTestLines file depth answers env (.answer contract operation arguments value :: lines) out
  | run {name : Name} {f : FnDecl} :
      file.fnNamed? name.text = some f →
      RunArgs file answers depth env arguments (f.params.map (·.type.text)) [] args →
      RunBody file answers depth (bindParams f.params args) f.steps f.returnValue f.result.text calls result →
      RunTestLines file depth answers env (.run name arguments :: lines) ⟨name.text, args, calls, result⟩

/-- A finite source execution under the test's own inputs and platform answers. -/
def RunsTest (file : File) (t : TestDecl) (result : TestRecord) : Prop :=
  ∃ depth, RunTestLines file depth [] [] t.lines result

end Buttermilk.Source
