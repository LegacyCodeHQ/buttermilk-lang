import Buttermilk.Valid

/-!
# Resolving calls of a type's functions

`price.doubled()` names a function of `price`'s type, which only the names in scope
tell. The reader leaves that type empty; `File.resolve` fills it in, each value with
the names in scope where it is written, as the checker sees them. `Fits` checks
that what is filled in is the value's type, so a call resolved wrongly, or not at
all, is refused (F12) (notebook: reference/functions#a-type-s-functions).
-/

namespace Buttermilk

mutual
/-- A value with each call of a type's function given the type of the value it is
called on, with `env` the names in scope, each with its type. -/
private def Value.resolve (file : File) (env : ValueScope) : Value → Value
  | .parts fields position => .parts (Value.resolveFields file env fields) position
  | .tag name fields => .tag name (Value.resolveFields file env fields)
  | .binary op left right => .binary op (Value.resolve file env left) (Value.resolve file env right)
  | .call fn arguments => .call fn (Value.resolveArgs file env arguments)
  | .range left right position => .range (left.resolve file env) (right.resolve file env) position
  | .list items position => .list (Value.resolveArgs file env items) position
  | .method target fn arguments _ =>
    let target := Value.resolve file env target
    .method target fn (Value.resolveArgs file env arguments)
      ((env.typeOf? file target).getD "")
  | .matchValue subject arms position =>
    .matchValue subject (Value.resolveArms file env subject arms) position
  | .ifValue op left right _ yes no position =>
    let left := left.resolve file env
    let right := right.resolve file env
    let operandType := ((env.typeOf? file left).orElse fun _ => env.typeOf? file right).getD ""
    .ifValue op left right operandType (resolveBranch file env yes) (resolveBranch file env no) position
  | v => v

private def resolveBranch (file : File) (env : ValueScope) : ConditionalBranch Value → ConditionalBranch Value
  | ⟨none, result⟩ => ⟨none, result.resolve file env⟩
  | ⟨some steps, result⟩ =>
    let (steps, localEnv) := resolveSteps file env steps
    ⟨some steps, result.resolve file localEnv⟩

/-- An arm's local bindings end with its result. -/
private def Value.resolveArms (file : File) (env : ValueScope) (subject : Name) :
    List (MatchArm Value) → List (MatchArm Value)
  | [] => []
  | ⟨armTag, none, result⟩ :: arms =>
    ⟨armTag, none, result.resolve file (env.select file subject armTag)⟩ ::
      Value.resolveArms file env subject arms
  | ⟨armTag, some steps, result⟩ :: arms =>
    let (steps, localEnv) := resolveSteps file (env.select file subject armTag) steps
    ⟨armTag, some steps, result.resolve file localEnv⟩ :: Value.resolveArms file env subject arms

/-- Values, each resolved. -/
private def Value.resolveArgs (file : File) (env : ValueScope) : List Value → List Value
  | [] => []
  | v :: vs => Value.resolve file env v :: Value.resolveArgs file env vs

/-- Parts given, each value resolved. -/
private def Value.resolveFields (file : File) (env : ValueScope) :
    List (Name × Value) → List (Name × Value)
  | [] => []
  | (name, v) :: fields => (name, Value.resolve file env v) :: Value.resolveFields file env fields
/-- A function's steps resolved, with the names in scope after them. -/
private def resolveSteps (file : File) : ValueScope → List Step → List Step × ValueScope
  | env, [] => ([], env)
  | env, .bind name type value :: steps =>
    let (rest, out) := resolveSteps file (env.bind name.text type.text) steps
    (.bind name type (value.resolve file env) :: rest, out)
  | env, .call contract operation arguments :: steps =>
    let (rest, out) := resolveSteps file env steps
    (.call contract operation (Value.resolveArgs file env arguments) :: rest, out)
  | env, .ask name type contract operation arguments :: steps =>
    let (rest, out) := resolveSteps file (if name.text == "_" then env else env.bind name.text type.text) steps
    (.ask name type contract operation (Value.resolveArgs file env arguments) :: rest, out)
end

/-- A test's lines resolved, with `env` its values so far. -/
def resolveTestLines (file : File) : List (String × String) → List TestLine → List TestLine
  | _, [] => []
  | env, .bind name type value :: lines =>
    .bind name type (value.resolve file ⟨env, []⟩) :: resolveTestLines file ((name.text, type.text) :: env) lines
  | env, .run fn arguments :: lines =>
    .run fn (Value.resolveArgs file ⟨env, []⟩ arguments) :: resolveTestLines file env lines
  | env, .answer contract operation arguments value :: lines =>
    .answer contract operation (Value.resolveArgs file ⟨env, []⟩ arguments) (value.resolve file ⟨env, []⟩) ::
      resolveTestLines file env lines

/-- A declaration resolved. -/
def Decl.resolve (file : File) : Decl → Decl
  | .value v => .value { v with value := v.value.resolve file ⟨[], []⟩ }
  | .op d =>
    match d.form with
    | .defined sym left right body =>
      let env := [(left.text, d.type.text), (right.text, d.type.text)]
      .op { d with form := .defined sym left right (body.resolve file ⟨env, []⟩) }
    | .short _ => .op d
  | .fn f =>
    let (steps, env) := resolveSteps file ⟨f.scope, []⟩ f.steps
    .fn { f with steps, returnValue := f.returnValue.resolve file env }
  | .test t => .test { t with lines := resolveTestLines file [] t.lines }
  | d => d

/-- A file with each call of a type's function resolved. -/
def File.resolve (file : File) : File :=
  { file with decls := file.decls.map (Decl.resolve file) }

end Buttermilk
