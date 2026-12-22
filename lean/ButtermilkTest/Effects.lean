import ButtermilkTest.Verification

namespace ButtermilkTest.Verification

def inspectProgram := "type Action: cancel | submit type State: yes | no " ++
  "platform Git { fn inspect(): State fn touch(): unit } " ++
  "entry fn run(action: Action): State needs { Git } " ++
  "ensures calls(Git) == 0 when action == cancel " ++
  "ensures calls(Git.inspect) == 1 when action == submit " ++
  "{ return match action { cancel => no submit => { Git.touch() let s: State = Git.inspect() s } } }"

#guard ids inspectProgram == []
#guard ids (inspectProgram.replace "cancel => no" "cancel => { Git.touch() no }") == ["K5"]
#guard ids (inspectProgram.replace "== 1" "== 2") == ["K5"]
#guard ids (inspectProgram.replace "calls(Git.inspect)" "calls(Git.missing)") == ["K2"]

def loginProgram := "type Action: enable | disable type State: on | off " ++
  "platform Login { fn status(): State fn start(): unit promises status() != off " ++
  "fn stop(): unit promises status() == off } " ++
  "entry fn run(action: Action): State needs { Login } " ++
  "ensures result != off when action == enable ensures result == off when action == disable " ++
  "{ return match action { enable => { Login.start() let a: State = Login.status() a } " ++
  "disable => { Login.stop() let b: State = Login.status() b } } }"

#guard ids loginProgram == []
#guard ids (loginProgram.replace "promises status() == off" "") == ["K5"]
#guard ids (loginProgram.replace "Login.stop()" "Login.start() Login.stop() Login.start()") == ["K5"]
#guard ids (loginProgram.replace "let b: State = Login.status() b" "let _: State = Login.status() on") == ["K5"]


-- A guarded tag can be reached through aliases of two different fields.
def nestedInspection :=
  "type Stage: first | last type Flow: active(step: Stage) | finished " ++
  "type Setup: (flow: Flow) type Action: submit | cancel type Status: yes | no " ++
  "platform Git { fn inspect(): Status } " ++
  "entry fn run(c: Setup, action: Action): Status needs { Git } " ++
  "ensures calls(Git) == 0 when action == cancel " ++
  "ensures calls(Git) == 0 when c.flow == active(step = first) " ++
  "ensures calls(Git.inspect) == 1 when c.flow == active(step = last) and action == submit " ++
  "{ let flow: Flow = c.flow return match flow { finished => no active => { " ++
  "let s: Stage = flow.step match s { first => no last => match action { " ++
  "cancel => no submit => { let status: Status = Git.inspect() status } } } } } }"

#guard ids nestedInspection == []
#guard ids (nestedInspection.replace "step = last" "step = first") == ["K5"]
#guard ids (nestedInspection.replace "step = last" "step = missing") == ["K2"]
#guard ids (nestedInspection.replace "let status:" "let _: Status = Git.inspect() let status:") == ["K5"]
#guard ids (nestedInspection.replace "step = first" "step = last") == ["K5"]
#guard ids (loginProgram.replace "promises status() == off" "promises status() != off") == ["K5"]

def guardedReturn := "type Permission: denied | granted type Decision: stop | proceed " ++
  "entry fn run(permission: Permission): Decision " ++
  "ensures result != proceed when permission == denied " ++
  "{ return match permission { denied => stop granted => proceed } }"

#guard ids guardedReturn == []
#guard ids (guardedReturn.replace "denied => stop granted => proceed" "denied => proceed granted => stop") == ["K5"]
#guard ids (guardedReturn.replace "permission == denied" "permission == granted") == ["K5"]

end ButtermilkTest.Verification
