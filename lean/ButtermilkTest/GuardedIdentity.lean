import ButtermilkTest.Verification

namespace ButtermilkTest.Verification

def guardedRecord :=
  "type Identity: string op Identity: == " ++
  "type Phase: pending | ready type Record: (id: Identity, phase: Phase) " ++
  "fn update(record: Record, id: Identity): Record " ++
  "ensures result == record when record.id != id " ++
  "{ return if record.id == id { (id = record.id, phase = ready) } else { record } } " ++
  "entry fn run(record: Record, id: Identity): Phase { let next: Record = update(record, id) return next.phase } " ++
  "test otherId { run((id = \"one\", phase = pending), \"two\") }"

#guard ids guardedRecord == []
#guard ids (guardedRecord.replace "else { record }" "else { (id = id, phase = ready) }") == ["K5"]
private def reversedGuard := guardedRecord.replace "op Identity: ==" "op Identity: !="
  |>.replace "if record.id == id" "if record.id != id"

#guard ids reversedGuard == ["K5"]
#guard ids (reversedGuard.replace "{ (id = record.id, phase = ready) } else { record }"
    "{ record } else { (id = record.id, phase = ready) }") == []

#guard match ButtermilkText.parseProgram "type Identity: string" with
  | .ok file => Buttermilk.admitsResult file "Identity" (.text "one") &&
      !Buttermilk.admitsResult file "Identity" (.number 1)
  | .error _ => false

end ButtermilkTest.Verification
