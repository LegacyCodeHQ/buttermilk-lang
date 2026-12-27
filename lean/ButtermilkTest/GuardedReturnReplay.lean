import ButtermilkText

open Buttermilk

private def source : String := "
type Amount: int
op Amount: <
type Phase: ready | denied
type Prepared: (value: Amount, phase: Phase)
type Attempt: accepted(value: Amount) | rejected(original: Amount)

fn prepare(amount: Amount, limit: Amount): Prepared {
  return if amount < limit {
    (value = amount, phase = ready)
  } else {
    (value = amount, phase = denied)
  }
}

fn finish(amount: Amount): Amount {
  return amount
}

fn expected(amount: Amount, substitute: Amount): Attempt {
  let prepared: Prepared = prepare(amount, substitute)
  let finished: Amount = finish(prepared.value)
  return accepted(value = finished)
}

fn route(amount: Amount, substitute: Amount): Attempt
  ensures result == expected(amount, substitute) when result == accepted
{
  let prepared: Prepared = prepare(amount, substitute)
  return match prepared.phase {
    ready => {
      let finished: Amount = finish(prepared.value)
      accepted(value = finished)
    }
    denied => rejected(original = amount)
  }
}

entry fn run(amount: Amount, substitute: Amount): Attempt {
  return route(amount, substitute)
}

entry fn reject(amount: Amount): Attempt {
  return rejected(original = amount)
}
"

private def errors (text : String) : List String :=
  match ButtermilkText.readProgram text [] with
  | .error _ => ["parse"]
  | .ok program => program.errors.map (·.id.code)

#guard errors source == []
#guard errors (source.replace "      let finished: Amount = finish(prepared.value)"
  "      let finished: Amount = finish(substitute)") == ["K5"]
#guard errors (source.replace "      accepted(value = finished)" "      accepted(value = finish(finished))") == ["K5"]
#guard errors (source.replace "denied => rejected(original = amount)" "denied => accepted(value = amount)") == ["K5"]
#guard errors (source.replace "expected(amount, substitute) when" "expected(substitute, amount) when") == ["K5"]
