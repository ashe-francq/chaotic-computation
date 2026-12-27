import ChaoticComputation.Golem.Read

/-- Show a decimal as written. -/
def showDecimal (d : Decimal) : String :=
  if d.places == 0 then toString d.digits
  else
    let cs := (toString d.digits).toList
    let cs := List.replicate (d.places + 1 - cs.length) '0' ++ cs
    let k := cs.length - d.places
    String.ofList (cs.take k) ++ "." ++ String.ofList (cs.drop k)

def showStrengths (s : Strengths Decimal) : String :=
  s!"excite {showDecimal s.excite}, inhibit {showDecimal s.inhibit}, modulate {showDecimal s.modulate}"

def showStep : Step String Decimal → String
  | .touch r => s!"touch {r}"
  | .grow p x s => s!"grow {x} from {p} ({showStrengths s})"
  | .link a b s => s!"link {a} -> {b} ({showStrengths s})"

/-- `golem FILE`: read a core-form `.golem` file and print what it declares. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let src ← IO.FS.readFile path
    match readGolem src with
    | .error e =>
      IO.eprintln s!"{path}: {e}"
      pure 1
    | .ok P =>
      IO.println s!"mind {P.name}"
      let ts := P.touches
      if ts.length ≤ 8 then
        IO.println s!"  touches the world at: {", ".intercalate ts}"
      else
        IO.println s!"  touches the world at {ts.length} places: {", ".intercalate (ts.take 5)}, …"
      IO.println s!"  genome ({P.genome.length} steps):"
      for st in P.genome do IO.println s!"    {showStep st}"
      IO.println s!"  resources {showDecimal P.resources}, birth maturity {showDecimal P.birthMaturity}"
      unless P.schedule.isEmpty do
        IO.println s!"  schedule: {", ".intercalate (P.schedule.map fun (a, v) => s!"from age {showDecimal a}: {showDecimal v}")}"
      pure 0
  | _ =>
    IO.eprintln "usage: golem FILE.golem"
    pure 2
