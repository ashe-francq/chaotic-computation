import ChaoticComputation.Golem.Core

/-!
# Reading `.golem` files (core form)

Grammar of the core form:

```
program   := "mind" NAME "{" item* "}"
item      := "touch" NAME ";"
           | "grow" NAME "from" NAME strengths ";"
           | "link" NAME "->" NAME strengths ";"
           | "resources" "=" NUMBER ";"
           | "birth-maturity" "=" NUMBER ";"
           | "schedule" "=" "{" (NUMBER "=" NUMBER ";")* "}" ";"
strengths := "{" (("excite" | "inhibit" | "modulate") "=" NUMBER ";")* "}"
```

`#` starts a comment that runs to the end of the line. Names may contain
letters, digits, `-` and `_` (write `a -> b` with spaces). Missing strengths are
zero; missing resources are zero; missing birth maturity is one.

The reader is written for running, not yet for proving: its loops are marked
`partial`. A total version, with proofs that reading matches the grammar, can
replace it once the language settles.
-/

/-- A token of the core form. -/
inductive Tok where
  | name (s : String)
  | num (d : Decimal)
  | sym (s : String)
  deriving Repr, DecidableEq, Inhabited

def Tok.show : Tok → String
  | .name s => s!"name '{s}'"
  | .num d => s!"number {d.digits}e-{d.places}"
  | .sym s => s!"'{s}'"

private def isNameChar (c : Char) : Bool :=
  c.isAlphanum || c == '-' || c == '_'

/-- Split the source into tokens. -/
partial def tokenize (src : String) : Except String (List Tok) :=
  go src.toList []
where
  go : List Char → List Tok → Except String (List Tok)
    | [], acc => .ok acc.reverse
    | '#' :: rest, acc => go (rest.dropWhile (· != '\n')) acc
    | '-' :: '>' :: rest, acc => go rest (.sym "->" :: acc)
    | c :: rest, acc =>
      if c.isWhitespace then go rest acc
      else if c == '{' || c == '}' || c == ';' || c == '=' then
        go rest (.sym c.toString :: acc)
      else if c.isDigit then
        let (whole, r1) := (c :: rest).span Char.isDigit
        match r1 with
        | '.' :: r2 =>
          let (frac, r3) := r2.span Char.isDigit
          let digits := String.ofList (whole ++ frac) |>.toNat!
          go r3 (.num ⟨digits, frac.length⟩ :: acc)
        | _ => go r1 (.num ⟨(String.ofList whole).toNat!, 0⟩ :: acc)
      else if isNameChar c then
        let rec takeName : List Char → List Char × List Char
          | '-' :: '>' :: r => ([], '-' :: '>' :: r)
          | x :: r => if isNameChar x then
              let (n, r') := takeName r; (x :: n, r') else ([], x :: r)
          | [] => ([], [])
        let (n, r) := takeName (c :: rest)
        go r (.name (String.ofList n) :: acc)
      else .error s!"unexpected character '{c}'"

abbrev Reader := StateT (List Tok) (Except String)

private def next : Reader Tok := do
  match (← get) with
  | t :: ts => set ts; pure t
  | [] => throw "unexpected end of file"

private def peek : Reader (Option Tok) := do
  pure (← get).head?

private def expect (t : Tok) : Reader Unit := do
  let got ← next
  if got != t then throw s!"expected {t.show}, found {got.show}"

private def readName : Reader String := do
  match ← next with
  | .name s => pure s
  | t => throw s!"expected a name, found {t.show}"

private def readNum : Reader Decimal := do
  match ← next with
  | .num d => pure d
  | t => throw s!"expected a number, found {t.show}"

/-- Read a strengths block `{ excite = …; inhibit = …; modulate = …; }`. -/
private partial def readStrengths : Reader (Strengths Decimal) := do
  expect (.sym "{")
  let rec loop (s : Strengths Decimal) : Reader (Strengths Decimal) := do
    if (← peek) == some (.sym "}") then
      let _ ← next; pure s
    else
      let key ← readName
      expect (.sym "="); let v ← readNum; expect (.sym ";")
      match key with
      | "excite" => loop { s with excite := v }
      | "inhibit" => loop { s with inhibit := v }
      | "modulate" => loop { s with modulate := v }
      | k => throw s!"unknown strength '{k}' (expected excite, inhibit or modulate)"
  loop ⟨Decimal.zero, Decimal.zero, Decimal.zero⟩

private partial def readSchedule : Reader (List (Decimal × Decimal)) := do
  expect (.sym "{")
  let rec loop (acc : List (Decimal × Decimal)) : Reader (List (Decimal × Decimal)) := do
    if (← peek) == some (.sym "}") then
      let _ ← next; pure acc.reverse
    else
      let age ← readNum; expect (.sym "="); let v ← readNum; expect (.sym ";")
      loop ((age, v) :: acc)
  loop []

/-- Read the items inside a `mind { … }` block. -/
private partial def readItems (P : CoreProgram) : Reader CoreProgram := do
  if (← peek) == some (.sym "}") then
    let _ ← next
    pure { P with genome := P.genome.reverse }
  else
    match ← readName with
    | "touch" =>
      let r ← readName; expect (.sym ";")
      readItems { P with genome := .touch r :: P.genome }
    | "grow" =>
      let x ← readName; expect (.name "from"); let p ← readName
      let s ← readStrengths; expect (.sym ";")
      readItems { P with genome := .grow p x s :: P.genome }
    | "link" =>
      let a ← readName; expect (.sym "->"); let b ← readName
      let s ← readStrengths; expect (.sym ";")
      readItems { P with genome := .link a b s :: P.genome }
    | "resources" =>
      expect (.sym "="); let v ← readNum; expect (.sym ";")
      readItems { P with resources := v }
    | "birth-maturity" =>
      expect (.sym "="); let v ← readNum; expect (.sym ";")
      readItems { P with birthMaturity := v }
    | "schedule" =>
      expect (.sym "="); let sch ← readSchedule; expect (.sym ";")
      readItems { P with schedule := sch }
    | w => throw s!"unknown item '{w}'"

/-- Read a core-form `.golem` program from its source text. -/
def readGolem (src : String) : Except String CoreProgram := do
  let toks ← tokenize src
  let (P, rest) ← (do
      expect (.name "mind")
      let n ← readName
      expect (.sym "{")
      readItems { name := n, genome := [] } : Reader CoreProgram).run toks
  if rest.isEmpty then pure P
  else throw s!"unexpected {rest.head!.show} after the end of the mind"
