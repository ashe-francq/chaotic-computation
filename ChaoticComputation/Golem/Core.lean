import ChaoticComputation.Program

/-!
# The core of the `.golem` language

What every engine must understand: one mind, declared by its genome steps
(touch, grow, link) and its parameters. Growth-rule functions, the Nix-style
part of the language, are sugar that unfolds into exactly these steps; they come
later and won't change this core.

Numbers in a file are written as decimals. The core keeps them as written
(`Decimal`), without choosing a number system: turning a core program into a
`Program` takes an interpretation of decimals into the engine's magnitudes.
-/

/-- A decimal as written in a file: `digits / 10^places`, e.g. `0.75` is
digits 75, places 2. Kept exactly as written; no rounding. -/
structure Decimal where
  digits : Nat
  places : Nat
  deriving Repr, DecidableEq

def Decimal.zero : Decimal := ⟨0, 0⟩
def Decimal.one : Decimal := ⟨1, 0⟩

/-- A core program, as read from a `.golem` file. Nodes are named by strings;
the names are only for whoever wrote the file. -/
structure CoreProgram where
  name : String
  genome : List (Step String Decimal)
  resources : Decimal := Decimal.zero
  birthMaturity : Decimal := Decimal.one
  /-- Growth readiness from each age onward, as `(age, readiness)` pairs. -/
  schedule : List (Decimal × Decimal) := []

/-- The places the program touches the world. -/
def CoreProgram.touches (P : CoreProgram) : List String :=
  P.genome.filterMap fun
    | .touch r => some r
    | _ => none

/-- Turn a core program into a `Program`, given how the engine reads decimals as
strengths and times, how genome connections fade, the learning rule, and how a
written schedule becomes a function of age. -/
def CoreProgram.toProgram {T M : Type} [Magnitude T] [Magnitude M]
    (P : CoreProgram) (num : Decimal → M) (fade : Plasticity T M)
    (learning : LearningRule M)
    (schedule : List (Decimal × Decimal) → T → M) : Program String T M where
  genome := P.genome.map fun
    | .touch r => .touch r
    | .grow p x s => .grow p x ⟨num s.excite, num s.inhibit, num s.modulate⟩
    | .link a b s => .link a b ⟨num s.excite, num s.inhibit, num s.modulate⟩
  fade := fade
  birthMaturity := num P.birthMaturity
  resources := num P.resources
  learning := learning
  schedule := schedule P.schedule

/-- Converting keeps every step: the program has exactly as many genome steps as
the file. -/
theorem CoreProgram.toProgram_length {T M : Type} [Magnitude T] [Magnitude M]
    (P : CoreProgram) (num : Decimal → M) (fade : Plasticity T M)
    (learning : LearningRule M) (schedule : List (Decimal × Decimal) → T → M) :
    (P.toProgram num fade learning schedule).genome.length = P.genome.length := by
  simp [CoreProgram.toProgram]
