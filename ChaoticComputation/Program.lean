import ChaoticComputation.Executor

/-!
# Programs

A program is a **body plan for a mind**, written declaratively. It says what the
mind is made of; an executor works out how it runs (like Nix declaring a system,
except this one keeps growing after it's built). The logic underneath is how
anything in it gets read and combined.

A program's core is its **genome**: a list of developmental steps. A `.golem`
file writes the genome with seeds and reusable growth rules (Nix-style
functions); evaluating the file unfolds those rules into this flat list of
steps, the way a recipe unfolds into actions. There are three kinds of step:

* **touch** a node: a place where the mind touches the world. Not an input or an
  output: each coupling works both ways, the way seeing involves moving your
  eyes. Something arriving there is sensing; activity there is acting, as an
  observer would read it;
* **grow** a new node off an existing one, connected with some strengths;
* **link** two nodes with some strengths.

Developing the genome gives the starting structure. Alongside it, a program
gives how genome connections fade over time, how established they are at
birth, the starting resources, the learning rule, and a **growth schedule**
(how readily it grows at each age, so critical periods and slowing with age can
be written down).

A program lists no instincts or behaviours. It describes a starting structure
and growth rules that tend to produce them. Everything in it can be revised over
the mind's life, on its own timescale, the genome included; only the executor
contract, the physics it lives in, is fixed.

What the genome builds counts as established from the start: genome
connections have positive maturity, so they can fade but are never deleted as
unused newborns (`genome_kept`). Every coupling must end up connected.

Still open: the growth schedule is recorded but not yet used by the contract
(that needs the machine to keep track of its age), and nothing reads `.golem`
files yet.
-/

/-- The three strengths a connection can carry, in any mix. -/
structure Strengths (M : Type) where
  excite : M
  inhibit : M
  modulate : M

/-- One developmental step of a genome. -/
inductive Step (R M : Type) where
  /-- `r` is a place where the mind touches the world. -/
  | touch (r : R) : Step R M
  /-- Grow the new node `x` off `parent`, connected with these strengths. -/
  | grow (parent x : R) (str : Strengths M) : Step R M
  /-- Connect `a` to `b` with these strengths. -/
  | link (a b : R) (str : Strengths M) : Step R M

/-- A program: a body plan for a mind. -/
structure Program (R T M : Type) [Magnitude T] [Magnitude M] where
  /-- The developmental steps, unfolded from the `.golem` file's growth rules. -/
  genome : List (Step R M)
  /-- How genome connections fade over time. -/
  fade : Plasticity T M
  /-- How established genome connections are at birth. -/
  birthMaturity : M
  /-- Free capacity for growth at birth. -/
  resources : M
  /-- How connections change with use. -/
  learning : LearningRule M
  /-- How readily it grows at each age. -/
  schedule : T → M

/-- The connection a program builds from `a` to `b` with given strengths. -/
def Program.conn {R T M : Type} [Magnitude T] [Magnitude M]
    (P : Program R T M) (a b : R) (str : Strengths M) : Connection R T M :=
  { source := a, target := b,
    excite := str.excite, inhibit := str.inhibit, modulate := str.modulate,
    maturity := P.birthMaturity,
    excitePlasticity := P.fade, inhibitPlasticity := P.fade, modulatePlasticity := P.fade }

/-- Carry out one developmental step. -/
def Program.apply {R T M : Type} [Magnitude T] [Magnitude M]
    (P : Program R T M) (n : Network R T M) : Step R M → Network R T M
  | .touch _ => n
  | .grow parent x str => ⟨n.connections ++ [P.conn parent x str]⟩
  | .link a b str => ⟨n.connections ++ [P.conn a b str]⟩

/-- The structure the genome develops into. -/
def Program.network {R T M : Type} [Magnitude T] [Magnitude M]
    (P : Program R T M) : Network R T M :=
  P.genome.foldl P.apply ⟨[]⟩

/-- The places where the mind touches the world. -/
def Program.couplings {R T M : Type} [Magnitude T] [Magnitude M]
    (P : Program R T M) (r : R) : Prop :=
  Step.touch r ∈ P.genome

/-- The machine at birth: the developed structure, nothing active yet. -/
def Program.initial {R T M : Type} [Magnitude T] [Magnitude M]
    (P : Program R T M) : MachineState R T M :=
  { network := P.network, active := fun _ => False,
    excitation := fun _ => Magnitude.zero, inhibition := fun _ => Magnitude.zero,
    trace := fun _ => Magnitude.zero, modulation := fun _ => Magnitude.zero,
    resources := P.resources }

/-- A well-formed program: genome connections start established, and every
place it touches the world ends up connected. -/
structure Program.WellFormed {R T M : Type} [Magnitude T] [Magnitude M]
    (P : Program R T M) : Prop where
  birth_established : (Magnitude.zero : M) < P.birthMaturity
  couplings_present : ∀ r, P.couplings r → P.network.Has r

/-- Every connection the genome builds has the program's birth maturity. -/
theorem Program.network_maturity {R T M : Type} [Magnitude T] [Magnitude M]
    (P : Program R T M) : ∀ c ∈ P.network.connections, c.maturity = P.birthMaturity := by
  unfold Program.network
  suffices h : ∀ (l : List (Step R M)) (n : Network R T M),
      (∀ c ∈ n.connections, c.maturity = P.birthMaturity) →
      ∀ c ∈ (l.foldl P.apply n).connections, c.maturity = P.birthMaturity by
    exact h P.genome ⟨[]⟩ (fun _ hc => by cases hc)
  intro l
  induction l with
  | nil => intro n hn; exact hn
  | cons st rest ih =>
    intro n hn
    apply ih
    intro c hc
    cases st with
    | touch _ => exact hn c hc
    | grow parent x str =>
      simp only [Program.apply, List.mem_append, List.mem_singleton] at hc
      rcases hc with h | h
      · exact hn c h
      · subst h; rfl
    | link a b str =>
      simp only [Program.apply, List.mem_append, List.mem_singleton] at hc
      rcases hc with h | h
      · exact hn c h
      · subst h; rfl

/-- Executor `E` can run program `P`: it treats exactly the program's couplings
as where the world comes in, and it learns by the program's rule. -/
def Executor.Runs {R T M : Type} [Magnitude T] [Magnitude M]
    (E : Executor R T M) (P : Program R T M) : Prop :=
  (∀ r, E.inputs r ↔ P.couplings r) ∧ E.learning = P.learning

/-- Running program `P` on executor `E` for time `t` from birth. -/
def Executor.runProgram {R T M : Type} [Magnitude T] [Magnitude M]
    (E : Executor R T M) (P : Program R T M) (t : T) : MachineState R T M :=
  E.run t P.initial

/-- A genome connection is never deleted, however long the program runs on a
lawful executor: it can only fade. -/
theorem Executor.Lawful.genome_kept {R T M : Type} [Magnitude T] [Magnitude M]
    {E : Executor R T M} (hE : E.Lawful) {P : Program R T M} (hP : P.WellFormed)
    (t : T) {c : Connection R T M} (hc : c ∈ P.network.connections) :
    (E.runProgram P t).Survives c := by
  apply hE.used_never_deleted P.initial t c hc
  rw [P.network_maturity c hc]
  exact hP.birth_established
