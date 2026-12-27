import ChaoticComputation.Executor

/-!
# Programs

A program is a **body plan for a mind**, written declaratively. It says what the
mind is made of; an executor works out how it runs (like Nix declaring a system,
except this one keeps growing after it's built). The logic underneath is how
anything in it gets read and combined.

A program has four parts:

* **couplings**: the places where the mind touches the world. Not inputs and
  outputs: each coupling works both ways, the way seeing involves moving your
  eyes. Something arriving there is sensing; activity there is acting, as an
  observer would read it;
* **initial state**: the structure it starts with, as the genome would build it
  at birth (and it may start partly grown, so it can be shown in useful time);
* **learning rule**: how its connections change with use, part of its genome;
* **growth schedule**: how readily it grows at each age, so critical periods
  and slowing with age can be written down.

A program lists no instincts or behaviours. It describes a starting structure
and growth rules that tend to produce them. Everything in it can be revised over
the mind's life, on its own timescale, the genome included; only the executor
contract, the physics it lives in, is fixed.

What the genome builds counts as established from the start: initial
connections have positive maturity, so they can fade but are never deleted as
unused newborns. Every coupling is part of the starting network.

Still open: the growth schedule is recorded but not yet used by the contract
(that needs the machine to keep track of its age), and there is no text syntax
yet for writing programs; this is the abstract form.
-/

/-- A program: a body plan for a mind. -/
structure Program (R T M : Type) [Magnitude T] [Magnitude M] where
  /-- Where the mind touches the world, both ways. -/
  couplings : R → Prop
  /-- The structure it starts with. -/
  initial : MachineState R T M
  /-- How its connections change with use. -/
  learning : LearningRule M
  /-- How readily it grows at each age. -/
  schedule : T → M

/-- A well-formed program: what the genome builds is established, and every
coupling is part of the starting network. -/
structure Program.WellFormed {R T M : Type} [Magnitude T] [Magnitude M]
    (P : Program R T M) : Prop where
  initial_established : ∀ c ∈ P.initial.network.connections,
    (Magnitude.zero : M) < c.maturity
  couplings_present : ∀ r, P.couplings r → P.initial.network.Has r

/-- Executor `E` can run program `P`: it treats exactly the program's couplings
as where the world comes in, and it learns by the program's rule. -/
def Executor.Runs {R T M : Type} [Magnitude T] [Magnitude M]
    (E : Executor R T M) (P : Program R T M) : Prop :=
  (∀ r, E.inputs r ↔ P.couplings r) ∧ E.learning = P.learning

/-- Running program `P` on executor `E` for time `t` from its start. -/
def Executor.runProgram {R T M : Type} [Magnitude T] [Magnitude M]
    (E : Executor R T M) (P : Program R T M) (t : T) : MachineState R T M :=
  E.run t P.initial

/-- A genome connection is never deleted, however long the program runs on a
lawful executor: it can only fade. -/
theorem Executor.Lawful.genome_kept {R T M : Type} [Magnitude T] [Magnitude M]
    {E : Executor R T M} (hE : E.Lawful) {P : Program R T M} (hP : P.WellFormed)
    (t : T) {c : Connection R T M} (hc : c ∈ P.initial.network.connections) :
    (E.runProgram P t).Survives c :=
  hE.used_never_deleted P.initial t c hc (hP.initial_established c hc)
