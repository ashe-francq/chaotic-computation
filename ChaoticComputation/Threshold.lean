import ChaoticComputation.Semantics.Tribool

/-!
# The threshold, step one: odd loops

The main goal (see `DESIGN.md`) is a threshold between consistent and inconsistent
learners: past some amount of conflicting context, there are works that only an
inconsistent learner can make. This file holds its smallest version.

* A **view** says that two things differ. It is one partial way of seeing the
  context, and it always makes sense alone.
* A **context** is a list of views. They may not all fit together, like the corners
  of a Penrose triangle.
* A **work** gives each thing true, false or both. A **consistent** work never uses
  both.
* A work **honours** a view if one of the two things can be read as true while the
  other is read as false. Something that is both can be read either way.

What is proved:

* `triangle_needs_both`: three things, each differing from the next, can't all be
  honoured by a consistent work. `triangle_with_both`: one "both" is enough.
* `no_consistent_of_oddLoop`: the same for a loop of any odd length, anywhere in a
  context. This is the half of the threshold that shuts consistent works out.
* `square_consistent`: a loop of four is no trouble for a consistent work, so loops
  alone aren't the obstacle. Odd ones are.

Calling everything "both" honours every view (`all_both_honours`). So honouring
views is only something a great work would *need*, never enough to make it one.

Not proved yet: that a context with no odd loop can always be honoured consistently
(the other half of the threshold), and the version at scale. This file is about
finished works only. Nothing here learns, and nothing is connected to the network.
-/

/-- `v.Allows b`: something labelled `v` can be read as `b`. Both can be read either
way. -/
inductive Tribool.Allows : Tribool → Bool → Prop where
  | true : Tribool.Allows .true Bool.true
  | false : Tribool.Allows .false Bool.false
  | both (b : Bool) : Tribool.Allows .both b

/-- A partial view of the context: these two things differ. -/
structure View (α : Type) where
  left : α
  right : α

/-- A body of views, which may not all fit together. -/
abbrev Context (α : Type) := List (View α)

/-- A finished work: what it makes of each thing. -/
abbrev Work (α : Type) := α → Tribool

/-- A consistent work never holds both. -/
def Work.Consistent {α : Type} (w : Work α) : Prop :=
  ∀ a, w a ≠ .both

/-- A work honours a view if its two things can be read differently. -/
def Work.Honours {α : Type} (w : Work α) (v : View α) : Prop :=
  ∃ b : Bool, (w v.left).Allows b ∧ (w v.right).Allows (!b)

/-- A work honours a context if it honours every view in it. -/
def Work.HonoursAll {α : Type} (w : Work α) (C : Context α) : Prop :=
  ∀ v ∈ C, w.Honours v

/-- Calling everything both honours any context, which is why honouring views can't
be all there is to a great work. -/
theorem Work.all_both_honours {α : Type} (C : Context α) :
    Work.HonoursAll (fun _ => .both) C :=
  fun _ _ => ⟨true, .both _, .both _⟩

/-! ## Loops -/

/-- `C.Chain n a b`: `n` views in a row lead from `a` to `b`. Views have no
direction, so each can be followed either way. -/
inductive Context.Chain {α : Type} (C : Context α) : Nat → α → α → Prop where
  | nil (a : α) : C.Chain 0 a a
  | step {n : Nat} {a b c : α} :
      (⟨a, b⟩ ∈ C ∨ ⟨b, a⟩ ∈ C) → C.Chain n b c → C.Chain (n + 1) a c

/-- Somewhere in the context, an odd number of views lead from a thing back to
itself. -/
def Context.OddLoop {α : Type} (C : Context α) : Prop :=
  ∃ (a : α) (n : Nat), C.Chain (2 * n + 1) a a

/-- The one way to read a label that isn't both. -/
def Tribool.side : Tribool → Bool
  | .true => Bool.true
  | _ => Bool.false

/-- A label that isn't both can only be read one way. -/
theorem Tribool.Allows.eq_side {v : Tribool} {b : Bool} (h : v.Allows b)
    (hv : v ≠ .both) : b = v.side := by
  cases h with
  | true => rfl
  | false => rfl
  | both => exact absurd rfl hv

/-- When a consistent work honours a view, its two things get opposite readings. -/
theorem Work.Honours.opposite {α : Type} {w : Work α} {v : View α}
    (h : w.Honours v) (hw : w.Consistent) : (w v.right).side = !(w v.left).side := by
  obtain ⟨b, hl, hr⟩ := h
  rw [← hl.eq_side (hw _), ← hr.eq_side (hw _)]

/-- Flip a reading `n` times. -/
def flips : Nat → Bool → Bool
  | 0, b => b
  | n + 1, b => flips n (!b)

/-- An even number of flips changes nothing. -/
theorem flips_even (n : Nat) (b : Bool) : flips (2 * n) b = b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show flips (2 * n) (!!b) = b
    cases b <;> exact ih

/-- Along a chain of honoured views, a consistent work flips once per view. -/
theorem Context.Chain.side_flips {α : Type} {C : Context α} {w : Work α}
    (hw : w.Consistent) (h : w.HonoursAll C) {n : Nat} {a b : α} (hc : C.Chain n a b) :
    (w b).side = flips n (w a).side := by
  induction hc with
  | nil _ => rfl
  | @step n a b c hv _ ih =>
    rw [ih]
    show flips n (w b).side = flips n (!(w a).side)
    rcases hv with hv | hv
    · have e : (w b).side = !(w a).side := (h _ hv).opposite hw
      rw [e]
    · have e : (w a).side = !(w b).side := (h _ hv).opposite hw
      rw [e]; cases (w b).side <;> rfl

/-- **Half of the threshold.** If the context has an odd loop, no consistent work
honours all of it: going round the loop would flip a reading into its opposite. -/
theorem Context.no_consistent_of_oddLoop {α : Type} {C : Context α} (hC : C.OddLoop) :
    ¬ ∃ w : Work α, w.Consistent ∧ w.HonoursAll C := by
  rintro ⟨w, hw, h⟩
  obtain ⟨a, n, hc⟩ := hC
  have e := hc.side_flips hw h
  have e' : (w a).side = flips (2 * n) (!(w a).side) := e
  rw [flips_even] at e'
  revert e'
  cases (w a).side <;> exact fun e' => Bool.noConfusion e'

/-! ## Three things, each differing from the next -/

/-- Three things in a ring, each differing from the next. -/
def Context.triangle : Context (Fin 3) := [⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 0⟩]

/-- The triangle is an odd loop. -/
theorem Context.triangle_oddLoop : Context.triangle.OddLoop :=
  ⟨0, 1, .step (b := 1) (.inl (.head _)) (.step (b := 2) (.inl (.tail _ (.head _)))
    (.step (b := 0) (.inl (.tail _ (.tail _ (.head _)))) (.nil _)))⟩

/-- No consistent work honours the whole triangle. -/
theorem Context.triangle_needs_both :
    ¬ ∃ w : Work (Fin 3), w.Consistent ∧ w.HonoursAll Context.triangle :=
  Context.no_consistent_of_oddLoop Context.triangle_oddLoop

/-- A work for the triangle that holds both in one place only. -/
def Work.triangle : Work (Fin 3)
  | 0 => .both
  | 1 => .true
  | 2 => .false

/-- One "both" is enough to honour the whole triangle. -/
theorem Context.triangle_with_both :
    Work.triangle.HonoursAll Context.triangle ∧
      ∀ a, Work.triangle a = .both → a = 0 := by
  constructor
  · intro v hv
    cases hv with
    | head => exact ⟨false, .both _, .true⟩
    | tail _ hv => cases hv with
      | head => exact ⟨true, .true, .false⟩
      | tail _ hv => cases hv with
        | head => exact ⟨false, .false, .both _⟩
        | tail _ hv => cases hv
  · intro a h
    match a, h with
    | 0, _ => rfl
    | 1, h => exact Tribool.noConfusion h
    | 2, h => exact Tribool.noConfusion h

/-! ## Four things: an even loop is no obstacle -/

/-- Four things in a ring, each differing from the next. -/
def Context.square : Context (Fin 4) := [⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩, ⟨3, 0⟩]

/-- A consistent work for the square: readings alternate. -/
def Work.square : Work (Fin 4)
  | 0 => .true
  | 1 => .false
  | 2 => .true
  | 3 => .false

/-- A consistent work honours the whole square. -/
theorem Context.square_consistent :
    Work.square.Consistent ∧ Work.square.HonoursAll Context.square := by
  constructor
  · intro a h
    match a, h with
    | 0, h => exact Tribool.noConfusion h
    | 1, h => exact Tribool.noConfusion h
    | 2, h => exact Tribool.noConfusion h
    | 3, h => exact Tribool.noConfusion h
  · intro v hv
    cases hv with
    | head => exact ⟨true, .true, .false⟩
    | tail _ hv => cases hv with
      | head => exact ⟨false, .false, .true⟩
      | tail _ hv => cases hv with
        | head => exact ⟨true, .true, .false⟩
        | tail _ hv => cases hv with
          | head => exact ⟨false, .false, .true⟩
          | tail _ hv => cases hv
