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

* `threshold`: a consistent work can honour the whole context **exactly when** it has
  no odd loop (an odd number of things in a ring, each differing from the next).
* `threshold_with_both`: a work that may hold "both" only at certain chosen things can
  honour the whole context exactly when every odd loop passes through one of them.
  So the fewest "boths" needed is the fewest things whose removal leaves no odd loop.
* Small examples: a loop of three needs one "both" and one is enough
  (`triangle_needs_both`, `triangle_with_both`); a loop of four needs none
  (`square_consistent`).

The proof that a consistent work exists is a method for building one, so it needs no
classical logic. It does need to be able to tell whether two things are the same
(`DecidableEq`).

Calling everything "both" honours every view (`all_both_honours`). So honouring
views is only something a great work would *need*, never enough to make it one.

Not proved yet: the version at scale, where many separate odd loops force many broken
views. This file is about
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

/-! ## The other half: with no odd loop, a consistent work always exists -/

/-- Chains still hold when views are added. -/
theorem Context.Chain.mono {α : Type} {C D : Context α} (hCD : ∀ v ∈ C, v ∈ D)
    {n : Nat} {a b : α} (h : C.Chain n a b) : D.Chain n a b := by
  induction h with
  | nil a => exact .nil a
  | step hv _ ih => exact .step (hv.imp (hCD _) (hCD _)) ih

/-- Two chains, one after the other, make a chain. -/
theorem Context.Chain.append {α : Type} {C : Context α} {m n : Nat} {a b c : α}
    (h₁ : C.Chain m a b) (h₂ : C.Chain n b c) : ∃ k, C.Chain k a c := by
  induction h₁ with
  | nil _ => exact ⟨n, h₂⟩
  | step hv _ ih =>
    obtain ⟨k, hk⟩ := ih h₂
    exact ⟨k + 1, .step hv hk⟩

/-- A chain can be followed backwards. -/
theorem Context.Chain.back {α : Type} {C : Context α} {n : Nat} {a b : α}
    (h : C.Chain n a b) : ∃ k, C.Chain k b a := by
  induction h with
  | nil a => exact ⟨0, .nil a⟩
  | step hv _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact hk.append (.step hv.symm (.nil _))

/-- Every number is even or odd. -/
theorem even_or_odd (n : Nat) : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := by
  induction n with
  | zero => exact ⟨0, .inl rfl⟩
  | succ n ih =>
    obtain ⟨m, h | h⟩ := ih
    · exact ⟨m, .inr (congrArg (· + 1) h)⟩
    · exact ⟨m + 1, .inl (congrArg (· + 1) h)⟩

/-- A reading of every thing that fits the context, together with which group of
linked things each one belongs to. Used to build a consistent work view by view. -/
structure Context.Fits {α : Type} (C : Context α) (read : α → Bool) (group : α → α) :
    Prop where
  /-- Things that differ get opposite readings. -/
  opposite : ∀ v ∈ C, read v.right = !read v.left
  /-- Things that differ are in the same group. -/
  together : ∀ v ∈ C, group v.left = group v.right
  /-- Things in the same group are linked by a chain of views. -/
  linked : ∀ x y, group x = group y → ∃ n, C.Chain n x y

/-- Along a chain, a reading that fits flips once per view. -/
theorem Context.Fits.flips {α : Type} {C : Context α} {read : α → Bool} {group : α → α}
    (h : C.Fits read group) {n : Nat} {a b : α} (hc : C.Chain n a b) :
    read b = _root_.flips n (read a) := by
  induction hc with
  | nil _ => rfl
  | @step n a b c hv _ ih =>
    rw [ih]
    show _root_.flips n (read b) = _root_.flips n (!(read a))
    rcases hv with hv | hv
    · have e : read b = !read a := h.opposite _ hv
      rw [e]
    · have e : read a = !read b := h.opposite _ hv
      rw [e]; cases read b <;> rfl

/-- Every context either has an odd loop or has a reading that fits. The proof is a
method: add the views one at a time. A view inside one group either already fits or
closes an odd loop. A view between two groups joins them, turning one group's
readings over if they clash. -/
theorem Context.oddLoop_or_fits {α : Type} [DecidableEq α] (C : Context α) :
    C.OddLoop ∨ ∃ read group, C.Fits read group := by
  induction C with
  | nil =>
    refine .inr ⟨fun _ => true, id, ?_, ?_, ?_⟩
    · intro v hv; cases hv
    · intro v hv; cases hv
    · intro x y h
      have h : x = y := h
      subst h; exact ⟨0, .nil _⟩
  | cons v C ih =>
    have up : ∀ u ∈ C, u ∈ v :: C := fun _ hu => .tail _ hu
    rcases ih with ⟨a, n, hc⟩ | ⟨read, group, hf⟩
    · exact .inl ⟨a, n, hc.mono up⟩
    obtain ⟨a, b⟩ := v
    by_cases hg : group a = group b
    · obtain ⟨n, hn⟩ := hf.linked a b hg
      obtain ⟨m, hm | hm⟩ := even_or_odd n
      · subst hm
        exact .inl ⟨b, m, .step (.inr (.head _)) (hn.mono up)⟩
      · subst hm
        refine .inr ⟨read, group, ?_, ?_, ?_⟩
        · intro u hu
          cases hu with
          | head =>
            have e : read b = _root_.flips (2 * m) (!read a) := hf.flips hn
            rw [flips_even] at e; exact e
          | tail _ hu => exact hf.opposite u hu
        · intro u hu
          cases hu with
          | head => exact hg
          | tail _ hu => exact hf.together u hu
        · intro x y h
          obtain ⟨k, hk⟩ := hf.linked x y h
          exact ⟨k, hk.mono up⟩
    · have lift : ∀ x y, group x = group y → ∃ n, Context.Chain (⟨a, b⟩ :: C) n x y := by
        intro x y h
        obtain ⟨k, hk⟩ := hf.linked x y h
        exact ⟨k, hk.mono up⟩
      have cross : ∀ x y, group x = group a → group b = group y →
          ∃ n, Context.Chain (⟨a, b⟩ :: C) n x y := by
        intro x y hx hy
        obtain ⟨_, h₁⟩ := lift x a hx
        obtain ⟨_, h₂⟩ := lift b y hy
        exact h₁.append (.step (.inl (.head _)) h₂)
      refine .inr ⟨fun x => if group x = group a then
          (if read b = read a then !read x else read x) else read x,
        fun x => if group x = group a then group b else group x, ?_, ?_, ?_⟩
      · intro u hu
        cases hu with
        | head =>
          show (if group b = group a then _ else read b) =
            !(if group a = group a then (if read b = read a then !read a else read a)
              else read a)
          rw [ite_eq_right (fun h => hg h.symm), ite_eq_left rfl]
          cases read a <;> cases read b <;> rfl
        | tail _ hu =>
          have ho := hf.opposite u hu
          have ht := hf.together u hu
          show (if group u.right = group a then
              (if read b = read a then !read u.right else read u.right) else read u.right) =
            !(if group u.left = group a then
              (if read b = read a then !read u.left else read u.left) else read u.left)
          rw [ht, ho]
          by_cases h₁ : group u.right = group a
          · rw [ite_eq_left h₁, ite_eq_left h₁]
            by_cases h₂ : read b = read a
            · rw [ite_eq_left h₂, ite_eq_left h₂]
            · rw [ite_eq_right h₂, ite_eq_right h₂]
          · rw [ite_eq_right h₁, ite_eq_right h₁]
      · intro u hu
        cases hu with
        | head =>
          show (if group a = group a then group b else group a) =
            (if group b = group a then group b else group b)
          rw [ite_eq_left rfl, ite_eq_right (fun h => hg h.symm)]
        | tail _ hu =>
          show (if group u.left = group a then group b else group u.left) =
            (if group u.right = group a then group b else group u.right)
          rw [hf.together u hu]
      · intro x y h
        have h : (if group x = group a then group b else group x) =
          (if group y = group a then group b else group y) := h
        by_cases hx : group x = group a
        · by_cases hy : group y = group a
          · exact lift x y (hx.trans hy.symm)
          · rw [ite_eq_left hx, ite_eq_right hy] at h
            exact cross x y hx h
        · by_cases hy : group y = group a
          · rw [ite_eq_right hx, ite_eq_left hy] at h
            obtain ⟨_, hk⟩ := cross y x hy h.symm
            exact hk.back
          · rw [ite_eq_right hx, ite_eq_right hy] at h
            exact lift x y h

/-- The label for a definite reading. -/
def Tribool.ofBool : Bool → Tribool
  | Bool.true => .true
  | Bool.false => .false

/-- A definite label can be read as what it says. -/
theorem Tribool.ofBool_allows (b : Bool) : (Tribool.ofBool b).Allows b := by
  cases b
  · exact .false
  · exact .true

/-- A definite label is never both. -/
theorem Tribool.ofBool_ne_both (b : Bool) : Tribool.ofBool b ≠ .both := by
  cases b <;> exact fun h => Tribool.noConfusion h

/-- **The threshold.** A consistent work can honour the whole context exactly when
the context has no odd loop. -/
theorem Context.threshold {α : Type} [DecidableEq α] (C : Context α) :
    (∃ w : Work α, w.Consistent ∧ w.HonoursAll C) ↔ ¬ C.OddLoop := by
  constructor
  · exact fun hw hC => Context.no_consistent_of_oddLoop hC hw
  · intro hC
    rcases C.oddLoop_or_fits with h | ⟨read, _, hf⟩
    · exact absurd h hC
    · refine ⟨fun x => .ofBool (read x), fun x => Tribool.ofBool_ne_both _, ?_⟩
      intro v hv
      refine ⟨read v.left, Tribool.ofBool_allows _, ?_⟩
      rw [← hf.opposite v hv]; exact Tribool.ofBool_allows _

/-! ## Holding both in chosen places -/

/-- The views that don't touch any of the chosen things. -/
def Context.without {α : Type} (C : Context α) (S : α → Bool) : Context α :=
  C.filter fun v => !S v.left && !S v.right

/-- A view is left over exactly when it was there and touches nothing chosen. -/
theorem Context.mem_without {α : Type} {C : Context α} {S : α → Bool} {v : View α} :
    v ∈ C.without S ↔ v ∈ C ∧ S v.left = false ∧ S v.right = false := by
  unfold Context.without
  rw [List.mem_filter]
  cases S v.left <;> cases S v.right <;> simp

/-- A work holds both only in the chosen places. -/
def Work.BothOnlyIn {α : Type} (w : Work α) (S : α → Bool) : Prop :=
  ∀ a, w a = .both → S a = true

/-- **The threshold with room for "both".** A work allowed to hold both only at the
chosen things can honour the whole context exactly when every odd loop passes through
one of them. So the fewest "boths" needed is the fewest things whose removal leaves no
odd loop. -/
theorem Context.threshold_with_both {α : Type} [DecidableEq α] (C : Context α)
    (S : α → Bool) :
    (∃ w : Work α, w.BothOnlyIn S ∧ w.HonoursAll C) ↔ ¬ (C.without S).OddLoop := by
  constructor
  · rintro ⟨w, hS, hw⟩ hodd
    -- outside the chosen things the work is consistent, so the first half applies
    refine Context.no_consistent_of_oddLoop hodd
      ⟨fun x => if w x = .both then .true else w x, ?_, ?_⟩
    · intro a
      show (if w a = .both then Tribool.true else w a) ≠ .both
      by_cases h : w a = .both
      · rw [ite_eq_left h]; exact fun h => Tribool.noConfusion h
      · rw [ite_eq_right h]; exact h
    · intro v hv
      obtain ⟨hv, hl, hr⟩ := Context.mem_without.mp hv
      have nl : w v.left ≠ .both := fun h => Bool.noConfusion (hl.symm.trans (hS _ h))
      have nr : w v.right ≠ .both := fun h => Bool.noConfusion (hr.symm.trans (hS _ h))
      obtain ⟨b, h₁, h₂⟩ := hw v hv
      refine ⟨b, ?_, ?_⟩
      · show (if w v.left = .both then Tribool.true else w v.left).Allows b
        rw [ite_eq_right nl]; exact h₁
      · show (if w v.right = .both then Tribool.true else w v.right).Allows (!b)
        rw [ite_eq_right nr]; exact h₂
  · intro hodd
    rcases (C.without S).oddLoop_or_fits with h | ⟨read, _, hf⟩
    · exact absurd h hodd
    refine ⟨fun x => if S x = true then .both else .ofBool (read x), ?_, ?_⟩
    · intro a h
      have h : (if S a = true then Tribool.both else .ofBool (read a)) = .both := h
      by_cases hs : S a = true
      · exact hs
      · rw [ite_eq_right hs] at h; exact absurd h (Tribool.ofBool_ne_both _)
    · intro v hv
      show ∃ b : Bool, (if S v.left = true then Tribool.both else .ofBool (read v.left)).Allows b ∧
        (if S v.right = true then Tribool.both else .ofBool (read v.right)).Allows (!b)
      by_cases hl : S v.left = true
      · rw [ite_eq_left hl]
        by_cases hr : S v.right = true
        · rw [ite_eq_left hr]; exact ⟨true, .both _, .both _⟩
        · rw [ite_eq_right hr]
          refine ⟨!read v.right, .both _, ?_⟩
          rw [Bool.not_not]; exact Tribool.ofBool_allows _
      · rw [ite_eq_right hl]
        refine ⟨read v.left, Tribool.ofBool_allows _, ?_⟩
        by_cases hr : S v.right = true
        · rw [ite_eq_left hr]; exact .both _
        · rw [ite_eq_right hr]
          have hm : v ∈ C.without S := Context.mem_without.mpr
            ⟨hv, Bool.eq_false_iff.mpr hl, Bool.eq_false_iff.mpr hr⟩
          rw [← hf.opposite v hm]; exact Tribool.ofBool_allows _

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
