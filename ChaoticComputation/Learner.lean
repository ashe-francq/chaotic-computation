import ChaoticComputation.Threshold

/-!
# Learning online

`Threshold.lean` is about finished works. Here the views arrive **one at a time**. The
learner answers with a work after each one, without seeing what comes next, and keeps
going: there is no final answer.

* A **learner** says what its work is, given what it has seen so far. It remembers
  everything and may revise freely, with no limit on computing. That is generous on
  purpose: whatever a consistent learner can't do here, it can't do for lack of memory
  or time.
* The **history** is a context with the newest view first.
* A learner **fails** at a moment if its work, at that moment, doesn't honour everything
  seen so far. `failures` counts those moments.
* A **consistent learner** never says both, whatever it sees.
* The **holding learner** (`Learner.holding`) stays consistent for as long as it can. It
  makes something "both" only when it is *forced* to: when no work that holds both only
  where it already does could honour everything seen. Once held, a "both" is kept.

What is proved:

* `online_threshold`: some consistent learner gets through a history without failing
  exactly when the history has no odd loop.
* `never_recovers`: once an odd loop has been seen, a consistent learner fails at that
  moment and at every later one, however it revises.
* `holding_never_fails`: the holding learner never fails, on any history.
* `holding_only_when_forced` and `holding_consistent`: it never says both by default. With
  no odd loop it never says both at all, so there it is as good as a consistent learner
  and no different from one.

The holding learner can't see ahead, so it may hold more than it needed to
(`held_more_than_needed`). When "both" is a good move is left open.

This is the online setting of the executor (input arrives, state carries on), but it is
not connected to the network or to `.golem` programs yet. The definitions are written to be
proved about, not to run fast: they recompute everything at each step.
-/

/-- A learner: its current work, given the views seen so far (newest first). -/
abbrev Learner (α : Type) := Context α → Work α

/-- A consistent learner never says both, whatever it has seen. -/
def Learner.Consistent {α : Type} (L : Learner α) : Prop :=
  ∀ C, (L C).Consistent

/-- It can be checked whether a work honours a whole context. -/
instance Work.decHonoursAll {α : Type} (w : Work α) (C : Context α) :
    Decidable (w.HonoursAll C) :=
  decidable_of_iff (w.broken C = 0) Work.broken_eq_zero

/-- How many times, over a history, the learner's work failed to honour everything seen
so far. -/
def Learner.failures {α : Type} (L : Learner α) : Context α → Nat
  | [] => 0
  | v :: C => L.failures C + if (L (v :: C)).HonoursAll (v :: C) then 0 else 1

/-! ## Consistent learners -/

/-- An odd loop is still there after more views arrive. -/
theorem Context.OddLoop.mono {α : Type} {C D : Context α} (hCD : ∀ v ∈ C, v ∈ D)
    (h : C.OddLoop) : D.OddLoop := by
  obtain ⟨a, n, hc⟩ := h
  exact ⟨a, n, hc.mono hCD⟩

/-- With an odd loop in its history, a consistent learner's work fails right now. -/
theorem Learner.Consistent.fails {α : Type} {L : Learner α} (hL : L.Consistent)
    {C : Context α} (hC : C.OddLoop) : ¬ (L C).HonoursAll C :=
  fun h => Context.no_consistent_of_oddLoop hC ⟨L C, hL C, h⟩

/-- **A consistent learner never recovers.** Once its history has an odd loop, it fails at
that moment and at every later one: `D` more views mean at least that many more
failures. -/
theorem Learner.Consistent.never_recovers {α : Type} {L : Learner α} (hL : L.Consistent)
    {C : Context α} (hC : C.OddLoop) (D : Context α) :
    D.length + 1 ≤ L.failures (D ++ C) := by
  induction D with
  | nil =>
    cases C with
    | nil =>
      obtain ⟨a, n, hc⟩ := hC
      cases hc with
      | step hv _ => exact hv.elim (fun h => nomatch h) (fun h => nomatch h)
    | cons v C =>
      show 1 ≤ L.failures C + if (L (v :: C)).HonoursAll (v :: C) then 0 else 1
      rw [ite_eq_right (hL.fails hC)]
      exact Nat.le_add_left 1 _
  | cons v D ih =>
    have h : Context.OddLoop (v :: (D ++ C)) :=
      hC.mono fun u hu => .tail _ (List.mem_append_right _ hu)
    show D.length + 1 + 1 ≤ L.failures (D ++ C) +
      if (L (v :: (D ++ C))).HonoursAll (v :: (D ++ C)) then 0 else 1
    rw [ite_eq_right (hL.fails h)]
    exact Nat.add_le_add_right ih 1

/-- A consistent learner that revises freely: it re-reads its whole history each time. If
no consistent reading exists, it says true of everything. -/
def Learner.steady (α : Type) [DecidableEq α] : Learner α := fun C x =>
  match Context.solve C with
  | some g => .ofBool (g.read x)
  | none => .true

/-- The steady learner is consistent. -/
theorem Learner.steady_consistent (α : Type) [DecidableEq α] :
    (Learner.steady α).Consistent := by
  intro C x
  unfold Learner.steady
  cases Context.solve C with
  | some g => exact Tribool.ofBool_ne_both _
  | none => exact fun h => Tribool.noConfusion h

/-- A reading that fits honours the context. -/
theorem Context.Fits.honours {α : Type} {C : Context α} {read : α → Bool} {group : α → α}
    (h : C.Fits read group) : Work.HonoursAll (fun x => .ofBool (read x)) C := by
  intro v hv
  refine ⟨read v.left, Tribool.ofBool_allows _, ?_⟩
  rw [← h.opposite v hv]; exact Tribool.ofBool_allows _

/-- With no odd loop, the steady learner never fails. -/
theorem Learner.steady_never_fails {α : Type} [DecidableEq α] {C : Context α}
    (hC : ¬ C.OddLoop) : (Learner.steady α).failures C = 0 := by
  induction C with
  | nil => rfl
  | cons v C ih =>
    have h : (Learner.steady α (v :: C)).HonoursAll (v :: C) := by
      have e : Learner.steady α (v :: C) = fun x => match Context.solve (v :: C) with
        | some g => .ofBool (g.read x)
        | none => .true := rfl
      rw [e]
      cases hs : Context.solve (v :: C) with
      | none => exact absurd ((Context.solve_spec (v :: C)).2 hs) hC
      | some g => exact ((Context.solve_spec (v :: C)).1 g hs).honours
    show (Learner.steady α).failures C +
      (if (Learner.steady α (v :: C)).HonoursAll (v :: C) then 0 else 1) = 0
    rw [ite_eq_left h, ih fun h => hC (h.mono fun _ hu => .tail _ hu)]

/-- **The online threshold.** Some consistent learner gets through this history without
ever failing exactly when the history has no odd loop. -/
theorem Learner.online_threshold {α : Type} [DecidableEq α] (C : Context α) :
    (∃ L : Learner α, L.Consistent ∧ L.failures C = 0) ↔ ¬ C.OddLoop := by
  constructor
  · rintro ⟨L, hL, h⟩ hC
    have h' := hL.never_recovers hC []
    rw [List.nil_append, h] at h'
    exact Nat.not_succ_le_zero _ h'
  · exact fun hC => ⟨_, Learner.steady_consistent α, Learner.steady_never_fails hC⟩

/-! ## The holding learner -/

/-- What the holding learner holds both on, after a history. When a view arrives it first
looks for a consistent reading of everything that doesn't touch what it already holds.
Only if there is none does it hold one thing more. -/
def Context.held {α : Type} [DecidableEq α] : Context α → α → Bool
  | [] => fun _ => false
  | v :: C =>
    match Context.solve (Context.without (v :: C) (Context.held C)) with
    | some _ => Context.held C
    | none => fun x => if x = v.right then true else Context.held C x

/-- The work that holds both at the chosen things, with a consistent reading elsewhere. -/
def Context.workWith {α : Type} [DecidableEq α] (C : Context α) (S : α → Bool) : Work α :=
  fun x => if S x = true then .both else
    match Context.solve (Context.without C S) with
    | some g => .ofBool (g.read x)
    | none => .true

/-- The holding learner: both where it holds both, and a consistent reading elsewhere. -/
def Learner.holding (α : Type) [DecidableEq α] : Learner α := fun C =>
  Context.workWith C (Context.held C)

/-- What is held is held for good. -/
theorem Context.held_kept {α : Type} [DecidableEq α] (v : View α) (C : Context α) {x : α}
    (h : Context.held C x = true) : Context.held (v :: C) x = true := by
  unfold Context.held
  cases Context.solve (Context.without (v :: C) (Context.held C)) with
  | some _ => exact h
  | none =>
    show (if x = v.right then true else Context.held C x) = true
    by_cases hx : x = v.right
    · rw [ite_eq_left hx]
    · rw [ite_eq_right hx]; exact h

/-- Away from what the holding learner holds, its history never has an odd loop. -/
theorem Context.held_enough {α : Type} [DecidableEq α] (C : Context α) :
    ¬ (Context.without C (Context.held C)).OddLoop := by
  induction C with
  | nil =>
    rintro ⟨a, n, hc⟩
    cases hc with
    | step hv _ => exact hv.elim (fun h => nomatch h) (fun h => nomatch h)
  | cons v C ih =>
    cases hs : Context.solve (Context.without (v :: C) (Context.held C)) with
    | some g =>
      have e : Context.held (v :: C) = Context.held C := by
        rw [Context.held, hs]
      rw [e]
      exact fun hodd => Context.no_consistent_of_oddLoop hodd
        ⟨_, fun x => Tribool.ofBool_ne_both (g.read x),
          ((Context.solve_spec _).1 g hs).honours⟩
    | none =>
      have e : Context.held (v :: C) =
          fun x => if x = v.right then true else Context.held C x := by
        rw [Context.held, hs]
      refine fun hodd => ih (hodd.mono fun u hu => ?_)
      obtain ⟨hu, hl, hr⟩ := Context.mem_without.mp hu
      have drop : ∀ x, Context.held (v :: C) x = false →
          x ≠ v.right ∧ Context.held C x = false := by
        intro x hx
        rw [e] at hx
        have hx : (if x = v.right then true else Context.held C x) = false := hx
        by_cases h : x = v.right
        · rw [ite_eq_left h] at hx; exact Bool.noConfusion hx
        · rw [ite_eq_right h] at hx; exact ⟨h, hx⟩
      cases hu with
      | head => exact absurd rfl (drop _ hr).1
      | tail _ hu => exact Context.mem_without.mpr ⟨hu, (drop _ hl).2, (drop _ hr).2⟩

/-- If every odd loop touches a chosen thing, holding both there honours everything. -/
theorem Context.workWith_honours {α : Type} [DecidableEq α] {C : Context α} {S : α → Bool}
    (hS : ¬ (Context.without C S).OddLoop) : (Context.workWith C S).HonoursAll C := by
  cases hs : Context.solve (Context.without C (S)) with
  | none => exact absurd ((Context.solve_spec _).2 hs) hS
  | some g =>
    have hf := (Context.solve_spec _).1 g hs
    have e : ∀ x, Context.workWith C S x =
        if S x = true then .both else .ofBool (g.read x) := by
      intro x; unfold Context.workWith; rw [hs]
    intro v hv
    show ∃ b : Bool, (Context.workWith C S v.left).Allows b ∧
      (Context.workWith C S v.right).Allows (!b)
    rw [e, e]
    by_cases hl : S v.left = true
    · rw [ite_eq_left hl]
      by_cases hr : S v.right = true
      · rw [ite_eq_left hr]; exact ⟨true, .both _, .both _⟩
      · rw [ite_eq_right hr]
        refine ⟨!g.read v.right, .both _, ?_⟩
        rw [Bool.not_not]; exact Tribool.ofBool_allows _
    · rw [ite_eq_right hl]
      refine ⟨g.read v.left, Tribool.ofBool_allows _, ?_⟩
      by_cases hr : S v.right = true
      · rw [ite_eq_left hr]; exact .both _
      · rw [ite_eq_right hr]
        rw [← hf.opposite v (Context.mem_without.mpr
          ⟨hv, Bool.eq_false_iff.mpr hl, Bool.eq_false_iff.mpr hr⟩)]
        exact Tribool.ofBool_allows _

/-- At every moment, the holding learner's work honours everything seen so far. -/
theorem Learner.holding_honours {α : Type} [DecidableEq α] (C : Context α) :
    (Learner.holding α C).HonoursAll C :=
  Context.workWith_honours (Context.held_enough C)

/-- **The holding learner never fails**, on any history. -/
theorem Learner.holding_never_fails {α : Type} [DecidableEq α] (C : Context α) :
    (Learner.holding α).failures C = 0 := by
  induction C with
  | nil => rfl
  | cons v C ih =>
    show (Learner.holding α).failures C +
      (if (Learner.holding α (v :: C)).HonoursAll (v :: C) then 0 else 1) = 0
    rw [ite_eq_left (Learner.holding_honours (v :: C)), ih]

/-- **Both only when forced.** If the holding learner comes to hold something new when a
view arrives, then no work holding both only where it already did could have honoured
everything seen. -/
theorem Learner.holding_only_when_forced {α : Type} [DecidableEq α] {v : View α}
    {C : Context α} {x : α} (hnew : Context.held (v :: C) x = true)
    (hold : Context.held C x = false) :
    ¬ ∃ w : Work α, w.BothOnlyIn (Context.held C) ∧ w.HonoursAll (v :: C) := by
  cases hs : Context.solve (Context.without (v :: C) (Context.held C)) with
  | some g =>
    have e : Context.held (v :: C) = Context.held C := by rw [Context.held, hs]
    rw [e, hold] at hnew
    exact Bool.noConfusion hnew
  | none =>
    exact fun h => (Context.threshold_with_both (v :: C) (Context.held C)).mp h
      ((Context.solve_spec _).2 hs)

/-- With no odd loop, nothing is ever held. -/
theorem Context.held_none {α : Type} [DecidableEq α] {C : Context α}
    (hC : ¬ C.OddLoop) (x : α) : Context.held C x = false := by
  induction C with
  | nil => rfl
  | cons v C ih =>
    have ih := ih fun h => hC (h.mono fun _ hu => .tail _ hu)
    cases hx : Context.held (v :: C) x with
    | false => rfl
    | true =>
      obtain ⟨w, hw, h⟩ := (Context.threshold (v :: C)).mpr hC
      exact absurd ⟨w, fun a ha => absurd ha (hw a), h⟩
        (Learner.holding_only_when_forced hx ih)

/-- With no odd loop, the holding learner's work is consistent. -/
theorem Learner.holding_consistent {α : Type} [DecidableEq α] {C : Context α}
    (hC : ¬ C.OddLoop) : (Learner.holding α C).Consistent := by
  intro x
  unfold Learner.holding Context.workWith
  rw [Context.held_none hC x]
  show (match Context.solve (Context.without C (Context.held C)) with
    | some g => Tribool.ofBool (g.read x)
    | none => .true) ≠ .both
  cases Context.solve (Context.without C (Context.held C)) with
  | some g => exact Tribool.ofBool_ne_both _
  | none => exact fun h => Tribool.noConfusion h

/-! ## Not seeing ahead has a price -/

/-- Two loops of three that share thing 0, newest view first. Holding both on 0 alone
would be enough. -/
def Context.twoLoops : Context (Fin 5) :=
  [⟨3, 4⟩, ⟨0, 4⟩, ⟨0, 3⟩, ⟨1, 2⟩, ⟨0, 2⟩, ⟨0, 1⟩]

/-- A work that holds both on 0 only. -/
def Work.twoLoops : Work (Fin 5)
  | 0 => .both
  | 1 => .true
  | 2 => .false
  | 3 => .true
  | 4 => .false

/-- The holding learner ends up holding both on 2 and on 4, though 0 alone would have
done: when each loop closed, it couldn't know that 0 would matter again. -/
theorem Context.held_more_than_needed :
    (Context.held Context.twoLoops 2 = true ∧ Context.held Context.twoLoops 4 = true) ∧
      (∀ x, Work.twoLoops x = .both → x = 0) ∧
      Work.twoLoops.HonoursAll Context.twoLoops := by
  refine ⟨⟨rfl, rfl⟩, fun x h => ?_, fun v hv => ?_⟩
  · match x, h with
    | 0, _ => rfl
    | 1, h => exact Tribool.noConfusion h
    | 2, h => exact Tribool.noConfusion h
    | 3, h => exact Tribool.noConfusion h
    | 4, h => exact Tribool.noConfusion h
  · rcases hv with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, hv⟩⟩⟩⟩⟩⟩
    · exact ⟨true, .true, .false⟩
    · exact ⟨true, .both _, .false⟩
    · exact ⟨false, .both _, .true⟩
    · exact ⟨true, .true, .false⟩
    · exact ⟨true, .both _, .false⟩
    · exact ⟨false, .both _, .true⟩
    · cases hv
