import ChaoticComputation.Learner

/-!
# When "both" is necessary

In `Learner.lean` a learner fails only by not honouring what it has seen, so calling
everything "both" never fails. That is a loophole. Here a needless "both" is a mistake
too, just like a wrong true or false. A learner that can say both still has to give a
single answer wherever one will do.

* The context is **in conflict at** a thing if following views from it, an odd number of
  them, leads back to it. Whatever you say of it, the views then make it the opposite:
  true if false, and false if true. It is a small liar.
* A "both" is **earned** if the context is in conflict there.
* A work is **right** if it honours every view and every "both" in it is earned.

What is proved:

* `right_says_both_iff`: a right work says both somewhere **exactly when** the context has
  an odd loop. So "both" is a mistake when it isn't needed, and unavoidable when it is.
* `both_near_conflict`: the "both" can't be just anywhere. Wherever there is a conflict,
  some thing linked to it has to be both.
* `right_exists`: every context has a right work, so being right is always possible. For a
  learner that can't say both, it isn't (`no_consistent_right`).
* `holding_always_right`: the holding learner is right at every moment of every history.
* `both_is_necessary`: **any** learner that is right at every moment says both exactly from
  the moment an odd loop appears. This isn't about one learner's habits.
* `all_both_wrong`: calling everything both is wrong as soon as one thing has no conflict.

One limit: a conflict spreads to everything linked to it by views, so a "both" is earned
anywhere in a tangle, not only at its centre. Saying both in more places of a tangle than
needed isn't punished here. That is the separate question of how many are needed.
-/

/-- Following views from `x`, an odd number of them, leads back to `x`: the views make it
its own opposite. -/
def Context.ConflictAt {α : Type} (C : Context α) (x : α) : Prop :=
  ∃ n : Nat, C.Chain (2 * n + 1) x x

/-- Every "both" in the work is earned: the context is in conflict there. -/
def Work.Earned {α : Type} (w : Work α) (C : Context α) : Prop :=
  ∀ x, w x = .both → C.ConflictAt x

/-- A right work: it honours every view, and never says both without need. -/
def Work.Right {α : Type} (w : Work α) (C : Context α) : Prop :=
  w.HonoursAll C ∧ w.Earned C

/-- A conflict is still there after more views arrive. -/
theorem Context.ConflictAt.mono {α : Type} {C D : Context α} (hCD : ∀ v ∈ C, v ∈ D)
    {x : α} (h : C.ConflictAt x) : D.ConflictAt x := by
  obtain ⟨n, hc⟩ := h
  exact ⟨n, hc.mono hCD⟩

/-- Along a chain, a work that honours everything either says both somewhere or flips
once per view. -/
theorem Context.Chain.both_or_flips {α : Type} {C : Context α} {w : Work α}
    (h : w.HonoursAll C) {n : Nat} {a b : α} (hc : C.Chain n a b) :
    (∃ y k, C.Chain k a y ∧ w y = .both) ∨ (w b).side = flips n (w a).side := by
  induction hc with
  | nil _ => exact .inr rfl
  | @step n a b c hv _ ih =>
    by_cases ha : w a = .both
    · exact .inl ⟨a, 0, .nil a, ha⟩
    by_cases hb : w b = .both
    · exact .inl ⟨b, 1, .step hv (.nil b), hb⟩
    rcases ih with ⟨y, k, hk, hy⟩ | ih
    · exact .inl ⟨y, k + 1, .step hv hk, hy⟩
    · refine .inr ?_
      rw [ih]
      show flips n (w b).side = flips n (!(w a).side)
      have e : (w b).side = !(w a).side := by
        rcases hv with hv | hv
        · obtain ⟨r, h₁, h₂⟩ := h _ hv
          have h₁ : (w a).Allows r := h₁
          have h₂ : (w b).Allows (!r) := h₂
          rw [← h₁.eq_side ha, ← h₂.eq_side hb]
        · obtain ⟨r, h₁, h₂⟩ := h _ hv
          have h₁ : (w b).Allows r := h₁
          have h₂ : (w a).Allows (!r) := h₂
          rw [← h₁.eq_side hb, ← h₂.eq_side ha, Bool.not_not]
      rw [e]

/-- Wherever there is a conflict, a work that honours everything has to say both of
something linked to it. -/
theorem Context.ConflictAt.both_near_conflict {α : Type} {C : Context α} {x : α}
    (hx : C.ConflictAt x) {w : Work α} (h : w.HonoursAll C) :
    ∃ y k, C.Chain k x y ∧ w y = .both := by
  obtain ⟨n, hc⟩ := hx
  rcases hc.both_or_flips h with hb | e
  · exact hb
  · have e : (w x).side = flips (2 * n) (!(w x).side) := e
    rw [flips_even] at e
    revert e
    cases (w x).side <;> exact fun e => Bool.noConfusion e

/-- **Both exactly when needed.** A right work says both somewhere exactly when the
context has an odd loop. -/
theorem Work.Right.right_says_both_iff {α : Type} {w : Work α} {C : Context α}
    (hw : w.Right C) : (∃ x, w x = .both) ↔ C.OddLoop := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨n, hc⟩ := hw.2 x hx
    exact ⟨x, n, hc⟩
  · rintro ⟨x, n, hc⟩
    have hx : C.ConflictAt x := ⟨n, hc⟩
    obtain ⟨y, _, _, hy⟩ := hx.both_near_conflict hw.1
    exact ⟨y, hy⟩

/-- Where there is no conflict, a right work gives a single answer. -/
theorem Work.Right.single_answer {α : Type} {w : Work α} {C : Context α}
    (hw : w.Right C) {x : α} (hx : ¬ C.ConflictAt x) : w x ≠ .both :=
  fun h => hx (hw.2 x h)

/-- Once there is an odd loop, no consistent work is right. -/
theorem Context.OddLoop.no_consistent_right {α : Type} {C : Context α} (hC : C.OddLoop)
    {w : Work α} (hw : w.Consistent) : ¬ w.Right C :=
  fun h => Context.no_consistent_of_oddLoop hC ⟨w, hw, h.1⟩

/-- Calling everything both is wrong as soon as one thing has no conflict. -/
theorem Context.all_both_wrong {α : Type} {C : Context α} {x : α}
    (hx : ¬ C.ConflictAt x) : ¬ Work.Right (fun _ => .both) C :=
  fun h => hx (h.2 x rfl)

/-! ## The holding learner is right -/

/-- When a view can't be fitted in, its second thing is in conflict. -/
theorem Context.Fits.conflict_of_add_none {α : Type} [DecidableEq α] {C : Context α}
    {g : Groups α} (hf : C.Fits g.read g.group) {v : View α} (h : g.add v = none) :
    Context.ConflictAt (v :: C) v.right := by
  unfold Groups.add at h
  by_cases hg : g.group v.left = g.group v.right
  · rw [ite_eq_left hg] at h
    by_cases hr : g.read v.right = !g.read v.left
    · rw [ite_eq_left hr] at h; exact nomatch h
    · obtain ⟨n, hn⟩ := hf.linked _ _ hg
      obtain ⟨m, hm | hm⟩ := even_or_odd n
      · subst hm
        exact ⟨m, .step (.inr (.head _)) (hn.mono fun _ hu => .tail _ hu)⟩
      · subst hm
        have e : g.read v.right = _root_.flips (2 * m) (!g.read v.left) := hf.flips hn
        rw [flips_even] at e
        exact absurd e hr
  · rw [ite_eq_right hg] at h; exact nomatch h

/-- Everything the holding learner holds is in conflict. -/
theorem Context.held_earned {α : Type} [DecidableEq α] (C : Context α) :
    ∀ x, Context.held C x = true → C.ConflictAt x := by
  induction C with
  | nil => intro x h; exact Bool.noConfusion h
  | cons v C ih =>
    intro x hx
    have old : Context.held C x = true → Context.ConflictAt (v :: C) x :=
      fun h => (ih x h).mono fun _ hu => .tail _ hu
    cases hs : Context.solve (Context.without (v :: C) (Context.held C)) with
    | some _ =>
      have e : Context.held (v :: C) = Context.held C := by rw [Context.held, hs]
      rw [e] at hx; exact old hx
    | none =>
      have e : Context.held (v :: C) =
          fun x => if x = v.right then true else Context.held C x := by
        rw [Context.held, hs]
      rw [e] at hx
      have hx : (if x = v.right then true else Context.held C x) = true := hx
      by_cases h : x = v.right
      · subst h
        cases hq : (!Context.held C v.left && !Context.held C v.right) with
        | false =>
          -- the new view touches something already held, so it can't have caused trouble
          have e' : Context.without (v :: C) (Context.held C) =
              Context.without C (Context.held C) := by
            unfold Context.without
            rw [List.filter_cons, hq]; rfl
          rw [e'] at hs
          exact absurd ((Context.solve_spec _).2 hs) (Context.held_enough C)
        | true =>
          have e' : Context.without (v :: C) (Context.held C) =
              v :: Context.without C (Context.held C) := by
            unfold Context.without
            rw [List.filter_cons, hq]; rfl
          rw [e'] at hs
          cases hg : Context.solve (Context.without C (Context.held C)) with
          | none => exact absurd ((Context.solve_spec _).2 hg) (Context.held_enough C)
          | some g =>
            have ha : g.add v = none := by
              simp only [Context.solve, hg] at hs; exact hs
            refine (((Context.solve_spec _).1 g hg).conflict_of_add_none ha).mono ?_
            intro u hu
            cases hu with
            | head => exact .head _
            | tail _ hu => exact .tail _ (Context.mem_without.mp hu).1
      · rw [ite_eq_right h] at hx; exact old hx

/-- The holding learner's work is right, whatever it has seen. -/
theorem Learner.holding_right {α : Type} [DecidableEq α] (C : Context α) :
    (Learner.holding α C).Right C := by
  refine ⟨Learner.holding_honours C, fun x hx => Context.held_earned C x ?_⟩
  cases hh : Context.held C x with
  | true => rfl
  | false =>
    unfold Learner.holding Context.workWith at hx
    rw [hh] at hx
    have hx : (match Context.solve (Context.without C (Context.held C)) with
      | some g => Tribool.ofBool (g.read x)
      | none => .true) = .both := hx
    cases hs : Context.solve (Context.without C (Context.held C)) with
    | some g => rw [hs] at hx; exact absurd hx (Tribool.ofBool_ne_both _)
    | none => rw [hs] at hx; exact Tribool.noConfusion hx

/-- Every context has a right work. -/
theorem Context.right_exists {α : Type} [DecidableEq α] (C : Context α) :
    ∃ w : Work α, w.Right C :=
  ⟨_, Learner.holding_right C⟩

/-! ## Over a whole history -/

/-- A learner is always right over a history if its work is right at every moment of it.
(The moments are the endings of the list, since the newest view comes first.) -/
def Learner.AlwaysRight {α : Type} (L : Learner α) (C : Context α) : Prop :=
  ∀ D, D <:+ C → (L D).Right D

/-- **The holding learner is always right**, on every history. -/
theorem Learner.holding_always_right {α : Type} [DecidableEq α] (C : Context α) :
    (Learner.holding α).AlwaysRight C :=
  fun D _ => Learner.holding_right D

/-- **Both is necessary.** Take any learner at all that is right at every moment. At each
moment it says both somewhere exactly when it has seen an odd loop: not before, and
always from then on. -/
theorem Learner.AlwaysRight.both_is_necessary {α : Type} {L : Learner α} {C : Context α}
    (hL : L.AlwaysRight C) {D : Context α} (hD : D <:+ C) :
    (∃ x, L D x = .both) ↔ D.OddLoop :=
  (hL D hD).right_says_both_iff

/-- Some consistent learner is always right over a history exactly when the history has no
odd loop. Everywhere else, being right takes a learner that can say both. -/
theorem Learner.consistent_right_iff {α : Type} [DecidableEq α] (C : Context α) :
    (∃ L : Learner α, L.Consistent ∧ L.AlwaysRight C) ↔ ¬ C.OddLoop := by
  constructor
  · rintro ⟨L, hL, h⟩ hC
    exact hC.no_consistent_right (hL C) (h C (List.suffix_refl C))
  · intro hC
    refine ⟨Learner.steady α, Learner.steady_consistent α, fun D hD => ⟨?_, ?_⟩⟩
    · have hno : ¬ Context.OddLoop D := fun h => hC (h.mono fun _ hu => hD.subset hu)
      have e : Learner.steady α D = fun x => match Context.solve D with
        | some g => .ofBool (g.read x)
        | none => .true := rfl
      rw [e]
      cases hs : Context.solve D with
      | none => exact absurd ((Context.solve_spec D).2 hs) hno
      | some g => exact ((Context.solve_spec D).1 g hs).honours
    · exact fun x hx => absurd hx (Learner.steady_consistent α D x)
