import ChaoticComputation.Necessity

/-!
# How many "boths" are needed

`Necessity.lean` lets "both" be used anywhere in a tangle, so a learner could still say it
more often than it has to. This file closes that gap. It pins down `k`, the number of
contradictions a context needs, and makes every extra one a mistake.

* `Context.need C` is the fewest things that have to be both for a work to honour all of
  `C`. It is found by trying every choice of none, then one, then two, and so on.
* A work is **exact** if it honours every view and holds both at no more things than that.

What is proved:

* `need_le`: no work that honours everything gets by with fewer. `exact_exists`: that many
  is always enough.
* `need_eq_zero`: none are needed exactly when there is no odd loop.
* `Exact.right`: exact is stricter than right. If no "both" is wasted, each one is earned.
* `need_grows` and `need_step`: as views arrive, the need never falls, and each view
  raises it by at most one.
* `Separate.le_need` and `need_unbounded`: separate odd loops each need their own, so there
  is no limit to how many contradictions a context can need.
* `exactly_as_needed`: some learner is exact at every moment of every history.

Two cautions. Finding the fewest is known to be hard in general, and the search here is the
slow, obvious one. And the exact learner may **let go** of a "both" when a better choice
turns up, unlike the holding learner, which keeps what it holds. What it costs never to let
go is still open.
-/

/-- Is `x` one of these things? -/
def among {α : Type} [DecidableEq α] (S : List α) (x : α) : Bool := decide (x ∈ S)

/-- Being among some things, as a statement. -/
theorem among_iff {α : Type} [DecidableEq α] {S : List α} {x : α} :
    among S x = true ↔ x ∈ S :=
  ⟨of_decide_eq_true, decide_eq_true⟩

/-- Not being among some things, as a statement. -/
theorem among_false {α : Type} [DecidableEq α] {S : List α} {x : α} :
    among S x = false ↔ x ∉ S :=
  ⟨of_decide_eq_false, decide_eq_false⟩

/-- Holding both at these things is enough to honour the whole context: every odd loop
touches one of them. -/
def Context.Enough {α : Type} [DecidableEq α] (C : Context α) (S : List α) : Prop :=
  ¬ (Context.without C (among S)).OddLoop

/-- Checking whether some things are enough. -/
def Context.enough {α : Type} [DecidableEq α] (C : Context α) (S : List α) : Bool :=
  (Context.solve (Context.without C (among S))).isSome

/-- The check is correct. -/
theorem Context.enough_iff {α : Type} [DecidableEq α] {C : Context α} {S : List α} :
    Context.enough C S = true ↔ Context.Enough C S := by
  unfold Context.enough Context.Enough
  cases hs : Context.solve (Context.without C (among S)) with
  | none => exact ⟨fun h => Bool.noConfusion h,
      fun h => absurd ((Context.solve_spec _).2 hs) h⟩
  | some g =>
    exact ⟨fun _ h => Context.no_consistent_of_oddLoop h
      ⟨_, fun x => Tribool.ofBool_ne_both (g.read x),
        ((Context.solve_spec _).1 g hs).honours⟩, fun _ => rfl⟩

/-- If some things are enough, so are any that include them among the context's things. -/
theorem Context.Enough.mono {α : Type} [DecidableEq α] {C D : Context α} {S T : List α}
    (h : Context.Enough D S)
    (hv : ∀ v ∈ C, v.left ∉ T → v.right ∉ T → v ∈ D ∧ v.left ∉ S ∧ v.right ∉ S) :
    Context.Enough C T := by
  refine fun hodd => h (hodd.mono fun v hm => ?_)
  obtain ⟨hC, hl, hr⟩ := Context.mem_without.mp hm
  obtain ⟨hD, hl', hr'⟩ := hv v hC (among_false.mp hl) (among_false.mp hr)
  exact Context.mem_without.mpr ⟨hD, among_false.mpr hl', among_false.mpr hr'⟩

/-- The places where a work that honours everything says both are enough. -/
theorem Work.HonoursAll.enough {α : Type} [DecidableEq α] {w : Work α} {C : Context α}
    (h : w.HonoursAll C) {S : List α} (hS : ∀ x, w x = .both → x ∈ S) :
    Context.Enough C S :=
  (Context.threshold_with_both C (among S)).mp
    ⟨w, fun x hx => among_iff.mpr (hS x hx), h⟩

/-! ## Finding the fewest -/

/-- Everything a context mentions. -/
def Context.things {α : Type} : Context α → List α
  | [] => []
  | v :: C => v.left :: v.right :: Context.things C

/-- The two things in a view are mentioned. -/
theorem Context.mem_things {α : Type} {C : Context α} {v : View α} (hv : v ∈ C) :
    v.left ∈ Context.things C ∧ v.right ∈ Context.things C := by
  induction hv with
  | head _ => exact ⟨.head _, .tail _ (.head _)⟩
  | tail _ _ ih => exact ⟨.tail _ (.tail _ ih.1), .tail _ (.tail _ ih.2)⟩

/-- Every way to choose `k` things in order from a list. -/
def choices {α : Type} (T : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => T.flatMap fun a => (choices T k).map (a :: ·)

/-- A list of `k` things from `T` is one of the choices. -/
theorem mem_choices {α : Type} {T : List α} (S : List α) (hS : ∀ x ∈ S, x ∈ T) :
    S ∈ choices T S.length := by
  induction S with
  | nil => exact .head _
  | cons a S ih =>
    exact List.mem_flatMap.mpr ⟨a, hS a (.head _),
      List.mem_map.mpr ⟨S, ih fun x hx => hS x (.tail _ hx), rfl⟩⟩

/-- Each choice of `k` things has `k` things in it. -/
theorem length_of_mem_choices {α : Type} {T : List α} :
    ∀ {k : Nat} {S : List α}, S ∈ choices T k → S.length = k
  | 0, S, h => by
    cases h with
    | head => rfl
    | tail _ h => cases h
  | k + 1, S, h => by
    obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨S', h', e⟩ := List.mem_map.mp h
    subst e
    exact congrArg (· + 1) (length_of_mem_choices h')

/-- The first item in a list that passes a check, or a reason there is none. -/
def firstWhere {α : Type} (p : α → Bool) : (l : List α) →
    {a : α // a ∈ l ∧ p a = true} ⊕' (∀ a ∈ l, p a = false)
  | [] => .inr fun _ h => nomatch h
  | a :: l =>
    match h : p a with
    | true => .inl ⟨a, .head _, h⟩
    | false => match firstWhere p l with
      | .inl ⟨b, hb, hp⟩ => .inl ⟨b, .tail _ hb, hp⟩
      | .inr hn => .inr fun b hb => by
          cases hb with
          | head => exact h
          | tail _ hb => exact hn b hb

/-- Try `k` things, then `k + 1`, and so on, until some choice is enough. -/
def Context.search {α : Type} [DecidableEq α] (C : Context α) : Nat → Nat → List α
  | 0, _ => Context.things C
  | fuel + 1, k =>
    match firstWhere (Context.enough C) (choices (Context.things C) k) with
    | .inl S => S.1
    | .inr _ => Context.search C fuel (k + 1)

/-- A smallest set of things to hold both at. -/
def Context.fewest {α : Type} [DecidableEq α] (C : Context α) : List α :=
  Context.search C (Context.things C).length 0

/-- **The number of contradictions a context needs.** -/
def Context.need {α : Type} [DecidableEq α] (C : Context α) : Nat :=
  (Context.fewest C).length

/-- Holding both at everything mentioned is always enough. -/
theorem Context.things_enough {α : Type} [DecidableEq α] (C : Context α) :
    Context.Enough C (Context.things C) := by
  rintro ⟨a, n, hc⟩
  cases hc with
  | step hv _ =>
    rcases hv with hv | hv <;>
    · obtain ⟨hv, hl, _⟩ := Context.mem_without.mp hv
      exact among_false.mp hl (Context.mem_things hv).1

/-- The search finds something that is enough, and nothing smaller is. -/
theorem Context.search_spec {α : Type} [DecidableEq α] (C : Context α) :
    ∀ fuel k, fuel + k = (Context.things C).length →
      (∀ S, Context.Enough C S → (∀ x ∈ S, x ∈ Context.things C) → k ≤ S.length) →
      Context.Enough C (Context.search C fuel k) ∧
        ∀ S, Context.Enough C S → (∀ x ∈ S, x ∈ Context.things C) →
          (Context.search C fuel k).length ≤ S.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk hlow
    rw [Nat.zero_add] at hk
    refine ⟨Context.things_enough C, fun S hS hT => ?_⟩
    show (Context.things C).length ≤ S.length
    rw [← hk]; exact hlow S hS hT
  | succ fuel ih =>
    intro k hk hlow
    unfold Context.search
    cases firstWhere (Context.enough C) (choices (Context.things C) k) with
    | inl S =>
      obtain ⟨S, hm, hp⟩ := S
      refine ⟨Context.enough_iff.mp hp, fun S' hS' hT => ?_⟩
      show S.length ≤ S'.length
      rw [length_of_mem_choices hm]; exact hlow S' hS' hT
    | inr hn =>
      refine ih (k + 1) (by rw [← hk]; omega) fun S hS hT => ?_
      rcases Nat.lt_or_ge k S.length with h | h
      · exact h
      · have e : S.length = k := Nat.le_antisymm h (hlow S hS hT)
        have hm := mem_choices S hT
        rw [e] at hm
        have h' := hn S hm
        rw [Context.enough_iff.mpr hS] at h'
        exact Bool.noConfusion h'

/-- What the search finds is enough. -/
theorem Context.fewest_enough {α : Type} [DecidableEq α] (C : Context α) :
    Context.Enough C (Context.fewest C) :=
  (Context.search_spec C _ 0 rfl fun _ _ _ => Nat.zero_le _).1

/-- Keep only the items that pass a check: what is left, and that it is no longer. -/
theorem keep_some {α : Type} [DecidableEq α] (T S : List α) :
    ∃ S' : List α, S'.length ≤ S.length ∧ (∀ x ∈ S', x ∈ T) ∧
      ∀ x ∈ S, x ∈ T → x ∈ S' := by
  induction S with
  | nil => exact ⟨[], Nat.le_refl _, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | cons a S ih =>
    obtain ⟨S', h₁, h₂, h₃⟩ := ih
    by_cases ha : a ∈ T
    · refine ⟨a :: S', Nat.succ_le_succ h₁, fun x hx => ?_, fun x hx hT => ?_⟩
      · cases hx with
        | head => exact ha
        | tail _ hx => exact h₂ x hx
      · cases hx with
        | head => exact .head _
        | tail _ hx => exact .tail _ (h₃ x hx hT)
    · refine ⟨S', Nat.le_succ_of_le h₁, h₂, fun x hx hT => ?_⟩
      cases hx with
      | head => exact absurd hT ha
      | tail _ hx => exact h₃ x hx hT

/-- Nothing smaller than the need is enough. -/
theorem Context.Enough.need_le {α : Type} [DecidableEq α] {C : Context α} {S : List α}
    (hS : Context.Enough C S) : Context.need C ≤ S.length := by
  obtain ⟨S', h₁, h₂, h₃⟩ := keep_some (Context.things C) S
  refine Nat.le_trans ((Context.search_spec C _ 0 rfl fun _ _ _ => Nat.zero_le _).2 S' ?_ h₂) h₁
  refine hS.mono fun v hv hl hr => ⟨hv, fun h => hl ?_, fun h => hr ?_⟩
  · exact h₃ _ h (Context.mem_things hv).1
  · exact h₃ _ h (Context.mem_things hv).2

/-- **No work gets by with fewer.** If a work honours everything, the places where it
says both number at least the need. -/
theorem Work.HonoursAll.need_le {α : Type} [DecidableEq α] {w : Work α} {C : Context α}
    (h : w.HonoursAll C) {S : List α} (hS : ∀ x, w x = .both → x ∈ S) :
    Context.need C ≤ S.length :=
  (h.enough hS).need_le

/-! ## Exact works: no "both" wasted -/

/-- An exact work honours every view and says both at no more things than needed. -/
def Work.Exact {α : Type} [DecidableEq α] (w : Work α) (C : Context α) : Prop :=
  w.HonoursAll C ∧ ∃ S : List α, S.length = Context.need C ∧ ∀ x, w x = .both → x ∈ S

/-- The learner that holds both at a smallest set of things, chosen afresh each time. -/
def Learner.exact (α : Type) [DecidableEq α] : Learner α := fun C =>
  Context.workWith C (among (Context.fewest C))

/-- **Exactly as needed.** This learner's work is exact, whatever it has seen. -/
theorem Learner.exactly_as_needed {α : Type} [DecidableEq α] (C : Context α) :
    (Learner.exact α C).Exact C := by
  refine ⟨Context.workWith_honours (Context.fewest_enough C), Context.fewest C, rfl,
    fun x hx => ?_⟩
  by_cases h : among (Context.fewest C) x = true
  · exact among_iff.mp h
  · unfold Learner.exact Context.workWith at hx
    rw [ite_eq_right h] at hx
    cases hs : Context.solve (Context.without C (among (Context.fewest C))) with
    | some g => rw [hs] at hx; exact absurd hx (Tribool.ofBool_ne_both _)
    | none => rw [hs] at hx; exact Tribool.noConfusion hx

/-- Every context has an exact work. -/
theorem Context.exact_exists {α : Type} [DecidableEq α] (C : Context α) :
    ∃ w : Work α, w.Exact C :=
  ⟨_, Learner.exactly_as_needed C⟩

/-- Two chains, one after the other, keeping count of the length. -/
theorem Context.Chain.join {α : Type} {C : Context α} {m n : Nat} {a b c : α}
    (h₁ : C.Chain m a b) (h₂ : C.Chain n b c) : C.Chain (m + n) a c := by
  induction h₁ with
  | nil _ => rw [Nat.zero_add]; exact h₂
  | step hv _ ih => rw [Nat.succ_add]; exact .step hv (ih h₂)

/-- A chain either passes through `x` or avoids it altogether. -/
theorem Context.Chain.through_or_avoids {α : Type} [DecidableEq α] {C D : Context α} {x : α}
    (hD : ∀ v ∈ C, v.left ≠ x → v.right ≠ x → v ∈ D) {n : Nat} {a b : α}
    (hc : C.Chain n a b) :
    (∃ i j, i + j = n ∧ C.Chain i a x ∧ C.Chain j x b) ∨ D.Chain n a b := by
  induction hc with
  | nil a => exact .inr (.nil a)
  | @step n a b c hv hrest ih =>
    by_cases ha : a = x
    · subst ha
      exact .inl ⟨0, n + 1, Nat.zero_add _, .nil _, .step hv hrest⟩
    by_cases hb : b = x
    · subst hb
      exact .inl ⟨1, n, Nat.add_comm 1 n, .step hv (.nil _), hrest⟩
    rcases ih with ⟨i, j, hij, h₁, h₂⟩ | ih
    · exact .inl ⟨i + 1, j, by rw [← hij]; omega, .step hv h₁, h₂⟩
    · exact .inr (.step (hv.imp (fun h => hD _ h ha hb) (fun h => hD _ h hb ha)) ih)

/-- **Exact is stricter than right.** If no "both" is wasted, every one is earned. -/
theorem Work.Exact.right {α : Type} [DecidableEq α] {w : Work α} {C : Context α}
    (hw : w.Exact C) : w.Right C := by
  obtain ⟨hh, S, hlen, hS⟩ := hw
  refine ⟨hh, fun x hx => ?_⟩
  obtain ⟨T, hT, hm⟩ := take_out (hS x hx)
  cases he : Context.enough C T with
  | true =>
    have h := (Context.enough_iff.mp he).need_le
    rw [← hlen, ← hT] at h
    exact absurd h (Nat.not_succ_le_self _)
  | false =>
    -- without `x` some odd loop is left over, and it must pass through `x`
    have hodd : (Context.without C (among T)).OddLoop := by
      unfold Context.enough at he
      cases hs : Context.solve (Context.without C (among T)) with
      | none => exact (Context.solve_spec _).2 hs
      | some g => rw [hs] at he; exact Bool.noConfusion he
    obtain ⟨a, n, hc⟩ := hodd
    have hD : ∀ v ∈ Context.without C (among T), v.left ≠ x → v.right ≠ x →
        v ∈ Context.without C (among S) := by
      intro v hv hl hr
      obtain ⟨hv, h₁, h₂⟩ := Context.mem_without.mp hv
      exact Context.mem_without.mpr ⟨hv,
        among_false.mpr fun h => among_false.mp h₁ (hm _ h hl),
        among_false.mpr fun h => among_false.mp h₂ (hm _ h hr)⟩
    rcases hc.through_or_avoids hD with ⟨i, j, hij, h₁, h₂⟩ | h
    · have hloop := h₂.join h₁
      rw [Nat.add_comm, hij] at hloop
      exact ⟨n, hloop.mono fun u hu => (Context.mem_without.mp hu).1⟩
    · exact absurd ⟨a, n, h⟩ (hh.enough hS)

/-! ## How the need behaves -/

/-- No contradictions are needed exactly when there is no odd loop. -/
theorem Context.need_eq_zero {α : Type} [DecidableEq α] {C : Context α} :
    Context.need C = 0 ↔ ¬ C.OddLoop := by
  constructor
  · intro h hodd
    refine Context.fewest_enough C (hodd.mono fun v hv => Context.mem_without.mpr ⟨hv, ?_⟩)
    have e : Context.fewest C = [] := List.eq_nil_of_length_eq_zero h
    rw [e]; exact ⟨rfl, rfl⟩
  · intro h
    have h0 : Context.Enough C [] :=
      fun hodd => h (hodd.mono fun v hv => (Context.mem_without.mp hv).1)
    exact Nat.le_zero.mp h0.need_le

/-- As views arrive, the need never falls. -/
theorem Context.need_grows {α : Type} [DecidableEq α] (v : View α) (C : Context α) :
    Context.need C ≤ Context.need (v :: C) :=
  ((Context.fewest_enough (v :: C)).mono
    fun _ hu hl hr => ⟨.tail _ hu, hl, hr⟩ : Context.Enough C _).need_le

/-- One view raises the need by at most one. -/
theorem Context.need_step {α : Type} [DecidableEq α] (v : View α) (C : Context α) :
    Context.need (v :: C) ≤ Context.need C + 1 := by
  have h : Context.Enough (v :: C) (v.right :: Context.fewest C) := by
    refine (Context.fewest_enough C).mono fun u hu hl hr => ?_
    cases hu with
    | head => exact absurd (.head _) hr
    | tail _ hu => exact ⟨hu, fun h => hl (.tail _ h), fun h => hr (.tail _ h)⟩
  exact h.need_le

/-- Separate odd loops each need a contradiction of their own. -/
theorem Context.Separate.le_need {α : Type} [DecidableEq α] {d : Nat} {C : Context α}
    (hC : C.Separate d) : d ≤ Context.need C := by
  obtain ⟨h, S, hlen, hS⟩ := Learner.exactly_as_needed C
  rw [← hlen]
  exact hC.needs_both h fun _ _ => ⟨hS _, hS _⟩

/-- **There is no limit** to how many contradictions a context can need. -/
theorem Context.need_unbounded (n : Nat) :
    ∃ C : Context (Nat × Fin 3), n ≤ Context.need C :=
  ⟨_, (Context.triangles_separate n).le_need⟩
