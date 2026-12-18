import Mathlib

namespace ImmersionAssembly

/-- An incidence order is determined by the order restricted to each part
and by the positions occupied by those parts. This is the order check at
a marked site shared by two adjacent segments. -/
theorem order_eq_of_part_positions {E P : Type*} [DecidableEq P]
    (part : E → P) {xs ys : List E}
    (positions : xs.map part = ys.map part)
    (restrict : ∀ p, xs.filter (fun e => part e == p) = ys.filter (fun e => part e == p)) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at positions
  | cons x xs ih =>
    cases ys with
    | nil => simp at positions
    | cons y ys =>
      have tags : part x = part y ∧ xs.map part = ys.map part := by simpa using positions
      have head : x = y := by
        have h := restrict (part x)
        have equal : x = y ∧
            xs.filter (fun e => part e == part x) = ys.filter (fun e => part e == part x) := by
          simpa [List.filter_cons, ← tags.1] using h
        exact equal.1
      subst y
      apply congrArg (List.cons x)
      apply ih tags.2
      intro p
      by_cases hp : part x = p
      · simpa [List.filter_cons, hp] using restrict p
      · simpa [List.filter_cons, hp] using restrict p

/-- Tagwise cardinality bounds suffice to choose distinct tagged edges
when restoring a vertex at unmarked incidences. -/
theorem inject_by_tag {E F T : Type*} [Finite E] [Finite F]
    (source : E → T) (host : F → T)
    (enough : ∀ t, Nat.card {e // source e = t} ≤ Nat.card {f // host f = t}) :
    ∃ assign : E ↪ F, ∀ e, host (assign e) = source e := by
  classical
  have existsFiber (t : T) : Nonempty ({e // source e = t} ↪ {f // host f = t}) := by
    letI := Fintype.ofFinite {e // source e = t}
    letI := Fintype.ofFinite {f // host f = t}
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Nat.card_eq_fintype_card] using enough t
  let fiber (t : T) := (existsFiber t).some
  let pick (e : E) := (fiber (source e) ⟨e, rfl⟩).val
  have tags (e : E) : host (pick e) = source e := (fiber _ _).property
  have injective : Function.Injective pick := by
    intro e e' he
    have same : source e' = source e := (tags e').symm.trans ((congrArg host he).symm.trans (tags e))
    have samePick : fiber (source e) ⟨e, rfl⟩ = fiber (source e) ⟨e', same⟩ := by
      apply Subtype.ext
      change pick e = (fiber (source e) ⟨e', same⟩).val
      apply he.trans
      generalize source e = t at same ⊢
      subst t
      rfl
    exact congrArg Subtype.val ((fiber _).injective samePick)
  exact ⟨⟨pick, injective⟩, tags⟩

end ImmersionAssembly
