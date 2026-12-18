import Mathlib

namespace SimpleGraph

universe u

private def remainingNeighbor {V : Type u} (G : SimpleGraph V) {S : Set V} (u : S) :
    (G.induce S).neighborSet u ↪ G.neighborSet u.val :=
  ⟨fun v => ⟨v.val.val, v.property⟩, fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : G.neighborSet u.val => z.val) h))⟩

private theorem remainingNeighbor_mono {V : Type u} [Finite V] (G : SimpleGraph V)
    {S : Set V} (u : S) : Nat.card ((G.induce S).neighborSet u) ≤ Nat.card (G.neighborSet u.val) :=
  Nat.card_le_card_of_injective (G.remainingNeighbor u) (G.remainingNeighbor u).injective

private theorem remainingNeighbor_lt {V : Type u} [Finite V] (G : SimpleGraph V)
    {S : Set V} (u : S) {deleted : V} (outside : deleted ∉ S) (adjacent : G.Adj u.val deleted) :
    Nat.card ((G.induce S).neighborSet u) < Nat.card (G.neighborSet u.val) := by
  classical
  letI := Fintype.ofFinite ↑((G.induce S).neighborSet u)
  letI := Fintype.ofFinite ↑(G.neighborSet u.val)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_of_notMem (G.remainingNeighbor u) (G.remainingNeighbor u).injective
    (b := ⟨deleted, adjacent⟩) ?_
  rintro ⟨z, hz⟩
  have eq : z.val.val = deleted := congrArg (fun a : G.neighborSet u.val => a.val) hz
  exact outside (eq ▸ z.val.property)

private theorem lowDegree_of_forest {V : Type u} [Finite V] [Nonempty V] (G : SimpleGraph V)
    (acyclic : G.IsAcyclic) : ∃ v, Nat.card (G.neighborSet v) ≤ 1 := by
  classical
  letI := Fintype.ofFinite V
  let v : V := Classical.arbitrary V
  let C := G.connectedComponentMk v
  let H := G.induce C.supp
  letI := Fintype.ofFinite C.supp
  have conn : H.Connected := C.connected_toSimpleGraph
  letI : Nonempty C.supp := conn.nonempty
  by_cases many : Nontrivial C.supp
  · letI := many
    have t : H.IsTree := ⟨conn, acyclic.induce C.supp⟩
    obtain ⟨u, degree⟩ := t.exists_vert_degree_one_of_nontrivial
    have neighbors : G.neighborSet u.val ⊆ C.supp := fun _ h =>
      (C.mem_supp_congr_adj h).mp u.property
    let incl := G.remainingNeighbor u
    have onto : Function.Surjective incl := fun x => ⟨⟨⟨x.val, neighbors x.property⟩, x.property⟩, rfl⟩
    have equal := Nat.card_congr (Equiv.ofBijective incl ⟨incl.injective, onto⟩)
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card] at degree
    have ofOne : Nat.card (H.neighborSet u) = 1 := degree
    exact ⟨u.val, equal.symm.trans_le ofOne.le⟩
  · letI : Subsingleton C.supp := not_nontrivial_iff_subsingleton.mp many
    have none : IsEmpty ↑(G.neighborSet v) := ⟨fun ⟨u, h⟩ => h.ne (congrArg Subtype.val
      (Subsingleton.elim (⟨v, rfl⟩ : C.supp) ⟨u, (C.mem_supp_congr_adj h).mp rfl⟩))⟩
    exact ⟨v, by simp⟩

private theorem ordered_forest_core (n : ℕ) :
    ∀ {V : Type u} [Finite V], Nat.card V = n → (G : SimpleGraph V) → G.IsAcyclic →
      (∀ v, Nat.card (G.neighborSet v) ≤ 2) → (start : Option V) →
      (∀ v, start = some v → Nat.card (G.neighborSet v) ≤ 1) →
        ∃ order : Fin n ≃ V,
          (∀ i j, G.Adj (order i) (order j) → i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
          ∀ v, start = some v → ∀ i, i.val = 0 → order i = v := by
  induction n with
  | zero =>
    intro V _ card G _ _ _ _
    letI := Fintype.ofFinite V
    have empty : Fintype.card V = 0 := by simpa only [Nat.card_eq_fintype_card] using card
    exact ⟨(Fintype.equivFinOfCardEq empty).symm, fun i => i.elim0, fun _ _ i => i.elim0⟩
  | succ n ih =>
    intro V _ card G acyclic bound start low
    classical
    have inhabited : Nonempty V := by
      letI := Fintype.ofFinite V
      apply Fintype.card_pos_iff.mp
      rw [← Nat.card_eq_fintype_card, card]
      omega
    letI := inhabited
    obtain ⟨v, degree, agrees⟩ : ∃ v, Nat.card (G.neighborSet v) ≤ 1 ∧
        ∀ w, start = some w → v = w := by
      cases start with
      | none =>
        obtain ⟨v, h⟩ := G.lowDegree_of_forest acyclic
        exact ⟨v, h, fun _ h => by cases h⟩
      | some v => exact ⟨v, low v rfl, fun _ h => Option.some.inj h⟩
    let U : Set V := {u | u ≠ v}
    let H := G.induce U
    let tailNames := Equiv.optionSubtypeNe v
    have cardTail : Nat.card (↑U : Type u) = n := by
      letI := Fintype.ofFinite (↑U : Type u)
      letI := Fintype.ofFinite V
      have size := Fintype.card_congr tailNames
      rw [Fintype.card_option, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card] at size
      exact Nat.add_right_cancel size
    obtain ⟨next, nextLow, contains⟩ : ∃ next : Option U,
        (∀ u, next = some u → Nat.card (H.neighborSet u) ≤ 1) ∧
          ∀ u : U, G.Adj v u.val → next = some u := by
      by_cases existsNeighbor : ∃ u : U, G.Adj v u.val
      · obtain ⟨u, adjacent⟩ := existsNeighbor
        refine ⟨some u, ?_, ?_⟩
        · intro z hz
          obtain rfl := Option.some.inj hz
          have h := G.remainingNeighbor_lt u (show v ∉ U from fun eq => eq rfl) adjacent.symm
          have hb := bound u.val
          change Nat.card ((G.induce U).neighborSet u) ≤ 1
          omega
        · intro z hz
          letI := Fintype.ofFinite ↑(G.neighborSet v)
          have one : Fintype.card ↑(G.neighborSet v) ≤ 1 := by simpa only [Nat.card_eq_fintype_card] using degree
          letI := Fintype.card_le_one_iff_subsingleton.mp one
          have same : (⟨u.val, adjacent⟩ : G.neighborSet v) = ⟨z.val, hz⟩ := Subsingleton.elim _ _
          exact congrArg some (Subtype.ext (congrArg (fun z : G.neighborSet v => z.val) same))
      · refine ⟨none, ?_, fun u hu => (existsNeighbor ⟨u, hu⟩).elim⟩
        intro _ h
        cases h
    obtain ⟨tailOrder, tailAdjacent, tailFirst⟩ := ih cardTail H (acyclic.induce U)
      (fun u => (G.remainingNeighbor_mono u).trans (bound u.val)) next nextLow
    let order : Fin (n + 1) ≃ V := (finSuccEquiv n).trans ((Equiv.optionCongr tailOrder).trans tailNames)
    have atZero : order 0 = v := rfl
    have atSucc (i : Fin n) : order i.succ = (tailOrder i).val := rfl
    have nextVal (j : Fin n) (edge : G.Adj v (tailOrder j).val) : j.val = 0 := by
      have pos : 0 < n := Nat.zero_lt_of_lt j.isLt
      let first : Fin n := ⟨0, pos⟩
      have h := tailFirst (tailOrder j) (contains _ edge) first rfl
      exact (congrArg Fin.val (tailOrder.injective h)).symm
    refine ⟨order, ?_, fun w hw i hi => ?_⟩
    · intro i j
      refine Fin.cases (motive := fun i => G.Adj (order i) (order j) →
        i.val + 1 = j.val ∨ j.val + 1 = i.val) ?_ ?_ i
      · refine Fin.cases (motive := fun j => G.Adj (order 0) (order j) →
          (0 : Fin (n + 1)).val + 1 = j.val ∨ j.val + 1 = (0 : Fin (n + 1)).val) ?_ ?_ j
        · intro e
          exact (G.irrefl e).elim
        · intro j e
          rw [atZero, atSucc] at e
          exact Or.inl (by have := nextVal j e; simp only [Fin.val_zero, Fin.val_succ]; omega)
      · intro i
        refine Fin.cases (motive := fun j => G.Adj (order i.succ) (order j) →
          i.succ.val + 1 = j.val ∨ j.val + 1 = i.succ.val) ?_ ?_ j
        · intro e
          rw [atSucc, atZero] at e
          exact Or.inr (by have := nextVal i e.symm; simp only [Fin.val_zero, Fin.val_succ]; omega)
        · intro j e
          rw [atSucc, atSucc] at e
          rcases tailAdjacent i j e with h | h <;> simp only [Fin.val_succ] <;> omega
    · have eq : i = 0 := Fin.ext hi
      exact eq.symm ▸ atZero.trans (agrees w hw)

/-- A finite acyclic graph of maximum degree two can be enumerated so that
every edge joins consecutive positions. -/
theorem exists_consecutive_order_of_forest {V : Type u} [Finite V] (G : SimpleGraph V)
    (acyclic : G.IsAcyclic) (degree : ∀ v, Nat.card (G.neighborSet v) ≤ 2) :
    ∃ order : Fin (Nat.card V) ≃ V,
      ∀ i j, G.Adj (order i) (order j) → i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  obtain ⟨order, adjacent, _⟩ := ordered_forest_core (Nat.card V) rfl G acyclic degree none
    (fun _ eq => by cases eq)
  exact ⟨order, adjacent⟩

end SimpleGraph
