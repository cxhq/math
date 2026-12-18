import RSSeparations
import Mathlib.Combinatorics.Matroid.IndepAxioms

namespace ImmersionAssembly.RobertsonSeymour.Tangle

open Finset

variable {Q : Type*} {rank : ℕ} {G : MarkedHypergraph Q rank} {theta : ℕ}
  (T : Tangle G theta)

private def coversAt (X : Finset (Fin G.vertices)) (n : ℕ) : Prop :=
  n = theta ∨ ∃ s ∈ T.family, X ⊆ s.leftVertices ∧ s.order = n

private theorem coversAt_exists (X : Finset (Fin G.vertices)) : ∃ n, T.coversAt X n :=
  ⟨theta, Or.inl rfl⟩

/-- The order of the least small side containing the given vertices,
with the tangle order as the default. -/
noncomputable def vertexRank (X : Finset (Fin G.vertices)) : ℕ := by
  classical
  exact Nat.find (T.coversAt_exists X)

private theorem rank_spec (X : Finset (Fin G.vertices)) : T.coversAt X (T.vertexRank X) := by
  classical
  exact Nat.find_spec (T.coversAt_exists X)

private theorem rank_le_of_coversAt {X : Finset (Fin G.vertices)} {n : ℕ} (h : T.coversAt X n) :
    T.vertexRank X ≤ n := by
  classical
  exact Nat.find_min' (T.coversAt_exists X) h

theorem vertexRank_le_order (X : Finset (Fin G.vertices)) : T.vertexRank X ≤ theta :=
  T.rank_le_of_coversAt (Or.inl rfl)

theorem vertexRank_le_of_cover {X : Finset (Fin G.vertices)} {s : Separation G}
    (hs : s ∈ T.family) (cover : X ⊆ s.leftVertices) : T.vertexRank X ≤ s.order :=
  T.rank_le_of_coversAt (Or.inr ⟨s, hs, cover, rfl⟩)

theorem exists_cover_of_vertexRank_lt {X : Finset (Fin G.vertices)}
    (low : T.vertexRank X < theta) :
    ∃ s ∈ T.family, X ⊆ s.leftVertices ∧ s.order = T.vertexRank X :=
  (T.rank_spec X).resolve_left (ne_of_lt low)

theorem vertexRank_mono {X Y : Finset (Fin G.vertices)} (sub : X ⊆ Y) :
    T.vertexRank X ≤ T.vertexRank Y := by
  rcases T.rank_spec Y with atOrder | ⟨s, hs, cover, eq⟩
  · rw [atOrder]
    exact T.vertexRank_le_order X
  · rw [← eq]
    exact T.vertexRank_le_of_cover hs (sub.trans cover)

theorem vertexRank_le_card (X : Finset (Fin G.vertices)) : T.vertexRank X ≤ X.card := by
  by_cases small : X.card < theta
  · exact (T.vertexRank_le_of_cover (T.initial_mem small) Subset.rfl).trans_eq (by simp [Separation.order, Separation.initial])
  · exact (T.vertexRank_le_order X).trans (Nat.le_of_not_gt small)

theorem vertexRank_univ : T.vertexRank univ = theta := by
  refine le_antisymm (T.vertexRank_le_order _) (Nat.le_of_not_gt ?_)
  intro lt
  obtain ⟨s, ht, covers, _⟩ := T.exists_cover_of_vertexRank_lt lt
  exact T.proper s ht (Subset.antisymm (subset_univ _) covers)

theorem vertexRank_submodular (X Y : Finset (Fin G.vertices)) :
    T.vertexRank (X ∩ Y) + T.vertexRank (X ∪ Y) ≤ T.vertexRank X + T.vertexRank Y := by
  by_cases hX : T.vertexRank X = theta
  · have a := T.vertexRank_le_order (X ∪ Y)
    have b := T.vertexRank_mono (inter_subset_right : X ∩ Y ⊆ Y)
    omega
  by_cases hY : T.vertexRank Y = theta
  · have a := T.vertexRank_le_order (X ∪ Y)
    have b := T.vertexRank_mono (inter_subset_left : X ∩ Y ⊆ X)
    omega
  obtain ⟨s, hs, sx, eqs⟩ := T.exists_cover_of_vertexRank_lt (lt_of_le_of_ne (T.vertexRank_le_order X) hX)
  obtain ⟨t, ht, ty, eqt⟩ := T.exists_cover_of_vertexRank_lt (lt_of_le_of_ne (T.vertexRank_le_order Y) hY)
  have meets : T.vertexRank (X ∩ Y) ≤ (s.meet t).order := by
    by_cases h : (s.meet t).order < theta
    · exact T.vertexRank_le_of_cover (T.of_le (s.meet_le_left t) hs h) (inter_subset_inter sx ty)
    · exact (T.vertexRank_le_order _).trans (Nat.le_of_not_gt h)
  have joins : T.vertexRank (X ∪ Y) ≤ (s.join t).order := by
    by_cases h : (s.join t).order < theta
    · exact T.vertexRank_le_of_cover (T.join_mem hs ht h) (union_subset_union sx ty)
    · exact (T.vertexRank_le_order _).trans (Nat.le_of_not_gt h)
  rw [← eqs, ← eqt, ← s.order_meet_add_order_join t]
  exact Nat.add_le_add meets joins

/-- Freedom relative to a tangle, expressed by its maximum possible rank. -/
def FreeSet (X : Finset (Fin G.vertices)) : Prop := T.vertexRank X = X.card

theorem free_iff (X : Finset (Fin G.vertices)) : T.FreeSet X ↔
    X.card ≤ theta ∧ ∀ s ∈ T.family, X ⊆ s.leftVertices → X.card ≤ s.order := by
  constructor
  · intro eq
    exact ⟨eq ▸ T.vertexRank_le_order X, fun _ hs sub => eq ▸ T.vertexRank_le_of_cover hs sub⟩
  · rintro ⟨bound, h⟩
    apply le_antisymm (T.vertexRank_le_card X)
    rcases T.rank_spec X with top | ⟨s, hs, covers, eq⟩
    · rw [top]
      exact bound
    · exact eq ▸ h s hs covers

theorem free_empty : T.FreeSet ∅ := by
  have h := T.vertexRank_le_card ∅
  simp [FreeSet, Nat.eq_zero_of_le_zero h]

theorem free_subset {X Y : Finset (Fin G.vertices)} (hy : T.FreeSet Y) (sub : X ⊆ Y) : T.FreeSet X := by
  have h := T.vertexRank_submodular X (Y \ X)
  have eqU : X ∪ (Y \ X) = Y := by
    ext v
    simp only [mem_union, mem_sdiff]
    exact ⟨fun h => h.elim (fun hv => sub hv) And.left, fun h => by by_cases hv : v ∈ X <;> tauto⟩
  have bound := T.vertexRank_le_card (Y \ X)
  have size := card_sdiff_add_card_eq_card sub
  have upper := T.vertexRank_le_card X
  rw [eqU, (show T.vertexRank Y = Y.card from hy)] at h
  unfold FreeSet
  omega

private theorem rank_insert_le_of_subset {X Z : Finset (Fin G.vertices)} {a : Fin G.vertices}
    (sub : X ⊆ Z) (same : T.vertexRank (insert a X) ≤ T.vertexRank X) :
    T.vertexRank (insert a Z) ≤ T.vertexRank Z := by
  classical
  by_cases h : a ∈ Z
  · rw [insert_eq_of_mem h]
  have inter : Z ∩ insert a X = X := by
    ext v
    simp only [mem_inter, mem_insert]
    exact ⟨fun ⟨hz, hx⟩ => hx.resolve_left (fun eq => h (eq ▸ hz)), fun hx => ⟨sub hx, Or.inr hx⟩⟩
  have union : Z ∪ insert a X = insert a Z := by
    ext v
    simp only [mem_union, mem_insert]
    exact ⟨fun h => h.elim Or.inr (fun hh => hh.imp id (fun hh => sub hh)),
      fun h => h.elim (fun h => Or.inr (Or.inl h)) Or.inl⟩
  have bound := T.vertexRank_submodular Z (insert a X)
  rw [inter, union] at bound
  omega

/-- The augmentation property in Graph Minors X (12.2). A set of greater
rank supplies a vertex extending a free set. -/
theorem extend_free_of_rank_lt {X Y : Finset (Fin G.vertices)} (hx : T.FreeSet X)
    (lt : T.vertexRank X < T.vertexRank Y) : ∃ a ∈ Y, a ∉ X ∧ T.FreeSet (insert a X) := by
  classical
  by_contra! no
  have same (a : Fin G.vertices) (ha : a ∈ Y) : T.vertexRank (insert a X) ≤ T.vertexRank X := by
    by_cases h : a ∈ X
    · rw [insert_eq_of_mem h]
    have count := card_insert_of_notMem h
    have bound := T.vertexRank_le_card (insert a X)
    have neq := no a ha h
    unfold FreeSet at hx neq
    omega
  have absorbs (Z : Finset (Fin G.vertices)) (sub : Z ⊆ Y) :
      T.vertexRank (X ∪ Z) ≤ T.vertexRank X := by
    induction Z using Finset.induction_on with
    | empty => simp
    | @insert a Z _ ih =>
      have ha := sub (mem_insert_self _ _)
      have hZ := ih (subset_insert _ _ |>.trans sub)
      rw [union_insert]
      exact (T.rank_insert_le_of_subset subset_union_left (same a ha)).trans hZ
  have h := (T.vertexRank_mono (subset_union_right : Y ⊆ X ∪ Y)).trans (absorbs Y Subset.rfl)
  exact (not_le_of_gt lt) h

theorem extend_free {X Y : Finset (Fin G.vertices)} (hx : T.FreeSet X) (hy : T.FreeSet Y)
    (lt : X.card < Y.card) : ∃ a ∈ Y, a ∉ X ∧ T.FreeSet (insert a X) :=
  T.extend_free_of_rank_lt hx (by rwa [(show T.vertexRank X = X.card from hx), (show T.vertexRank Y = Y.card from hy)])

/-- The matroid of tangle-free sets on the vertices of the hypergraph. -/
noncomputable def vertexMatroid : Matroid (Fin G.vertices) := by
  classical
  let free (X : Set (Fin G.vertices)) := T.FreeSet X.toFinset
  refine (IndepMatroid.ofFinite Set.finite_univ free ?_ ?_ ?_ (fun _ _ => Set.subset_univ _)).matroid
  · simpa [free] using T.free_empty
  · intro I J hj shim
    exact T.free_subset hj (by simpa using shim)
  · intro I J hi hj lt
    rw [Set.ncard_eq_toFinset_card' I, Set.ncard_eq_toFinset_card' J] at lt
    obtain ⟨a, ha, off, h⟩ := T.extend_free hi hj lt
    refine ⟨a, by simpa using ha, by simpa using off, ?_⟩
    simpa [free] using h

end ImmersionAssembly.RobertsonSeymour.Tangle
