import PrintedTopLevel

namespace ImmersionAssembly

/-- An upward-closed set in a well-quasi-order has a finite basis. -/
theorem finite_basis {α : Type*} [Preorder α] {U : Set α}
    (wqo : WellQuasiOrdered ((· ≤ ·) : α → α → Prop)) (upper : IsUpperSet U) :
    ∃ basis : Finset α, ↑basis ⊆ U ∧ ∀ x, x ∈ U ↔ ∃ y ∈ basis, y ≤ x := by
  classical
  by_contra! h
  let Prefix := {s : Finset α // (↑s : Set α) ⊆ U}
  have next (s : Prefix) : ∃ x ∈ U, ∀ y ∈ s.val, ¬ y ≤ x := by
    obtain ⟨x, hx | hx⟩ := h s.val s.property
    · exact ⟨x, hx.1, hx.2⟩
    · obtain ⟨y, hy, hle⟩ := hx.2
      exact (hx.1 (upper hle (s.property hy))).elim
  let point (s : Prefix) := Classical.choose (next s)
  have point_mem (s : Prefix) : point s ∈ U := (Classical.choose_spec (next s)).1
  have point_avoids (s : Prefix) {y : α} (hy : y ∈ s.val) : ¬ y ≤ point s :=
    (Classical.choose_spec (next s)).2 y hy
  let step (s : Prefix) : Prefix :=
    ⟨insert (point s) s.val, fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact point_mem s
      · exact s.property hx⟩
  let stages : ℕ → Prefix := fun n => Nat.rec ⟨∅, by simp⟩ (fun _ s => step s) n
  let sequence (n : ℕ) := point (stages n)
  have grows : Monotone (fun n => (stages n).val) :=
    monotone_nat_of_le_succ (fun n => Finset.subset_insert (sequence n) (stages n).val)
  obtain ⟨i, j, hij, hle⟩ := wqo sequence
  have hi : sequence i ∈ (stages (i + 1)).val := Finset.mem_insert_self _ _
  exact point_avoids (stages j) (grows (Nat.succ_le_of_lt hij) hi) hle

namespace FiniteGraph

/-- The finite-obstruction part of Corollary 1.2 for loopless multigraphs,
conditional on the main well-quasi-ordering theorem. -/
theorem finite_obstructions
    (wqo : WellQuasiOrdered ((· ≤ ·) : FiniteGraph → FiniteGraph → Prop))
    {C : Set FiniteGraph} (closed : IsLowerSet C) :
    ∃ forbidden : Finset FiniteGraph, ↑forbidden ⊆ Cᶜ ∧
      ∀ G, G ∈ C ↔ ∀ H ∈ forbidden, ¬ H ≤ G := by
  obtain ⟨forbidden, contains, covers⟩ := finite_basis wqo closed.compl
  refine ⟨forbidden, contains, fun G => ?_⟩
  have equivalence := not_congr (covers G)
  simpa only [Set.mem_compl_iff, not_not, not_exists, not_and] using equivalence

end FiniteGraph
namespace FiniteMultigraph

/-- Finite forbidden strong immersions for a downward-closed class of
multigraphs, including loops. -/
theorem finite_obstructions
    {C : Set FiniteMultigraph} (closed : IsLowerSet C) :
    ∃ forbidden : Finset FiniteMultigraph, ↑forbidden ⊆ Cᶜ ∧
      ∀ G, G ∈ C ↔ ∀ H ∈ forbidden, ¬ H ≤ G := by
  obtain ⟨forbidden, contains, covers⟩ := finite_basis wqo closed.compl
  refine ⟨forbidden, contains, fun G => ?_⟩
  have equivalence := not_congr (covers G)
  simpa only [Set.mem_compl_iff, not_not, not_exists, not_and] using equivalence

end FiniteMultigraph

end ImmersionAssembly
