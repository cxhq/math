import DisjointUnions
import LimbDescent
import LoopCounts
import SiteBase

namespace ImmersionAssembly.FiniteGraph

universe u

/-- Theorem 2.2. Choose the threshold for the specified degree bound,
descend at one fixed mark bound, then compare the connected components. -/
theorem ordered_fixed_clique {t : ℕ} (ht : 3 ≤ t) :
    OrderedWQO.{u} {G | G.ExcludesClique t} := by
  obtain ⟨_, w, _, _, hw, _, _, base⟩ := high_connectivity_base_via_sites.{u} ht
  apply orderedWQO_iff_at.mpr
  intro D
  let h := max (8 * w) (D + 1)
  have hw' : 8 * w ≤ h := le_max_left _ _
  have hD : D + 1 ≤ h := le_max_right _ _
  have down (i : ℕ) (hi : i < h) : OrderedWQOAt.{u} (h - 1) (highClass t h (h - i)) := by
    induction i with
    | zero => simpa only [Nat.sub_zero] using base h hw'
    | succ i ih =>
      apply ordered_connectivity_descent_at (by omega) (by omega) (by omega)
      rw [show h - (i + 1) + 1 = h - i by omega]
      exact ih (by omega)
  have connected : OrderedWQOAt.{u} D {G | G.Connected ∧ G.ExcludesClique t} := by
    rw [← highClass_one t h]
    apply OrderedWQOAt.restrict _ (show D ≤ h - 1 by omega)
    simpa only [show h - (h - 1) = 1 by omega] using down (h - 1) (by omega)
  intro Q _ hQ sequence
  exact (OrderedWQOAt.of_disjoint_unions connected) Q hQ (fun n =>
    ⟨(sequence n).val, mem_disjointUnions_of_components (fun c =>
      ⟨(sequence n).val.carrier.component_connected c, component_excludes (sequence n).property c⟩)⟩)

end ImmersionAssembly.FiniteGraph

namespace ImmersionAssembly.FiniteMultigraph

/-- Theorem 1.1, with loops compared by their per-vertex counts in the
loopless tail of the sequence. -/
theorem wqo : WellQuasiOrdered ((· ≤ ·) : FiniteMultigraph → FiniteMultigraph → Prop) :=
  wqo_of_loop_counts (fun _ ht => FiniteGraph.ordered_fixed_clique.{0} ht)

end ImmersionAssembly.FiniteMultigraph
