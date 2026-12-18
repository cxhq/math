import Packing

namespace ImmersionAssembly.Multigraph

variable {V E : Type*} {G : Multigraph V E}

/-- Keep the edges of a route whose two ends lie in one specified shore. -/
def shoreEdges (G : Multigraph V E) (S : Set V) (path : Set E) : Set E :=
  {e | e ∈ path ∧ G.tail e ∈ S ∧ G.head e ∈ S}

namespace Reaches

variable {S : Set V} {P : Set E} {u v : V}

theorem shoreStep {x y : V} {e : E} (he : e ∈ P) (h : G.Joins e x y)
    (hx : x ∈ S) (hy : y ∈ S) : G.Reaches (G.shoreEdges S P) x y := by
  apply single (S := G.shoreEdges S P) ?_ h
  rcases h with h | h
  · exact ⟨he, h.1.symm ▸ hx, h.2.symm ▸ hy⟩
  · exact ⟨he, h.1.symm ▸ hy, h.2.symm ▸ hx⟩

/-- A crossing path that uses exactly one cut edge splits into paths in
the two shores, joined by that edge. The proof uses the physical edge
identity, so it also applies to a multigraph with parallel edges. -/
theorem split_at_unique_cut [Fintype E] {e : E} {left right : V}
    (path : G.Reaches P u v) (start : u ∈ S) (finish : v ∉ S)
    (across : G.Joins e left right) (inLeft : left ∈ S) (inRight : right ∉ S)
    (unique : ∀ a ∈ P, a ∈ G.cut ∅ S → a = e) :
    G.Reaches (G.shoreEdges S P) u left ∧ G.Reaches (G.shoreEdges Sᶜ P) right v := by
  have crossed {a : E} {x y : V} (ha : a ∈ P) (joins : G.Joins a x y) (hx : x ∈ S) (hy : y ∉ S) :
      a = e := by
    apply unique a ha
    apply G.mem_cut.mpr
    refine ⟨Set.notMem_empty _, Set.notMem_empty _, ?_⟩
    rcases joins with h | h
    · exact fun both => hy (h.2 ▸ both.mp (h.1.symm ▸ hx))
    · exact fun both => hy (h.1 ▸ both.mpr (h.2.symm ▸ hx))
  have locates {x y : V} (joins : G.Joins e x y) (hx : x ∈ S) (hy : y ∉ S) :
      x = left ∧ y = right := by
    refine ⟨(across.incident_iff.mp joins.left).resolve_right (fun h => inRight (h ▸ hx)),
      (across.incident_iff.mp joins.right).resolve_left (fun h => hy (h.symm ▸ inLeft))⟩
  have invariant {w : V} (initial : G.Reaches P u w) :
      (w ∈ S → G.Reaches (G.shoreEdges S P) u w) ∧
        (w ∉ S → G.Reaches (G.shoreEdges S P) u left ∧ G.Reaches (G.shoreEdges Sᶜ P) right w) := by
    classical
    induction initial with
    | refl => exact ⟨fun _ => refl, fun hw => (hw start).elim⟩
    | @tail x y before step ih =>
      obtain ⟨a, ha, joins⟩ := step
      constructor
      · intro hy
        by_cases hx : x ∈ S
        · exact (ih.1 hx).trans (shoreStep ha joins hx hy)
        · obtain rfl := crossed ha joins.symm hy hx
          obtain ⟨eq, _⟩ := locates joins.symm hy hx
          exact eq.symm ▸ (ih.2 hx).1
      · intro hy
        by_cases hx : x ∈ S
        · obtain rfl := crossed ha joins hx hy
          obtain ⟨eqx, eqy⟩ := locates joins hx hy
          exact ⟨eqx ▸ ih.1 hx, eqy.symm ▸ refl⟩
        · obtain ⟨leftReach, rightReach⟩ := ih.2 hx
          exact ⟨leftReach, rightReach.trans (shoreStep (S := Sᶜ) ha joins hx hy)⟩
  exact (invariant path).2 finish

/-- Concatenate consecutive path pieces after reserving the union of their
edge sets. Endpoint equalities at shared boundaries are already reflected
in the single vertex function. -/
theorem along_parts (vertices : ℕ → V) (edges : ℕ → Set E) {n : ℕ}
    (piece : ∀ i < n, G.Reaches (edges i) (vertices i) (vertices (i + 1))) :
    G.Reaches (⋃ i < n, edges i) (vertices 0) (vertices n) := by
  have initial (i : ℕ) (hi : i ≤ n) : G.Reaches (⋃ j < n, edges j) (vertices 0) (vertices i) := by
    induction i with
    | zero => exact refl
    | succ i ih =>
      have within : i < n := hi
      exact (ih within.le).trans ((piece i within).mono (fun e he =>
        Set.mem_iUnion₂.mpr ⟨i, within, he⟩))
  exact initial n le_rfl

end Reaches
end ImmersionAssembly.Multigraph
