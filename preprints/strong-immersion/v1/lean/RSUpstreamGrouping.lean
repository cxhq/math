import RSUpstreamSimulation
import RSUpstreamPatchProfiles

namespace ImmersionAssembly.MarkedHypergraph

open GraphMinor GraphMinor.GM04

variable {R A B : Type*} {rank : ℕ}

/-- Exporting a partition of the ordered ends gives an actual grouping
on the image of those ends. -/
theorem exportedGrouping_isGrouping (G : MarkedHypergraph R rank) (vertices : Fin G.vertices ↪ A)
    (e : Fin G.edges) (group : G.Grouping e) :
    IsGrouping (vertices '' {x | x ∈ G.ends e}) (G.exportGrouping vertices e group) := by
  apply isGrouping_iff.mpr
  refine ⟨Set.Subset.rfl, ?_⟩
  rintro a b c ne ⟨_, x, y, xa, yb, rel⟩ ⟨_, w, z, wb, zc, next⟩
  have yw : y = w := Subtype.ext (vertices.injective (yb.trans wb.symm))
  exact ⟨ne, x, z, xa, zc, group.trans rel (yw.symm ▸ next)⟩

/-- The patch vertex set is the encoded set of ordered ends. -/
theorem PatchworkPresentation.patch_verts {G : MarkedHypergraph R rank} {P : Patchwork R A B}
    {vertices : Fin G.vertices ↪ A} {edges : Fin G.edges ↪ B}
    (pres : PatchworkPresentation G P vertices edges) (e : Fin G.edges) :
    (P.Δ (edges e)).verts = vertices '' {x | x ∈ G.ends e} := by
  have hdom : edges e ∈ P.dom := by rw [pres.ordered]; exact Set.mem_range_self _
  rw [P.Δ_verts _ (P.dom_subset hdom), ← P.μ_set _ hdom, pres.march]
  ext v
  exact List.mem_map

/-- The patch vertex set is the set of vertices in its march. -/
theorem _root_.GraphMinor.GM04.Patchwork.patch_verts_march (P : Patchwork R A B) {e : B} (h : e ∈ P.dom) :
    (P.Δ e).verts = {v | v ∈ P.μ e} :=
  (P.Δ_verts _ (P.dom_subset h)).trans (P.μ_set _ h).symm

/-- A free patch accepts every exported partition of its full end set. -/
theorem PatchworkPresentation.exportGrouping_mem_free {G : MarkedHypergraph R rank} {P : Patchwork R A B}
    {vertices : Fin G.vertices ↪ A} {edges : Fin G.edges ↪ B}
    (pres : PatchworkPresentation G P vertices edges) (e : Fin G.edges) (group : G.Grouping e)
    (free : (P.Δ (edges e)).IsFree) : G.exportGrouping vertices e group ∈ P.Δ (edges e) := by
  apply free
  · rw [pres.patch_verts]
    exact G.exportedGrouping_isGrouping vertices e group
  · exact (pres.patch_verts e).symm

end ImmersionAssembly.MarkedHypergraph
