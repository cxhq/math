import SiteRunComparison
import RSCollapseWQO

namespace ImmersionAssembly.FiniteGraph

open Multigraph Multigraph.Layout Parts

universe u

noncomputable section

private def chooseLineRun {Q : Type u} {h w : ℕ} (hw : 0 < w) (threshold : 8 * w ≤ h)
    (G : Decorated Q (h - 1)) (line : LineOfSites G.carrier.graph h w) :
    ColouredSiteLine Q h w := by
  let cuts := (line.exists_shores).choose
  let L := cuts.parts
  let minimum := cuts.minimum hw
  let cut (i : Fin line.bands) := (L.exists_minimumBandCut G.carrier.graph i).some
  let pack (i : Fin line.bands) := ((cut i).exists_saturatedBand minimum).choose
  have size (i : Fin line.bands) : 2 * w ≤ Fintype.card (pack i).Path := by
    rw [(pack i).saturated, ((cut i).exists_saturatedBand minimum).choose_spec]
    exact (cut i).size_ge (line.capacity i)
  let run := Classical.indefiniteDescription _ (exists_line_colouring minimum hw pack size)
  exact ⟨G, line.bands, line.positive, L, run.val,
    fun v => (line.high v).trans (by rw [G.carrier.degree_eq_card]), by omega, by omega⟩

/-- Theorem 5.1 at the printed mark bound. The positive width is the
parameter from Theorem 5.2. -/
theorem ordered_lineOfSites {h w : ℕ} (hw : 0 < w) (threshold : 8 * w ≤ h) :
    OrderedWQOAt.{u} (h - 1) (lineOfSitesClass h w) := by
  intro Q _ hQ sequence
  let line (i : ℕ) := (sequence i).property.some
  let run (i : ℕ) := chooseLineRun hw threshold (sequence i).val (line i)
  let marked := MarkedHypergraph.markedTransposeWQO_of_collapseWQO MarkedHypergraph.collapseWQO.{u}
  exact ColouredSiteLine.exists_comparison marked hQ run

end
end ImmersionAssembly.FiniteGraph
