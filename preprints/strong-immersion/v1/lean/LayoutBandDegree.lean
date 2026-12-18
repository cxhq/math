import CutRenaming
import LayoutBandCut
import LayoutSuppression
import ConsolidationCuts

namespace ImmersionAssembly

namespace Multigraph.Layout.Parts

variable {V E : Type*} {n : ℕ} (L : Parts V n) (G : Multigraph V E) (i : Fin n)

def bandLeftSite : L.bandVertices G i :=
  L.originalInBand G i (L.site (leftSite i)) (by simp [rank_site]) (by simp [rank_site])

def bandRightSite : L.bandVertices G i :=
  L.originalInBand G i (L.site (rightSite i)) (by simp [rank_site]) (by simp [rank_site])

theorem bandSites_distinct : L.bandLeftSite G i ≠ L.bandRightSite G i := by
  intro eq
  have rankEq := congrArg (fun x : L.bandVertices G i => L.vertexRank G x.val) eq
  change L.rank (L.site (leftSite i)) = L.rank (L.site (rightSite i)) at rankEq
  simp only [rank_site] at rankEq
  omega

theorem band_degree_le [Finite E] (x : L.bandVertices G i) {v : V}
    (hv : x.val = .inl v) :
    Nat.card {e : L.BandEdge G i // (L.bandGraph G i).Incident e x} ≤
      Nat.card {e : E // G.Incident e v} := by
  let includeEdge (e : {e : L.BandEdge G i // (L.bandGraph G i).Incident e x}) :
      {e : E // G.Incident e v} :=
    ⟨e.val.val, L.incident_original G (by
      rw [← hv]
      exact e.property.imp (congrArg Subtype.val) (congrArg Subtype.val))⟩
  apply Nat.card_le_card_of_injective includeEdge
  intro e f eq
  exact Subtype.ext (Subtype.ext (congrArg (fun a : {e : E // G.Incident e v} => a.val) eq))

theorem band_wire_degree [Finite E] (x : L.bandVertices G i) {p : L.Wire G}
    (hp : x.val = .inr p) :
    Nat.card {e : L.BandEdge G i // (L.bandGraph G i).Incident e x} ≤ 1 := by
  have name (e : {e : L.BandEdge G i // (L.bandGraph G i).Incident e x}) :
      e.val.val = p.val.1 := by
    have wire : (L.wiredGraph G).Incident (L.toSegment G i e.val) (.inr p) := by
      rw [← hp]
      exact e.property.imp (congrArg Subtype.val) (congrArg Subtype.val)
    rcases wire with ht | hh
    · exact ((L.segmentTail_eq_wire_iff G _ _).mp ht).1
    · exact ((L.segmentHead_eq_wire_iff G _ _).mp hh).1
  have inj : Function.Injective (fun _ : {e : L.BandEdge G i //
      (L.bandGraph G i).Incident e x} => ()) := by
    intro e f _
    exact Subtype.ext (Subtype.ext ((name e).trans (name f).symm))
  simpa using Nat.card_le_card_of_injective _ inj

/-- Only the two sites of an actual induced band can have large degree. -/
theorem band_degree_away [Finite E] {d : ℕ} (wire : 1 ≤ d)
    (low : ∀ v ∉ Set.range L.site, Nat.card {e : E // G.Incident e v} ≤ d)
    (x : L.bandVertices G i) (hx : x ≠ L.bandLeftSite G i) (hy : x ≠ L.bandRightSite G i) :
    Nat.card {e : L.BandEdge G i // (L.bandGraph G i).Incident e x} ≤ d := by
  cases h : x.val with
  | inl v =>
    refine (L.band_degree_le G i x h).trans (low v ?_)
    rintro ⟨j, rfl⟩
    have bounds := x.property
    rw [h] at bounds
    change 2 * i.val ≤ L.rank (L.site j) ∧ L.rank (L.site j) ≤ 2 * (i.val + 1) at bounds
    rw [L.rank_site j] at bounds
    have position : j = leftSite i ∨ j = rightSite i := by
      simp only [Fin.ext_iff]
      omega
    rcases position with rfl | rfl
    · exact hx (Subtype.ext h)
    · exact hy (Subtype.ext h)
  | inr p => exact (L.band_wire_degree G i x h).trans wire

end Multigraph.Layout.Parts

end ImmersionAssembly
