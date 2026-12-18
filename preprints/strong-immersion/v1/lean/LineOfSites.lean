import HighLayoutStructural
import CutRenaming
import LayoutBandCut
import OrderedWQOSlices

namespace ImmersionAssembly.Multigraph.Layout

open Parts

variable {V E : Type*} [Fintype E] {G : Multigraph V E} {h w : ℕ}

/-- A set separating the sites up to and including the left site of a band
from all the subsequent sites. -/
def IsInitialShore {n : ℕ} (x : Fin (n + 1) ↪ V) (i : Fin n) (U : Set V) : Prop :=
  ∀ j, x j ∈ U ↔ j ≤ leftSite i

/-- A line of sites in the sense of Section 5.1. The index counts the
bands, so the sites are indexed by `Fin (bands + 1)`. -/
structure LineOfSites (G : Multigraph V E) (h w : ℕ) where
  bands : ℕ
  positive : 0 < bands
  site : Fin (bands + 1) ↪ V
  high : ∀ v, v ∈ Set.range site ↔ h ≤ Nat.card {e // G.Incident e v}
  narrow : ∀ i, i ≠ 0 → i ≠ Fin.last bands →
    ∃ U : Set V, IsSiteSeparator site i U ∧ (G.cut {site i} U).card < w
  capacity : ∀ i U, IsInitialShore site i U → 2 * w ≤ (G.cut ∅ U).card

/-- Lemma 6.1. Choose least-cost, then least-size interior shores, with
the prescribed endpoints. The original chosen shores are nested. -/
theorem LineOfSites.exists_shores [Finite V] (line : LineOfSites G h w) :
    ∃ cuts : SelectedSeparators G line.site w, ∀ i : Fin line.bands,
      cuts.shore (leftSite i) ∪ {line.site (leftSite i)} ⊆ cuts.shore (rightSite i) := by
  obtain ⟨cuts⟩ := exists_selectedSeparators G line.site line.positive line.narrow
  exact ⟨cuts, cuts.nestedShore.next⟩

namespace Parts

variable {n : ℕ} (L : Parts V n) (G : Multigraph V E) (i : Fin n)

omit [Fintype E] in
theorem extendShore_initial (S : Set (L.bandVertices G i)) :
    IsInitialShore L.site i (L.extendShore G i S) := by
  intro j
  rw [L.mem_extendShore_iff, L.rank_site]
  have outside : L.site j ∉ L.bagShore G i S := by
    intro hj
    have := (L.rank_site j).symm.trans (L.bagShore_rank G i hj)
    omega
  simp only [outside, or_false]
  change 2 * j.val ≤ 2 * i.val ↔ j.val ≤ i.val
  omega

/-- Lemma 6.2. The map sending a cut segment to its original edge is a
bijection onto the cut of the extended shore. -/
theorem band_cut_map (S : Set (L.bandVertices G i))
    (left : L.leftBoundary G i ⊆ S) (right : Disjoint (L.rightBoundary G i) S) :
    ((L.bandGraph G i).cut ∅ S).map (Function.Embedding.subtype (L.occupies G i)) =
      G.cut ∅ (L.extendShore G i S) := by
  classical
  let U := L.extendShore G i S
  have loIn (v : V) (hv : L.rank v ≤ 2 * i.val) : v ∈ U :=
    (L.mem_extendShore_iff G i S).mpr (Or.inl hv)
  have hiOut (v : V) (hv : 2 * (i.val + 1) ≤ L.rank v) : v ∉ U := by
    intro hm
    rcases (L.mem_extendShore_iff G i S).mp hm with h | h
    · omega
    · have := L.bagShore_rank G i h
      omega
  have orientedCut (e : E) :
      e ∈ G.cut ∅ U ↔ ¬ (L.lower G e ∈ U ↔ L.upper G e ∈ U) := by
    simp only [mem_cut, Set.notMem_empty, not_false_eq_true, true_and]
    rcases L.oriented G e with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · rw [ht, hh]
    · rw [ht, hh, iff_comm (a := L.upper G e ∈ U)]
  have inBand (e : E) (he : e ∈ G.cut ∅ U) : L.occupies G i e := by
    have ord := L.lo_le_hi G e
    have sep := (orientedCut e).mp he
    constructor
    · by_contra! h
      exact sep (iff_of_false (hiOut _ h) (hiOut _ (h.trans ord)))
    · by_contra! h
      exact sep (iff_of_true (loIn _ (ord.trans h)) (loIn _ h))
  have segmentMembership (e : L.BandEdge G i) :
      (L.bandGraph G i).tail e ∈ S ↔ L.lower G e.val ∈ U := by
    have bound := e.property.1
    by_cases h : L.lo G e.val < 2 * i.val
    · have eq : ((L.bandGraph G i).tail e).val =
          .inr ⟨(e.val, leftSite i), h, e.property.2⟩ := dif_pos h
      have mem : (L.bandGraph G i).tail e ∈ L.leftBoundary G i := by
        change ((L.bandGraph G i).tail e).val ∈ L.boundary G (leftSite i)
        rw [eq]
        exact (L.boundary_wire G).mpr rfl
      exact iff_of_true (left mem) (loIn _ h.le)
    · have hlo := Nat.le_of_not_gt h
      have eq : (L.bandGraph G i).tail e = L.originalInBand G i (L.lower G e.val) hlo bound.le :=
        Subtype.ext (dif_neg h)
      rw [eq, L.mem_extendShore_at_band G i S left right]
  have segmentMembership' (e : L.BandEdge G i) :
      (L.bandGraph G i).head e ∈ S ↔ L.upper G e.val ∈ U := by
    have bound := e.property.2
    by_cases h : 2 * (i.val + 1) < L.hi G e.val
    · have eq : ((L.bandGraph G i).head e).val =
          .inr ⟨(e.val, rightSite i), e.property.1, h⟩ := dif_pos h
      have mem : (L.bandGraph G i).head e ∈ L.rightBoundary G i := by
        change ((L.bandGraph G i).head e).val ∈ L.boundary G (rightSite i)
        rw [eq]
        exact (L.boundary_wire G).mpr rfl
      exact iff_of_false (Set.disjoint_left.mp right mem) (hiOut _ h.le)
    · have hhi := Nat.le_of_not_gt h
      have eq : (L.bandGraph G i).head e = L.originalInBand G i (L.upper G e.val) bound.le hhi :=
        Subtype.ext (dif_neg h)
      rw [eq, L.mem_extendShore_at_band G i S left right]
  have cutIff (e : L.BandEdge G i) : e ∈ (L.bandGraph G i).cut ∅ S ↔ e.val ∈ G.cut ∅ U := by
    rw [orientedCut, mem_cut]
    simp only [Set.notMem_empty, not_false_eq_true, true_and, segmentMembership, segmentMembership']
  ext e
  constructor
  · intro hm
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hm
    exact (cutIff f).mp hf
  · intro hm
    let f : L.BandEdge G i := ⟨e, inBand e hm⟩
    exact Finset.mem_map.mpr ⟨f, (cutIff f).mpr hm, rfl⟩

theorem band_cut_capacity
    (capacity : ∀ U, IsInitialShore L.site i U → 2 * w ≤ (G.cut ∅ U).card)
    (S : Set (L.bandVertices G i))
    (left : L.leftBoundary G i ⊆ S) (right : Disjoint (L.rightBoundary G i) S) :
    2 * w ≤ ((L.bandGraph G i).cut ∅ S).card := by
  have bound := capacity _ (L.extendShore_initial G i S)
  rwa [← L.band_cut_map G i S left right, Finset.card_map] at bound

end Parts
end ImmersionAssembly.Multigraph.Layout

namespace ImmersionAssembly.Multigraph.Renaming

open Layout

theorem lineOfSites {V E W F : Type*} [Fintype E] [Fintype F]
    {G : Multigraph V E} {H : Multigraph W F} (f : G.Renaming H) {h w : ℕ}
    (hasLine : Nonempty (LineOfSites G h w)) : Nonempty (LineOfSites H h w) := by
  obtain ⟨line⟩ := hasLine
  let x := line.site.trans f.vertex.toEmbedding
  refine ⟨⟨line.bands, line.positive, x, ?_, ?_, ?_⟩⟩
  · intro v
    obtain ⟨u, rfl⟩ := f.vertex.surjective v
    rw [f.incidence_card]
    exact (show f.vertex u ∈ Set.range x ↔ u ∈ Set.range line.site from
      ⟨fun ⟨i, hi⟩ => ⟨i, f.vertex.injective hi⟩, fun ⟨i, hi⟩ => ⟨i, congrArg f.vertex hi⟩⟩).trans
      (line.high u)
  · intro i first last
    obtain ⟨U, shore, cost⟩ := line.narrow i first last
    refine ⟨f.vertex '' U, fun j => ?_, ?_⟩
    · exact (f.vertex.injective.mem_set_image).trans (shore j)
    · rw [f.cut_card_preimage, f.vertex.injective.preimage_image,
        show f.vertex ⁻¹' {x i} = {line.site i} from
          Set.ext (fun y => f.vertex.apply_eq_iff_eq)]
      exact cost
  · intro i U shore
    rw [f.cut_card_preimage, Set.preimage_empty]
    apply line.capacity i
    exact shore

end ImmersionAssembly.Multigraph.Renaming

namespace ImmersionAssembly.FiniteGraph

/-- The class of loopless graphs admitting a line of sites. -/
def lineOfSitesClass (h w : ℕ) : Set FiniteGraph :=
  {G | Nonempty (Multigraph.Layout.LineOfSites G.graph h w)}

end ImmersionAssembly.FiniteGraph
