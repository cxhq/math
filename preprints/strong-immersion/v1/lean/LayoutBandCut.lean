import LayoutShore

namespace ImmersionAssembly.Multigraph.Layout.Parts

open Finset

variable {V E : Type*} {n : ℕ} (L : Parts V n) (G : Multigraph V E) (i : Fin n)

abbrev BandEdge := {e : E // L.occupies G i e}

abbrev toSegment (e : L.BandEdge G i) : L.Segment G := ⟨i, e⟩

/-- The subgraph induced by the two boundaries and their intervening bag.
Its physical edge identities retain their original names. -/
def bandGraph : Multigraph (L.bandVertices G i) (L.BandEdge G i) where
  ends e :=
    let s := toSegment L G i e
    let h := (L.segment_band_iff G s i).mpr rfl
    (⟨L.segmentTail G s, h.1⟩, ⟨L.segmentHead G s, h.2⟩)

theorem bandGraph_loopless (h : G.Loopless) : (L.bandGraph G i).Loopless :=
  fun e he => L.wired_loopless G h (toSegment L G i e) (congrArg Subtype.val he)

def originalInBand (v : V) (hl : 2 * i.val ≤ L.rank v) (hr : L.rank v ≤ 2 * (i.val + 1)) :
    L.bandVertices G i :=
  ⟨Sum.inl v, hl, hr⟩

abbrev leftBoundary : Set (L.bandVertices G i) :=
  Subtype.val ⁻¹' L.boundary G (leftSite i)

abbrev rightBoundary : Set (L.bandVertices G i) :=
  Subtype.val ⁻¹' L.boundary G (rightSite i)

/-- The vertices of the original bag on the left shore of a band cut. -/
def bagShore (X : Set (L.bandVertices G i)) : Set V :=
  {v | ∃ hv : v ∈ L.bag i, L.originalInBand G i v (by
    change L.rank v = 2 * i.val + 1 at hv
    omega) (by change L.rank v = 2 * i.val + 1 at hv; omega) ∈ X}

/-- Extend a band cut to the original graph by placing earlier parts and
the left site in the left shore. Wires need no corresponding vertices. -/
def extendShore (X : Set (L.bandVertices G i)) : Set V :=
  L.shore (leftSite i) ∪ {L.site (leftSite i)} ∪ L.bagShore G i X

theorem mem_extendShore_iff (X : Set (L.bandVertices G i)) {v : V} :
    v ∈ L.extendShore G i X ↔ L.rank v ≤ 2 * i.val ∨ v ∈ L.bagShore G i X := by
  simp only [extendShore, Set.mem_union, shore, Set.mem_setOf_eq, Set.mem_singleton_iff, ← L.eq_site]
  have h : (L.rank v < 2 * i.val ∨ L.rank v = 2 * i.val) ↔ L.rank v ≤ 2 * i.val := by omega
  rw [h]

theorem bagShore_rank {X : Set (L.bandVertices G i)} {v : V} (hv : v ∈ L.bagShore G i X) :
    L.rank v = 2 * i.val + 1 := by
  obtain ⟨h, _⟩ := hv
  exact h

theorem mem_extendShore_at_band (X : Set (L.bandVertices G i))
    (hleft : L.leftBoundary G i ⊆ X) (hright : Disjoint (L.rightBoundary G i) X)
    (v : V) (hl : 2 * i.val ≤ L.rank v) (hr : L.rank v ≤ 2 * (i.val + 1)) :
    v ∈ L.extendShore G i X ↔ L.originalInBand G i v hl hr ∈ X := by
  rw [L.mem_extendShore_iff G i X]
  let a := L.originalInBand G i v hl hr
  by_cases he : L.rank v = 2 * i.val
  · have hm : a ∈ L.leftBoundary G i := he
    exact iff_of_true (Or.inl he.le) (hleft hm)
  · by_cases he' : L.rank v = 2 * (i.val + 1)
    · have hm : a ∈ L.rightBoundary G i := he'
      have hn : a ∉ X := fun h => Set.disjoint_left.mp hright hm h
      refine iff_of_false ?_ hn
      rintro (h | h)
      · omega
      · have := L.bagShore_rank G i h
        omega
    · have hbag : v ∈ L.bag i := by
        change L.rank v = 2 * i.val + 1
        omega
      constructor
      · rintro (h | ⟨_, h⟩)
        · exact (he (Nat.le_antisymm h hl)).elim
        · exact h
      · exact fun h => Or.inr ⟨hbag, h⟩

variable [Fintype E]

noncomputable instance bandEdgeFintype : Fintype (L.BandEdge G i) := Fintype.ofFinite _

private theorem oriented_cut {X : Set V} {e : E} (he : e ∈ G.cut ∅ X) :
    ¬ (L.lower G e ∈ X ↔ L.upper G e ∈ X) := by
  have hh := ((G.mem_cut).mp he).2.2
  rcases L.oriented G e with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] at hh <;> tauto

private theorem ordinary_crossing (X : Set (L.bandVertices G i)) {e : E}
    (hex : e ∈ G.cut ∅ (L.extendShore G i X))
    (hL : ¬ L.bypass G (leftSite i) e) (hR : ¬ L.bypass G (rightSite i) e) :
    2 * i.val ≤ L.lo G e ∧ L.hi G e ≤ 2 * (i.val + 1) ∧ L.occupies G i e := by
  have h := L.oriented_cut G hex
  simp only [L.mem_extendShore_iff G i X] at h
  have ho := L.lo_le_hi G e
  have hL' : ¬ (L.lo G e < 2 * i.val ∧ 2 * i.val < L.hi G e) := hL
  have hR' : ¬ (L.lo G e < 2 * (i.val + 1) ∧ 2 * (i.val + 1) < L.hi G e) := hR
  change ¬ ((L.lo G e ≤ 2 * i.val ∨ _) ↔ L.hi G e ≤ 2 * i.val ∨ _) at h
  unfold occupies
  by_cases hl : L.lower G e ∈ L.bagShore G i X <;> by_cases hu : L.upper G e ∈ L.bagShore G i X
  all_goals
    try have hrl : L.lo G e = 2 * i.val + 1 := L.bagShore_rank G i hl
    try have hru : L.hi G e = 2 * i.val + 1 := L.bagShore_rank G i hu
    simp [hl, hu] at h
    all_goals omega

private theorem band_cut_mem (X : Set (L.bandVertices G i))
    (hleft : L.leftBoundary G i ⊆ X) (hright : Disjoint (L.rightBoundary G i) X) {e : E}
    (hex : e ∈ G.cut ∅ (L.extendShore G i X))
    (hL : ¬ L.bypass G (leftSite i) e) (hR : ¬ L.bypass G (rightSite i) e) :
    ∃ a : L.BandEdge G i, a.val = e ∧ a ∈ (L.bandGraph G i).cut ∅ X := by
  obtain ⟨hlo, hhi, hocc⟩ := L.ordinary_crossing G i X hex hL hR
  have ho := L.lo_le_hi G e
  let a : L.BandEdge G i := ⟨e, hocc⟩
  have hlt : ¬ L.lo G e < 2 * i.val := Nat.not_lt.mpr hlo
  have hrt : ¬ 2 * (i.val + 1) < L.hi G e := Nat.not_lt.mpr hhi
  have eqTail : (L.bandGraph G i).tail a = L.originalInBand G i (L.lower G e) hlo (ho.trans hhi) := by
    apply Subtype.ext
    change L.segmentTail G ⟨i, a⟩ = .inl (L.lower G e)
    simp only [segmentTail, a, dif_neg hlt]
  have eqHead : (L.bandGraph G i).head a = L.originalInBand G i (L.upper G e) (hlo.trans ho) hhi := by
    apply Subtype.ext
    change L.segmentHead G ⟨i, a⟩ = .inl (L.upper G e)
    simp only [segmentHead, a, dif_neg hrt]
  refine ⟨a, rfl, ?_⟩
  rw [mem_cut, eqTail, eqHead, ← L.mem_extendShore_at_band G i X hleft hright _ _ _,
    ← L.mem_extendShore_at_band G i X hleft hright _ _ _]
  exact ⟨fun h => h, fun h => h, L.oriented_cut G hex⟩

/-- The cut bound for bad bands in Lemma 5.7. Every crossing edge of the
extended shore either bypasses a boundary or lies in the band cut. -/
theorem extendShore_cut_bound (X : Set (L.bandVertices G i))
    (hleft : L.leftBoundary G i ⊆ X) (hright : Disjoint (L.rightBoundary G i) X) :
    (G.cut ∅ (L.extendShore G i X)).card ≤
      ((L.bandGraph G i).cut ∅ X).card +
        (G.cut {L.site (leftSite i)} (L.shore (leftSite i))).card +
        (G.cut {L.site (rightSite i)} (L.shore (rightSite i))).card := by
  classical
  let middle := ((L.bandGraph G i).cut ∅ X).map (Function.Embedding.subtype (L.occupies G i))
  let left := G.cut {L.site (leftSite i)} (L.shore (leftSite i))
  let right := G.cut {L.site (rightSite i)} (L.shore (rightSite i))
  have sub : G.cut ∅ (L.extendShore G i X) ⊆ middle ∪ left ∪ right := by
    intro e he
    by_cases hr : e ∈ right
    · exact mem_union_right _ hr
    by_cases hl : e ∈ left
    · exact mem_union_left _ (mem_union_right _ hl)
    obtain ⟨a, ha, hc⟩ := L.band_cut_mem G i X hleft hright he
      (fun h => hl ((L.bypass_iff_mem_cut G).mp h)) (fun h => hr ((L.bypass_iff_mem_cut G).mp h))
    exact mem_union_left _ (mem_union_left _ (mem_map.mpr ⟨a, hc, ha⟩))
  calc
    _ ≤ (middle ∪ left ∪ right).card := card_le_card sub
    _ ≤ (middle ∪ left).card + right.card := card_union_le _ _
    _ ≤ middle.card + left.card + right.card := Nat.add_le_add_right (card_union_le _ _) _
    _ = _ := by simp [middle, left, right]

theorem extendShore_cut_lt {width b : ℕ} (hmin : L.Minimum G width)
    (X : Set (L.bandVertices G i)) (hleft : L.leftBoundary G i ⊆ X)
    (hright : Disjoint (L.rightBoundary G i) X) (hcut : ((L.bandGraph G i).cut ∅ X).card < b) :
    (G.cut ∅ (L.extendShore G i X)).card < b + 2 * width := by
  have h := L.extendShore_cut_bound G i X hleft hright
  have hL := hmin.narrow (leftSite i)
  have hR := hmin.narrow (rightSite i)
  omega

end ImmersionAssembly.Multigraph.Layout.Parts
