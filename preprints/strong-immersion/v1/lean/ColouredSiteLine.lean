import SiteColours
import SiteProfiles
import LayoutRoles
import NumberedConsolidation
import SitePieceDefinitions
import HalfPieces

namespace ImmersionAssembly.FiniteGraph

open Multigraph Multigraph.Layout Parts

universe u

noncomputable section

private local instance {V E : Type*} [Finite E] (G : Multigraph V E) (S : Set V) :
    Finite (G.PlantEdge S) :=
  inferInstanceAs (Finite {e : E // G.tail e ∈ S ∨ G.head e ∈ S})

/-- A decorated line with its selected minimum shores, cuts, crossing
packings and colours. -/
structure ColouredSiteLine (Q : Type u) (h w : ℕ) where
  graph : Decorated Q (h - 1)
  bands : ℕ
  positive : 0 < bands
  layout : Parts (Fin graph.carrier.vertices) bands
  packing : Parts.PaintedRun (L := layout) (G := graph.carrier.graph) (b := 2 * w)
    (Function.Embedding.refl (Fin bands))
  high : ∀ v, v ∈ Set.range layout.site ↔ h ≤ graph.carrier.degree v
  wireLow : 1 ≤ h - 1
  hPositive : 0 < h

namespace ColouredSiteLine

abbrev SiteLabel (Q : Type u) (b : ℕ) := Q ⊕ EqualityTag (Fin b)
abbrev BandLabel (Q : Type u) (b : ℕ) := WithTop (SiteLabel Q b) × EqualityTag (Fin 4)
abbrev HalfLabel (Q : Type u) (b : ℕ) :=
  (BandLabel Q b ⊕ EqualityTag (Option (Fin b))) ⊕ EqualityTag Bool

variable {Q : Type u} {h w : ℕ} (a : ColouredSiteLine Q h w)

abbrev G := a.graph.carrier.graph

def originalOrWire : a.layout.WiredVertex a.G → SiteLabel Q (2 * w)
  | .inl x => .inl (a.graph.decoration.label x)
  | .inr p => .inr ⟨a.packing.wireColour p⟩

def baseLabel (v : a.layout.WiredVertex a.G) : BandLabel Q (2 * w) :=
  (a.originalOrWire v, ⟨2⟩)

def base : (a.layout.wiredGraph a.G).Decoration (BandLabel Q (2 * w)) :=
  a.layout.subdividedDecoration a.graph.carrier.loopless a.graph.decoration a.baseLabel

def intervalLabel (i j : Fin (a.bands + 1)) (v : a.layout.WiredVertex a.G) : BandLabel Q (2 * w) :=
  (a.originalOrWire v, ⟨a.layout.intervalRole a.G i j v⟩)

abbrev run : DecoratedRun (BandLabel Q (2 * w)) (h - 1) (h - 1) (2 * w) where
  graph := a.graph.carrier
  bands := a.bands
  length := a.bands
  positive := a.positive
  layout := a.layout
  locate := Function.Embedding.refl _
  packing := a.packing
  decoration := a.base
  bounded := a.layout.subdividedDecoration_bounded a.graph.carrier.loopless a.graph.decoration _ a.graph.bound
  wire := a.wireLow
  degree v away := by
    rw [← a.graph.carrier.degree_eq_card]
    have low := Nat.lt_of_not_ge (fun he => away ((a.high v).mpr he))
    omega
  label i v := a.intervalLabel (leftSite i) (rightSite i) v.val
  root := (⊤, ⟨3⟩)

theorem boundary_unmarked (i : Fin (a.bands + 1)) (v : a.layout.WiredVertex a.G)
    (hv : v ∈ a.layout.boundary a.G i) : a.base.order v = none := by
  cases v with
  | inr p => rfl
  | inl v =>
    have site := (a.layout.boundary_original a.G).mp hv
    have high := (a.high v).mp ⟨i, site.symm⟩
    cases he : a.graph.decoration.order v with
    | none => simp [base, subdividedDecoration, he]
    | some es =>
      have size := marked_length_eq_degree a.graph.decoration he
      have bound := a.graph.bound v es he
      have positive := a.hPositive
      omega

abbrev fullPiece (i : Fin a.bands) :=
  a.layout.numberedBandPiece a.graph.carrier.loopless (a.run.fullDecoration i)
    (a.layout.bandDecoration_bounded a.G i a.base (a.run.label i) a.run.bounded)
    a.run.wire a.run.degree

private theorem sites_unmarked (i : Fin a.bands) (v : a.layout.bandVertices a.G i)
    (hv : v ∈ a.layout.bandSites a.G i) : (a.run.fullDecoration i).order v = none := by
  have node : ∃ j, v.val ∈ a.layout.boundary a.G j := by
    rcases hv with left | right
    · refine ⟨leftSite i, ?_⟩
      rw [left]
      exact (a.layout.boundary_original a.G).mpr rfl
    · change v = a.layout.bandRightSite a.G i at right
      refine ⟨rightSite i, ?_⟩
      rw [right]
      exact (a.layout.boundary_original a.G).mpr rfl
  obtain ⟨j, hj⟩ := node
  simp [bandDecoration, Decoration.pullback, a.boundary_unmarked j v.val hj]

abbrev halfShore (i : Fin a.bands) (right : Bool) : Set (a.layout.bandVertices a.G i) :=
  if right then (a.packing.band i).shoreᶜ else (a.packing.band i).shore

abbrev bandSite (i : Fin a.bands) (right : Bool) : a.layout.bandVertices a.G i :=
  if right then a.layout.bandRightSite a.G i else a.layout.bandLeftSite a.G i

def halfSite (i : Fin a.bands) (right : Bool) : a.halfShore i right := by
  refine ⟨a.bandSite i right, ?_⟩
  cases right
  · exact (a.packing.band i).leftInside ((a.layout.boundary_original a.G).mpr rfl)
  · exact Set.disjoint_left.mp (a.packing.band i).rightOutside
      ((a.layout.boundary_original a.G).mpr rfl)

abbrev halfDecoration (i : Fin a.bands) (right : Bool) :=
  (a.run.fullDecoration i).plantWithRoot (a.halfShore i right) a.run.root

private theorem halfDegree (i : Fin a.bands) (right : Bool) (x : a.halfShore i right)
    (away : x ≠ a.halfSite i right) :
    Nat.card {e // (a.run.bandGraph i).Incident e x.val} ≤ h - 1 := by
  apply a.layout.band_degree_away a.G i a.run.wire a.run.degree
  · intro eq
    cases right
    · exact away (Subtype.ext eq)
    · exact x.property (eq.symm ▸ (a.packing.band i).leftInside ((a.layout.boundary_original a.G).mpr rfl))
  · intro eq
    cases right
    · exact Set.disjoint_left.mp (a.packing.band i).rightOutside
        (eq.symm ▸ (a.layout.boundary_original a.G).mpr rfl) x.property
    · exact away (Subtype.ext eq)

private theorem halfBound (i : Fin a.bands) (right : Bool) : (a.halfDecoration i right).BoundedMarks (h - 1) :=
  (a.run.fullDecoration i).planted_bounded _ _
    (a.layout.bandDecoration_bounded a.G i a.base (a.run.label i) a.run.bounded)

private theorem halfLoopless (i : Fin a.bands) (right : Bool) :
    ((a.run.bandGraph i).planted (a.halfShore i right)).Loopless :=
  (a.run.bandGraph i).planted_loopless (a.layout.bandGraph_loopless a.G i a.graph.carrier.loopless) _

abbrev halfPiece (i : Fin a.bands) (right : Bool) :=
  (a.run.bandGraph i).numberedHalfPiece (a.halfShore i right) (a.halfSite i right)
    (a.halfDecoration i right) (fun e => a.run.cutTag i e.val) right
    (a.halfBound i right) (a.halfLoopless i right) a.run.wire (a.halfDegree i right)

abbrev Piece (Q : Type u) (h b : ℕ) :=
  {g : Decorated (HalfLabel Q b) (h - 1) // g.carrier ∈ boundedDegree (h - 1)}

abbrev profile : SiteProfile Q (Piece Q h (2 * w)) (Piece Q h (2 * w))
    {g : Decorated (BandLabel Q (2 * w) ⊕ EqualityTag Bool) (h - 1) // g.carrier ∈ boundedDegree (h - 1)} :=
  ⟨a.bands, a.positive, fun i => a.graph.decoration.label (a.layout.site i),
    (fun i => a.halfPiece i false), (fun i => a.halfPiece i true), a.fullPiece,
    fun i => Nat.card (a.packing.band i).Path - 2 * w⟩

variable [Preorder Q] {a b : ColouredSiteLine Q h w}

omit [Preorder Q] in
private theorem bandSiteLabels (r : ColouredSiteLine Q h w) (i : Fin r.bands) :
    r.run.label i (r.layout.bandLeftSite r.G i) =
      ((↑(Sum.inl (r.graph.decoration.label (r.layout.site (leftSite i))) : SiteLabel Q (2 * w)),
        ⟨0⟩) : BandLabel Q (2 * w)) ∧
    r.run.label i (r.layout.bandRightSite r.G i) =
      ((↑(Sum.inl (r.graph.decoration.label (r.layout.site (rightSite i))) : SiteLabel Q (2 * w)),
        ⟨1⟩) : BandLabel Q (2 * w)) := by
  simp [intervalLabel, intervalRole, originalOrWire, bandLeftSite, bandRightSite, originalInBand, vertexRank, rank_site]

/-- A comparison of the bounded pieces gives the comparison of the two
cut shores, with each cut edge's terminal tag and the site's label. -/
theorem compareHalf {i : Fin a.bands} {j : Fin b.bands} (right : Bool)
    (label : a.graph.decoration.label (a.layout.site (if right then rightSite i else leftSite i)) ≤
      b.graph.decoration.label (b.layout.site (if right then rightSite j else leftSite j)))
    (fits : a.halfPiece i right ≤ b.halfPiece j right) :
    Nonempty (CutTerminalComparison (a.halfDecoration i right) (b.halfDecoration j right) none none
      (fun e => a.run.cutTag i e.val) (fun e => b.run.cutTag j e.val)) := by
  obtain ⟨c⟩ := fits
  let A := a.run.bandGraph i
  let B := b.run.bandGraph j
  let ha := a.halfDecoration i right
  let hb := b.halfDecoration j right
  let tag (e : A.PlantEdge (a.halfShore i right)) := a.run.cutTag i e.val
  let tag' (e : B.PlantEdge (b.halfShore j right)) := b.run.cutTag j e.val
  have part := Renaming.unnumberComparison
    (hm := A.halfPieceBounded _ (a.halfSite i right) ha tag right (a.halfBound i right))
    (hm' := B.halfPieceBounded _ (b.halfSite j right) hb tag' right (b.halfBound j right)) c
  have mark (r : ColouredSiteLine Q h w) (k : Fin r.bands) :
      (r.halfDecoration k right).order (some (r.halfSite k right)) = none := by
    have hs : r.bandSite k right ∈ r.layout.bandSites r.G k := by
      cases right
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hn := r.sites_unmarked k _ hs
    simp [Decoration.plantWithRoot, Decoration.planted, halfSite, hn]
  have siteLabel : ha.label (some (a.halfSite i right)) ≤ hb.label (some (b.halfSite j right)) := by
    change a.run.label i (a.bandSite i right) ≤ b.run.label j (b.bandSite j right)
    cases right
    · change a.run.label i (a.layout.bandLeftSite a.G i) ≤ b.run.label j (b.layout.bandLeftSite b.G j)
      rw [(bandSiteLabels a i).1, (bandSiteLabels b j).1]
      exact ⟨WithTop.coe_le_coe.mpr (Sum.inl_le_inl_iff.mpr label), rfl⟩
    · change a.run.label i (a.layout.bandRightSite a.G i) ≤ b.run.label j (b.layout.bandRightSite b.G j)
      rw [(bandSiteLabels a i).2, (bandSiteLabels b j).2]
      exact ⟨WithTop.coe_le_coe.mpr (Sum.inl_le_inl_iff.mpr label), rfl⟩
  exact restoreHalfPiece (a.halfLoopless i right) rfl rfl (mark a i) (mark b j) le_rfl siteLabel part

/-- A comparison of the bounded band pieces gives a comparison of the
physical bands after restoring both sites with their own labels. -/
theorem restoreBand {i : Fin a.bands} {j : Fin b.bands}
    (left : a.graph.decoration.label (a.layout.site (leftSite i)) ≤
      b.graph.decoration.label (b.layout.site (leftSite j)))
    (right : a.graph.decoration.label (a.layout.site (rightSite i)) ≤
      b.graph.decoration.label (b.layout.site (rightSite j)))
    (fits : a.fullPiece i ≤ b.fullPiece j) : a.run.fullBand i ≤ b.run.fullBand j := by
  obtain ⟨c⟩ := fits
  let na := a.layout.bandSiteNames a.G i
  let nb := b.layout.bandSiteNames b.G j
  let da := a.run.fullDecoration i
  let db := b.run.fullDecoration j
  let ha := a.layout.bandGraph_loopless a.G i a.graph.carrier.loopless
  let hb := b.layout.bandGraph_loopless b.G j b.graph.carrier.loopless
  have boundsA := a.layout.bandDecoration_bounded a.G i a.base (a.run.label i) a.run.bounded
  have boundsB := b.layout.bandDecoration_bounded b.G j b.base (b.run.label j) b.run.bounded
  have part := Renaming.unnumberComparison
    (hm := da.splitDecoration_bounded na.toEmbedding boundsA)
    (hm' := db.splitDecoration_bounded nb.toEmbedding boundsB) c
  have labelsFor (k : Bool) : da.label (na.symm k).val ≤ db.label (nb.symm k).val := by
    cases k
    · change a.run.label i ((a.layout.bandSiteNames a.G i).symm false).val ≤
        b.run.label j ((b.layout.bandSiteNames b.G j).symm false).val
      rw [bandSiteNames_symm_false, bandSiteNames_symm_false, (bandSiteLabels a i).1, (bandSiteLabels b j).1]
      exact ⟨WithTop.coe_le_coe.mpr (Sum.inl_le_inl_iff.mpr left), rfl⟩
    · change a.run.label i ((a.layout.bandSiteNames a.G i).symm true).val ≤
        b.run.label j ((b.layout.bandSiteNames b.G j).symm true).val
      rw [bandSiteNames_symm_true, bandSiteNames_symm_true, (bandSiteLabels a i).2, (bandSiteLabels b j).2]
      exact ⟨WithTop.coe_le_coe.mpr (Sum.inl_le_inl_iff.mpr right), rfl⟩
  have compares (v : a.layout.bandSites a.G i) :
      da.label v.val ≤ db.label ((na.trans nb.symm) v).val := by
    simpa only [Equiv.symm_apply_apply, Equiv.trans_apply] using labelsFor (na v)
  obtain ⟨restored, _⟩ := restore_splitOff ha (a.sites_unmarked i) (b.sites_unmarked j) (na.trans nb.symm)
    (fun v => (nb.apply_symm_apply (na v)).symm) compares part
  let src := (a.run.bandGraph i).numberedRenaming ha
  let dst := (b.run.bandGraph j).numberedRenaming hb
  exact ⟨((src.orderedSymm ha da).trans restored ha).trans (dst.ordered hb db) hb⟩

end ColouredSiteLine
end
end ImmersionAssembly.FiniteGraph
