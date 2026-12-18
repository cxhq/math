import SitePieces

namespace ImmersionAssembly.FiniteGraph.ColouredSiteLine

open Multigraph Multigraph.Layout Parts

universe u

variable {Q : Type u} [Preorder Q] {h w : ℕ} {a b : ColouredSiteLine Q h w}
  {i : Fin a.bands} {first last : Fin b.bands}

/-- Lemma 6.6. Join a left comparison and a right comparison across a
host interval of more than one band. Each strictly intermediate cut is
at least as large as the source cut. The vertex map agrees with the
two given comparisons on their respective shores. -/
theorem joinBands (gap : first < last)
    (left : a.LeftComparison b i first) (right : a.RightComparison b i last)
    (capacity : ∀ j, first < j → j < last →
      ((a.run.bandGraph i).cut ∅ (a.packing.band i).shore).card ≤
        ((b.run.bandGraph j).cut ∅ (b.packing.band j).shore).card) :
    ∃ c : OrderedImmersion (a.run.fullDecoration i) (b.layout.intervalDecoration b.G b.base
        (fun v => b.intervalLabel (leftSite first) (rightSite last) v.val)),
      (∀ x : a.halfShore i false, c.vertex x.val =
        b.layout.intervalVertex b.G ⟨le_rfl, gap.le⟩ (left.shoreEmbedding x).val) ∧
      (∀ x : a.halfShore i true, c.vertex x.val =
        b.layout.intervalVertex b.G ⟨gap.le, le_rfl⟩ (right.shoreEmbedding x).val) := by
  have ordinary (j : Fin b.bands) (lo : first < j) (hi : j < last) :
      Nat.card (a.packing.band i).Path - 2 * w ≤ Nat.card (b.packing.band j).Path - 2 * w := by
    have size := capacity j lo hi
    rw [← (a.packing.band i).saturated, ← (b.packing.band j).saturated] at size
    simpa only [Nat.card_eq_fintype_card] using Nat.sub_le_sub_right size (2 * w)
  have keepLeft (v : b.halfShore first false) :
      b.intervalLabel (leftSite first) (rightSite first) v.val.val ≤
        b.intervalLabel (leftSite first) (rightSite last) v.val.val := by
    have away : b.layout.vertexRank b.G v.val.val ≠ 2 * (first.val + 1) :=
      fun eq => Set.disjoint_left.mp (b.packing.band first).rightOutside eq v.property
    have upper := v.val.property.2
    have order : first.val < last.val := gap
    have awayLast : b.layout.vertexRank b.G v.val.val ≠ 2 * (last.val + 1) := by omega
    simp only [intervalLabel, Parts.intervalRole, if_neg away, if_neg awayLast, le_refl]
  have keepRight (v : b.halfShore last true) :
      b.intervalLabel (leftSite last) (rightSite last) v.val.val ≤
        b.intervalLabel (leftSite first) (rightSite last) v.val.val := by
    have away : b.layout.vertexRank b.G v.val.val ≠ 2 * last.val :=
      fun eq => v.property ((b.packing.band last).leftInside eq)
    have lower := v.val.property.1
    have order : first.val < last.val := gap
    have awayFirst : b.layout.vertexRank b.G v.val.val ≠ 2 * first.val := by omega
    simp only [intervalLabel, Parts.intervalRole, if_neg away, if_neg awayFirst, le_refl]
  let hostLabel (v : (b.layout.bandInterval b.G first last).vertices) :=
    b.intervalLabel (leftSite first) (rightSite last) v.val
  let joined := b.packing.joinOrdered gap (a.packing.band i) (a.packing.paint i)
    a.graph.carrier.loopless b.graph.carrier.loopless (a.run.fullDecoration i) b.base
    (b.run.label first) (b.run.label last) a.run.root b.run.root hostLabel
    left right (a.packing.once i) ordinary keepLeft keepRight
  let shores := b.packing.intervalJoin gap (a.packing.band i) (a.packing.paint i)
    left right b.graph.carrier.loopless
  refine ⟨joined, ?_, ?_⟩
  · intro x
    change shores.vertex x.val = _
    rw [shores.vertex_left x]
    have image := shores.left.shoreEmbedding_spec x
    change (b.layout.left_intervalPlantRenaming b.G gap.le
      (b.packing.band first).rightOutside).vertex (left.comparison.vertex (some x)) = _ at image
    rw [left.shoreEmbedding_spec x] at image
    exact congrArg Subtype.val (Option.some.inj image).symm
  · intro x
    change shores.vertex x.val = _
    rw [shores.vertex_right x]
    have outside : Disjoint (b.layout.leftBoundary b.G last) (b.packing.band last).shoreᶜ :=
      Set.disjoint_left.mpr fun _ hl hr => hr ((b.packing.band last).leftInside hl)
    have image := shores.right.shoreEmbedding_spec x
    change (b.layout.right_intervalPlantRenaming b.G gap.le outside).vertex
      (right.comparison.vertex (some x)) = _ at image
    rw [right.shoreEmbedding_spec x] at image
    exact congrArg Subtype.val (Option.some.inj image).symm

end ImmersionAssembly.FiniteGraph.ColouredSiteLine
