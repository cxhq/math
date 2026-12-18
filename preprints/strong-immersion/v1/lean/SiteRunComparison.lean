import SiteJoin
import LayoutIntervalAssembly

namespace ImmersionAssembly.FiniteGraph

open Multigraph Multigraph.Layout Parts

universe u

noncomputable section

namespace ColouredSiteLine

variable {Q : Type u} {h w : ℕ} (a : ColouredSiteLine Q h w)

private theorem boundary_colour_injective {i : Fin (a.bands + 1)}
    {x y : a.layout.WiredVertex a.G} (hx : x ∈ a.layout.boundary a.G i)
    (hy : y ∈ a.layout.boundary a.G i) : a.originalOrWire x = a.originalOrWire y → x = y := by
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      intro _
      exact congrArg Sum.inl (((a.layout.boundary_original a.G).mp hx).trans
        ((a.layout.boundary_original a.G).mp hy).symm)
    | inr y => exact fun hh => (Sum.inl_ne_inr hh).elim
  | inr x =>
    cases y with
    | inl y => exact fun hh => (Sum.inr_ne_inl hh).elim
    | inr y =>
      intro eq
      exact congrArg Sum.inr (a.packing.wireColour_injective
        (((a.layout.boundary_wire a.G).mp hx).trans ((a.layout.boundary_wire a.G).mp hy).symm)
        (congrArg EqualityTag.value (Sum.inr.inj eq)))

variable [Preorder Q] {a b : ColouredSiteLine Q h w}

private def sourcePartition (a : ColouredSiteLine Q h w) : IntervalPartition a.bands a.bands :=
  ⟨a.positive, OrderEmbedding.id _⟩

private def hostPartition (m : SiteProfile.Match a.profile b.profile) : IntervalPartition b.bands a.bands :=
  ⟨a.positive, m.boundary⟩

private def physical (m : SiteProfile.Match a.profile b.profile) (i : Fin a.bands) :
    let first := (hostPartition m).firstBand i
    let last := (hostPartition m).lastBand i
    OrderedImmersion (a.run.fullDecoration i) (b.layout.intervalDecoration b.G b.base
      (fun v : (b.layout.bandInterval b.G first last).vertices =>
        b.intervalLabel (leftSite first) (rightSite last) v.val)) := by
  let R := hostPartition m
  let first := R.firstBand i
  let last := R.lastBand i
  have atLeft : m.boundary (leftSite i) = leftSite first := Fin.ext rfl
  have atRight : m.boundary (rightSite i) = rightSite last := Fin.ext (R.lastBand_val_add_one i).symm
  have left := m.labels (leftSite i)
  have right := m.labels (rightSite i)
  change a.graph.decoration.label (a.layout.site (leftSite i)) ≤
    b.graph.decoration.label (b.layout.site (m.boundary (leftSite i))) at left
  change a.graph.decoration.label (a.layout.site (rightSite i)) ≤
    b.graph.decoration.label (b.layout.site (m.boundary (rightSite i))) at right
  rw [atLeft] at left
  rw [atRight] at right
  have liftSingle {j k : Fin b.bands} (same : j = k) :
      OrderedImmersion (b.run.fullDecoration j) (b.layout.intervalDecoration b.G b.base
        (fun v : (b.layout.bandInterval b.G j k).vertices =>
          b.intervalLabel (leftSite j) (rightSite k) v.val)) := by
    subst k
    exact b.layout.singletonComparison b.G j b.graph.carrier.loopless b.base
      (b.run.label j) _ (fun _ => le_rfl)
  by_cases same : first = last
  · rw [← same] at right
    let full := ((comparePieces (a := a) (b := b) (i := i) (j := first)).2.2 left right
      (m.full i first rfl)).some
    exact full.trans (liftSingle same) (b.layout.bandGraph_loopless b.G first b.graph.carrier.loopless)
  · have ends := R.left_lt_right i
    have lastEnd := R.lastBand_val_add_one i
    change first.val < (R.mark (rightSite i)).val at ends
    change last.val + 1 = (R.mark (rightSite i)).val at lastEnd
    have gap : first < last := lt_of_le_of_ne (by omega) same
    have capacity (j : Fin b.bands) (lo : first < j) (hi : j < last) :
        ((a.run.bandGraph i).cut ∅ (a.packing.band i).shore).card ≤
          ((b.run.bandGraph j).cut ∅ (b.packing.band j).shore).card := by
      have ordinary := m.capacity i j lo.le (by change j.val < (R.mark (rightSite i)).val; omega)
      change Nat.card (a.packing.band i).Path - 2 * w ≤
        Nat.card (b.packing.band j).Path - 2 * w at ordinary
      have sourceEnough := a.packing.colourCapacity i
      have hostEnough := b.packing.colourCapacity j
      rw [← (a.packing.band i).saturated, ← (b.packing.band j).saturated,
        ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      change Nat.card (a.packing.band i).Path ≤ Nat.card (b.packing.band j).Path
      omega
    let leftCmp := ((comparePieces (a := a) (b := b) (i := i) (j := first)).1 left
      (m.left i first rfl)).some
    let rightCmp := ((comparePieces (a := a) (b := b) (i := i) (j := last)).2.1 right
      (m.right i last lastEnd.symm)).some
    exact (joinBands gap leftCmp rightCmp capacity).choose

private def intervalOrders (m : SiteProfile.Match a.profile b.profile) :
    let P := sourcePartition a
    let R := hostPartition m
    IntervalComparisons P R ((P.span a.layout a.G).decoration a.base)
      ((R.span b.layout b.G).decoration b.base) := by
  let P := sourcePartition a
  let R := hostPartition m
  have firstA (i : Fin a.bands) : P.firstBand i = i := rfl
  have lastA (i : Fin a.bands) : P.lastBand i = i := Fin.ext (Nat.add_sub_cancel i.val 1)
  let relative (r : ColouredSiteLine Q h w) (i j : Fin r.bands) :
      (r.layout.wiredGraph r.G).Decoration (BandLabel Q (2 * w)) :=
    { r.base with label := r.intervalLabel (leftSite i) (rightSite j) }
  have bandOrders (i : Fin a.bands) :
      OrderedImmersion ((a.layout.bandInterval a.G i i).decoration (relative a i i))
        ((b.layout.bandInterval b.G (R.firstBand i) (R.lastBand i)).decoration (relative b (R.firstBand i) (R.lastBand i))) := by
    let c := physical m i
    let half := a.layout.bandIntervalSingletonRenaming a.G i
    let src := half.orderedSymm (a.layout.bandGraph_loopless a.G i a.graph.carrier.loopless)
      (a.run.fullDecoration i)
    have eq1 : half.decoration (a.run.fullDecoration i) =
        (a.layout.bandInterval a.G i i).decoration (relative a i i) :=
      a.layout.singletonDecoration a.G i (relative a i i)
    have eq2 : b.layout.intervalDecoration b.G b.base
        (fun v : (b.layout.bandInterval b.G (R.firstBand i) (R.lastBand i)).vertices =>
          b.intervalLabel (leftSite (R.firstBand i)) (rightSite (R.lastBand i)) v.val) =
        (b.layout.bandInterval b.G (R.firstBand i) (R.lastBand i)).decoration (relative b (R.firstBand i) (R.lastBand i)) := rfl
    rw [← eq1, ← eq2]
    exact src.trans c (a.layout.bandGraph_loopless a.G i a.graph.carrier.loopless)
  let pieces (i : Fin a.bands) :
      OrderedImmersion
        ((a.layout.bandInterval a.G (P.firstBand i) (P.lastBand i)).decoration
          (relative a (P.firstBand i) (P.lastBand i)))
        ((b.layout.bandInterval b.G (R.firstBand i) (R.lastBand i)).decoration
          (relative b (R.firstBand i) (R.lastBand i))) := by
    rw [firstA, lastA]
    exact bandOrders i
  let strip (i : Fin a.bands) :
      OrderedImmersion ((a.layout.bandInterval a.G (P.firstBand i) (P.lastBand i)).decoration a.base)
        ((b.layout.bandInterval b.G (R.firstBand i) (R.lastBand i)).decoration b.base) :=
    ⟨(pieces i).toImmersion, fun x => ⟨((pieces i).labels x).1, rfl⟩, (pieces i).orders⟩
  let localOrder (i : Fin a.bands) := importIntervalComparison
    a.graph.carrier.loopless b.graph.carrier.loopless i a.base b.base (strip i)
  have roles (i : Fin a.bands) (v : (P.piece a.layout a.G i).vertices) :
      a.layout.intervalRole a.G (P.mark (leftSite i)) (P.mark (rightSite i)) v.val.val =
        b.layout.intervalRole b.G (R.mark (leftSite i)) (R.mark (rightSite i))
          ((localOrder i).vertex v).val.val := by
    have found := (pieces i).labels ((P.pieceRenaming a.layout a.G i).vertex v)
    have sourceLeft : leftSite (P.firstBand i) = P.mark (leftSite i) := Fin.ext rfl
    have sourceRight : rightSite (P.lastBand i) = P.mark (rightSite i) := Fin.ext (P.lastBand_val_add_one i)
    have hostLeft : leftSite (R.firstBand i) = R.mark (leftSite i) := Fin.ext rfl
    have hostRight : rightSite (R.lastBand i) = R.mark (rightSite i) := Fin.ext (R.lastBand_val_add_one i)
    have h : a.layout.intervalRole a.G (leftSite (P.firstBand i)) (rightSite (P.lastBand i)) v.val.val =
        b.layout.intervalRole b.G (leftSite (R.firstBand i)) (rightSite (R.lastBand i))
          ((localOrder i).vertex v).val.val := found.2
    simpa only [sourceLeft, sourceRight, hostLeft, hostRight] using h
  have left (i : Fin a.bands) (v : (P.piece a.layout a.G i).vertices) :
      v.val.val ∈ a.layout.boundary a.G (P.mark (leftSite i)) ↔
        ((localOrder i).vertex v).val.val ∈ b.layout.boundary b.G (R.mark (leftSite i)) := by
    rw [← a.layout.intervalRole_left a.G (j := P.mark (rightSite i)),
      ← b.layout.intervalRole_left b.G (j := R.mark (rightSite i)), roles]
  have right (i : Fin a.bands) (v : (P.piece a.layout a.G i).vertices) :
      v.val.val ∈ a.layout.boundary a.G (P.mark (rightSite i)) ↔
        ((localOrder i).vertex v).val.val ∈ b.layout.boundary b.G (R.mark (rightSite i)) := by
    rw [← a.layout.intervalRole_right a.G (P.left_lt_right i).ne,
      ← b.layout.intervalRole_right b.G (R.left_lt_right i).ne, roles]
  refine ⟨localOrder, left, right, ?_⟩
  intro i j adj v hi hj
  have source : v.val ∈ a.layout.boundary a.G (P.mark (rightSite i)) := by
    apply le_antisymm ((P.piece_vertex_iff a.layout a.G i v).mp hi).2
    simpa only [adj] using ((P.piece_vertex_iff a.layout a.G j v).mp hj).1
  have host := (right i ⟨v, hi⟩).mp source
  have host' := (left j ⟨v, hj⟩).mp (show v.val ∈ a.layout.boundary a.G (P.mark (leftSite j)) from adj ▸ source)
  rw [← adj] at host'
  apply Subtype.ext
  apply b.boundary_colour_injective host host'
  have comp (k : Fin a.bands) (hk : v ∈ (P.piece a.layout a.G k).vertices) :
      a.originalOrWire v.val ≤ b.originalOrWire ((localOrder k).vertex ⟨v, hk⟩).val.val :=
    WithTop.coe_le_coe.mp ((localOrder k).labels ⟨v, hk⟩).1
  cases he : v.val with
  | inl x =>
    have h1 := comp i hi
    have h2 := comp j hj
    rw [he] at h1 h2
    generalize hI : ((localOrder i).vertex ⟨v, hi⟩).val.val = p at host h1 ⊢
    generalize hJ : ((localOrder j).vertex ⟨v, hj⟩).val.val = q at host' h2 ⊢
    cases p with
    | inr p => exact (Sum.not_inl_le_inr h1).elim
    | inl p =>
      cases q with
      | inr q => exact (Sum.not_inl_le_inr h2).elim
      | inl q =>
        rw [(b.layout.boundary_original b.G).mp host, (b.layout.boundary_original b.G).mp host']
  | inr x =>
    have h1 := comp i hi
    have h2 := comp j hj
    rw [he] at h1 h2
    generalize hI : ((localOrder i).vertex ⟨v, hi⟩).val.val = p at h1 ⊢
    generalize hJ : ((localOrder j).vertex ⟨v, hj⟩).val.val = q at h2 ⊢
    cases p with
    | inl p => exact (Sum.not_inr_le_inl h1).elim
    | inr p =>
      cases q with
      | inl q => exact (Sum.not_inr_le_inl h2).elim
      | inr q =>
        exact congrArg (fun c : Fin (2 * w) => (Sum.inr ⟨c⟩ : SiteLabel Q (2 * w)))
          ((Sum.inr_le_inr_iff.mp h1).symm.trans (Sum.inr_le_inr_iff.mp h2))

/-- Assemble the matched physical host intervals. At a shared boundary
the site is forced, and comparison of the wire colours identifies each
wire image. Marks occur only in the bags. -/
def compare (m : SiteProfile.Match a.profile b.profile) :
    OrderedImmersion a.graph.decoration b.graph.decoration := by
  let P := sourcePartition a
  let R := hostPartition m
  let C := intervalOrders m
  have masks : C.SharedMasksAgree := by
    intro i j adj v hv xs _ hx _
    have onBoundary : v.val.val ∈ a.layout.boundary a.G (P.mark (rightSite i)) := by
      have vi := ((P.piece_vertex_iff a.layout a.G i v.val).mp v.property).2
      have vj := ((P.piece_vertex_iff a.layout a.G j v.val).mp hv).1
      rw [← adj] at vj
      exact le_antisymm vi vj
    have hn := a.boundary_unmarked _ _ onBoundary
    have h := congrArg Option.isSome hx
    simp [Part.decoration, Decoration.pullback, hn] at h
  have positions := C.positionsAgree_of_sharedMasks masks
  have first : P.mark 0 = 0 := rfl
  have last : P.mark (Fin.last a.bands) = Fin.last a.bands := rfl
  have first' : R.mark 0 = 0 := m.first
  have last' : R.mark (Fin.last a.bands) = Fin.last b.bands := m.last
  apply glueAndSuppress a.graph.carrier.loopless b.graph.carrier.loopless
    (first := first) (last := last) (first' := first') (last' := last') C positions
  intro x
  let u := (P.spanRenaming a.layout a.G first last).vertex.symm (.inl x)
  have h := (C.glue positions).labels u
  rw [C.glue_vertex positions] at h
  change a.baseLabel (.inl x) ≤ b.baseLabel (C.image u).val at h
  have labels := WithTop.coe_le_coe.mp h.1
  cases e : (C.image u).val with
  | inl y =>
    rw [e] at labels
    exact ⟨y, rfl, Sum.inl_le_inl_iff.mp labels⟩
  | inr p =>
    rw [e] at labels
    exact (Sum.not_inl_le_inr labels).elim

theorem exists_comparison (marked : MarkedTransposeWQO.{u})
    (hQ : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop))
    (sequence : ℕ → ColouredSiteLine Q h w) :
    ∃ i j, i < j ∧ Nonempty (OrderedImmersion (sequence i).graph.decoration (sequence j).graph.decoration) := by
  have labelWQO : WellQuasiOrdered ((· ≤ ·) : BandLabel Q (2 * w) → BandLabel Q (2 * w) → Prop) :=
    (wellQuasiOrdered_withTop (wqo_sum hQ (Finite.wellQuasiOrdered _))).prod (Finite.wellQuasiOrdered _)
  have halfLabelWQO : WellQuasiOrdered ((· ≤ ·) : HalfLabel Q (2 * w) → HalfLabel Q (2 * w) → Prop) :=
    wqo_sum (wqo_sum labelWQO (Finite.wellQuasiOrdered _)) (Finite.wellQuasiOrdered _)
  have bounded := Decorated.ordered_bounded_degree_of_marked_transposes marked (h - 1) _ halfLabelWQO (h - 1)
  obtain ⟨i, j, earlier, ⟨m⟩⟩ := SiteProfile.exists_match hQ bounded bounded
    (Decorated.ordered_bounded_degree_of_marked_transposes marked (h - 1) _
      (wqo_sum labelWQO (Finite.wellQuasiOrdered _)) (h - 1)) (fun n => (sequence n).profile)
  exact ⟨i, j, earlier, ⟨compare m⟩⟩

end ColouredSiteLine
end
end ImmersionAssembly.FiniteGraph
