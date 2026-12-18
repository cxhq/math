import BandHalfJoinPacking
import LayoutBandPacking
import ConsolidationCuts

namespace ImmersionAssembly.Multigraph.Layout.Parts

variable {V E I : Type*} {n : ℕ} (L : Parts V n) (G : Multigraph V E)

/-- The subgraph of the subdivided layout formed by a closed interval of bands. -/
def bandInterval (first last : Fin n) : (L.wiredGraph G).Part where
  vertices := {v | 2 * first.val ≤ L.vertexRank G v ∧ L.vertexRank G v ≤ 2 * (last.val + 1)}
  edges := {e | first ≤ e.1 ∧ e.1 ≤ last}
  tail_mem := by
    intro e he
    obtain ⟨hl, hr⟩ := he
    obtain ⟨ha, hb⟩ := ((L.segment_band_iff G e e.1).mpr rfl).1
    change 2 * first.val ≤ L.vertexRank G (L.segmentTail G e) ∧
      L.vertexRank G (L.segmentTail G e) ≤ 2 * (last.val + 1)
    change first.val ≤ e.1.val at hl
    change e.1.val ≤ last.val at hr
    exact ⟨by omega, by omega⟩
  head_mem := by
    intro e he
    obtain ⟨hl, hr⟩ := he
    obtain ⟨ha, hb⟩ := ((L.segment_band_iff G e e.1).mpr rfl).2
    change 2 * first.val ≤ L.vertexRank G (L.segmentHead G e) ∧
      L.vertexRank G (L.segmentHead G e) ≤ 2 * (last.val + 1)
    change first.val ≤ e.1.val at hl
    change e.1.val ≤ last.val at hr
    exact ⟨by omega, by omega⟩

variable {first last i : Fin n}

/-- A band's vertices keep their physical identities inside an interval. -/
def intervalVertex (hi : first ≤ i ∧ i ≤ last) : L.bandVertices G i ↪
    (L.bandInterval G first last).vertices where
  toFun x := ⟨x.val, by
    obtain ⟨ha, hb⟩ := x.property
    have hl : first.val ≤ i.val := hi.1
    have hr : i.val ≤ last.val := hi.2
    exact ⟨by omega, by omega⟩⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun x : (L.bandInterval G first last).vertices => x.val) h)

/-- A band's edges retain both the band index and the original physical name. -/
def intervalEdge (hi : first ≤ i ∧ i ≤ last) : L.BandEdge G i ↪ (L.bandInterval G first last).edges where
  toFun e := ⟨⟨i, e⟩, hi⟩
  inj' := by
    intro e f h
    have h' : (⟨i, e⟩ : L.Segment G) = ⟨i, f⟩ := congrArg Subtype.val h
    exact eq_of_heq (Sigma.mk.inj_iff.mp h').2

theorem intervalEdge_separate {j : Fin n} (hi : first ≤ i ∧ i ≤ last) (hj : first ≤ j ∧ j ≤ last) (different : i ≠ j) :
    Disjoint (Set.range (L.intervalEdge G hi)) (Set.range (L.intervalEdge G hj)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨e, rfl⟩ ⟨f, same⟩
  exact different (congrArg (fun x : (L.bandInterval G first last).edges => x.val.1) same).symm

/-- The physical path in an actual layout band lifts to its interval. -/
theorem BandCrossing.interval_reaches (p : L.BandCrossing G i) (hi : first ≤ i ∧ i ≤ last) :
    (L.bandInterval G first last).graph.Reaches (L.intervalEdge G hi '' p.edges)
      (L.intervalVertex G hi p.left) (L.intervalVertex G hi p.right) := by
  apply p.reaches.substitute (L.intervalVertex G hi)
  intro e he
  exact Reaches.single (Set.mem_image_of_mem _ he) (Or.inl ⟨rfl, rfl⟩)

/-- A separating shore of one end band is a vertex set in the host interval. -/
def intervalShore (hi : first ≤ i ∧ i ≤ last) (S : Set (L.bandVertices G i)) :
    Set (L.bandInterval G first last).vertices := L.intervalVertex G hi '' S

theorem mem_intervalShore (hi : first ≤ i ∧ i ≤ last) {S : Set (L.bandVertices G i)}
    {x : L.bandVertices G i} : L.intervalVertex G hi x ∈ L.intervalShore G hi S ↔ x ∈ S :=
  (L.intervalVertex G hi).injective.mem_set_image

private theorem left_shore_rank (h : first ≤ last) {S : Set (L.bandVertices G first)}
    (far : Disjoint (L.rightBoundary G first) S) {x : (L.bandInterval G first last).vertices}
    (hx : x ∈ L.intervalShore G ⟨le_rfl, h⟩ S) : L.vertexRank G x.val < 2 * (first.val + 1) := by
  obtain ⟨v, hv, rfl⟩ := hx
  have bound := v.property.2
  have different : L.vertexRank G v.val ≠ 2 * (first.val + 1) := fun he => Set.disjoint_left.mp far he hv
  change L.vertexRank G v.val < 2 * (first.val + 1)
  omega

private theorem right_shore_rank (h : first ≤ last) {S : Set (L.bandVertices G last)}
    (far : Disjoint (L.leftBoundary G last) S) {x : (L.bandInterval G first last).vertices}
    (hx : x ∈ L.intervalShore G ⟨h, le_rfl⟩ S) : 2 * last.val < L.vertexRank G x.val := by
  obtain ⟨v, hv, rfl⟩ := hx
  have bound := v.property.1
  have different : L.vertexRank G v.val ≠ 2 * last.val := fun he => Set.disjoint_left.mp far he hv
  change 2 * last.val < L.vertexRank G v.val
  omega

/-- The retained shores in different end bands share no physical vertex. -/
theorem end_shores_disjoint (h : first < last) {S : Set (L.bandVertices G first)} {R : Set (L.bandVertices G last)}
    (left : Disjoint (L.rightBoundary G first) S) (right : Disjoint (L.leftBoundary G last) R) :
    Disjoint (L.intervalShore G ⟨le_rfl, h.le⟩ S) (L.intervalShore G ⟨h.le, le_rfl⟩ R) := by
  rw [Set.disjoint_left]
  intro x hx hr
  have lo := L.left_shore_rank G h.le left hx
  have hi := L.right_shore_rank G h.le right hr
  change first.val < last.val at h
  omega

private theorem edge_ends_rank (e : (L.bandInterval G first last).edges) :
    let r := L.vertexRank G
    let H := (L.bandInterval G first last).graph
    (2 * e.val.1.val ≤ r (H.tail e).val ∧ r (H.tail e).val ≤ 2 * (e.val.1.val + 1)) ∧
      (2 * e.val.1.val ≤ r (H.head e).val ∧ r (H.head e).val ≤ 2 * (e.val.1.val + 1)) :=
  (L.segment_band_iff G e.val e.val.1).mpr rfl

/-- Every edge in a later band has both endpoints outside the left shore. -/
theorem later_avoids_left (h : first ≤ last) {S : Set (L.bandVertices G first)}
    (far : Disjoint (L.rightBoundary G first) S) (e : (L.bandInterval G first last).edges) (after : first < e.val.1) :
    let H := (L.bandInterval G first last).graph
    H.tail e ∉ L.intervalShore G ⟨le_rfl, h⟩ S ∧ H.head e ∉ L.intervalShore G ⟨le_rfl, h⟩ S := by
  dsimp only
  have rank := L.edge_ends_rank G e
  change first.val < e.val.1.val at after
  exact ⟨fun ht => by have := L.left_shore_rank G h far ht; omega,
    fun hh => by have := L.left_shore_rank G h far hh; omega⟩

/-- Every edge in an earlier band has both endpoints outside the right shore. -/
theorem earlier_avoids_right (h : first ≤ last) {R : Set (L.bandVertices G last)}
    (far : Disjoint (L.leftBoundary G last) R) (e : (L.bandInterval G first last).edges) (before : e.val.1 < last) :
    let H := (L.bandInterval G first last).graph
    H.tail e ∉ L.intervalShore G ⟨h, le_rfl⟩ R ∧ H.head e ∉ L.intervalShore G ⟨h, le_rfl⟩ R := by
  dsimp only
  have rank := L.edge_ends_rank G e
  change e.val.1.val < last.val at before
  exact ⟨fun ht => by have := L.right_shore_rank G h far ht; omega,
    fun hh => by have := L.right_shore_rank G h far hh; omega⟩

private noncomputable def intervalShoreEquiv (hi : first ≤ i ∧ i ≤ last) (X : Set (L.bandVertices G i)) :
    X ≃ L.intervalShore G hi X := by
  refine Equiv.ofBijective (fun x : X => ⟨L.intervalVertex G hi x.val, ⟨x.val, x.property, rfl⟩⟩) ⟨?_, ?_⟩
  · intro x y he
    apply Subtype.ext
    exact (L.intervalVertex G hi).injective (congrArg (fun z : L.intervalShore G hi X => z.val) he)
  · rintro ⟨v, w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩

private theorem interval_plantVertex (hi : first ≤ i ∧ i ≤ last) (X : Set (L.bandVertices G i))
    (v : L.bandVertices G i) :
    plantVertex (L.intervalShore G hi X) (L.intervalVertex G hi v) =
      (Equiv.optionCongr (L.intervalShoreEquiv G hi X)) (plantVertex X v) := by
  classical
  by_cases hv : v ∈ X
  · have hh := (L.mem_intervalShore G hi).mpr hv
    unfold plantVertex
    rw [dif_pos hh, dif_pos hv]
    rfl
  · have hh := fun h => hv ((L.mem_intervalShore G hi).mp h)
    unfold plantVertex
    rw [dif_neg hh, dif_neg hv]
    rfl

private theorem intervalEdge_tail (hi : first ≤ i ∧ i ≤ last) (e : L.BandEdge G i) :
    (L.bandInterval G first last).graph.tail (L.intervalEdge G hi e) =
      L.intervalVertex G hi ((L.bandGraph G i).tail e) := Subtype.ext rfl

private theorem intervalEdge_head (hi : first ≤ i ∧ i ≤ last) (e : L.BandEdge G i) :
    (L.bandInterval G first last).graph.head (L.intervalEdge G hi e) =
      L.intervalVertex G hi ((L.bandGraph G i).head e) := Subtype.ext rfl

private theorem intervalPlantEdge_iff (hi : first ≤ i ∧ i ≤ last) (X : Set (L.bandVertices G i))
    (e : L.BandEdge G i) :
    (L.bandInterval G first last).graph.tail (L.intervalEdge G hi e) ∈ L.intervalShore G hi X ∨
      (L.bandInterval G first last).graph.head (L.intervalEdge G hi e) ∈ L.intervalShore G hi X ↔
    (L.bandGraph G i).tail e ∈ X ∨ (L.bandGraph G i).head e ∈ X := by
  rw [L.intervalEdge_tail, L.intervalEdge_head, L.mem_intervalShore, L.mem_intervalShore]

private noncomputable def intervalPlantRenaming (hi : first ≤ i ∧ i ≤ last) (X : Set (L.bandVertices G i))
    (only : ∀ e : ((L.bandInterval G first last).graph).PlantEdge (L.intervalShore G hi X), e.val.val.1 = i) :
    ((L.bandGraph G i).planted X).Renaming ((L.bandInterval G first last).graph.planted (L.intervalShore G hi X)) where
  vertex := Equiv.optionCongr (L.intervalShoreEquiv G hi X)
  edge := by
    let lift (e : (L.bandGraph G i).PlantEdge X) :
        ((L.bandInterval G first last).graph).PlantEdge (L.intervalShore G hi X) :=
      ⟨L.intervalEdge G hi e.val, (L.intervalPlantEdge_iff G hi X e.val).mpr e.property⟩
    refine Equiv.ofBijective lift ⟨?_, ?_⟩
    · intro e f h
      apply Subtype.ext
      exact (L.intervalEdge G hi).injective
        (congrArg (fun a : ((L.bandInterval G first last).graph).PlantEdge (L.intervalShore G hi X) => a.val) h)
    · intro e
      have own := only e
      obtain ⟨⟨⟨j, f⟩, _⟩, hp⟩ := e
      change j = i at own
      subst j
      exact ⟨⟨f, (L.intervalPlantEdge_iff G hi X f).mp hp⟩, rfl⟩
  tail e := by
    change plantVertex (L.intervalShore G hi X)
      ((L.bandInterval G first last).graph.tail (L.intervalEdge G hi e.val)) = _
    rw [L.intervalEdge_tail, L.interval_plantVertex]
    rfl
  head e := by
    change plantVertex (L.intervalShore G hi X)
      ((L.bandInterval G first last).graph.head (L.intervalEdge G hi e.val)) = _
    rw [L.intervalEdge_head, L.interval_plantVertex]
    rfl

/-- The left planted half-band is exactly a renaming of the left planted
shore of the interval. This identifies the artificial roots and the physical
edge identities, including the cut edges prescribed by a tagged comparison. -/
noncomputable def left_intervalPlantRenaming (h : first ≤ last) {X : Set (L.bandVertices G first)}
    (far : Disjoint (L.rightBoundary G first) X) :
    ((L.bandGraph G first).planted X).Renaming
      ((L.bandInterval G first last).graph.planted (L.intervalShore G ⟨le_rfl, h⟩ X)) :=
  L.intervalPlantRenaming G ⟨le_rfl, h⟩ X (fun e => by
    by_contra he
    have later : first < e.val.val.1 := lt_of_le_of_ne e.val.property.1 (Ne.symm he)
    have outside := L.later_avoids_left G h far e.val later
    exact e.property.elim outside.1 outside.2)

/-- The right planted half-band is exactly a renaming of the right planted
shore of the interval. -/
noncomputable def right_intervalPlantRenaming (h : first ≤ last) {X : Set (L.bandVertices G last)}
    (far : Disjoint (L.leftBoundary G last) X) :
    ((L.bandGraph G last).planted X).Renaming
      ((L.bandInterval G first last).graph.planted (L.intervalShore G ⟨h, le_rfl⟩ X)) :=
  L.intervalPlantRenaming G ⟨h, le_rfl⟩ X (fun e => by
    by_contra he
    have earlier : e.val.val.1 < last := lt_of_le_of_ne e.val.property.2 he
    have outside := L.earlier_avoids_right G h far e.val earlier
    exact e.property.elim outside.1 outside.2)

/-- Use the two actual end-band comparisons as the comparisons of the two
planted shores of the interval. Only physical names change in the host. -/
noncomputable def intervalHalfJoin {A B Q T : Type*} [Preorder Q] {source : Multigraph A B} {S : Set A}
    (hl : G.Loopless) (h : first < last) {X : Set (L.bandVertices G first)} {Y : Set (L.bandVertices G last)}
    (leftFar : Disjoint (L.rightBoundary G first) X) (rightFar : Disjoint (L.leftBoundary G last) Y)
    {a : (source.planted S).Decoration Q} {b : (source.planted Sᶜ).Decoration Q}
    {x : ((L.bandGraph G first).planted X).Decoration Q} {y : ((L.bandGraph G last).planted Y).Decoration Q}
    {ta : source.PlantEdge S → T} {tb : source.PlantEdge Sᶜ → T}
    {tx : (L.bandGraph G first).PlantEdge X → T} {ty : (L.bandGraph G last).PlantEdge Y → T}
    (α : CutTerminalComparison a x none none ta tx) (β : CutTerminalComparison b y none none tb ty) :
    source.BandHalfJoin (L.bandInterval G first last).graph S
      (L.intervalShore G ⟨le_rfl, h.le⟩ X) (L.intervalShore G ⟨h.le, le_rfl⟩ Y) Q T := by
  let left := L.left_intervalPlantRenaming G h.le leftFar
  let right := L.right_intervalPlantRenaming G h.le rightFar
  exact {
    sourceLeft := a
    sourceRight := b
    hostLeft := left.decoration x
    hostRight := right.decoration y
    sourceLeftTag := ta
    sourceRightTag := tb
    hostLeftTag := tx ∘ left.edge.symm
    hostRightTag := ty ∘ right.edge.symm
    left := α.renameTarget left ((L.bandGraph G first).planted_loopless (L.bandGraph_loopless G first hl) X)
    right := β.renameTarget right ((L.bandGraph G last).planted_loopless (L.bandGraph_loopless G last hl) Y)
    separate := L.end_shores_disjoint G h leftFar rightFar }

variable [Fintype E]

noncomputable instance intervalEdgesFintype : Fintype (L.bandInterval G first last).edges := Fintype.ofFinite _

private theorem cut_intervalEdge_iff (hi : first ≤ i ∧ i ≤ last) (X : Set (L.bandVertices G i))
    (e : L.BandEdge G i) :
    L.intervalEdge G hi e ∈ (L.bandInterval G first last).graph.cut ∅ (L.intervalShore G hi X) ↔
      e ∈ (L.bandGraph G i).cut ∅ X := by
  have tail : (L.bandInterval G first last).graph.tail (L.intervalEdge G hi e) =
      L.intervalVertex G hi ((L.bandGraph G i).tail e) := Subtype.ext rfl
  have head : (L.bandInterval G first last).graph.head (L.intervalEdge G hi e) =
      L.intervalVertex G hi ((L.bandGraph G i).head e) := Subtype.ext rfl
  simp only [mem_cut, Set.notMem_empty, not_false_eq_true, true_and, tail, head, L.mem_intervalShore G hi]

private theorem map_intervalCut (hi : first ≤ i ∧ i ≤ last) (X : Set (L.bandVertices G i))
    (only : ∀ e : (L.bandInterval G first last).edges,
      let H := (L.bandInterval G first last).graph
      H.tail e ∈ L.intervalShore G hi X ∨ H.head e ∈ L.intervalShore G hi X → e.val.1 = i) :
    ((L.bandGraph G i).cut ∅ X).map (L.intervalEdge G hi) =
      (L.bandInterval G first last).graph.cut ∅ (L.intervalShore G hi X) := by
  classical
  ext e
  constructor
  · intro hm
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hm
    exact (L.cut_intervalEdge_iff G hi X f).mpr hf
  · intro he
    have cut := ((L.bandInterval G first last).graph.mem_cut.mp he).2.2
    have owns : e.val.1 = i := only e (by
      by_contra! h
      exact cut (iff_of_false h.1 h.2))
    obtain ⟨⟨j, f⟩, hj⟩ := e
    change j = i at owns
    subst j
    exact Finset.mem_map.mpr ⟨f, (L.cut_intervalEdge_iff G hi X f).mp he, rfl⟩

/-- The left end band's cut lifts to the same physical cut in the interval. -/
theorem left_intervalCut (h : first ≤ last) {X : Set (L.bandVertices G first)}
    (far : Disjoint (L.rightBoundary G first) X) :
    ((L.bandGraph G first).cut ∅ X).map (L.intervalEdge G ⟨le_rfl, h⟩) =
      (L.bandInterval G first last).graph.cut ∅ (L.intervalShore G ⟨le_rfl, h⟩ X) := by
  apply L.map_intervalCut G ⟨le_rfl, h⟩ X
  intro e _ onShore
  by_contra he
  have later : first < e.val.1 := lt_of_le_of_ne e.property.1 (Ne.symm he)
  have outside := L.later_avoids_left G h far e later
  exact onShore.elim outside.1 outside.2

/-- The right end band's cut lifts to the same physical cut in the interval. -/
theorem right_intervalCut (h : first ≤ last) {X : Set (L.bandVertices G last)}
    (far : Disjoint (L.leftBoundary G last) X) :
    ((L.bandGraph G last).cut ∅ X).map (L.intervalEdge G ⟨h, le_rfl⟩) =
      (L.bandInterval G first last).graph.cut ∅ (L.intervalShore G ⟨h, le_rfl⟩ X) := by
  apply L.map_intervalCut G ⟨h, le_rfl⟩ X
  intro e _ onShore
  by_contra he
  have earlier : e.val.1 < last := lt_of_le_of_ne e.property.2 he
  have outside := L.earlier_avoids_right G h far e earlier
  exact onShore.elim outside.1 outside.2

open BandHalfJoin

omit [Fintype E] in
private theorem BandPacking.interval_disjoint (p : L.BandPacking G i I) (hi : first ≤ i ∧ i ≤ last) :
    Pairwise (fun a b => Disjoint (L.intervalEdge G hi '' (p.path a).edges)
      (L.intervalEdge G hi '' (p.path b).edges)) := by
  intro a b h
  exact Set.disjoint_image_of_injective (L.intervalEdge G hi).injective (p.disjoint h)

/-- The saturating packing of the left end band supplies all its terminal
cut edges in the interval, with the original path indices and tags. -/
theorem left_endPacking [Fintype I] {T : Type*} (h : first < last)
    {X : Set (L.bandVertices G first)} {Y : Set (L.bandVertices G last)}
    (contains : L.leftBoundary G first ⊆ X) (leftFar : Disjoint (L.rightBoundary G first) X)
    (rightFar : Disjoint (L.leftBoundary G last) Y)
    (p : L.BandPacking G first I) (tag : I → T) (boundary : T → (L.bandInterval G first last).vertices)
    (aligned : ∀ a, boundary (tag a) = L.intervalVertex G ⟨le_rfl, h.le⟩ (p.path a).right)
    (size : Fintype.card I = ((L.bandGraph G first).cut ∅ X).card) :
    let hi := (show first ≤ first ∧ first ≤ last from ⟨le_rfl, h.le⟩)
    let H := (L.bandInterval G first last).graph
    let U := L.intervalShore G hi X
    let R := L.intervalShore G ⟨h.le, le_rfl⟩ Y
    ∃ q : EndPacking H U R boundary I,
      q.region = Set.range (L.intervalEdge G hi) ∧ q.tag = tag ∧
        q.edges = (fun a => L.intervalEdge G hi '' (p.path a).edges) ∧
        ∀ f ∈ H.cut ∅ U, ∃ a, q.cutEdge a = f := by
  dsimp only
  refine EndPacking.exists_of_saturated_cut _ _ _
    (fun a => L.intervalVertex G ⟨le_rfl, h.le⟩ (p.path a).left)
    (fun a => (L.mem_intervalShore G _).mpr (contains (p.path a).left_mem)) ?_ ?_ ?_ ?_
    (p.interval_disjoint L G _) ?_
  · intro a ha
    exact Set.disjoint_left.mp leftFar (p.path a).right_mem
      ((L.mem_intervalShore G _).mp (aligned a ▸ ha))
  · intro a
    rw [aligned]
    exact (p.path a).interval_reaches L G _
  · intro a f hf
    obtain ⟨e, _, eq⟩ := hf
    exact ⟨e, eq⟩
  · rintro _ ⟨e, rfl⟩
    exact L.earlier_avoids_right G h.le rightFar _ h
  · rwa [← L.left_intervalCut G h.le leftFar, Finset.card_map]

/-- The saturating packing of the right end band provides the exit cut
edges. Its paths are oriented towards the interior of the interval. -/
theorem right_endPacking [Fintype I] {T : Type*} (h : first < last)
    {X : Set (L.bandVertices G first)} {Y : Set (L.bandVertices G last)}
    (rightContains : L.rightBoundary G last ⊆ Y) (leftFar : Disjoint (L.rightBoundary G first) X)
    (rightFar : Disjoint (L.leftBoundary G last) Y)
    (p : L.BandPacking G last I) (tag : I → T) (boundary : T → (L.bandInterval G first last).vertices)
    (aligned : ∀ a, boundary (tag a) = L.intervalVertex G ⟨h.le, le_rfl⟩ (p.path a).left)
    (size : Fintype.card I = ((L.bandGraph G last).cut ∅ Y).card) :
    let hi := (show first ≤ last ∧ last ≤ last from ⟨h.le, le_rfl⟩)
    let H := (L.bandInterval G first last).graph
    let U := L.intervalShore G ⟨le_rfl, h.le⟩ X
    let R := L.intervalShore G hi Y
    ∃ q : EndPacking H R U boundary I,
      q.region = Set.range (L.intervalEdge G hi) ∧ q.tag = tag ∧
        q.edges = (fun a => L.intervalEdge G hi '' (p.path a).edges) ∧
        ∀ f ∈ H.cut ∅ R, ∃ a, q.cutEdge a = f := by
  dsimp only
  refine EndPacking.exists_of_saturated_cut _ _ _
    (fun a => L.intervalVertex G ⟨h.le, le_rfl⟩ (p.path a).right)
    (fun a => (L.mem_intervalShore G _).mpr (rightContains (p.path a).right_mem)) ?_ ?_ ?_ ?_
    (p.interval_disjoint L G _) ?_
  · intro a ha
    exact Set.disjoint_left.mp rightFar (p.path a).left_mem
      ((L.mem_intervalShore G _).mp (aligned a ▸ ha))
  · intro a
    rw [aligned]
    exact ((p.path a).interval_reaches L G _).symm
  · intro a f hf
    obtain ⟨e, _, eq⟩ := hf
    exact ⟨e, eq⟩
  · rintro _ ⟨e, rfl⟩
    exact L.later_avoids_left G h.le leftFar _ h
  · rwa [← L.right_intervalCut G h.le rightFar, Finset.card_map]

/-- Transport the intermediate packings to the interval. The endpoints of
successive paths of the same tag are given by the shared boundary function. -/
def innerPacking {T : Type*} {k : ℕ} (h : first < last)
    {X : Set (L.bandVertices G first)} {Y : Set (L.bandVertices G last)}
    (leftFar : Disjoint (L.rightBoundary G first) X) (rightFar : Disjoint (L.leftBoundary G last) Y)
    (locate : ℕ → Fin n) (location : ∀ i < k, first < locate i ∧ locate i < last)
    (different : ∀ i j, i < k → j < k → i ≠ j → locate i ≠ locate j)
    {Path : ℕ → Type*} (p : ∀ i, (hi : i < k) → L.BandPacking G (locate i) (Path i))
    (tag : ∀ i, Path i → T) (boundary : ℕ → T → (L.bandInterval G first last).vertices)
    (aligned : ∀ i (hi : i < k) (a : Path i),
      let hit := ⟨(location i hi).1.le, (location i hi).2.le⟩
      boundary i (tag i a) = L.intervalVertex G hit ((p i hi).path a).left ∧
        boundary (i + 1) (tag i a) = L.intervalVertex G hit ((p i hi).path a).right) :
    InnerPacking (L.bandInterval G first last).graph
      (L.intervalShore G ⟨le_rfl, h.le⟩ X ∪ L.intervalShore G ⟨h.le, le_rfl⟩ Y)ᶜ boundary k Path where
  region i := if hi : i < k then Set.range (L.intervalEdge G ⟨(location i hi).1.le, (location i hi).2.le⟩) else ∅
  tag := tag
  edges i a := if hi : i < k then L.intervalEdge G ⟨(location i hi).1.le, (location i hi).2.le⟩ '' ((p i hi).path a).edges else ∅
  reaches := by
    intro i hi a
    rw [dif_pos hi, (aligned i hi a).1, (aligned i hi a).2]
    exact ((p i hi).path a).interval_reaches L G _
  contained := by
    intro i hi a
    rw [dif_pos hi, dif_pos hi]
    exact Set.image_subset_range _ _
  inside := by
    intro i hi e he
    rw [dif_pos hi] at he
    obtain ⟨f, rfl⟩ := he
    let lift := L.intervalEdge G ⟨(location i hi).1.le, (location i hi).2.le⟩
    have hl := L.later_avoids_left G h.le leftFar (lift f) (location i hi).1
    have hr := L.earlier_avoids_right G h.le rightFar (lift f) (location i hi).2
    exact ⟨fun ht => ht.elim hl.1 hr.1, fun hh => hh.elim hl.2 hr.2⟩
  disjoint := by
    intro i hi a b hab
    rw [dif_pos hi, dif_pos hi]
    exact (p i hi).interval_disjoint L G _ hab
  separate := by
    intro i j hij
    by_cases hi : i < k <;> by_cases hj : j < k
    · rw [dif_pos hi, dif_pos hj]
      exact L.intervalEdge_separate G _ _ (different i j hi hj hij)
    · rw [dif_pos hi, dif_neg hj]
      exact Set.disjoint_empty _
    · rw [dif_neg hi, dif_pos hj]
      exact Set.empty_disjoint _
    · rw [dif_neg hi, dif_neg hj]
      exact Set.empty_disjoint _

/-- The selected cuts and equal-colour endpoints in an actual layout interval
supply the middle routes. The rank intervals give all separation between end
and intermediate band edge sets. -/
theorem intervalMiddle {A B C Q J : Type*} [Finite B] [Preorder Q]
    {source : Multigraph A B} {S : Set A} {k : ℕ} (h : first < last)
    {X : Set (L.bandVertices G first)} {Y : Set (L.bandVertices G last)}
    (boundary : ℕ → Option C → (L.bandInterval G first last).vertices)
    (c : source.BandHalfJoin (L.bandInterval G first last).graph S
      (L.intervalShore G ⟨le_rfl, h.le⟩ X) (L.intervalShore G ⟨h.le, le_rfl⟩ Y) Q (Option C))
    (left : EndPacking (L.bandInterval G first last).graph
      (L.intervalShore G ⟨le_rfl, h.le⟩ X) (L.intervalShore G ⟨h.le, le_rfl⟩ Y) (boundary 0) I)
    (right : EndPacking (L.bandInterval G first last).graph
      (L.intervalShore G ⟨h.le, le_rfl⟩ Y) (L.intervalShore G ⟨le_rfl, h.le⟩ X) (boundary k) J)
    {Path : ℕ → Type*} [∀ i, Finite (Path i)]
    (packing : InnerPacking (L.bandInterval G first last).graph
      (L.intervalShore G ⟨le_rfl, h.le⟩ X ∪ L.intervalShore G ⟨h.le, le_rfl⟩ Y)ᶜ boundary k Path)
    (leftCutCover : ∀ f ∈ (L.bandInterval G first last).graph.cut ∅ (L.intervalShore G ⟨le_rfl, h.le⟩ X),
      ∃ i, left.cutEdge i = f)
    (rightCutCover : ∀ f ∈ (L.bandInterval G first last).graph.cut ∅ (L.intervalShore G ⟨h.le, le_rfl⟩ Y),
      ∃ i, right.cutEdge i = f)
    (leftRegion : left.region ⊆ Set.range (L.intervalEdge G ⟨le_rfl, h.le⟩))
    (rightRegion : right.region ⊆ Set.range (L.intervalEdge G ⟨h.le, le_rfl⟩))
    (middleRegion : ∀ i < k, ∃ (j : Fin n) (inside : first < j ∧ j < last),
      packing.region i ⊆ Set.range (L.intervalEdge G ⟨inside.1.le, inside.2.le⟩))
    (source_agrees : ∀ e : source.BandCutEdge S, c.sourceLeftTag e.leftEdge = c.sourceRightTag e.rightEdge)
    (left_tag : ∀ i f, f.val = left.cutEdge i → c.hostLeftTag f = left.tag i)
    (right_tag : ∀ i f, f.val = right.cutEdge i → c.hostRightTag f = right.tag i)
    (ordinary_capacity : ∀ i < k, Nat.card {e : source.BandCutEdge S // c.sourceLeftTag e.leftEdge = none} ≤
      Nat.card {p : Path i // packing.tag i p = none})
    (source_colour_once : ∀ (t : C) ⦃e f : source.BandCutEdge S⦄, c.sourceLeftTag e.leftEdge = some t →
      c.sourceLeftTag f.leftEdge = some t → e = f)
    (middle_colours : ∀ i < k, ∀ t : C, ∃ p, packing.tag i p = some t) : Nonempty c.Middle := by
  refine c.middle_of_tagged_packings boundary left right packing source_agrees
    (fun e => leftCutCover _ (c.leftCut_mem_cut e)) (fun e => rightCutCover _ (c.rightCut_mem_cut e))
    left_tag right_tag (fun i hi => tag_capacity_of_colours _ _ (ordinary_capacity i hi) source_colour_once
      (middle_colours i hi)) ?_ ?_ ?_
  · exact (L.intervalEdge_separate G ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩ h.ne).mono leftRegion rightRegion
  · intro i hi
    obtain ⟨j, hj, inside⟩ := middleRegion i hi
    exact (L.intervalEdge_separate G ⟨le_rfl, h.le⟩ ⟨hj.1.le, hj.2.le⟩ hj.1.ne).mono leftRegion inside
  · intro i hi
    obtain ⟨j, hj, inside⟩ := middleRegion i hi
    exact (L.intervalEdge_separate G ⟨h.le, le_rfl⟩ ⟨hj.1.le, hj.2.le⟩ hj.2.ne.symm).mono rightRegion inside

end ImmersionAssembly.Multigraph.Layout.Parts
