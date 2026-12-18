import LayoutRun
import LayoutIntervalAssembly

namespace ImmersionAssembly.Multigraph

noncomputable section

namespace Renaming

variable {V E W F A B C D Q T : Type*} [Preorder Q]
variable {G : Multigraph V E} {H : Multigraph W F} {G' : Multigraph A B} {H' : Multigraph C D}

/-- Undo the numbering on both sides of an ordered comparison. -/
def transportComparison (p : G.Renaming G') (q : H.Renaming H') (hG : G.Loopless) (hH : H.Loopless)
    {a : G.Decoration Q} {b : H.Decoration Q} (f : OrderedImmersion (p.decoration a) (q.decoration b)) :
    OrderedImmersion a b :=
  ((p.ordered hG a).trans f (p.loopless hG)).trans (q.orderedSymm hH b) (q.loopless hH)

def transportTerminalComparison (p : G.Renaming G') (q : H.Renaming H')
    (hG : G.Loopless) (hH : H.Loopless) {a : G.Decoration Q} {b : H.Decoration Q}
    {r : V} {s : W} {ta : E → T} {tb : F → T}
    (f : CutTerminalComparison (p.decoration a) (q.decoration b) (p.vertex r) (q.vertex s)
      (ta ∘ p.edge.symm) (tb ∘ q.edge.symm)) : CutTerminalComparison a b r s ta tb := by
  let source := CutTerminalComparison.ofRenaming a r ta p hG
  let target : CutTerminalComparison (q.decoration b) b (q.vertex s) s (tb ∘ q.edge.symm) tb :=
    { comparison := q.orderedSymm hH b
      root := q.vertex.symm_apply_apply s
      terminal e _ := by
        change tb ((q.symm.immersion (q.loopless hH)).endEdge e (q.vertex s)) = _
        rw [Renaming.immersion_endEdge]
        rfl }
  exact (source.trans f (p.loopless hG)).trans target (q.loopless hH)

end Renaming

namespace Decoration

variable {V E W F Q Q' : Type*} {G : Multigraph V E} {H : Multigraph W F}

/-- A retained vertex in a planted graph keeps all its incidences in their
original order. Only the names of those incidences change. -/
theorem planted_order_project (d : G.Decoration Q) (S : Set V) (label : Option S → Q') (x : S) :
    ((d.planted S label).order (some x)).map (List.map Subtype.val) = d.order x.val := by
  classical
  cases h : d.order x.val with
  | none => rw [show (d.planted S label).order (some x) = none by simp [planted, h]]; rfl
  | some es =>
    let edge : G.PlantEdge S ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
    have order : (d.planted S label).order (some x) = some (restrictIncidences edge es) := by
      simp [planted, edge, h]
    change ((d.planted S label).order (some x)).map (List.map (edge : G.PlantEdge S → E)) = some es
    rw [order, Option.map_some, Option.some.injEq]
    rw [restrictIncidences_project]
    apply List.filter_eq_self.mpr
    intro e he
    apply decide_eq_true
    have inside := (d.valid x.val es h).2 e |>.mp he
    exact ⟨⟨e, inside.elim (fun h => Or.inl (h.symm ▸ x.property))
      (fun h => Or.inr (h.symm ▸ x.property))⟩, rfl⟩


/-- Keep each retained label and give the artificial vertex its own label. -/
def plantWithRoot (d : G.Decoration Q) (S : Set V) (root : Q) : (G.planted S).Decoration Q :=
  d.planted S (fun x => x.elim root (fun v => d.label v.val))

end Decoration

namespace Layout.Parts

variable {V E : Type*} {n : ℕ} (L : Parts V n) (G : Multigraph V E) {Q Q' : Type*}
variable {first last i : Fin n}

/-- Restrict a subdivision's decoration to an interval of bands and provide
labels relative to that interval. -/
def intervalDecoration (d : (L.wiredGraph G).Decoration Q)
    (label : (L.bandInterval G first last).vertices → Q') :
    (L.bandInterval G first last).graph.Decoration Q' :=
  d.pullback Subtype.val (Function.Embedding.subtype _) (fun _ _ => or_congr Subtype.ext_iff Subtype.ext_iff) label

/-- Project the restricted interval orders onto the ambient edge names. -/
theorem intervalDecoration_order_project (d : (L.wiredGraph G).Decoration Q)
    (label : (L.bandInterval G first last).vertices → Q') (x : (L.bandInterval G first last).vertices) :
    ((L.intervalDecoration G d label).order x).map (List.map Subtype.val) =
      (d.order x.val).map (List.filter (fun e => decide (first ≤ e.1 ∧ e.1 ≤ last))) := by
  classical
  cases h : d.order x.val with
  | none => simp [intervalDecoration, Decoration.pullback, h]
  | some es =>
    simp only [intervalDecoration, Decoration.pullback, h, Option.map_some, Option.some.injEq]
    let edge : (L.bandInterval G first last).edges ↪ L.Segment G := Function.Embedding.subtype _
    change (restrictIncidences edge es).map edge = _
    rw [restrictIncidences_project]
    apply List.filter_congr
    intro e _
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ a.property, fun h => ⟨⟨e, h⟩, rfl⟩⟩


private theorem order_at_interval_end (hi : first ≤ i ∧ i ≤ last) {X : Set (L.bandVertices G i)}
    (d : (L.wiredGraph G).Decoration Q) (bandLabel : L.bandVertices G i → Q')
    (intervalLabel : (L.bandInterval G first last).vertices → Q') (x : X)
    (onlyBand : ∀ e : (L.bandInterval G first last).edges,
      (L.bandInterval G first last).graph.Incident e (L.intervalVertex G hi x.val) → e.val.1 = i) :
    ((L.bandDecoration G i d bandLabel).order x.val).map (List.map (L.intervalEdge G hi)) =
      (L.intervalDecoration G d intervalLabel).order (L.intervalVertex G hi x.val) := by
  classical
  let includeEdge : (L.bandInterval G first last).edges ↪ L.Segment G := Function.Embedding.subtype _
  apply Option.map_injective (List.map_injective_iff.mpr includeEdge.injective)
  change (((L.bandDecoration G i d bandLabel).order x.val).map (List.map (L.intervalEdge G hi))).map
    (List.map includeEdge) = _
  have intervalOrder : ((L.intervalDecoration G d intervalLabel).order (L.intervalVertex G hi x.val)).map
      (List.map includeEdge) = (d.order x.val).map (List.filter (fun e => decide (first ≤ e.1 ∧ e.1 ≤ last))) :=
    L.intervalDecoration_order_project G d intervalLabel (L.intervalVertex G hi x.val)
  rw [intervalOrder, Option.map_map]
  simp only [Function.comp_def, List.map_map]
  have projection := L.bandDecoration_order_project G i d bandLabel x.val
  change ((L.bandDecoration G i d bandLabel).order x.val).map (List.map (includeEdge ∘ L.intervalEdge G hi)) = _
  rw [show (includeEdge ∘ L.intervalEdge G hi : L.BandEdge G i → L.Segment G) = L.bandEdgeEmbedding G i from rfl, projection]
  cases hx : d.order x.val with
  | none => rfl
  | some es =>
    simp only [Option.map_some, Option.some.injEq]
    apply List.filter_congr
    intro e he
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro eq
      exact eq.symm ▸ hi
    · intro he'
      let eIn : (L.bandInterval G first last).edges := ⟨e, he'⟩
      have incident := (d.valid x.val es hx).2 e |>.mp he
      exact onlyBand eIn ((L.bandInterval G first last).incident_iff.mpr incident)

private theorem planted_order_at_interval_end (hi : first ≤ i ∧ i ≤ last) {X : Set (L.bandVertices G i)}
    (d : (L.wiredGraph G).Decoration Q) (bandLabel : L.bandVertices G i → Q') (halfLabel : Option X → Q')
    (intervalLabel : (L.bandInterval G first last).vertices → Q')
    (names : ((L.bandGraph G i).planted X).Renaming
      ((L.bandInterval G first last).graph.planted (L.intervalShore G hi X)))
    (namesEdge : ∀ e, (names.edge e).val = L.intervalEdge G hi e.val)
    (v : L.intervalShore G hi X) (x : X) (vertexEq : names.vertex (some x) = some v)
    (project : v.val = L.intervalVertex G hi x.val)
    (onlyBand : ∀ e : (L.bandInterval G first last).edges,
      (L.bandInterval G first last).graph.Incident e v.val → e.val.1 = i) :
    ((names.decoration ((L.bandDecoration G i d bandLabel).planted X halfLabel)).order (some v)).map
      (List.map Subtype.val) = (L.intervalDecoration G d intervalLabel).order v.val := by
  let band := L.bandDecoration G i d bandLabel
  let plant := band.planted X halfLabel
  have atV : names.vertex.symm (some v) = some x := names.vertex.symm_apply_eq.mpr vertexEq.symm
  let edgeVal : (L.bandInterval G first last).graph.PlantEdge (L.intervalShore G hi X) →
      (L.bandInterval G first last).edges := Subtype.val
  change ((plant.order (names.vertex.symm (some v))).map (List.map names.edge)).map (List.map edgeVal) = _
  rw [atV, Option.map_map]
  have mapped (e : (L.bandGraph G i).PlantEdge X) : edgeVal (names.edge e) = L.intervalEdge G hi e.val := namesEdge e
  simp only [List.map_map, Function.comp_def, mapped]
  have owners : ∀ e : (L.bandInterval G first last).edges,
      (L.bandInterval G first last).graph.Incident e (L.intervalVertex G hi x.val) → e.val.1 = i :=
    project ▸ onlyBand
  rw [project, ← L.order_at_interval_end G hi d bandLabel intervalLabel x owners]
  rw [← band.planted_order_project X halfLabel x, Option.map_map]
  simp only [List.map_map, Function.comp_def]
  rfl

/-- The order on the left retained half of an interval comes entirely from
its first band. -/
theorem left_half_interval_order (h : first ≤ last) {X : Set (L.bandVertices G first)}
    (far : Disjoint (L.rightBoundary G first) X)
    (d : (L.wiredGraph G).Decoration Q) (bandLabel : L.bandVertices G first → Q') (halfLabel : Option X → Q')
    (intervalLabel : (L.bandInterval G first last).vertices → Q')
    (v : L.intervalShore G ⟨le_rfl, h⟩ X) :
    (((L.left_intervalPlantRenaming G h far).decoration ((L.bandDecoration G first d bandLabel).planted X halfLabel)).order
      (some v)).map (List.map Subtype.val) = (L.intervalDecoration G d intervalLabel).order v.val := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨x, hx, hv'⟩ := hv
  subst v
  let localV : X := ⟨x, hx⟩
  apply L.planted_order_at_interval_end G ⟨le_rfl, h⟩ d bandLabel halfLabel intervalLabel _ (fun _ => rfl)
    _ localV rfl rfl
  intro e he
  by_contra ne
  have later : first < e.val.1 := lt_of_le_of_ne e.property.1 (Ne.symm ne)
  obtain ⟨ht, hh⟩ := L.later_avoids_left G h far e later
  exact he.elim (fun h => ht (h.symm ▸ Set.mem_image_of_mem _ hx))
    (fun h => hh (h.symm ▸ Set.mem_image_of_mem _ hx))

/-- The order on the right retained half of an interval comes entirely from
its last band. -/
theorem right_half_interval_order (h : first ≤ last) {X : Set (L.bandVertices G last)}
    (far : Disjoint (L.leftBoundary G last) X)
    (d : (L.wiredGraph G).Decoration Q) (bandLabel : L.bandVertices G last → Q') (halfLabel : Option X → Q')
    (intervalLabel : (L.bandInterval G first last).vertices → Q')
    (v : L.intervalShore G ⟨h, le_rfl⟩ X) :
    (((L.right_intervalPlantRenaming G h far).decoration ((L.bandDecoration G last d bandLabel).planted X halfLabel)).order
      (some v)).map (List.map Subtype.val) = (L.intervalDecoration G d intervalLabel).order v.val := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨x, hx, hv'⟩ := hv
  subst v
  let localV : X := ⟨x, hx⟩
  apply L.planted_order_at_interval_end G ⟨h, le_rfl⟩ d bandLabel halfLabel intervalLabel _ (fun _ => rfl)
    _ localV rfl rfl
  intro e he
  by_contra ne
  have earlier : e.val.1 < last := lt_of_le_of_ne e.property.2 ne
  obtain ⟨ht, hh⟩ := L.earlier_avoids_right G h far e earlier
  exact he.elim (fun h => ht (h.symm ▸ Set.mem_image_of_mem _ hx))
    (fun h => hh (h.symm ▸ Set.mem_image_of_mem _ hx))



/-- Interpret the ordered decoration of one band as the restriction to its
singleton interval. This keeps physical labels through the renaming. -/
def singletonComparison [Preorder Q'] (i : Fin n) (hl : G.Loopless) (d : (L.wiredGraph G).Decoration Q)
    (bandLabel : L.bandVertices G i → Q') (intervalLabel : (L.bandInterval G i i).vertices → Q')
    (labels : ∀ v, bandLabel v ≤ intervalLabel (L.intervalVertex G ⟨le_rfl, le_rfl⟩ v)) :
    OrderedImmersion (L.bandDecoration G i d bandLabel) (L.intervalDecoration G d intervalLabel) where
  toImmersion := (L.bandIntervalSingletonRenaming G i).immersion (L.bandGraph_loopless G i hl)
  labels := labels
  orders v := by
    simp only [Renaming.immersion_endEdge]
    exact L.order_at_interval_end G ⟨le_rfl, le_rfl⟩ (X := Set.univ) d bandLabel intervalLabel
      ⟨v, trivial⟩ (fun e _ => le_antisymm e.property.2 e.property.1)


/-- The two representations of an actual singleton band carry the same
decoration when viewed as restrictions of the physical layout. -/
theorem singletonDecoration (i : Fin n) (d : (L.wiredGraph G).Decoration Q) :
    (L.bandIntervalSingletonRenaming G i).decoration
      (L.bandDecoration G i d (fun v => d.label v.val)) = (L.bandInterval G i i).decoration d := by
  refine Part.compareDecoration (fun _ => ?_) ?_
  · rfl
  ·
    intro v
    exact L.order_at_interval_end G ⟨le_rfl, le_rfl⟩ (X := Set.univ) d
      (fun v => d.label v.val) (fun v => d.label v.val) ⟨v, trivial⟩
      (fun e _ => le_antisymm e.property.2 e.property.1)

namespace PaintedRun

variable [Fintype E] {L G} {k b : ℕ} {locate : Fin k ↪ Fin n}
    (run : PaintedRun (L := L) (G := G) (b := b) locate) {j l : Fin k} (gap : j < l)
variable {A B : Type*} [Fintype B] [Preorder Q] {m : ℕ} {S : Parts A m} {K : Multigraph A B} {a : Fin m}
    (source : S.SaturatedBand K a) (paint : source.Path → Option (Fin b))
variable (hK : K.Loopless) (hG : G.Loopless) (sd : (S.bandGraph K a).Decoration Q)
    (hd : (L.wiredGraph G).Decoration Q') (leftLabel : L.bandVertices G (locate j) → Q)
    (rightLabel : L.bandVertices G (locate l) → Q) (sourceRoot hostRoot : Q)
    (hostLabel : (L.bandInterval G (locate j) (locate l)).vertices → Q)
variable (α : CutTerminalComparison (sd.plantWithRoot source.shore sourceRoot)
    ((L.bandDecoration G (locate j) hd leftLabel).plantWithRoot (run.band j).shore hostRoot) none none
    (fun e => source.cutPaint paint e.val) (fun e => (run.band j).cutPaint (run.paint j) e.val))
variable (β : CutTerminalComparison (sd.plantWithRoot source.shoreᶜ sourceRoot)
    ((L.bandDecoration G (locate l) hd rightLabel).plantWithRoot (run.band l).shoreᶜ hostRoot) none none
    (fun e => source.cutPaint paint e.val) (fun e => (run.band l).cutPaint (run.paint l) e.val))

/-- Join actual half comparisons into an ordered comparison into the host
interval. Each retained label is interpreted in the host interval, and its
prescribed incidence order is inherited from its end band. -/
def joinOrdered
    (sourceOnce : ∀ c, ∃! a, paint a = some c)
    (capacity : ∀ i, j < i → i < l → Nat.card source.Path - b ≤ Nat.card (run.band i).Path - b)
    (keepLeft : ∀ v : (run.band j).shore, leftLabel v.val ≤
      hostLabel (L.intervalVertex G ⟨le_rfl, (run.locate_strictMono gap).le⟩ v.val))
    (keepRight : ∀ v : {x // x ∈ (run.band l).shoreᶜ}, rightLabel v.val ≤
      hostLabel (L.intervalVertex G ⟨(run.locate_strictMono gap).le, le_rfl⟩ v.val)) :
    OrderedImmersion sd (L.intervalDecoration G hd hostLabel) := by
  let join := run.intervalJoin gap source paint α β hG
  let mid := (run.intervalJoin_middle gap source paint α β hG sourceOnce capacity).some
  refine join.orderedImmersion mid (S.bandGraph_loopless K a hK) (fun _ => le_rfl) (fun _ => le_rfl)
    ?_ ?_ (fun _ => sd.planted_order_project _ _ _) (fun _ => sd.planted_order_project _ _ _) ?_ ?_
  · intro x
    rw [join.left.shoreEmbedding_spec, join.vertex_left x]
    let v := join.left.shoreEmbedding x
    show join.hostLeft.label (some v) ≤ hostLabel v.val
    obtain ⟨z, hz⟩ := v
    obtain ⟨u, hu, eq⟩ := hz
    subst z
    let names := L.left_intervalPlantRenaming G (run.locate_strictMono gap).le (run.band j).rightOutside
    have index : names.vertex.symm (some ⟨_, ⟨u, hu, rfl⟩⟩) = some ⟨u, hu⟩ := names.vertex.symm_apply_apply (some ⟨u, hu⟩)
    change ((L.bandDecoration G (locate j) hd leftLabel).plantWithRoot _ hostRoot).label
      (names.vertex.symm (some _)) ≤ _
    rw [index]
    exact keepLeft ⟨u, hu⟩
  · intro x
    rw [join.right.shoreEmbedding_spec, join.vertex_right x]
    let v := join.right.shoreEmbedding x
    show join.hostRight.label (some v) ≤ hostLabel v.val
    obtain ⟨z, hz⟩ := v
    obtain ⟨u, hu, eq⟩ := hz
    subst z
    have outside : Disjoint (L.leftBoundary G (locate l)) (run.band l).shoreᶜ :=
      Set.disjoint_left.mpr fun _ hl hr => hr ((run.band l).leftInside hl)
    let names := L.right_intervalPlantRenaming G (run.locate_strictMono gap).le outside
    have index : names.vertex.symm (some ⟨_, ⟨u, hu, rfl⟩⟩) = some ⟨u, hu⟩ := names.vertex.symm_apply_apply (some ⟨u, hu⟩)
    change ((L.bandDecoration G (locate l) hd rightLabel).plantWithRoot _ hostRoot).label
      (names.vertex.symm (some _)) ≤ _
    rw [index]
    exact keepRight ⟨u, hu⟩
  · intro x
    rw [join.left.shoreEmbedding_spec, join.vertex_left x]
    exact L.left_half_interval_order G (run.locate_strictMono gap).le (run.band j).rightOutside hd leftLabel _
      hostLabel (join.left.shoreEmbedding x)
  · intro x
    rw [join.right.shoreEmbedding_spec, join.vertex_right x]
    have outside : Disjoint (L.leftBoundary G (locate l)) (run.band l).shoreᶜ :=
      Set.disjoint_left.mpr fun _ hl hr => hr ((run.band l).leftInside hl)
    exact L.right_half_interval_order G (run.locate_strictMono gap).le outside hd rightLabel _
      hostLabel (join.right.shoreEmbedding x)

end PaintedRun

end Layout.Parts
end
end ImmersionAssembly.Multigraph
