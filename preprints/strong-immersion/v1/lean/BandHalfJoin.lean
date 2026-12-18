import BandAssembly
import TerminalShoreRoutes

namespace ImmersionAssembly.Multigraph

variable {V E W F Q T : Type*} [Preorder Q]
variable {G : Multigraph V E} {H : Multigraph W F}

namespace CutTerminalComparison

variable {S : Set V} {U : Set W}
  {a : (G.planted S).Decoration Q} {b : (H.planted U).Decoration Q}
  {ta : G.PlantEdge S → T} {tb : H.PlantEdge U → T}
  (c : CutTerminalComparison a b none none ta tb)

private theorem some_image (x : S) : ∃ y : U, c.comparison.vertex (some x) = some y := by
  cases h : c.comparison.vertex (some x) with
  | none => exact (Option.some_ne_none _ (c.comparison.vertex.injective (h.trans c.root.symm))).elim
  | some y => exact ⟨y, rfl⟩

/-- The images of the retained vertices lie in the retained host shore. -/
noncomputable def shoreEmbedding : S ↪ U where
  toFun x := (c.some_image x).choose
  inj' := by
    intro x y h
    exact Option.some.inj (c.comparison.vertex.injective
      ((c.some_image x).choose_spec.trans ((congrArg some h).trans (c.some_image y).choose_spec.symm)))

theorem shoreEmbedding_spec (x : S) : c.comparison.vertex (some x) = some (c.shoreEmbedding x) :=
  (c.some_image x).choose_spec

/-- Lift the route for an edge whose two ends lie in the source shore. -/
noncomputable def shoreRoute {φ : V ↪ W}
    (agrees : ∀ (x : S), φ x.val = (c.shoreEmbedding x).val)
    (reflects : ∀ x, φ x ∈ U → x ∈ S)
    (e : E) (ht : G.tail e ∈ S) (hh : G.head e ∈ S) :
    H.Route (Set.range φ) (φ (G.tail e)) (φ (G.head e)) := by
  let f : G.PlantEdge S := ⟨e, Or.inl ht⟩
  have t : (G.planted S).tail f = some ⟨G.tail e, ht⟩ := Route.plant_some.mpr rfl
  have h : (G.planted S).head f = some ⟨G.head e, hh⟩ := Route.plant_some.mpr rfl
  let r := (c.comparison.route f).copy
    ((congrArg c.comparison.vertex t).trans (c.shoreEmbedding_spec _))
    ((congrArg c.comparison.vertex h).trans (c.shoreEmbedding_spec _))
  have project : ∀ z ∈ Set.range φ, ∀ hz : z ∈ U, some ⟨z, hz⟩ ∈ Set.range c.comparison.vertex := by
    rintro _ ⟨x, rfl⟩ hz
    let sx : S := ⟨x, reflects _ hz⟩
    exact ⟨some sx, (c.shoreEmbedding_spec _).trans
      (congrArg some (Subtype.ext (agrees sx).symm))⟩
  exact (r.liftPlantedInternal ⟨none, c.root⟩ project).copy (agrees ⟨_, ht⟩).symm (agrees ⟨_, hh⟩).symm

theorem shoreRoute_edges {φ : V ↪ W}
    (agrees : ∀ (x : S), φ x.val = (c.shoreEmbedding x).val)
    (reflects : ∀ x, φ x ∈ U → x ∈ S)
    (e : E) (ht : G.tail e ∈ S) (hh : G.head e ∈ S) :
    (c.shoreRoute agrees reflects e ht hh).edges = Subtype.val '' (c.comparison.route ⟨e, Or.inl ht⟩).edges := by
  simp only [shoreRoute, Route.copy_edges, Route.liftPlantedInternal]

theorem shoreRoute_inside {φ : V ↪ W}
    (agrees : ∀ (x : S), φ x.val = (c.shoreEmbedding x).val)
    (reflects : ∀ x, φ x ∈ U → x ∈ S)
    (e : E) (ht : G.tail e ∈ S) (hh : G.head e ∈ S) :
    (c.shoreRoute agrees reflects e ht hh).edges ⊆ {f | H.tail f ∈ U ∧ H.head f ∈ U} := by
  rw [shoreRoute_edges]
  rintro _ ⟨f, hf, rfl⟩
  have source : ¬ (G.planted S).Incident (⟨e, Or.inl ht⟩ : G.PlantEdge S) none := by
    simp [Route.incident_none, ht, hh]
  have target : ¬ (H.planted U).Incident f none := by
    intro hi
    exact source (c.comparison.incident_of_contact hf (c.root.symm ▸ hi))
  simpa only [Route.incident_none, not_or, not_not, Set.mem_setOf_eq] using target

private theorem shoreEndEdge_incident (x : S) (e : G.PlantEdge S)
    (he : (G.planted S).Incident e (some x)) :
    H.Incident (c.comparison.endEdge e (some x)).val (c.shoreEmbedding x).val := by
  have h := (c.comparison.toImmersion.endEdge_spec he).2
  rw [c.shoreEmbedding_spec] at h
  exact Route.incident_some.mp h

end CutTerminalComparison

/-- A physical edge that has exactly one endpoint on each side of a cut. -/
abbrev BandCutEdge (G : Multigraph V E) (S : Set V) :=
  {e : E // ¬ (G.tail e ∈ S ↔ G.head e ∈ S)}

namespace BandCutEdge

variable {S : Set V} (e : G.BandCutEdge S)

/-- Orient the physical edge from the left shore to the right shore. -/
noncomputable def left : S := by
  classical
  exact if h : G.tail e.val ∈ S then ⟨G.tail e.val, h⟩ else
    ⟨G.head e.val, by by_contra hn; exact e.property (iff_of_false h hn)⟩

noncomputable def right : (Sᶜ : Set V) := by
  classical
  exact if h : G.head e.val ∉ S then ⟨G.head e.val, h⟩ else
    ⟨G.tail e.val, fun ht => e.property (iff_of_true ht (not_not.mp h))⟩

theorem oriented :
    (e.left.val = G.tail e.val ∧ e.right.val = G.head e.val) ∨
    (e.left.val = G.head e.val ∧ e.right.val = G.tail e.val) := by
  classical
  by_cases ht : G.tail e.val ∈ S
  · have hh : G.head e.val ∉ S := fun h => e.property (iff_of_true ht h)
    exact Or.inl ⟨by simp [left, ht], by simp [right, hh]⟩
  · have hh : G.head e.val ∈ S := by by_contra h; exact e.property (iff_of_false ht h)
    exact Or.inr ⟨by simp [left, ht], by simp [right, hh]⟩

def leftEdge : G.PlantEdge S :=
  ⟨e.val, e.oriented.elim (fun h => Or.inl (h.1 ▸ e.left.property))
    (fun h => Or.inr (h.1 ▸ e.left.property))⟩

def rightEdge : G.PlantEdge (Sᶜ : Set V) :=
  ⟨e.val, e.oriented.elim (fun h => Or.inr (h.2 ▸ e.right.property))
    (fun h => Or.inl (h.2 ▸ e.right.property))⟩

theorem left_incident : (G.planted S).Incident e.leftEdge (some e.left) :=
  Route.incident_some.mpr (e.oriented.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.1.symm))

theorem right_incident : (G.planted Sᶜ).Incident e.rightEdge (some e.right) :=
  Route.incident_some.mpr (e.oriented.elim (fun h => Or.inr h.2.symm) (fun h => Or.inl h.2.symm))

theorem left_root : (G.planted S).Incident e.leftEdge none :=
  Route.incident_none.mpr (e.oriented.elim (fun h => Or.inr (h.2 ▸ e.right.property))
    (fun h => Or.inl (h.2 ▸ e.right.property)))

theorem right_root : (G.planted Sᶜ).Incident e.rightEdge none :=
  Route.incident_none.mpr (e.oriented.elim (fun h => Or.inl (h.1 ▸ not_not_intro e.left.property))
    (fun h => Or.inr (h.1 ▸ not_not_intro e.left.property)))

end BandCutEdge

/-- The two tagged comparisons for a source band and the outer shores of
its host interval. The two retained host shores are disjoint. -/
structure BandHalfJoin (G : Multigraph V E) (H : Multigraph W F)
    (S : Set V) (U R : Set W) (Q : Type*) [Preorder Q] (T : Type*) where
  sourceLeft : (G.planted S).Decoration Q
  sourceRight : (G.planted Sᶜ).Decoration Q
  hostLeft : (H.planted U).Decoration Q
  hostRight : (H.planted R).Decoration Q
  sourceLeftTag : G.PlantEdge S → T
  sourceRightTag : G.PlantEdge Sᶜ → T
  hostLeftTag : H.PlantEdge U → T
  hostRightTag : H.PlantEdge R → T
  left : CutTerminalComparison sourceLeft hostLeft none none sourceLeftTag hostLeftTag
  right : CutTerminalComparison sourceRight hostRight none none sourceRightTag hostRightTag
  separate : Disjoint U R

namespace BandHalfJoin

variable {S : Set V} {U R : Set W} (c : BandHalfJoin G H S U R Q T)

/-- Assemble the vertex map using the two retained shores. -/
noncomputable def vertex : V ↪ W := by
  classical
  refine ⟨fun x => if h : x ∈ S then (c.left.shoreEmbedding ⟨x, h⟩).val else
    (c.right.shoreEmbedding ⟨x, h⟩).val, ?_⟩
  intro x y he
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · simp only [dif_pos hx, dif_pos hy] at he
    exact congrArg Subtype.val (c.left.shoreEmbedding.injective (Subtype.ext he))
  · simp only [dif_pos hx, dif_neg hy] at he
    exact (Set.disjoint_left.mp c.separate (c.left.shoreEmbedding ⟨x, hx⟩).property
      (he.symm ▸ (c.right.shoreEmbedding ⟨y, hy⟩).property)).elim
  · simp only [dif_neg hx, dif_pos hy] at he
    exact (Set.disjoint_left.mp c.separate (c.left.shoreEmbedding ⟨y, hy⟩).property
      (he ▸ (c.right.shoreEmbedding ⟨x, hx⟩).property)).elim
  · simp only [dif_neg hx, dif_neg hy] at he
    exact congrArg Subtype.val (c.right.shoreEmbedding.injective (Subtype.ext he))

theorem vertex_left (x : S) : c.vertex x.val = (c.left.shoreEmbedding x).val := by
  classical
  exact dif_pos x.property

theorem vertex_right (x : (Sᶜ : Set V)) : c.vertex x.val = (c.right.shoreEmbedding x).val := by
  classical
  exact dif_neg x.property

theorem maps_left {x : V} (hx : x ∈ S) : c.vertex x ∈ U := by
  rw [c.vertex_left ⟨x, hx⟩]
  exact (c.left.shoreEmbedding ⟨x, hx⟩).property

theorem maps_right {x : V} (hx : x ∉ S) : c.vertex x ∈ R := by
  rw [c.vertex_right ⟨x, hx⟩]
  exact (c.right.shoreEmbedding ⟨x, hx⟩).property

theorem reflects_left (x : V) (hx : c.vertex x ∈ U) : x ∈ S := by
  by_contra hn
  exact Set.disjoint_left.mp c.separate hx (c.maps_right hn)

theorem reflects_right (x : V) (hx : c.vertex x ∈ R) : x ∈ Sᶜ := by
  exact fun hn => Set.disjoint_left.mp c.separate (c.maps_left hn) hx

/-- The physical entry edge prescribed by the left half comparison. -/
noncomputable def leftCut (e : G.BandCutEdge S) : F :=
  (c.left.comparison.endEdge e.leftEdge none).val

/-- The physical exit edge prescribed by the right half comparison. -/
noncomputable def rightCut (e : G.BandCutEdge S) : F :=
  (c.right.comparison.endEdge e.rightEdge none).val

theorem leftCut_injective : Function.Injective c.leftCut := by
  intro e f he
  exact Subtype.ext (congrArg (fun x : G.PlantEdge S => x.val) (c.left.half_cut_injective e.left_root f.left_root he))

theorem rightCut_injective : Function.Injective c.rightCut := by
  intro e f he
  exact Subtype.ext (congrArg (fun x : G.PlantEdge Sᶜ => x.val) (c.right.half_cut_injective e.right_root f.right_root he))

private theorem leftCut_spec (e : G.BandCutEdge S) :
    ∃ near far, near ∈ U ∧ far ∉ U ∧ H.Joins (c.leftCut e) near far :=
  c.left.terminal_joins e.left_root

private theorem rightCut_spec (e : G.BandCutEdge S) :
    ∃ near far, near ∈ R ∧ far ∉ R ∧ H.Joins (c.rightCut e) near far :=
  c.right.terminal_joins e.right_root

noncomputable def leftNear (e : G.BandCutEdge S) : W := (c.leftCut_spec e).choose
noncomputable def rightNear (e : G.BandCutEdge S) : W := (c.rightCut_spec e).choose
noncomputable def leftFar (e : G.BandCutEdge S) : W := (c.leftCut_spec e).choose_spec.choose
noncomputable def rightFar (e : G.BandCutEdge S) : W := (c.rightCut_spec e).choose_spec.choose

theorem leftNear_inside (e : G.BandCutEdge S) : c.leftNear e ∈ U := (c.leftCut_spec e).choose_spec.choose_spec.1
theorem rightNear_inside (e : G.BandCutEdge S) : c.rightNear e ∈ R := (c.rightCut_spec e).choose_spec.choose_spec.1
theorem leftFar_outside (e : G.BandCutEdge S) : c.leftFar e ∉ U := (c.leftCut_spec e).choose_spec.choose_spec.2.1
theorem rightFar_outside (e : G.BandCutEdge S) : c.rightFar e ∉ R := (c.rightCut_spec e).choose_spec.choose_spec.2.1

theorem leftCut_joins (e : G.BandCutEdge S) : H.Joins (c.leftCut e) (c.leftNear e) (c.leftFar e) :=
  (c.leftCut_spec e).choose_spec.choose_spec.2.2

theorem rightCut_joins (e : G.BandCutEdge S) : H.Joins (c.rightCut e) (c.rightNear e) (c.rightFar e) :=
  (c.rightCut_spec e).choose_spec.choose_spec.2.2

theorem leftCut_tag (e : G.BandCutEdge S) :
    c.hostLeftTag (c.left.comparison.endEdge e.leftEdge none) = c.sourceLeftTag e.leftEdge :=
  c.left.terminal _ e.left_root

theorem rightCut_tag (e : G.BandCutEdge S) :
    c.hostRightTag (c.right.comparison.endEdge e.rightEdge none) = c.sourceRightTag e.rightEdge :=
  c.right.terminal _ e.right_root

/-- The middle portions use edges whose endpoints are outside both outer
shores. Each portion joins the physical ends specified by the comparisons. -/
structure Middle where
  edges : G.BandCutEdge S → Set F
  reaches : ∀ e, H.Reaches (edges e) (c.leftFar e) (c.rightFar e)
  left_outside : ∀ e, c.leftFar e ∉ R
  right_outside : ∀ e, c.rightFar e ∉ U
  inside : ∀ e ⦃f⦄, f ∈ edges e → H.tail f ∉ U ∪ R ∧ H.head f ∉ U ∪ R
  disjoint : Pairwise (fun e f => Disjoint (edges e) (edges f))

variable (m : c.Middle)

private theorem image_union {x : W} (hx : x ∈ Set.range c.vertex) : x ∈ U ∪ R := by
  obtain ⟨v, rfl⟩ := hx
  by_cases h : v ∈ S
  · exact Or.inl (c.maps_left h)
  · exact Or.inr (c.maps_right h)

private theorem left_branch (x : U) (hx : x.val ∈ Set.range c.vertex) :
    some x ∈ Set.range c.left.comparison.vertex := by
  obtain ⟨v, eq⟩ := hx
  let u : S := ⟨v, c.reflects_left v (eq.symm ▸ x.property)⟩
  exact ⟨some u, (c.left.shoreEmbedding_spec u).trans
    (congrArg some (Subtype.ext ((c.vertex_left u).symm.trans eq)))⟩

private theorem right_branch (x : R) (hx : x.val ∈ Set.range c.vertex) :
    some x ∈ Set.range c.right.comparison.vertex := by
  obtain ⟨v, eq⟩ := hx
  let u : (Sᶜ : Set V) := ⟨v, c.reflects_right v (eq.symm ▸ x.property)⟩
  exact ⟨some u, (c.right.shoreEmbedding_spec u).trans
    (congrArg some (Subtype.ext ((c.vertex_right u).symm.trans eq)))⟩

private noncomputable def leftRoute (e : G.BandCutEdge S) :
    H.Route (Set.range c.vertex) (c.vertex e.left.val) (c.leftFar e) :=
  (c.left.liftCutRoute e.left_root e.left_incident (c.left.shoreEmbedding_spec _)
    (c.leftNear_inside e) (c.leftFar_outside e) (c.leftCut_joins e)
    (fun hx => (c.image_union hx).elim (c.leftFar_outside e) (m.left_outside e)) c.left_branch).copy
    (c.vertex_left e.left).symm rfl

private noncomputable def rightRoute (e : G.BandCutEdge S) :
    H.Route (Set.range c.vertex) (c.vertex e.right.val) (c.rightFar e) :=
  (c.right.liftCutRoute e.right_root e.right_incident (c.right.shoreEmbedding_spec _)
    (c.rightNear_inside e) (c.rightFar_outside e) (c.rightCut_joins e)
    (fun hx => (c.image_union hx).elim (m.right_outside e) (c.rightFar_outside e)) c.right_branch).copy
    (c.vertex_right e.right).symm rfl

private theorem leftRoute_edges (e : G.BandCutEdge S) :
    (c.leftRoute m e).edges = Subtype.val '' (c.left.comparison.route e.leftEdge).edges := by
  rw [leftRoute, Route.copy_edges]
  rfl

private theorem rightRoute_edges (e : G.BandCutEdge S) :
    (c.rightRoute m e).edges = Subtype.val '' (c.right.comparison.route e.rightEdge).edges := by
  rw [rightRoute, Route.copy_edges]
  rfl

private noncomputable def crossingRoute (e : G.BandCutEdge S) :
    H.Route (Set.range c.vertex) (c.vertex e.left.val) (c.vertex e.right.val) := by
  let l := c.leftRoute m e
  let r := c.rightRoute m e
  have la : c.leftFar e ∉ Set.range c.vertex :=
    fun hx => (c.image_union hx).elim (c.leftFar_outside e) (m.left_outside e)
  have ra : c.rightFar e ∉ Set.range c.vertex :=
    fun hx => (c.image_union hx).elim (m.right_outside e) (c.rightFar_outside e)
  refine ⟨c.vertex.injective.ne (fun h => e.right.property (h ▸ e.left.property)),
    l.edges ∪ m.edges e ∪ r.edges, l.first, r.first,
    Or.inl (Or.inl l.first_mem), Or.inr r.first_mem, l.first_inc, r.first_inc, ?_, ?_⟩
  · exact (l.reaches.mono (fun _ h => Or.inl (Or.inl h))).trans
      ((m.reaches e |>.mono (fun _ h => Or.inl (Or.inr h))).trans
        (r.reaches.symm.mono (fun _ h => Or.inr h)))
  · rintro f x ((hl | hm) | hr) hx hi
    · exact Or.inl ((l.contacts hl hx hi).resolve_right (fun he => la (he.1 ▸ hx)))
    · have h := m.inside e hm
      exact (hi.elim (fun eq => h.1 (eq.symm ▸ c.image_union hx))
        (fun eq => h.2 (eq.symm ▸ c.image_union hx))).elim
    · exact Or.inr ((r.contacts hr hx hi).resolve_right (fun he => ra (he.1 ▸ hx)))

/-- Orient the concatenated half paths and middle path as the source edge. -/
noncomputable def cutRoute (e : G.BandCutEdge S) :
    H.Route (Set.range c.vertex) (c.vertex (G.tail e.val)) (c.vertex (G.head e.val)) := by
  classical
  let p := c.crossingRoute m e
  by_cases h : e.left.val = G.tail e.val
  · have hh : e.right.val = G.head e.val := by
      refine e.oriented.elim And.right (fun ht => ?_)
      exact (e.right.property (ht.2.symm ▸ (h ▸ e.left.property))).elim
    exact p.copy (congrArg c.vertex h) (congrArg c.vertex hh)
  · have hh := e.oriented.resolve_left (fun ht => h ht.1)
    exact p.reverse.copy (congrArg c.vertex hh.2) (congrArg c.vertex hh.1)

theorem cutRoute_edges (e : G.BandCutEdge S) :
    (c.cutRoute m e).edges = (c.leftRoute m e).edges ∪ m.edges e ∪ (c.rightRoute m e).edges := by
  classical
  by_cases h : e.left.val = G.tail e.val
  · simp only [cutRoute, dif_pos h, Route.copy_edges, crossingRoute]
  · simp only [cutRoute, dif_neg h, Route.copy_edges, Route.reverse, crossingRoute]

private theorem halfSupport {P R' : Set W} {f : F} {near far : W}
    (separate : Disjoint P R') (physical : H.Joins f near far)
    (nearIn : near ∈ P) (farOut : far ∉ R') :
    (H.tail f ∈ P ∨ H.head f ∈ P) ∧ H.tail f ∉ R' ∧ H.head f ∉ R' := by
  have nearOut : near ∉ R' := Set.disjoint_left.mp separate nearIn
  rcases physical with ⟨t, h⟩ | ⟨t, h⟩
  · exact ⟨Or.inl (t.symm ▸ nearIn), t.symm ▸ nearOut, h.symm ▸ farOut⟩
  · exact ⟨Or.inr (h.symm ▸ nearIn), t.symm ▸ farOut, h.symm ▸ nearOut⟩

private theorem left_support (e : G.BandCutEdge S) {f : F} (used : f ∈ (c.leftRoute m e).edges) :
    (H.tail f ∈ U ∨ H.head f ∈ U) ∧ H.tail f ∉ R ∧ H.head f ∉ R := by
  rw [c.leftRoute_edges m] at used
  obtain ⟨g, hg, rfl⟩ := used
  rcases c.left.cut_route_support hg with hi | cut
  · exact ⟨Or.inl hi.1, Set.disjoint_left.mp c.separate hi.1, Set.disjoint_left.mp c.separate hi.2⟩
  · rw [cut]
    exact halfSupport c.separate (c.leftCut_joins e) (c.leftNear_inside e) (m.left_outside e)

private theorem right_support (e : G.BandCutEdge S) {f : F} (used : f ∈ (c.rightRoute m e).edges) :
    (H.tail f ∈ R ∨ H.head f ∈ R) ∧ H.tail f ∉ U ∧ H.head f ∉ U := by
  rw [c.rightRoute_edges m] at used
  obtain ⟨g, hg, rfl⟩ := used
  rcases c.right.cut_route_support hg with hi | cut
  · exact ⟨Or.inl hi.1, Set.disjoint_left.mp c.separate.symm hi.1, Set.disjoint_left.mp c.separate.symm hi.2⟩
  · rw [cut]
    exact halfSupport c.separate.symm (c.rightCut_joins e) (c.rightNear_inside e) (m.right_outside e)

private theorem edge_avoids {f : F} {P : Set W} (has : H.tail f ∈ P ∨ H.head f ∈ P)
    (away : H.tail f ∉ P ∧ H.head f ∉ P) : False := has.elim away.1 away.2

private theorem cutRoute_disjoint {e f : G.BandCutEdge S} (distinct : e ≠ f) :
    Disjoint (c.cutRoute m e).edges (c.cutRoute m f).edges := by
  rw [c.cutRoute_edges m e, c.cutRoute_edges m f]
  simp only [Set.disjoint_union_left, Set.disjoint_union_right]
  have midL (e : G.BandCutEdge S) {g : F} (hg : g ∈ m.edges e) : H.tail g ∉ U ∧ H.head g ∉ U :=
    ⟨fun h => (m.inside e hg).1 (Or.inl h), fun h => (m.inside e hg).2 (Or.inl h)⟩
  have midR (e : G.BandCutEdge S) {g : F} (hg : g ∈ m.edges e) : H.tail g ∉ R ∧ H.head g ∉ R :=
    ⟨fun h => (m.inside e hg).1 (Or.inr h), fun h => (m.inside e hg).2 (Or.inr h)⟩
  and_intros
  · rw [c.leftRoute_edges m, c.leftRoute_edges m]
    exact Set.disjoint_image_of_injective Subtype.val_injective
      (c.left.comparison.disjoint (fun h => distinct (Subtype.ext (congrArg (fun z : G.PlantEdge S => z.val) h))))
  · exact Set.disjoint_left.mpr fun _ q l => edge_avoids (c.left_support m f l).1 (midL e q)
  · exact Set.disjoint_left.mpr fun _ r l => edge_avoids (c.right_support m e r).1 (c.left_support m f l).2
  · exact Set.disjoint_left.mpr fun _ l q => edge_avoids (c.left_support m e l).1 (midL f q)
  · exact m.disjoint distinct
  · exact Set.disjoint_left.mpr fun _ r q => edge_avoids (c.right_support m e r).1 (midR f q)
  · exact Set.disjoint_left.mpr fun _ l r => edge_avoids (c.right_support m f r).1 (c.left_support m e l).2
  · exact Set.disjoint_left.mpr fun _ q r => edge_avoids (c.right_support m f r).1 (midR e q)
  · rw [c.rightRoute_edges m, c.rightRoute_edges m]
    exact Set.disjoint_image_of_injective Subtype.val_injective
      (c.right.comparison.disjoint (fun h => distinct (Subtype.ext (congrArg (fun z : G.PlantEdge Sᶜ => z.val) h))))

private noncomputable def keptRoute (e : E) (he : G.tail e ∈ S ↔ G.head e ∈ S) :
    H.Route (Set.range c.vertex) (c.vertex (G.tail e)) (c.vertex (G.head e)) := by
  classical
  by_cases ht : G.tail e ∈ S
  · exact c.left.shoreRoute c.vertex_left c.reflects_left e ht (he.mp ht)
  · exact c.right.shoreRoute c.vertex_right c.reflects_right e ht (fun hh => ht (he.mpr hh))

private theorem keptRoute_left (e : E) (he : G.tail e ∈ S ↔ G.head e ∈ S) (ht : G.tail e ∈ S) :
    c.keptRoute e he = c.left.shoreRoute c.vertex_left c.reflects_left e ht (he.mp ht) := by
  classical
  simp only [keptRoute, dif_pos ht]

private theorem keptRoute_right (e : E) (he : G.tail e ∈ S ↔ G.head e ∈ S) (ht : G.tail e ∉ S) :
    c.keptRoute e he = c.right.shoreRoute c.vertex_right c.reflects_right e ht (fun hh => ht (he.mpr hh)) := by
  classical
  simp only [keptRoute, dif_neg ht]

private theorem shore_edges_disjoint {P : Set W} {p q : Set (H.PlantEdge P)} (h : Disjoint p q) :
    Disjoint (Subtype.val '' p) (Subtype.val '' q) :=
  Set.disjoint_image_of_injective Subtype.val_injective h

private theorem keptRoute_disjoint (e f : E) (he : G.tail e ∈ S ↔ G.head e ∈ S)
    (hf : G.tail f ∈ S ↔ G.head f ∈ S) (distinct : e ≠ f) :
    Disjoint (c.keptRoute e he).edges (c.keptRoute f hf).edges := by
  have separate {p q : Set F} (left : p ⊆ {g | H.tail g ∈ U ∧ H.head g ∈ U})
      (right : q ⊆ {g | H.tail g ∈ R ∧ H.head g ∈ R}) : Disjoint p q := by
    rw [Set.disjoint_left]
    exact fun _ hp hq => Set.disjoint_left.mp c.separate (left hp).1 (right hq).1
  by_cases et : G.tail e ∈ S <;> by_cases ft : G.tail f ∈ S
  · rw [c.keptRoute_left e he et, c.keptRoute_left f hf ft, c.left.shoreRoute_edges, c.left.shoreRoute_edges]
    exact shore_edges_disjoint (c.left.comparison.disjoint (fun h => distinct (congrArg Subtype.val h)))
  · rw [c.keptRoute_left e he et, c.keptRoute_right f hf ft]
    exact separate (c.left.shoreRoute_inside ..) (c.right.shoreRoute_inside ..)
  · rw [c.keptRoute_right e he et, c.keptRoute_left f hf ft]
    exact (separate (c.left.shoreRoute_inside ..) (c.right.shoreRoute_inside ..)).symm
  · rw [c.keptRoute_right e he et, c.keptRoute_right f hf ft, c.right.shoreRoute_edges, c.right.shoreRoute_edges]
    exact shore_edges_disjoint (c.right.comparison.disjoint (fun h => distinct (congrArg Subtype.val h)))

/-- Joining the actual planted comparisons yields a strong immersion of the
source band into its host interval. -/
noncomputable def immersion : G.Immersion H := by
  classical
  refine ⟨c.vertex, fun e => if he : ¬ (G.tail e ∈ S ↔ G.head e ∈ S) then c.cutRoute m ⟨e, he⟩
    else c.keptRoute e (not_not.mp he), ?_⟩
  have separate (e : G.BandCutEdge S) (f : E) (hf : G.tail f ∈ S ↔ G.head f ∈ S) :
      Disjoint (c.cutRoute m e).edges (c.keptRoute f hf).edges := by
    rw [c.cutRoute_edges m]
    simp only [Set.disjoint_union_left]
    by_cases ft : G.tail f ∈ S
    · rw [c.keptRoute_left _ _ ft]
      have inside := c.left.shoreRoute_inside c.vertex_left c.reflects_left f ft (hf.mp ft)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [c.leftRoute_edges m, c.left.shoreRoute_edges]
        exact shore_edges_disjoint (c.left.comparison.disjoint (fun h =>
          have eq : e.val = f := congrArg (fun z : G.PlantEdge S => z.val) h
          e.property (eq.symm ▸ hf)))
      · exact Set.disjoint_left.mpr fun _ h h' => (m.inside e h).1 (Or.inl (inside h').1)
      · exact Set.disjoint_left.mpr fun _ h h' => (c.right_support m e h).2.1 (inside h').1
    · rw [c.keptRoute_right _ _ ft]
      have inside := c.right.shoreRoute_inside c.vertex_right c.reflects_right f ft (fun hh => ft (hf.mpr hh))
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact Set.disjoint_left.mpr fun _ h h' => (c.left_support m e h).2.1 (inside h').1
      · exact Set.disjoint_left.mpr fun _ h h' => (m.inside e h).1 (Or.inr (inside h').1)
      · rw [c.rightRoute_edges m, c.right.shoreRoute_edges]
        exact shore_edges_disjoint (c.right.comparison.disjoint (fun h =>
          have eq : e.val = f := congrArg (fun z : G.PlantEdge Sᶜ => z.val) h
          e.property (eq.symm ▸ hf)))
  intro e f hef
  by_cases he : ¬ (G.tail e ∈ S ↔ G.head e ∈ S) <;> by_cases hf : ¬ (G.tail f ∈ S ↔ G.head f ∈ S)
  · rw [dif_pos he, dif_pos hf]
    exact c.cutRoute_disjoint m (fun h => hef (congrArg Subtype.val h))
  · rw [dif_pos he, dif_neg hf]
    exact separate _ _ _
  · rw [dif_neg he, dif_pos hf]
    exact (separate _ _ _).symm
  · rw [dif_neg he, dif_neg hf]
    exact c.keptRoute_disjoint e f _ _ hef

/-- The order on the left shore sees exactly the physical endpoint edges
prescribed by the left planted comparison. -/
theorem endEdge_left (hG : G.Loopless) (x : S) (e : G.PlantEdge S)
    (hx : (G.planted S).Incident e (some x)) :
    (c.immersion m).endEdge e.val x.val = (c.left.comparison.endEdge e (some x)).val := by
  symm
  apply (c.immersion m).contact_eq_endEdge hG
  · classical
    unfold immersion
    dsimp only
    by_cases hc : ¬ (G.tail e.val ∈ S ↔ G.head e.val ∈ S)
    · rw [dif_pos hc, c.cutRoute_edges m]
      let d : G.BandCutEdge S := ⟨e.val, hc⟩
      have hp : d.leftEdge = e := Subtype.ext rfl
      apply Or.inl ∘ Or.inl
      rw [c.leftRoute_edges m, hp]
      exact Set.mem_image_of_mem _ (c.left.comparison.toImmersion.endEdge_spec hx).1
    · rw [dif_neg hc]
      have hs := not_not.mp hc
      have ht : G.tail e.val ∈ S := e.property.elim id hs.mpr
      rw [c.keptRoute_left _ _ ht, c.left.shoreRoute_edges]
      have hp : (⟨e.val, Or.inl ht⟩ : G.PlantEdge S) = e := Subtype.ext rfl
      rw [hp]
      exact Set.mem_image_of_mem _ (c.left.comparison.toImmersion.endEdge_spec hx).1
  · change H.Incident _ (c.vertex x.val)
    rw [c.vertex_left x]
    exact c.left.shoreEndEdge_incident x e hx

/-- The order on the right shore sees exactly the physical endpoint edges
prescribed by the right planted comparison. -/
theorem endEdge_right (hG : G.Loopless) (x : (Sᶜ : Set V)) (e : G.PlantEdge Sᶜ)
    (hx : (G.planted Sᶜ).Incident e (some x)) :
    (c.immersion m).endEdge e.val x.val = (c.right.comparison.endEdge e (some x)).val := by
  symm
  apply (c.immersion m).contact_eq_endEdge hG
  · classical
    unfold immersion
    dsimp only
    by_cases hc : ¬ (G.tail e.val ∈ S ↔ G.head e.val ∈ S)
    · rw [dif_pos hc, c.cutRoute_edges m]
      let d : G.BandCutEdge S := ⟨e.val, hc⟩
      have hp : d.rightEdge = e := Subtype.ext rfl
      apply Or.inr
      rw [c.rightRoute_edges m, hp]
      exact Set.mem_image_of_mem _ (c.right.comparison.toImmersion.endEdge_spec hx).1
    · rw [dif_neg hc]
      have hs := not_not.mp hc
      have ht : G.tail e.val ∉ S := e.property.elim id (fun hn h => hn (hs.mp h))
      rw [c.keptRoute_right _ _ ht, c.right.shoreRoute_edges]
      have hp : (⟨e.val, Or.inl ht⟩ : G.PlantEdge Sᶜ) = e := Subtype.ext rfl
      rw [hp]
      exact Set.mem_image_of_mem _ (c.right.comparison.toImmersion.endEdge_spec hx).1
  · change H.Incident _ (c.vertex x.val)
    rw [c.vertex_right x]
    exact c.right.shoreEndEdge_incident x e hx

private theorem order_of_half {P : Set V} {A : Set W} {p : G.Decoration Q} {q : H.Decoration Q}
    {pHalf : (G.planted P).Decoration Q} {qHalf : (H.planted A).Decoration Q}
    (f : OrderedImmersion pHalf qHalf) (x : P) (j : G.Immersion H)
    (source : (pHalf.order (some x)).map (List.map Subtype.val) = p.order x.val)
    (host : (qHalf.order (f.vertex (some x))).map (List.map Subtype.val) = q.order (j.vertex x.val))
    (ends : ∀ e : G.PlantEdge P, (G.planted P).Incident e (some x) →
      j.endEdge e.val x.val = (f.endEdge e (some x)).val) :
    (p.order x.val).map (List.map (fun e => j.endEdge e x.val)) = q.order (j.vertex x.val) := by
  rw [← source, ← host, ← f.orders]
  cases h : pHalf.order (some x) with
  | none => rfl
  | some edges =>
    apply congrArg some
    calc
      _ = edges.map (fun e : G.PlantEdge P => j.endEdge e.val x.val) := List.map_map
      _ = edges.map (fun e : G.PlantEdge P => (f.endEdge e (some x)).val) :=
        List.map_congr_left (fun e he => ends e ((pHalf.valid _ _ h).2 e |>.mp he))
      _ = _ := List.map_map.symm

/-- Join the two tagged ordered comparisons and the middle paths. At each
retained vertex the planted decoration gives the original incidence order
with the edge identities recorded by their copies in the planted graph. -/
noncomputable def orderedImmersion (hG : G.Loopless) {a : G.Decoration Q} {b : H.Decoration Q}
    (sourceLeftLabel : ∀ x : S, a.label x.val ≤ c.sourceLeft.label (some x))
    (sourceRightLabel : ∀ x : (Sᶜ : Set V), a.label x.val ≤ c.sourceRight.label (some x))
    (hostLeftLabel : ∀ x : S, c.hostLeft.label (c.left.comparison.vertex (some x)) ≤ b.label (c.vertex x.val))
    (hostRightLabel : ∀ x : (Sᶜ : Set V), c.hostRight.label (c.right.comparison.vertex (some x)) ≤
      b.label (c.vertex x.val))
    (sourceLeftOrder : ∀ x : S, (c.sourceLeft.order (some x)).map (List.map Subtype.val) = a.order x.val)
    (sourceRightOrder : ∀ x : (Sᶜ : Set V),
      (c.sourceRight.order (some x)).map (List.map Subtype.val) = a.order x.val)
    (hostLeftOrder : ∀ x : S, (c.hostLeft.order (c.left.comparison.vertex (some x))).map (List.map Subtype.val) =
      b.order (c.vertex x.val))
    (hostRightOrder : ∀ x : (Sᶜ : Set V),
      (c.hostRight.order (c.right.comparison.vertex (some x))).map (List.map Subtype.val) =
        b.order (c.vertex x.val)) : OrderedImmersion a b where
  toImmersion := c.immersion m
  labels := by
    intro v
    by_cases h : v ∈ S
    · exact (sourceLeftLabel ⟨v, h⟩).trans ((c.left.comparison.labels _).trans (hostLeftLabel ⟨v, h⟩))
    · exact (sourceRightLabel ⟨v, h⟩).trans ((c.right.comparison.labels _).trans (hostRightLabel ⟨v, h⟩))
  orders := by
    intro v
    by_cases h : v ∈ S
    · exact order_of_half c.left.comparison ⟨v, h⟩ (c.immersion m) (sourceLeftOrder ⟨v, h⟩)
        (hostLeftOrder ⟨v, h⟩) (c.endEdge_left m hG ⟨v, h⟩)
    · exact order_of_half c.right.comparison ⟨v, h⟩ (c.immersion m) (sourceRightOrder ⟨v, h⟩)
        (hostRightOrder ⟨v, h⟩) (c.endEdge_right m hG ⟨v, h⟩)

end BandHalfJoin

end ImmersionAssembly.Multigraph
