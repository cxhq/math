import ConsolidationExpansion

namespace ImmersionAssembly.Multigraph

variable {V E W F A B : Type*} {G : Multigraph V E} {H : Multigraph W F}
  {π : V → A} {ρ : W → B} {τ : (G.torso π).Immersion (H.torso ρ)} {vertex : V ↪ W}

/-- The copy of a torso edge in the planted graph of one of its endpoints. -/
def torsoCutEdge (e : G.TorsoEdge π) {a : A} (h : (G.torso π).Incident e a) :
    G.PlantEdge {v | π v = a} := ⟨e.val, h⟩

/-- A matched fiber has a planted comparison compatible with the embeddings
of vertices and the cut edges prescribed by the torso comparison. -/
structure RootedFiberComparison (τ : (G.torso π).Immersion (H.torso ρ)) (vertex : V ↪ W) (a : A) where
  comparison : (G.planted {v | π v = a}).Immersion (H.planted {w | ρ w = τ.vertex a})
  root : comparison.vertex none = none
  vertex_agrees : ∀ (v : {v | π v = a}), ∃ hv : ρ (vertex v.val) = τ.vertex a,
    comparison.vertex (some v) = some ⟨vertex v.val, hv⟩
  cut_agrees : ∀ (e : G.TorsoEdge π) (he : (G.torso π).Incident e a),
    (comparison.endEdge (torsoCutEdge e he) none).val = (τ.endEdge e a).val

namespace RootedFiberComparison

variable {a : A} (M : RootedFiberComparison τ vertex a)
  (project : ∀ v, ρ (vertex v) = τ.vertex (π v))

private theorem keep_vertex {v : V} (hv : π v = a) :
    M.comparison.vertex (some ⟨v, hv⟩) = some ⟨vertex v, (project v).trans (congrArg τ.vertex hv)⟩ :=
  (M.vertex_agrees ⟨v, hv⟩).choose_spec

include project in
private theorem project_branch {z : W} (hz : z ∈ Set.range vertex)
    (hzS : z ∈ {w | ρ w = τ.vertex a}) : some ⟨z, hzS⟩ ∈ Set.range M.comparison.vertex := by
  obtain ⟨v, rfl⟩ := hz
  have hv : π v = a := τ.vertex.injective ((project v).symm.trans hzS)
  exact ⟨some ⟨v, hv⟩, M.keep_vertex project hv⟩

private theorem planted_tail_of_mem (e : G.PlantEdge {v | π v = a}) (h : π (G.tail e.val) = a) :
    (G.planted {v | π v = a}).tail e = some ⟨G.tail e.val, h⟩ := Route.plant_some.mpr rfl

private theorem planted_head_of_mem (e : G.PlantEdge {v | π v = a}) (h : π (G.head e.val) = a) :
    (G.planted {v | π v = a}).head e = some ⟨G.head e.val, h⟩ := Route.plant_some.mpr rfl

private theorem planted_tail_of_notMem (e : G.PlantEdge {v | π v = a}) (h : π (G.tail e.val) ≠ a) :
    (G.planted {v | π v = a}).tail e = none := Route.plant_none.mpr h

private theorem planted_head_of_notMem (e : G.PlantEdge {v | π v = a}) (h : π (G.head e.val) ≠ a) :
    (G.planted {v | π v = a}).head e = none := Route.plant_none.mpr h

/-- The local route for an edge internal to the shore lifts back to the
original graph. -/
noncomputable def internalRoute (e : E) (ht : π (G.tail e) = a) (hh : π (G.head e) = a) :
    H.Route (Set.range vertex) (vertex (G.tail e)) (vertex (G.head e)) := by
  let f : G.PlantEdge {v | π v = a} := ⟨e, Or.inl ht⟩
  let r := (M.comparison.route f).copy
    ((congrArg M.comparison.vertex (planted_tail_of_mem f ht)).trans (M.keep_vertex project ht))
    ((congrArg M.comparison.vertex (planted_head_of_mem f hh)).trans (M.keep_vertex project hh))
  exact r.liftPlantedInternal ⟨none, M.root⟩ (fun _ hz hzs => M.project_branch project hz hzs)

theorem internalRoute_edges (e : E) (ht : π (G.tail e) = a) (hh : π (G.head e) = a) :
    (M.internalRoute project e ht hh).edges = Subtype.val '' (M.comparison.route ⟨e, Or.inl ht⟩).edges := by
  simp only [internalRoute, Route.liftPlantedInternal, Route.copy_edges]

theorem internalRoute_inside (e : E) (ht : π (G.tail e) = a) (hh : π (G.head e) = a) :
    (M.internalRoute project e ht hh).edges ⊆
      {f | ρ (H.tail f) = τ.vertex a ∧ ρ (H.head f) = τ.vertex a} := by
  classical
  rw [M.internalRoute_edges project e ht hh]
  rintro f ⟨p, hp, rfl⟩
  have hnot : ¬ (H.planted {w | ρ w = τ.vertex a}).Incident p none := by
    intro hi
    have hi' : (H.planted {w | ρ w = τ.vertex a}).Incident p (M.comparison.vertex none) := by
      simpa only [M.root] using hi
    let q : G.PlantEdge {v | π v = a} := ⟨e, Or.inl ht⟩
    rcases M.comparison.incident_of_contact (e := q) hp hi' with h | h
    · cases (planted_tail_of_mem q ht).symm.trans h
    · cases (planted_head_of_mem q hh).symm.trans h
  simpa only [Route.incident_none, not_or, not_not, Set.mem_setOf_eq] using hnot

private theorem copy_last {Q R : Type*} {K : Multigraph Q R} {C : Set Q} {x y x' y' : Q}
    (p : K.Route C x y) (hx : x = x') (hy : y = y') : (p.copy hx hy).last = p.last := by
  subst x' y'
  rfl

private noncomputable def toRoot (e : G.TorsoEdge π) (he : (G.torso π).Incident e a)
    (v : V) (hv : π v = a) (hi : G.Incident e.val v) :
    (H.planted {w | ρ w = τ.vertex a}).Route (Set.range M.comparison.vertex)
      (some ⟨vertex v, (project v).trans (congrArg τ.vertex hv)⟩) none := by
  classical
  let f := torsoCutEdge e he
  by_cases ht : G.tail e.val = v
  · have htail : π (G.tail f.val) = a := congrArg π ht |>.trans hv
    have hhead : π (G.head f.val) ≠ a := fun h => e.property (htail.trans h.symm)
    refine (M.comparison.route f).copy ?_ ?_
    · exact (congrArg M.comparison.vertex (planted_tail_of_mem f htail)).trans
        ((M.keep_vertex project htail).trans (congrArg (fun z => some z) (Subtype.ext (congrArg vertex ht))))
    · exact (congrArg M.comparison.vertex (planted_head_of_notMem f hhead)).trans M.root
  · have hh := hi.resolve_left ht
    have hhead : π (G.head f.val) = a := congrArg π hh |>.trans hv
    have htail : π (G.tail f.val) ≠ a := fun h => e.property (h.trans hhead.symm)
    refine (M.comparison.route f).reverse.copy ?_ ?_
    · exact (congrArg M.comparison.vertex (planted_head_of_mem f hhead)).trans
        ((M.keep_vertex project hhead).trans (congrArg (fun z => some z) (Subtype.ext (congrArg vertex hh))))
    · exact (congrArg M.comparison.vertex (planted_tail_of_notMem f htail)).trans M.root

private theorem toRoot_edges (e : G.TorsoEdge π) (he : (G.torso π).Incident e a)
    (v : V) (hv : π v = a) (hi : G.Incident e.val v) :
    (M.toRoot project e he v hv hi).edges = (M.comparison.route (torsoCutEdge e he)).edges := by
  classical
  by_cases ht : G.tail e.val = v
  · simp only [toRoot, dif_pos ht, Route.copy_edges]
  · simp only [toRoot, dif_neg ht, Route.copy_edges, Route.reverse]

private theorem toRoot_last (e : G.TorsoEdge π) (he : (G.torso π).Incident e a)
    (v : V) (hv : π v = a) (hi : G.Incident e.val v) :
    (M.toRoot project e he v hv hi).last = M.comparison.endEdge (torsoCutEdge e he) none := by
  classical
  unfold Immersion.endEdge
  by_cases ht : G.tail e.val = v
  · simp only [toRoot, dif_pos ht, copy_last]
    have hn : (G.planted {v | π v = a}).tail (torsoCutEdge e he) ≠ none := by
      rw [planted_tail_of_mem _ ((congrArg π ht).trans hv)]
      exact Option.some_ne_none _
    rw [if_neg hn]
  · simp only [toRoot, dif_neg ht, copy_last]
    have hh := hi.resolve_left ht
    have htail : π (G.tail e.val) ≠ a := fun h => e.property (h.trans ((congrArg π hh).trans hv).symm)
    rw [if_pos (planted_tail_of_notMem _ htail)]
    rfl

/-- The extension at a matched peripheral is the trimmed local route.
The cut agreement identifies the physical edge at both ends of the splice. -/
noncomputable def attachment (e : G.TorsoEdge π) (v : V) (hv : π v = a) (hi : G.Incident e.val v)
    (t : H.TorsoEdge ρ) (ht : t ∈ (τ.route e).edges) (shore : W)
    (hshore : ρ shore = τ.vertex a) (hinc : H.Incident t.val shore) :
    H.TorsoArm ρ (Set.range vertex) t.val (vertex v) shore := by
  have hit : (H.torso ρ).Incident t (τ.vertex a) := hinc.elim
    (fun h => Or.inl ((congrArg ρ h).trans hshore)) (fun h => Or.inr ((congrArg ρ h).trans hshore))
  let he := τ.incident_of_contact ht hit
  let p := M.toRoot project e he v hv hi
  have cut : p.last.val = t.val := calc
    p.last.val = (M.comparison.endEdge (torsoCutEdge e he) none).val :=
      congrArg Subtype.val (M.toRoot_last project e he v hv hi)
    _ = (τ.endEdge e a).val := M.cut_agrees e he
    _ = t.val := congrArg Subtype.val (τ.contact_eq_endEdge (G.torso_loopless π) ht hit).symm
  let q := p.matchedArm (ρ := ρ) (C := Set.range vertex) ⟨none, M.root⟩ ⟨shore, hshore⟩
    (cut.symm ▸ hinc) (fun _ => by simp only [Set.mem_setOf_eq, hshore])
    (fun _ hz hzs => M.project_branch project hz hzs)
  exact cut ▸ q

private theorem arm_cut_edges {C : Set W} {cut cut' : F} {x y : W}
    (q : H.TorsoArm ρ C cut x y) (h : cut = cut') : (h ▸ q : H.TorsoArm ρ C cut' x y).edges = q.edges := by
  subst cut'
  rfl

theorem attachment_edges_subset (e : G.TorsoEdge π) (v : V) (hv : π v = a) (hi : G.Incident e.val v)
    (t : H.TorsoEdge ρ) (ht : t ∈ (τ.route e).edges) (shore : W)
    (hshore : ρ shore = τ.vertex a) (hinc : H.Incident t.val shore)
    (he : (G.torso π).Incident e a) :
    (M.attachment project e v hv hi t ht shore hshore hinc).edges ⊆
      Subtype.val '' (M.comparison.route (torsoCutEdge e he)).edges := by
  simp only [attachment, arm_cut_edges, Route.matchedArm, Route.trimmedEdges, M.toRoot_edges]
  exact Set.image_mono Set.sdiff_subset

end RootedFiberComparison

/-- One-sided attachments for every cut edge into an unmatched child. -/
structure TorsoGrounding (H : Multigraph W F) (ρ : W → B) (b : B) where
  center : W
  center_mem : ρ center = b
  edges : ∀ t : H.TorsoEdge ρ, (H.torso ρ).Incident t b → Set F
  inside : ∀ t ht, edges t ht ⊆ {f | ρ (H.tail f) = b ∧ ρ (H.head f) = b}
  reaches : ∀ t ht z, ρ z = b → H.Incident t.val z → H.Reaches (edges t ht) center z
  disjoint : ∀ t s ht hs, t ≠ s → Disjoint (edges t ht) (edges s hs)

namespace TorsoGrounding

/-- The grounding paths start on distinct cut edges and meet at the
same shore vertex. Trimming at the planted root gives the attachments. -/
def ofPlantedRoutes {b : B} (center : {z | ρ z = b})
    (route : ∀ t : H.TorsoEdge ρ, (H.torso ρ).Incident t b →
      (H.planted {z | ρ z = b}).Route {none, some center} (some center) none)
    (cut : ∀ t ht, (route t ht).last.val = t.val)
    (disjoint : ∀ t s ht hs, t ≠ s → Disjoint (route t ht).edges (route s hs).edges) :
    H.TorsoGrounding ρ b where
  center := center.val
  center_mem := center.property
  edges t ht := (route t ht).trimmedEdges
  inside t ht := (route t ht).trimmed_inside (Set.mem_insert _ _)
  reaches t ht z hz hi := (route t ht).trimmed_reaches (Set.mem_insert _ _) ⟨z, hz⟩
    ((cut t ht).symm ▸ hi)
  disjoint := by
    intro t s ht hs hne
    rw [Set.disjoint_left]
    rintro f ⟨p, hp, rfl⟩ ⟨q, hq, heq⟩
    obtain rfl : q = p := Subtype.ext heq
    exact Set.disjoint_left.mp (disjoint t s ht hs hne) hp.1 hq.1

end TorsoGrounding

/-- Data for the comparison of root torsos and their planted children.
The vertex embedding combines the root-bag map and the matched-side maps. -/
structure RootTorsoComparison (τ : (G.torso π).Immersion (H.torso ρ)) (vertex : V ↪ W) where
  project : ∀ v, ρ (vertex v) = τ.vertex (π v)
  matched : ∀ a : A, RootedFiberComparison τ vertex a
  unmatched : ∀ b : B, b ∉ Set.range τ.vertex → H.TorsoGrounding ρ b

namespace RootTorsoComparison

variable (C : RootTorsoComparison τ vertex)

private theorem target_incident (t : H.TorsoEdge ρ) {z : W} (hz : H.Incident t.val z) :
    (H.torso ρ).Incident t (ρ z) := hz.elim (fun h => Or.inl (congrArg ρ h)) (fun h => Or.inr (congrArg ρ h))

private theorem unmatched_of_away (e : G.TorsoEdge π) (t : H.TorsoEdge ρ) (ht : t ∈ (τ.route e).edges)
    (z : W) (hz : H.Incident t.val z) (htail : ρ z ≠ τ.vertex (π (G.tail e.val)))
    (hhead : ρ z ≠ τ.vertex (π (G.head e.val))) : ρ z ∉ Set.range τ.vertex := by
  rintro ⟨a, ha⟩
  have hi := τ.incident_of_contact ht (ha.symm ▸ target_incident t hz)
  rcases hi with tail | head
  · exact htail (ha.symm.trans (congrArg τ.vertex tail.symm))
  · exact hhead (ha.symm.trans (congrArg τ.vertex head.symm))

private noncomputable def representative (e : G.TorsoEdge π) (b : B) : W := by
  classical
  exact if b = τ.vertex (π (G.tail e.val)) then vertex (G.tail e.val)
    else if b = τ.vertex (π (G.head e.val)) then vertex (G.head e.val)
    else if h : b ∉ Set.range τ.vertex then (C.unmatched b h).center else vertex (G.tail e.val)

private def copyRepresentative {D : Set W} {cut : F} {x x' y : W}
    (p : H.TorsoArm ρ D cut x y) (hx : x = x') : H.TorsoArm ρ D cut x' y := hx ▸ p

@[simp] private theorem copyRepresentative_edges {D : Set W} {cut : F} {x x' y : W}
    (p : H.TorsoArm ρ D cut x y) (hx : x = x') : (copyRepresentative p hx).edges = p.edges := by
  subst x'
  rfl

private noncomputable def arm (e : G.TorsoEdge π) (t : H.TorsoEdge ρ) (ht : t ∈ (τ.route e).edges)
    (z : W) (hz : H.Incident t.val z) : H.TorsoArm ρ (Set.range vertex) t.val (C.representative e (ρ z)) z := by
  classical
  by_cases htail : ρ z = τ.vertex (π (G.tail e.val))
  · exact copyRepresentative
      ((C.matched _).attachment C.project e (G.tail e.val) rfl (Or.inl rfl) t ht z htail hz)
      (by simp only [representative, if_pos htail])
  · by_cases hhead : ρ z = τ.vertex (π (G.head e.val))
    · exact copyRepresentative
        ((C.matched _).attachment C.project e (G.head e.val) rfl (Or.inr rfl) t ht z hhead hz)
        (by simp only [representative, if_neg htail, if_pos hhead])
    · let hb := unmatched_of_away e t ht z hz htail hhead
      let ground := C.unmatched (ρ z) hb
      let hi := target_incident t hz
      let g := TorsoArm.grounded (cut := t.val) (C := Set.range vertex)
        (ground.edges t hi) (ground.inside t hi) (ground.reaches t hi z rfl hz) ground.center_mem
        (by rintro _ ⟨v, rfl⟩ he; exact hb ⟨π v, (C.project v).symm.trans he⟩)
      exact copyRepresentative g (by simp only [representative, if_neg htail, if_neg hhead, dif_pos hb, ground])


private theorem arm_matched (e : G.TorsoEdge π) (t : H.TorsoEdge ρ) (ht : t ∈ (τ.route e).edges)
    (z : W) (hz : H.Incident t.val z) (a : A) (ha : ρ z = τ.vertex a) :
    ∃ he : (G.torso π).Incident e a, (C.arm e t ht z hz).edges ⊆
      Subtype.val '' ((C.matched a).comparison.route (torsoCutEdge e he)).edges := by
  classical
  by_cases htail : ρ z = τ.vertex (π (G.tail e.val))
  · have eq : a = π (G.tail e.val) := τ.vertex.injective (ha.symm.trans htail)
    subst a
    refine ⟨Or.inl rfl, ?_⟩
    simpa only [arm, dif_pos htail, copyRepresentative_edges] using
      (C.matched _).attachment_edges_subset C.project e (G.tail e.val) rfl (Or.inl rfl) t ht z htail hz (Or.inl rfl)
  · by_cases hhead : ρ z = τ.vertex (π (G.head e.val))
    · have eq : a = π (G.head e.val) := τ.vertex.injective (ha.symm.trans hhead)
      subst a
      refine ⟨Or.inr rfl, ?_⟩
      simpa only [arm, dif_neg htail, dif_pos hhead, copyRepresentative_edges] using
        (C.matched _).attachment_edges_subset C.project e (G.head e.val) rfl (Or.inr rfl) t ht z hhead hz (Or.inr rfl)
    · exact (unmatched_of_away e t ht z hz htail hhead ⟨a, ha.symm⟩).elim

private theorem arm_unmatched (e : G.TorsoEdge π) (t : H.TorsoEdge ρ) (ht : t ∈ (τ.route e).edges)
    (z : W) (hz : H.Incident t.val z) (hb : ρ z ∉ Set.range τ.vertex) :
    (C.arm e t ht z hz).edges = (C.unmatched (ρ z) hb).edges t (target_incident t hz) := by
  classical
  have htail : ρ z ≠ τ.vertex (π (G.tail e.val)) := fun h => hb ⟨_, h.symm⟩
  have hhead : ρ z ≠ τ.vertex (π (G.head e.val)) := fun h => hb ⟨_, h.symm⟩
  simp only [arm, dif_neg htail, dif_neg hhead, copyRepresentative_edges, TorsoArm.grounded]

private noncomputable def crossing (e : G.TorsoEdge π) :
    H.TorsoRouteExpansion ρ (Set.range vertex) (τ.route e) (vertex (G.tail e.val)) (vertex (G.head e.val)) where
  representative := C.representative e
  start := by
    classical
    change C.representative e (τ.vertex (π (G.tail e.val))) = _
    rw [representative, if_pos rfl]
  finish := by
    classical
    change C.representative e (τ.vertex (π (G.head e.val))) = _
    have hne : τ.vertex (π (G.head e.val)) ≠ τ.vertex (π (G.tail e.val)) :=
      τ.vertex.injective.ne e.property.symm
    rw [representative, if_neg hne, if_pos rfl]
  tailArm t ht := C.arm e t ht (H.tail t.val) (Or.inl rfl)
  headArm t ht := C.arm e t ht (H.head t.val) (Or.inr rfl)

private noncomputable def expansion : RootTorsoExpansion τ vertex where
  project := C.project
  crossing := C.crossing
  internal e h := (C.matched (π (G.tail e))).internalRoute C.project e rfl h.symm
  internal_support e h := (C.matched (π (G.tail e))).internalRoute_inside C.project e rfl h.symm

private theorem inner_matched (a : A) (e : E) {f : F}
    (hf : f ∈ C.expansion.inner (τ.vertex a) e) :
    ∃ q : G.PlantEdge {v | π v = a}, q.val = e ∧
      f ∈ Subtype.val '' ((C.matched a).comparison.route q).edges := by
  classical
  by_cases h : π (G.tail e) ≠ π (G.head e)
  · simp only [RootTorsoExpansion.inner, dif_pos h, expansion, TorsoRouteExpansion.inner, crossing] at hf
    obtain ⟨t, ht, hside | hside⟩ := hf
    · obtain ⟨he, hsub⟩ := C.arm_matched ⟨e, h⟩ t ht (H.tail t.val) (Or.inl rfl) a hside.1.symm
      exact ⟨torsoCutEdge ⟨e, h⟩ he, rfl, hsub hside.2⟩
    · obtain ⟨he, hsub⟩ := C.arm_matched ⟨e, h⟩ t ht (H.head t.val) (Or.inr rfl) a hside.1.symm
      exact ⟨torsoCutEdge ⟨e, h⟩ he, rfl, hsub hside.2⟩
  · by_cases ha : τ.vertex a = τ.vertex (π (G.tail e))
    · have eq : a = π (G.tail e) := τ.vertex.injective ha
      subst a
      simp only [RootTorsoExpansion.inner, dif_neg h, if_true, expansion,
        RootedFiberComparison.internalRoute_edges] at hf
      exact ⟨⟨e, Or.inl rfl⟩, rfl, hf⟩
    · simp [RootTorsoExpansion.inner, h, ha] at hf

private theorem inner_unmatched (b : B) (hb : b ∉ Set.range τ.vertex) (e : E) {f : F}
    (hf : f ∈ C.expansion.inner b e) :
    ∃ q : G.TorsoEdge π, q.val = e ∧ ∃ (t : H.TorsoEdge ρ) (ht : (H.torso ρ).Incident t b),
      t ∈ (τ.route q).edges ∧ f ∈ (C.unmatched b hb).edges t ht := by
  classical
  by_cases h : π (G.tail e) ≠ π (G.head e)
  · simp only [RootTorsoExpansion.inner, dif_pos h, expansion, TorsoRouteExpansion.inner, crossing] at hf
    obtain ⟨t, ht, hside | hside⟩ := hf
    · rcases hside with ⟨rfl, hf⟩
      rw [C.arm_unmatched ⟨e, h⟩ t ht (H.tail t.val) (Or.inl rfl) hb] at hf
      exact ⟨⟨e, h⟩, rfl, t, Or.inl rfl, ht, hf⟩
    · rcases hside with ⟨rfl, hf⟩
      rw [C.arm_unmatched ⟨e, h⟩ t ht (H.head t.val) (Or.inr rfl) hb] at hf
      exact ⟨⟨e, h⟩, rfl, t, Or.inr rfl, ht, hf⟩
  · have ha : b ≠ τ.vertex (π (G.tail e)) := fun h => hb ⟨_, h.symm⟩
    simp [RootTorsoExpansion.inner, h, ha] at hf

private theorem side_disjoint (b : B) :
    Pairwise (fun e f => Disjoint (C.expansion.inner b e) (C.expansion.inner b f)) := by
  classical
  intro e f hef
  rw [Set.disjoint_left]
  intro x hx hy
  by_cases hb : b ∈ Set.range τ.vertex
  · obtain ⟨a, rfl⟩ := hb
    obtain ⟨q, hq, ⟨y, hyq, rfl⟩⟩ := C.inner_matched a e hx
    obtain ⟨r, hr, ⟨z, hzr, heq⟩⟩ := C.inner_matched a f hy
    obtain rfl : z = y := Subtype.ext heq
    have hqr : q ≠ r := fun eq => hef (hq.symm.trans ((congrArg Subtype.val eq).trans hr))
    exact Set.disjoint_left.mp ((C.matched a).comparison.disjoint hqr) hyq hzr
  · obtain ⟨q, hq, t, ht, htq, hxt⟩ := C.inner_unmatched b hb e hx
    obtain ⟨r, hr, s, hs, hsr, hxs⟩ := C.inner_unmatched b hb f hy
    have hqr : q ≠ r := fun eq => hef (hq.symm.trans ((congrArg Subtype.val eq).trans hr))
    have hts : t ≠ s := fun eq => Set.disjoint_left.mp (τ.disjoint hqr) htq (eq ▸ hsr)
    exact Set.disjoint_left.mp ((C.unmatched b hb).disjoint t s ht hs hts) hxt hxs

/-- The strong immersion obtained by expanding the root-torso comparison,
including both ends of a physical edge between different children. -/
noncomputable def immersion (hG : G.Loopless) : G.Immersion H :=
  C.expansion.immersion hG C.side_disjoint


/-- The copy of a physical edge at a retained vertex in its own planted graph. -/
def plantAt (e : E) (v : V) (hi : G.Incident e v) : G.PlantEdge {w | π w = π v} :=
  ⟨e, hi.elim (fun h => Or.inl (congrArg π h)) (fun h => Or.inr (congrArg π h))⟩

private theorem cut_incident_root (e : G.TorsoEdge π) {a : A} (he : (G.torso π).Incident e a) :
    (G.planted {v | π v = a}).Incident (torsoCutEdge e he) none := by
  apply Route.incident_none.mpr
  rcases he with ht | hh
  · exact Or.inr (fun hs => e.property (ht.trans hs.symm))
  · exact Or.inl (fun hs => e.property (hs.trans hh.symm))

/-- The end of an expanded route uses the same physical edge as the local
comparison at that vertex. This includes attachments of length zero. -/
theorem endEdge_eq_local (hG : G.Loopless) (e : E) (v : V) (hi : G.Incident e v) :
    (C.immersion hG).endEdge e v = ((C.matched (π v)).comparison.endEdge (plantAt (π := π) e v hi)
      (some ⟨v, rfl⟩)).val := by
  classical
  let M := C.matched (π v)
  let q := plantAt (π := π) e v hi
  let f := (C.immersion hG).endEdge e v
  have hf : f ∈ (C.expansion.route hG e).edges := ((C.immersion hG).endEdge_spec hi).1
  have hinc : H.Incident f (vertex v) := ((C.immersion hG).endEdge_spec hi).2
  rw [C.expansion.route_support hG] at hf
  have hl : f ∈ Subtype.val '' (M.comparison.route q).edges := by
    rcases hf with hf | hf
    · by_cases h : π (G.tail e) ≠ π (G.head e)
      · let s : G.TorsoEdge π := ⟨e, h⟩
        simp only [RootTorsoExpansion.outer, dif_pos h, TorsoRouteExpansion.outer] at hf
        obtain ⟨t, ht, he⟩ := hf
        have hit : (H.torso ρ).Incident t (τ.vertex (π v)) := by
          rw [← C.project v]
          exact target_incident t (he.symm ▸ hinc)
        let hs := τ.incident_of_contact ht hit
        let z := M.comparison.endEdge (torsoCutEdge s hs) none
        have hz : z ∈ (M.comparison.route q).edges :=
          (M.comparison.endEdge_spec (cut_incident_root s hs)).1
        have heq : z.val = f := calc
          z.val = (τ.endEdge s (π v)).val := M.cut_agrees s hs
          _ = t.val := congrArg Subtype.val (τ.contact_eq_endEdge (G.torso_loopless π) ht hit).symm
          _ = f := he
        exact ⟨z, hz, heq⟩
      · simp [RootTorsoExpansion.outer, h] at hf
    · obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hf
      have hb' := C.expansion.inner_inside b e hb
      have hp : τ.vertex (π v) = b := (C.project v).symm.trans
        (hinc.elim (fun h => (congrArg ρ h).symm.trans hb'.1) (fun h => (congrArg ρ h).symm.trans hb'.2))
      obtain ⟨q', hq', hz⟩ := C.inner_matched (π v) e (hp.symm ▸ hb)
      obtain rfl : q' = q := Subtype.ext hq'
      exact hz
  obtain ⟨z, hz, he⟩ := hl
  have hs : (H.planted {w | ρ w = τ.vertex (π v)}).Incident z (M.comparison.vertex (some ⟨v, rfl⟩)) := by
    rw [M.keep_vertex C.project rfl]
    exact Route.incident_some.mpr (he.symm ▸ hinc)
  have hloop : (G.planted {w | π w = π v}).Loopless := fun p hp =>
    (M.comparison.route p).distinct (congrArg M.comparison.vertex hp)
  exact he.symm.trans (congrArg Subtype.val (M.comparison.contact_eq_endEdge hloop hz hs))

/-- Ordered local comparisons give an ordered comparison of the whole graph
when their decorations agree with the physical edge orders in each shore. -/
noncomputable def orderedImmersion {Q : Type*} [Preorder Q] (hG : G.Loopless)
    (d : G.Decoration Q) (d' : H.Decoration Q)
    (source : ∀ a : A, (G.planted {v | π v = a}).Decoration Q)
    (target : ∀ a : A, (H.planted {z | ρ z = τ.vertex a}).Decoration Q)
    (comparison : ∀ a, OrderedImmersion (source a) (target a))
    (underlying : ∀ a, (comparison a).toImmersion = (C.matched a).comparison)
    (source_label : ∀ v, (source (π v)).label (some ⟨v, rfl⟩) = d.label v)
    (target_label : ∀ v, (target (π v)).label ((comparison (π v)).vertex (some ⟨v, rfl⟩)) = d'.label (vertex v))
    (source_order : ∀ v, ((source (π v)).order (some ⟨v, rfl⟩)).map (List.map Subtype.val) = d.order v)
    (target_order : ∀ v, ((target (π v)).order ((comparison (π v)).vertex (some ⟨v, rfl⟩))).map
      (List.map Subtype.val) = d'.order (vertex v)) : OrderedImmersion d d' where
  toImmersion := C.immersion hG
  labels v := source_label v ▸ target_label v ▸ (comparison (π v)).labels (some ⟨v, rfl⟩)
  orders v := by
    change (d.order v).map _ = d'.order (vertex v)
    rw [← source_order v, ← target_order v, ← (comparison (π v)).orders]
    cases hv : (source (π v)).order (some ⟨v, rfl⟩) with
    | none => rfl
    | some es =>
      change some ((es.map Subtype.val).map (fun e => (C.immersion hG).endEdge e v)) =
        some ((es.map (fun e => (comparison (π v)).toImmersion.endEdge e (some ⟨v, rfl⟩))).map Subtype.val)
      apply congrArg some
      have lhs : (es.map Subtype.val).map (fun e => (C.immersion hG).endEdge e v) =
          es.map (fun e => (C.immersion hG).endEdge e.val v) := List.map_map
      have rhs : (es.map (fun e => (comparison (π v)).toImmersion.endEdge e (some ⟨v, rfl⟩))).map Subtype.val =
          es.map (fun e => ((comparison (π v)).toImmersion.endEdge e (some ⟨v, rfl⟩)).val) := List.map_map
      rw [lhs, rhs]
      apply List.map_congr_left
      intro e he
      have hi := Route.incident_some.mp (((source (π v)).valid _ _ hv).2 e |>.mp he)
      have hc := C.endEdge_eq_local hG e.val v hi
      rw [underlying]
      exact hc

end RootTorsoComparison
end ImmersionAssembly.Multigraph
