import ConsolidationAssembly
import GroundedCuts
import DecoratedGraphs

namespace ImmersionAssembly.Multigraph

variable {W F B : Type*} {H : Multigraph W F}

/-- The portion inside a fiber attached to one end of a physical torso edge.
A branch vertex can touch the portion, including the cut edge itself, only
at the prescribed terminal edge. -/
structure TorsoArm (H : Multigraph W F) (ρ : W → B) (branch : Set W)
    (cut : F) (representative shore : W) where
  edges : Set F
  inside : ∀ ⦃f⦄, f ∈ edges → ρ (H.tail f) = ρ shore ∧ ρ (H.head f) = ρ shore
  reaches : H.Reaches edges representative shore
  terminal : F
  endpoint : representative ∈ branch → terminal ∈ insert cut edges ∧
    H.Incident terminal representative
  contact : ∀ ⦃f z⦄, f ∈ insert cut edges → z ∈ branch → H.Incident f z →
    ρ z = ρ shore → z = representative ∧ f = terminal

/-- Route expansion data at the two ends of each used torso edge. All
attachments at an intervening peripheral vertex have the same representative. -/
structure TorsoRouteExpansion (H : Multigraph W F) (ρ : W → B) (branch : Set W)
    {D : Set B} {u v : B} (p : (H.torso ρ).Route D u v) (x y : W) where
  representative : B → W
  start : representative u = x
  finish : representative v = y
  tailArm : ∀ t : H.TorsoEdge ρ, t ∈ p.edges →
    H.TorsoArm ρ branch t.val (representative (ρ (H.tail t.val))) (H.tail t.val)
  headArm : ∀ t : H.TorsoEdge ρ, t ∈ p.edges →
    H.TorsoArm ρ branch t.val (representative (ρ (H.head t.val))) (H.head t.val)

namespace TorsoRouteExpansion

variable {ρ : W → B} {C : Set W} {D : Set B} {u v : B} {x y : W}
  {p : (H.torso ρ).Route D u v} (A : H.TorsoRouteExpansion ρ C p x y)

def outer (_A : H.TorsoRouteExpansion ρ C p x y) : Set F := Subtype.val '' p.edges

def inner (b : B) : Set F := {f | ∃ (t : H.TorsoEdge ρ) (ht : t ∈ p.edges),
  (b = ρ (H.tail t.val) ∧ f ∈ (A.tailArm t ht).edges) ∨
    (b = ρ (H.head t.val) ∧ f ∈ (A.headArm t ht).edges)}

theorem inner_inside (b : B) : A.inner b ⊆ {f | ρ (H.tail f) = b ∧ ρ (H.head f) = b} := by
  rintro f ⟨t, ht, h | h⟩
  · simpa only [h.1, Set.mem_setOf_eq] using (A.tailArm t ht).inside h.2
  · simpa only [h.1, Set.mem_setOf_eq] using (A.headArm t ht).inside h.2

def edges : Set F := A.outer ∪ ⋃ b, A.inner b

noncomputable def terminal (t : H.TorsoEdge ρ) (ht : t ∈ p.edges) (b : B) : F := by
  classical
  exact if b = ρ (H.tail t.val) then (A.tailArm t ht).terminal else (A.headArm t ht).terminal

private theorem cut_mem {t : H.TorsoEdge ρ} (ht : t ∈ p.edges) : t.val ∈ A.edges :=
  Or.inl (Set.mem_image_of_mem _ ht)

private theorem tail_mem {t : H.TorsoEdge ρ} (ht : t ∈ p.edges) :
    (A.tailArm t ht).edges ⊆ A.edges :=
  fun _ hf => Or.inr (Set.mem_iUnion.mpr ⟨_, t, ht, Or.inl ⟨rfl, hf⟩⟩)

private theorem head_mem {t : H.TorsoEdge ρ} (ht : t ∈ p.edges) :
    (A.headArm t ht).edges ⊆ A.edges :=
  fun _ hf => Or.inr (Set.mem_iUnion.mpr ⟨_, t, ht, Or.inr ⟨rfl, hf⟩⟩)

private theorem terminal_spec {t : H.TorsoEdge ρ} (ht : t ∈ p.edges) {b : B}
    (hb : (H.torso ρ).Incident t b) (hx : A.representative b ∈ C) :
    A.terminal t ht b ∈ A.edges ∧ H.Incident (A.terminal t ht b) (A.representative b) := by
  classical
  rcases hb with hb | hb
  · change ρ (H.tail t.val) = b at hb
    subst b
    rw [terminal, if_pos rfl]
    obtain ⟨he, hi⟩ := (A.tailArm t ht).endpoint hx
    refine ⟨?_, hi⟩
    rcases Set.mem_insert_iff.mp he with he | he
    · rw [he]
      exact A.cut_mem ht
    · exact A.tail_mem ht he
  · change ρ (H.head t.val) = b at hb
    subst b
    rw [terminal, if_neg (Ne.symm t.property)]
    obtain ⟨he, hi⟩ := (A.headArm t ht).endpoint hx
    refine ⟨?_, hi⟩
    rcases Set.mem_insert_iff.mp he with he | he
    · rw [he]
      exact A.cut_mem ht
    · exact A.head_mem ht he

private theorem tail_contact {t : H.TorsoEdge ρ} (ht : t ∈ p.edges) {f : F} {z : W}
    (hf : f ∈ insert t.val (A.tailArm t ht).edges) (hz : z ∈ C) (hi : H.Incident f z)
    (hp : ρ z = ρ (H.tail t.val)) :
    z = A.representative (ρ z) ∧ f = A.terminal t ht (ρ z) := by
  classical
  simpa only [hp, terminal, if_true] using (A.tailArm t ht).contact hf hz hi hp

private theorem head_contact {t : H.TorsoEdge ρ} (ht : t ∈ p.edges) {f : F} {z : W}
    (hf : f ∈ insert t.val (A.headArm t ht).edges) (hz : z ∈ C) (hi : H.Incident f z)
    (hp : ρ z = ρ (H.head t.val)) :
    z = A.representative (ρ z) ∧ f = A.terminal t ht (ρ z) := by
  classical
  simpa only [hp, terminal, if_neg (Ne.symm t.property)] using (A.headArm t ht).contact hf hz hi hp

private theorem reaches : H.Reaches A.edges x y := by
  have h : H.Reaches A.edges (A.representative u) (A.representative v) := by
    apply p.reaches.substitute A.representative
    intro t ht
    exact ((A.tailArm t ht).reaches.mono (A.tail_mem ht)).trans
      ((Reaches.single (A.cut_mem ht) (Or.inl ⟨rfl, rfl⟩)).trans
        ((A.headArm t ht).reaches.mono (A.head_mem ht)).symm)
  simpa only [A.start, A.finish] using h

/-- Expand the torso route and preserve its terminal edge at each branch
vertex, taking the terminal edge from the attachment when there is one. -/
noncomputable def route (hxy : x ≠ y) (hx : x ∈ C) (hy : y ∈ C)
    (project : ∀ z ∈ C, ρ z ∈ D) : H.Route C x y where
  distinct := hxy
  edges := A.edges
  first := A.terminal p.first p.first_mem u
  last := A.terminal p.last p.last_mem v
  first_mem := (A.terminal_spec p.first_mem p.first_inc (A.start.symm ▸ hx)).1
  last_mem := (A.terminal_spec p.last_mem p.last_inc (A.finish.symm ▸ hy)).1
  first_inc := by
    simpa only [A.start] using (A.terminal_spec p.first_mem p.first_inc (A.start.symm ▸ hx)).2
  last_inc := by
    simpa only [A.finish] using (A.terminal_spec p.last_mem p.last_inc (A.finish.symm ▸ hy)).2
  reaches := A.reaches
  contacts := by
    intro f z hf hz hi
    have locate : ∃ (t : H.TorsoEdge ρ) (ht : t ∈ p.edges), (H.torso ρ).Incident t (ρ z) ∧
        z = A.representative (ρ z) ∧ f = A.terminal t ht (ρ z) := by
      rcases hf with ⟨t, ht, rfl⟩ | hf
      · rcases hi with tail | head
        · exact ⟨t, ht, Or.inl (congrArg ρ tail), A.tail_contact ht (Set.mem_insert _ _) hz
            (Or.inl tail) (congrArg ρ tail.symm)⟩
        · exact ⟨t, ht, Or.inr (congrArg ρ head), A.head_contact ht (Set.mem_insert _ _) hz
            (Or.inr head) (congrArg ρ head.symm)⟩
      · obtain ⟨_, t, ht, h | h⟩ := Set.mem_iUnion.mp hf
        · have hs := (A.tailArm t ht).inside h.2
          have hp : ρ z = ρ (H.tail t.val) := hi.elim
            (fun he => (congrArg ρ he).symm.trans hs.1) (fun he => (congrArg ρ he).symm.trans hs.2)
          exact ⟨t, ht, Or.inl hp.symm, A.tail_contact ht (Set.mem_insert_of_mem _ h.2) hz hi hp⟩
        · have hs := (A.headArm t ht).inside h.2
          have hp : ρ z = ρ (H.head t.val) := hi.elim
            (fun he => (congrArg ρ he).symm.trans hs.1) (fun he => (congrArg ρ he).symm.trans hs.2)
          exact ⟨t, ht, Or.inr hp.symm, A.head_contact ht (Set.mem_insert_of_mem _ h.2) hz hi hp⟩
    obtain ⟨t, ht, hp, hz', hf'⟩ := locate
    rcases p.contacts ht (project z hz) hp with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact Or.inl ⟨hz'.trans (by simpa only [hu] using A.start), by simpa only [hu] using hf'⟩
    · exact Or.inr ⟨hz'.trans (by simpa only [hv] using A.finish), by simpa only [hv] using hf'⟩

end TorsoRouteExpansion

namespace Route

variable {C : Set W} {x y : W}

/-- Turn a route around while retaining its physical edge support. -/
def reverse (p : H.Route C x y) : H.Route C y x where
  distinct := p.distinct.symm
  edges := p.edges
  first := p.last
  last := p.first
  first_mem := p.last_mem
  last_mem := p.first_mem
  first_inc := p.last_inc
  last_inc := p.first_inc
  reaches := p.reaches.symm
  contacts := by
    intro _ _ he hv hi
    exact (p.contacts he hv hi).symm

end Route

namespace Route

variable {S : Set W} {D : Set (Option S)} {x : S}

@[simp] theorem plant_none {z : W} : plantVertex S z = none ↔ z ∉ S := by
  classical
  by_cases h : z ∈ S <;> simp [plantVertex, h]

@[simp] theorem plant_some {z : W} {w : S} : plantVertex S z = some w ↔ z = w.val := by
  classical
  by_cases h : z ∈ S
  · simp [plantVertex, h, Subtype.ext_iff]
  · simp [plantVertex, h, show z ≠ w.val from fun he => h (he.symm ▸ w.property)]

@[simp] theorem incident_some {e : H.PlantEdge S} {w : S} :
    (H.planted S).Incident e (some w) ↔ H.Incident e.val w.val := by
  change (plantVertex S (H.tail e.val) = some w ∨ plantVertex S (H.head e.val) = some w) ↔ _
  simp [Incident]

@[simp] theorem incident_none {e : H.PlantEdge S} :
    (H.planted S).Incident e none ↔ H.tail e.val ∉ S ∨ H.head e.val ∉ S := by
  change (plantVertex S (H.tail e.val) = none ∨ plantVertex S (H.head e.val) = none) ↔ _
  simp

variable (p : (H.planted S).Route D (some x) none)

def trimmedEdges : Set F := Subtype.val '' (p.edges \ {p.last})

theorem trimmed_inside (hr : none ∈ D) :
    p.trimmedEdges ⊆ {f | H.tail f ∈ S ∧ H.head f ∈ S} := by
  classical
  rintro f ⟨e, he, rfl⟩
  have hnot : ¬ (H.planted S).Incident e none := fun hi =>
    he.2 (Set.mem_singleton_iff.mpr (p.at_last hr he.1 hi))
  simpa only [incident_none, not_or, not_not, Set.mem_setOf_eq] using hnot

private theorem lift_eq_of_mem (shore : S) {z : W} (hz : z ∈ S) :
    Option.elim' shore.val Subtype.val (plantVertex S z) = z := by
  classical
  simp [plantVertex, hz]

/-- Deleting the planted root and the final cut edge leaves a walk in
its shore. The walk can have length zero. -/
theorem trimmed_reaches (hr : none ∈ D) (shore : S)
    (hs : H.Incident p.last.val shore.val) : H.Reaches p.trimmedEdges x.val shore.val := by
  let lift : Option S → W := Option.elim' shore.val Subtype.val
  change H.Reaches p.trimmedEdges (lift (some x)) (lift none)
  apply p.reaches.substitute lift
  intro e he
  by_cases h : e = p.last
  · subst e
    have hcut : (H.planted S).Incident p.last (some shore) := incident_some.mpr hs
    have hroot := p.last_inc
    change plantVertex S (H.tail p.last.val) = some shore ∨
      plantVertex S (H.head p.last.val) = some shore at hcut
    change plantVertex S (H.tail p.last.val) = none ∨ plantVertex S (H.head p.last.val) = none at hroot
    change H.Reaches p.trimmedEdges (lift (plantVertex S (H.tail p.last.val)))
      (lift (plantVertex S (H.head p.last.val)))
    rcases hcut with hc | hc <;> rcases hroot with hroot | hroot
    · cases hc.symm.trans hroot
    · rw [hc, hroot]
      exact Reaches.refl
    · rw [hc, hroot]
      exact Reaches.refl
    · cases hc.symm.trans hroot
  · have hm : e.val ∈ p.trimmedEdges := ⟨e, ⟨he, h⟩, rfl⟩
    have hin := p.trimmed_inside hr hm
    change H.Reaches p.trimmedEdges (lift (plantVertex S (H.tail e.val)))
      (lift (plantVertex S (H.head e.val)))
    have ht : lift (plantVertex S (H.tail e.val)) = H.tail e.val := lift_eq_of_mem shore hin.1
    have hh : lift (plantVertex S (H.head e.val)) = H.head e.val := lift_eq_of_mem shore hin.2
    rw [ht, hh]
    exact Reaches.single hm (Or.inl ⟨rfl, rfl⟩)

theorem mem_trimmed_or_cut {f : F} (hf : f ∈ insert p.last.val p.trimmedEdges) :
    ∃ e ∈ p.edges, e.val = f := by
  rcases Set.mem_insert_iff.mp hf with rfl | ⟨e, he, rfl⟩
  · exact ⟨p.last, p.last_mem, rfl⟩
  · exact ⟨e, he.1, rfl⟩

variable {ρ : W → B} {C : Set W}

/-- An endpoint extension in a matched child is obtained by trimming the
route of the planted comparison at the cut edge shared with the torso. -/
def matchedArm (hr : none ∈ D) (shore : S) (hs : H.Incident p.last.val shore.val)
    (fiber : ∀ z, z ∈ S ↔ ρ z = ρ shore.val)
    (project : ∀ z ∈ C, ∀ hz : z ∈ S, some ⟨z, hz⟩ ∈ D) :
    H.TorsoArm ρ C p.last.val x.val shore.val where
  edges := p.trimmedEdges
  inside := by
    intro _ hf
    exact ⟨(fiber _).mp (p.trimmed_inside hr hf).1, (fiber _).mp (p.trimmed_inside hr hf).2⟩
  reaches := p.trimmed_reaches hr shore hs
  terminal := p.first.val
  endpoint _ := by
    refine ⟨?_, incident_some.mp p.first_inc⟩
    by_cases h : p.first = p.last
    · exact Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val h))
    · exact Set.mem_insert_of_mem _ ⟨p.first, ⟨p.first_mem, h⟩, rfl⟩
  contact := by
    intro f z hf hz hi hside
    obtain ⟨e, he, rfl⟩ := p.mem_trimmed_or_cut hf
    let hzS : z ∈ S := (fiber z).mpr hside
    rcases p.contacts he (project z hz hzS) ((incident_some (w := ⟨z, hzS⟩)).mpr hi) with h | h
    · exact ⟨congrArg (Option.elim' shore.val Subtype.val) h.1, congrArg Subtype.val h.2⟩
    · cases h.1

end Route

namespace TorsoArm

variable {ρ : W → B} {C : Set W} {cut : F} {x y : W}

/-- A grounding contributes the segment from its common vertex to the
shore endpoint of the cut edge. Unmatched fibers contain no branch image. -/
def grounded (edges : Set F)
    (inside : ∀ ⦃f⦄, f ∈ edges → ρ (H.tail f) = ρ y ∧ ρ (H.head f) = ρ y)
    (reaches : H.Reaches edges x y) (fiber : ρ x = ρ y)
    (unmatched : ∀ z ∈ C, ρ z ≠ ρ y) : H.TorsoArm ρ C cut x y where
  edges := edges
  inside := inside
  reaches := reaches
  terminal := cut
  endpoint hx := False.elim (unmatched x hx fiber)
  contact := by
    intro _ z _ hz _ hp
    exact False.elim (unmatched z hz hp)

/-- A retained vertex has a singleton fiber, so its attachment is empty. -/
def retained (hi : H.Incident cut y) (singleton : ∀ z, ρ z = ρ y → z = y) :
    H.TorsoArm ρ C cut y y where
  edges := ∅
  inside := by
    intro _ hf
    exact hf.elim
  reaches := Reaches.refl
  terminal := cut
  endpoint _ := ⟨Set.mem_insert _ _, hi⟩
  contact := by
    intro _ z hf _ _ hp
    exact ⟨singleton z hp, (Set.mem_insert_iff.mp hf).resolve_right (fun h => h.elim)⟩

end TorsoArm

namespace Route

variable {S : Set W} {D : Set (Option S)} {C : Set W} {x y : S}

/-- A planted route between shore vertices avoids the planted root, so its
entire edge support can be used in the original graph without modification. -/
theorem planted_internal (p : (H.planted S).Route D (some x) (some y)) (hr : none ∈ D) :
    Subtype.val '' p.edges ⊆ {f | H.tail f ∈ S ∧ H.head f ∈ S} := by
  classical
  rintro f ⟨e, he, rfl⟩
  have hnot : ¬ (H.planted S).Incident e none := by
    intro hi
    rcases p.contacts he hr hi with h | h <;> cases h.1
  simpa only [incident_none, not_or, not_not, Set.mem_setOf_eq] using hnot

/-- Use a route entirely within a matched child, with the original physical
edge identities and with the global set of branch vertices. -/
def liftPlantedInternal (p : (H.planted S).Route D (some x) (some y)) (hr : none ∈ D)
    (project : ∀ z ∈ C, ∀ hz : z ∈ S, some ⟨z, hz⟩ ∈ D) : H.Route C x.val y.val where
  distinct h := p.distinct (congrArg some (Subtype.ext h))
  edges := Subtype.val '' p.edges
  first := p.first.val
  last := p.last.val
  first_mem := Set.mem_image_of_mem _ p.first_mem
  last_mem := Set.mem_image_of_mem _ p.last_mem
  first_inc := incident_some.mp p.first_inc
  last_inc := incident_some.mp p.last_inc
  reaches := by
    let lift : Option S → W := Option.elim' x.val Subtype.val
    change H.Reaches _ (lift (some x)) (lift (some y))
    apply p.reaches.substitute lift
    intro e he
    have hm : e.val ∈ Subtype.val '' p.edges := Set.mem_image_of_mem _ he
    have hin := p.planted_internal hr hm
    change H.Reaches _ (lift (plantVertex S (H.tail e.val))) (lift (plantVertex S (H.head e.val)))
    have ht : lift (plantVertex S (H.tail e.val)) = H.tail e.val := lift_eq_of_mem x hin.1
    have hh : lift (plantVertex S (H.head e.val)) = H.head e.val := lift_eq_of_mem x hin.2
    rw [ht, hh]
    exact Reaches.single hm (Or.inl ⟨rfl, rfl⟩)
  contacts := by
    rintro f z ⟨e, he, rfl⟩ hz hi
    have hin := p.planted_internal hr (Set.mem_image_of_mem _ he)
    let hs : z ∈ S := hi.elim (fun h => h ▸ hin.1) (fun h => h ▸ hin.2)
    rcases p.contacts he (project z hz hs) ((incident_some (w := ⟨z, hs⟩)).mpr hi) with h | h
    · exact Or.inl ⟨congrArg (Option.elim' x.val Subtype.val) h.1, congrArg Subtype.val h.2⟩
    · exact Or.inr ⟨congrArg (Option.elim' x.val Subtype.val) h.1, congrArg Subtype.val h.2⟩

end Route

variable {V E A : Type*} {G : Multigraph V E} {π : V → A} {ρ : W → B}

/-- The vertex and route data used to expand a comparison of root torsos.
A source edge either survives in the torso or lies inside one child. -/
structure RootTorsoExpansion (τ : (G.torso π).Immersion (H.torso ρ)) (vertex : V ↪ W) where
  project : ∀ v, ρ (vertex v) = τ.vertex (π v)
  crossing : ∀ e : G.TorsoEdge π,
    H.TorsoRouteExpansion ρ (Set.range vertex) (τ.route e) (vertex (G.tail e.val)) (vertex (G.head e.val))
  internal : ∀ e, π (G.tail e) = π (G.head e) →
    H.Route (Set.range vertex) (vertex (G.tail e)) (vertex (G.head e))
  internal_support : ∀ e h, (internal e h).edges ⊆
    {f | ρ (H.tail f) = τ.vertex (π (G.tail e)) ∧ ρ (H.head f) = τ.vertex (π (G.tail e))}

namespace RootTorsoExpansion

variable {τ : (G.torso π).Immersion (H.torso ρ)} {vertex : V ↪ W}
  (A : RootTorsoExpansion τ vertex)

noncomputable def outer (e : E) : Set F := by
  classical
  exact if h : π (G.tail e) ≠ π (G.head e) then (A.crossing ⟨e, h⟩).outer else ∅

noncomputable def inner (b : B) (e : E) : Set F := by
  classical
  exact if h : π (G.tail e) ≠ π (G.head e) then (A.crossing ⟨e, h⟩).inner b
    else if b = τ.vertex (π (G.tail e)) then (A.internal e (not_ne_iff.mp h)).edges else ∅

noncomputable def route (hG : G.Loopless) (e : E) :
    H.Route (Set.range vertex) (vertex (G.tail e)) (vertex (G.head e)) := by
  classical
  exact if h : π (G.tail e) ≠ π (G.head e) then
    (A.crossing ⟨e, h⟩).route (vertex.injective.ne (hG e)) ⟨_, rfl⟩ ⟨_, rfl⟩
      (by rintro _ ⟨v, rfl⟩; exact ⟨π v, (A.project v).symm⟩)
    else A.internal e (not_ne_iff.mp h)

theorem route_crossing (hG : G.Loopless) {e : E} (h : π (G.tail e) ≠ π (G.head e)) :
    A.route hG e = (A.crossing ⟨e, h⟩).route (vertex.injective.ne (hG e)) ⟨_, rfl⟩ ⟨_, rfl⟩
      (by rintro _ ⟨v, rfl⟩; exact ⟨π v, (A.project v).symm⟩) := by
  simp only [route, dif_pos h]

theorem route_internal (hG : G.Loopless) {e : E} (h : π (G.tail e) = π (G.head e)) :
    A.route hG e = A.internal e h := by
  simp only [route, dif_neg (not_not.mpr h)]

theorem route_support (hG : G.Loopless) (e : E) :
    (A.route hG e).edges = A.outer e ∪ ⋃ b, A.inner b e := by
  classical
  by_cases h : π (G.tail e) ≠ π (G.head e)
  · simp only [A.route_crossing hG h, TorsoRouteExpansion.route, TorsoRouteExpansion.edges,
      outer, inner, dif_pos h]
  · simp only [A.route_internal hG (not_ne_iff.mp h), outer, inner, dif_neg h, Set.empty_union]
    ext f
    simp only [Set.mem_iUnion]
    constructor
    · intro hf
      exact ⟨τ.vertex (π (G.tail e)), by simpa only [if_true] using hf⟩
    · rintro ⟨b, hb⟩
      split at hb
      · exact hb
      · exact hb.elim

private theorem outer_crosses (e : E) :
    A.outer e ⊆ {f | ρ (H.tail f) ≠ ρ (H.head f)} := by
  classical
  unfold outer
  split
  · rintro _ ⟨t, _, rfl⟩
    exact t.property
  · exact Set.empty_subset _

theorem inner_inside (b : B) (e : E) :
    A.inner b e ⊆ {f | ρ (H.tail f) = b ∧ ρ (H.head f) = b} := by
  classical
  by_cases h : π (G.tail e) ≠ π (G.head e)
  · simpa only [inner, dif_pos h] using (A.crossing ⟨e, h⟩).inner_inside b
  · by_cases hb : b = τ.vertex (π (G.tail e))
    · simpa only [inner, dif_neg h, if_pos hb, hb, if_true] using A.internal_support e (not_ne_iff.mp h)
    · simp [inner, h, hb]

private theorem outer_disjoint : Pairwise (fun e f => Disjoint (A.outer e) (A.outer f)) := by
  classical
  intro e f hef
  unfold outer
  split <;> split
  · rw [Set.disjoint_left]
    rintro a ⟨t, ht, rfl⟩ ⟨s, hs, hst⟩
    obtain rfl : s = t := Subtype.ext hst
    exact Set.disjoint_left.mp (τ.disjoint (fun h => hef (congrArg Subtype.val h))) ht hs
  · exact Set.disjoint_empty _
  · exact Set.empty_disjoint _
  · exact Set.empty_disjoint _

/-- Expand a torso comparison and all its side attachments. The remaining
edge-disjointness hypothesis is local to a single side, where the edge sets
come from one planted comparison or from the disjoint grounding paths. -/
noncomputable def immersion (hG : G.Loopless)
    (side_disjoint : ∀ b, Pairwise (fun e f => Disjoint (A.inner b e) (A.inner b f))) : G.Immersion H :=
  stitchTorso vertex (A.route hG) ρ A.outer A.inner (A.route_support hG)
    A.outer_crosses A.inner_inside A.outer_disjoint side_disjoint

end RootTorsoExpansion
end ImmersionAssembly.Multigraph
