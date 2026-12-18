import CliqueFan

namespace ImmersionAssembly.Multigraph

variable {V E W F : Type*} {G : Multigraph V E} {H : Multigraph W F}

/-- An edge replacement preserving strong-route contacts at designated
vertices. Replacement paths may pass through images of other vertices. -/
structure RelativeImmersion (G : Multigraph V E) (H : Multigraph W F) (marked : Set V) where
  vertex : V ↪ W
  route : ∀ e, H.Route (vertex '' marked) (vertex (G.tail e)) (vertex (G.head e))
  disjoint : Pairwise (fun e f => Disjoint (route e).edges (route f).edges)

/-- Restrict the designated vertices of a strong immersion. -/
def Immersion.relativeOn (M : G.Immersion H) (B : Set V) : G.RelativeImmersion H B where
  vertex := M.vertex
  route e :=
    { M.route e with contacts := fun {_ _} used ⟨x, _, eq⟩ incident =>
        (M.route e).contacts used ⟨x, eq⟩ incident }
  disjoint := M.disjoint

/-- Distinct edges incident with a source vertex have distinct first
physical edges at its image. -/
theorem Immersion.incident_card_le [Finite F] (M : G.Immersion H) (x : V) :
    Nat.card {e // G.Incident e x} ≤ Nat.card {f // H.Incident f (M.vertex x)} := by
  let first (e : {e // G.Incident e x}) : {f // H.Incident f (M.vertex x)} :=
    ⟨M.endEdge e.val x, (M.endEdge_spec e.property).2⟩
  apply Nat.card_le_card_of_injective first
  intro e f eq
  by_contra ne
  have different : e.val ≠ f.val := fun h => ne (Subtype.ext h)
  have same := congrArg Subtype.val eq
  change M.endEdge e.val x = M.endEdge f.val x at same
  exact Set.disjoint_left.mp (M.disjoint different) (M.endEdge_spec e.property).1
    (same.symm ▸ (M.endEdge_spec f.property).1)

namespace RelativeImmersion

variable {marked : Set V} (R : G.RelativeImmersion H marked)

private noncomputable def endEdge (e : E) (x : V) : F := by
  classical
  exact if G.tail e = x then (R.route e).first else (R.route e).last

private theorem endEdge_spec {e : E} {x : V} (hx : G.Incident e x) :
    R.endEdge e x ∈ (R.route e).edges ∧ H.Incident (R.endEdge e x) (R.vertex x) := by
  classical
  by_cases h : G.tail e = x
  · subst x
    simpa [endEdge] using ⟨(R.route e).first_mem, (R.route e).first_inc⟩
  · obtain rfl := hx.resolve_left h
    simpa [endEdge, h] using ⟨(R.route e).last_mem, (R.route e).last_inc⟩

/-- Distinct incident edges map to distinct physical edges at the image vertex. -/
theorem incident_card_le [Finite F] (x : V) :
    Nat.card {e // G.Incident e x} ≤ Nat.card {f // H.Incident f (R.vertex x)} := by
  let first (e : {e // G.Incident e x}) : {f // H.Incident f (R.vertex x)} :=
    ⟨R.endEdge e.val x, (R.endEdge_spec e.property).2⟩
  apply Nat.card_le_card_of_injective first
  intro e f eq
  by_contra ne
  have different : e.val ≠ f.val := fun h => ne (Subtype.ext h)
  have same := congrArg Subtype.val eq
  change R.endEdge e.val x = R.endEdge f.val x at same
  exact Set.disjoint_left.mp (R.disjoint different) (R.endEdge_spec e.property).1
    (same.symm ▸ (R.endEdge_spec f.property).1)

private theorem checked_contact {e : E} {f : F} {x : V}
    (hx : x ∈ marked) (hf : f ∈ (R.route e).edges) (hi : H.Incident f (R.vertex x)) :
    G.Incident e x ∧ f = R.endEdge e x := by
  classical
  rcases (R.route e).contacts hf ⟨x, hx, rfl⟩ hi with ⟨eq, port⟩ | ⟨eq, port⟩
  · obtain rfl := R.vertex.injective eq
    exact ⟨Or.inl rfl, by simpa [endEdge] using port⟩
  · obtain rfl := R.vertex.injective eq
    have neq : G.tail e ≠ G.head e :=
      fun h => (R.route e).distinct (congrArg R.vertex h)
    exact ⟨Or.inr rfl, by simpa [endEdge, neq] using port⟩

/-- Expanding the physical edge copies of a route preserves its first
and last contacts and avoids the other designated vertices. -/
noncomputable def liftRoute {branch : Set V} {u v : V} (p : G.Route branch u v)
    (sub : branch ⊆ marked) :
    H.Route (R.vertex '' branch) (R.vertex u) (R.vertex v) where
  distinct := R.vertex.injective.ne p.distinct
  edges := ⋃ e ∈ p.edges, (R.route e).edges
  first := R.endEdge p.first u
  last := R.endEdge p.last v
  first_mem := Set.mem_iUnion₂.mpr ⟨p.first, p.first_mem, (R.endEdge_spec p.first_inc).1⟩
  last_mem := Set.mem_iUnion₂.mpr ⟨p.last, p.last_mem, (R.endEdge_spec p.last_inc).1⟩
  first_inc := (R.endEdge_spec p.first_inc).2
  last_inc := (R.endEdge_spec p.last_inc).2
  reaches := p.reaches.substitute R.vertex fun e used =>
    (R.route e).reaches.mono fun _ he => Set.mem_iUnion₂.mpr ⟨e, used, he⟩
  contacts := by
    intro f _ used branch incident
    obtain ⟨x, hx, rfl⟩ := branch
    obtain ⟨e, he, hf⟩ := Set.mem_iUnion₂.mp used
    have ⟨hi, eq⟩ := R.checked_contact (sub hx) hf incident
    rcases p.contacts he hx hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, eq⟩
    · exact Or.inr ⟨rfl, eq⟩

theorem liftRoute_disjoint {branch : Set V} {u v x y : V}
    {p : G.Route branch u v} {q : G.Route branch x y} (sub : branch ⊆ marked)
    (disj : Disjoint p.edges q.edges) :
    Disjoint (R.liftRoute p sub).edges (R.liftRoute q sub).edges := by
  rw [Set.disjoint_left]
  intro f fp fq
  obtain ⟨e, he, fe⟩ := Set.mem_iUnion₂.mp fp
  obtain ⟨g, hg, fg⟩ := Set.mem_iUnion₂.mp fq
  have different : e ≠ g := by
    rintro rfl
    exact Set.disjoint_left.mp disj he hg
  exact Set.disjoint_left.mp (R.disjoint different) fe fg

/-- Compose relative immersions when the first map sends the designated
vertices to vertices designated by the second map. -/
noncomputable def trans {X I : Type*} {K : Multigraph X I} {B : Set W}
    (next : H.RelativeImmersion K B) (sub : R.vertex '' marked ⊆ B) :
    G.RelativeImmersion K marked where
  vertex := R.vertex.trans next.vertex
  route e :=
    { next.liftRoute (R.route e) sub with
      contacts := fun {_ _} used ⟨x, hx, eq⟩ incident =>
        (next.liftRoute (R.route e) sub).contacts used
          ⟨R.vertex x, ⟨x, hx, rfl⟩, eq⟩ incident }
  disjoint := fun _ _ different => next.liftRoute_disjoint sub (R.disjoint different)

private theorem image_branch {q : ℕ} (c : V) (site : Fin q ↪ V) :
    R.vertex '' insert c (Set.range site) =
      insert (R.vertex c) (Set.range (site.trans R.vertex)) := by
  rw [Set.image_insert_eq, Function.Embedding.coe_trans, Set.range_comp]

private noncomputable def liftFanRoute {q : ℕ} {c : V} {site : Fin q ↪ V} {u : V}
    (p : G.Route (insert c (Set.range site)) c u) (sub : insert c (Set.range site) ⊆ marked) :
    H.Route (insert (R.vertex c) (Set.range (site.trans R.vertex))) (R.vertex c) (R.vertex u) :=
  { R.liftRoute p sub with
    contacts := fun {_ _} he hx hi =>
      (R.liftRoute p sub).contacts he ((R.image_branch c site).symm ▸ hx) hi }

/-- Transfer a capped fan without changing the multiplicities of its arms. -/
noncomputable def liftTerminalFan {q size k : ℕ} {c : V} {site : Fin q ↪ V}
    (fan : G.TerminalFan c site size k) (sub : insert c (Set.range site) ⊆ marked) :
    H.TerminalFan (R.vertex c) (site.trans R.vertex) size k where
  endpoint := fan.endpoint
  routes i := R.liftFanRoute (fan.routes i) sub
  disjoint := fun _ _ different => R.liftRoute_disjoint sub (fan.disjoint different)
  capacity_le := fan.capacity_le

/-- Transfer a uniform fan on any selected subset of marked terminals. -/
noncomputable def liftUniformTerminalFan {q k : ℕ} {c : V} {site : Fin q ↪ V}
    (fan : G.UniformTerminalFan c site k) (sub : insert c (Set.range site) ⊆ marked) :
    H.UniformTerminalFan (R.vertex c) (site.trans R.vertex) k where
  routes i := R.liftFanRoute (fan.routes i) sub
  disjoint := fun _ _ different => R.liftRoute_disjoint sub (fan.disjoint different)

end RelativeImmersion

namespace TerminalFan

/-- Remove the terminals unused by a fan. The new indexing retains all
arms with their original endpoint images and physical edge sets. -/
theorem exists_active_restriction {q size k : ℕ} {c : V} {site : Fin q ↪ V}
    (fan : G.TerminalFan c site size k) :
    ∃ (r : ℕ) (ray : Fin r ↪ Fin q) (active : G.TerminalFan c (ray.trans site) size k),
      Function.Surjective active.endpoint ∧
      (∀ i, ray (active.endpoint i) = fan.endpoint i) ∧
      (∀ i, (active.routes i).edges = (fan.routes i).edges) := by
  classical
  let seen := Finset.univ.image fan.endpoint
  let names := seen.orderIsoOfFin rfl
  let ray := names.toEmbedding.trans (Function.Embedding.subtype _)
  let reindex (i : Fin size) := names.symm
    (⟨fan.endpoint i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : seen)
  have maps (i : Fin size) : ray (reindex i) = fan.endpoint i :=
    congrArg Subtype.val (names.apply_symm_apply _)
  have subset : insert c (Set.range (ray.trans site)) ⊆ insert c (Set.range site) :=
    Set.insert_subset_insert fun _ ⟨j, h⟩ => ⟨ray j, h⟩
  let route (i : Fin size) : G.Route (insert c (Set.range (ray.trans site))) c
      (site (ray (reindex i))) :=
    let p := (fan.routes i).copy rfl (congrArg site (maps i).symm)
    { p with contacts := fun {_ _} he hv hi => p.contacts he (subset hv) hi }
  have edgeSet (i : Fin size) : (route i).edges = (fan.routes i).edges :=
    Route.copy_edges _ _ _
  let active : G.TerminalFan c (ray.trans site) size k :=
    { endpoint := reindex
      routes := route
      disjoint := fun i j ne => by
        change Disjoint (route i).edges (route j).edges
        rw [edgeSet, edgeSet]
        exact fan.disjoint ne
      capacity_le := fun j => by
        have same : (Finset.univ.filter fun i => reindex i = j) =
            (Finset.univ.filter fun i => fan.endpoint i = ray j) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← maps i, ray.injective.eq_iff]
        rw [same]
        exact fan.capacity_le (ray j) }
  refine ⟨_, ray, active, ?_, maps, edgeSet⟩
  intro j
  obtain ⟨i, _, eq⟩ := Finset.mem_image.mp (names j).property
  exact ⟨i, ray.injective ((maps i).trans eq)⟩

end TerminalFan
end ImmersionAssembly.Multigraph
