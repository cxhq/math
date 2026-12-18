import Routes

namespace ImmersionAssembly.Multigraph

open scoped Sym2

variable {V E W F X I : Type*} {G : Multigraph V E}

/-- A walk records the physical edge used at every step. -/
inductive EdgeWalk (G : Multigraph V E) : V → V → Type _
  | nil (u) : EdgeWalk G u u
  | cons {u v w} (e : E) : G.Joins e u v → EdgeWalk G v w → EdgeWalk G u w

namespace EdgeWalk

variable {u v w : V}

def edges : {u v : V} → G.EdgeWalk u v → List E
  | _, _, .nil _ => []
  | _, _, .cons e _ p => e :: p.edges

def vertices : {u v : V} → G.EdgeWalk u v → List V
  | _, _, .nil u => [u]
  | u, _, .cons _ _ p => u :: p.vertices

@[simp] theorem edges_nil (u : V) : (EdgeWalk.nil (G := G) u).edges = [] := rfl
@[simp] theorem edges_cons {e : E} (h : G.Joins e u v) (p : G.EdgeWalk v w) :
    (EdgeWalk.cons e h p).edges = e :: p.edges := rfl
@[simp] theorem vertices_cons {e : E} (h : G.Joins e u v) (p : G.EdgeWalk v w) :
    (EdgeWalk.cons e h p).vertices = u :: p.vertices := rfl

def append : {u v : V} → G.EdgeWalk u v → G.EdgeWalk v w → G.EdgeWalk u w
  | _, _, .nil _, q => q
  | _, _, .cons e h r, q => .cons e h (r.append q)

@[simp] theorem edges_append (p : G.EdgeWalk u v) (q : G.EdgeWalk v w) :
    (p.append q).edges = p.edges ++ q.edges := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [append, ih]

def reverse : {u v : V} → G.EdgeWalk u v → G.EdgeWalk v u
  | _, _, .nil _ => .nil _
  | _, _, .cons e h q => q.reverse.append (.cons e h.symm (.nil _))

@[simp] theorem edges_reverse (p : G.EdgeWalk u v) : p.reverse.edges = p.edges.reverse := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [reverse, ih]

def copy (p : G.EdgeWalk u v) {u' v' : V} (hu : u = u') (hv : v = v') :
    G.EdgeWalk u' v' :=
  hu ▸ hv ▸ p

@[simp] theorem edges_copy (p : G.EdgeWalk u v) {u' v' : V} (hu : u = u') (hv : v = v') :
    (p.copy hu hv).edges = p.edges := by
  subst u'
  subst v'
  rfl

@[simp] theorem vertices_copy (p : G.EdgeWalk u v) {u' v' : V} (hu : u = u') (hv : v = v') :
    (p.copy hu hv).vertices = p.vertices := by
  subst u'
  subst v'
  rfl

theorem start_mem_vertices (p : G.EdgeWalk u v) : u ∈ p.vertices := by
  cases p <;> exact List.mem_cons_self

private theorem start_cons_vertices_tail (p : G.EdgeWalk u v) :
    u :: p.vertices.tail = p.vertices := by
  cases p <;> rfl

theorem vertices_append (p : G.EdgeWalk u v) (q : G.EdgeWalk v w) :
    (p.append q).vertices = p.vertices ++ q.vertices.tail := by
  induction p with
  | nil => exact (start_cons_vertices_tail q).symm
  | cons _ _ _ ih => simp [append, ih]

theorem vertices_reverse (p : G.EdgeWalk u v) : p.reverse.vertices = p.vertices.reverse := by
  induction p with
  | nil => rfl
  | cons e h p ih => simp [reverse, vertices_append, vertices, ih]

theorem vertex_mem_of_incident (p : G.EdgeWalk u v) {e : E} {x : V}
    (he : e ∈ p.edges) (hx : G.Incident e x) : x ∈ p.vertices := by
  induction p with
  | nil => simp at he
  | cons a ha p ih =>
    rcases List.mem_cons.mp he with rfl | he
    · rcases ha.incident_iff.mp hx with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ p.start_mem_vertices
    · exact List.mem_cons_of_mem _ (ih he)

def first (p : G.EdgeWalk u v) (h : p.edges ≠ []) : E := p.edges.head h

theorem first_mem (p : G.EdgeWalk u v) (h : p.edges ≠ []) : p.first h ∈ p.edges :=
  List.head_mem h

theorem first_incident (p : G.EdgeWalk u v) (h : p.edges ≠ []) :
    G.Incident (p.first h) u := by
  cases p with
  | nil => exact (h rfl).elim
  | cons e he p => exact he.left

theorem eq_first_of_incident (p : G.EdgeWalk u v) (h : p.edges ≠ [])
    (hn : p.vertices.Nodup) {e : E} (he : e ∈ p.edges) (hx : G.Incident e u) :
    e = p.first h := by
  cases p with
  | nil => exact (h rfl).elim
  | cons a ha p =>
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · exact ((List.nodup_cons.mp hn).1 (p.vertex_mem_of_incident he hx)).elim

theorem reaches (p : G.EdgeWalk u v) {S : Set E} (hs : ∀ e ∈ p.edges, e ∈ S) :
    G.Reaches S u v := by
  induction p with
  | nil => exact Reaches.refl
  | cons e h p ih =>
    exact (Reaches.single (hs e List.mem_cons_self) h).trans
      (ih fun a ha => hs a (List.mem_cons_of_mem _ ha))

theorem ends_eq_of_no_edges (p : G.EdgeWalk u v) (h : p.edges = []) : u = v := by
  cases p with
  | nil => rfl
  | cons e he p => simp at h

private def lift {S : Set E} (f : ∀ d : (G.supportGraph S).Dart, {e // e ∈ S ∧ G.Joins e d.fst d.snd})
    : {u v : V} → (G.supportGraph S).Walk u v → G.EdgeWalk u v
  | _, _, .nil => .nil _
  | _, _, .cons h q =>
    let e := f ⟨(_, _), h⟩
    .cons e.val e.property.2 (lift f q)

private theorem vertices_lift {S : Set E}
    (f : ∀ d : (G.supportGraph S).Dart, {e // e ∈ S ∧ G.Joins e d.fst d.snd})
    (p : (G.supportGraph S).Walk u v) : (lift f p).vertices = p.support := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [lift, ih]

private theorem edges_lift {S : Set E}
    (f : ∀ d : (G.supportGraph S).Dart, {e // e ∈ S ∧ G.Joins e d.fst d.snd})
    (p : (G.supportGraph S).Walk u v) : (lift f p).edges = p.darts.map (fun d => (f d).val) := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [lift, ih]

/-- Every reachable pair is joined by a vertex-simple walk on the given physical
edges. In particular its edges are distinct, even if the multigraph has parallel edges. -/
theorem exists_path {S : Set E} (h : G.Reaches S u v) :
    ∃ p : G.EdgeWalk u v, p.vertices.Nodup ∧ p.edges.Nodup ∧ ∀ e ∈ p.edges, e ∈ S := by
  classical
  obtain ⟨walk⟩ := h.reachable
  let p := walk.bypass
  let f (d : (G.supportGraph S).Dart) :
      {e // e ∈ S ∧ G.Joins e d.fst d.snd} := ⟨d.adj.2.choose, d.adj.2.choose_spec⟩
  have project (d : (G.supportGraph S).Dart) :
      s(G.tail (f d).val, G.head (f d).val) = d.edge := by
    rcases (f d).property.2 with he | he
    · show s(G.tail (f d).val, G.head (f d).val) = s(d.fst, d.snd)
      rw [he.1, he.2]
    · show s(G.tail (f d).val, G.head (f d).val) = s(d.fst, d.snd)
      rw [he.1, he.2, Sym2.eq_swap]
  have hp : p.IsPath := walk.bypass_isPath
  refine ⟨lift f p, (vertices_lift f p).symm ▸ hp.support_nodup, ?_, ?_⟩
  · have mapped : ((lift f p).edges.map (fun e => s(G.tail e, G.head e))) = p.edges := by
      rw [edges_lift, List.map_map]
      exact List.map_congr_left (fun d _ => project d)
    exact List.Nodup.of_map _ (mapped.symm ▸ hp.isTrail.edges_nodup)
  · intro e he
    rw [edges_lift] at he
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp he
    exact (f d).property.1

/-- A nonempty trail contains a simple path between distinct ends, or a circuit
through the common end. For a circuit the tail of the vertex list drops the
initial occurrence of its base and retains the final occurrence. -/
theorem exists_simple (p : G.EdgeWalk u v) (hne : p.edges ≠ []) (ht : p.edges.Nodup) :
    ∃ q : G.EdgeWalk u v, q.edges ≠ [] ∧ q.edges.Nodup ∧
      (u = v → q.vertices.tail.Nodup) ∧ (u ≠ v → q.vertices.Nodup) ∧
      q.edges ⊆ p.edges := by
  classical
  by_cases huv : u = v
  · subst v
    cases p with
    | nil => exact (hne rfl).elim
    | cons e he p =>
      obtain ⟨q, hqv, hqe, hsub⟩ := exists_path (p.reaches (S := {e | e ∈ p.edges}) fun _ h => h)
      refine ⟨.cons e he q, by simp, ?_, fun _ => hqv, fun h => (h rfl).elim, ?_⟩
      · exact List.nodup_cons.mpr ⟨fun h => (List.nodup_cons.mp ht).1 (hsub e h), hqe⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub a ha)
  · obtain ⟨q, hqv, hqe, hsub⟩ := exists_path (p.reaches (S := {e | e ∈ p.edges}) fun _ h => h)
    exact ⟨q, fun h => huv (q.ends_eq_of_no_edges h), hqe, fun h => (huv h).elim, fun _ => hqv,
      by intro a ha; exact hsub a ha⟩

end EdgeWalk

/-- A strong route certificate that also permits coincident ends. A certificate
can be replaced by a simple path or a circuit using only its edges. -/
structure TrailRoute (G : Multigraph V E) (branch : Set V) (u v : V) where
  walk : G.EdgeWalk u v
  nonempty : walk.edges ≠ []
  trail : walk.edges.Nodup
  contacts : ∀ ⦃e x⦄, e ∈ walk.edges → x ∈ branch → G.Incident e x → x = u ∨ x = v

namespace TrailRoute

variable {B : Set V} {u v : V}

theorem exists_simple (r : G.TrailRoute B u v) :
    ∃ q : G.TrailRoute B u v, (u = v → q.walk.vertices.tail.Nodup) ∧
      (u ≠ v → q.walk.vertices.Nodup) ∧ q.walk.edges ⊆ r.walk.edges := by
  classical
  obtain ⟨q, hne, ht, hc, hp, hsub⟩ := r.walk.exists_simple r.nonempty r.trail
  refine ⟨⟨q, hne, ht, ?_⟩, hc, hp, hsub⟩
  intro e x ha hx hi
  exact r.contacts (hsub ha) hx hi


private def toRouteOfSimple (r : G.TrailRoute B u v) (hd : u ≠ v)
    (hs : r.walk.vertices.Nodup) : G.Route B u v := by
  let rev := r.walk.reverse
  have hn : rev.edges ≠ [] := by simpa [rev] using r.nonempty
  have hv : rev.vertices.Nodup := by simpa [rev, EdgeWalk.vertices_reverse] using hs
  refine
    { distinct := hd
      edges := {e | e ∈ r.walk.edges}
      first := r.walk.first r.nonempty
      last := rev.first hn
      first_mem := r.walk.first_mem r.nonempty
      last_mem := by simpa [rev] using rev.first_mem hn
      first_inc := r.walk.first_incident r.nonempty
      last_inc := rev.first_incident hn
      reaches := r.walk.reaches fun _ h => h
      contacts := ?_ }
  intro e x he hx hi
  rcases r.contacts he hx hi with rfl | rfl
  · exact Or.inl ⟨rfl, r.walk.eq_first_of_incident r.nonempty hs he hi⟩
  · have he' : e ∈ rev.edges := by simpa [rev] using he
    exact Or.inr ⟨rfl, rev.eq_first_of_incident hn hv he' hi⟩

noncomputable def toRoute (r : G.TrailRoute B u v) (hd : u ≠ v) : G.Route B u v :=
  r.exists_simple.choose.toRouteOfSimple hd (r.exists_simple.choose_spec.2.1 hd)

theorem toRoute_subset (r : G.TrailRoute B u v) (hd : u ≠ v) (e : E)
    (he : e ∈ (r.toRoute hd).edges) : e ∈ r.walk.edges :=
  r.exists_simple.choose_spec.2.2 he

end TrailRoute

namespace Route

noncomputable def toTrailRoute {B : Set V} {u v : V} (r : G.Route B u v) :
    G.TrailRoute B u v := by
  classical
  let h := EdgeWalk.exists_path r.reaches
  refine ⟨h.choose, fun hn => r.distinct (h.choose.ends_eq_of_no_edges hn), h.choose_spec.2.1,
    ?_⟩
  intro e x ha hx hi
  exact (r.contacts (h.choose_spec.2.2 e ha) hx hi).imp And.left And.left

/-- The selected walk for a route uses only edges of the original certificate. -/
theorem toTrailRoute_subset {B : Set V} {u v : V} (r : G.Route B u v) :
    ∀ e ∈ r.toTrailRoute.walk.edges, e ∈ r.edges :=
  (EdgeWalk.exists_path r.reaches).choose_spec.2.2

end Route

namespace TrailRoute

def single {B : Set V} {u v : V} {e : E} (h : G.Joins e u v) : G.TrailRoute B u v where
  walk := .cons e h (.nil v)
  nonempty := by simp
  trail := by simp
  contacts := by
    intro a x ha _ hx
    have he : a = e := by simpa using ha
    subst a
    exact h.incident_iff.mp hx

end TrailRoute

/-- An edge-disjoint family of strong routes, allowing loops in the source.
Each route has a simple path or circuit representative by TrailRoute.exists_simple. -/
structure TrailImmersion (G : Multigraph V E) (H : Multigraph W F) where
  vertex : V ↪ W
  route : ∀ e, H.TrailRoute (Set.range vertex) (vertex (G.tail e)) (vertex (G.head e))
  disjoint : Pairwise (fun e f => Disjoint {a | a ∈ (route e).walk.edges} {a | a ∈ (route f).walk.edges})

def StrongImmersionWithLoops (G : Multigraph V E) (H : Multigraph W F) : Prop :=
  Nonempty (G.TrailImmersion H)

namespace TrailImmersion

variable {H : Multigraph W F}

def refl (G : Multigraph V E) : G.TrailImmersion G where
  vertex := Function.Embedding.refl V
  route e := TrailRoute.single (e := e) (Or.inl ⟨rfl, rfl⟩)
  disjoint := by
    intro e f hef
    rw [Set.disjoint_left]
    intro a ha hb
    have hae : a = e := by simpa [TrailRoute.single] using ha
    have haf : a = f := by simpa [TrailRoute.single] using hb
    exact hef (hae.symm.trans haf)

noncomputable def ofImmersion (f : G.Immersion H) : G.TrailImmersion H where
  vertex := f.vertex
  route e := (f.route e).toTrailRoute
  disjoint := by
    intro e g h
    exact Set.disjoint_of_subset
      (fun a ha => (f.route e).toTrailRoute_subset a ha)
      (fun a ha => (f.route g).toTrailRoute_subset a ha)
      (f.disjoint h)

noncomputable def toImmersion (f : G.TrailImmersion H) (hl : G.Loopless) : G.Immersion H where
  vertex := f.vertex
  route e := (f.route e).toRoute (f.vertex.injective.ne (hl e))
  disjoint := by
    intro e g h
    exact Set.disjoint_of_subset
      (fun a ha => (f.route e).toRoute_subset _ a ha)
      (fun a ha => (f.route g).toRoute_subset _ a ha)
      (f.disjoint h)

/-- Replace a single step by its immersion route, oriented in the direction
the step is traversed. -/
noncomputable def replacement (f : G.TrailImmersion H) {e : E} {u v : V}
    (h : G.Joins e u v) : H.EdgeWalk (f.vertex u) (f.vertex v) := by
  classical
  by_cases hu : G.tail e = u ∧ G.head e = v
  · exact hu.1 ▸ hu.2 ▸ (f.route e).walk
  · have hv := h.resolve_left hu
    exact hv.1 ▸ hv.2 ▸ (f.route e).walk.reverse

theorem mem_replacement (f : G.TrailImmersion H) {e : E} {u v : V} {a : F}
    (h : G.Joins e u v) : a ∈ (f.replacement h).edges ↔ a ∈ (f.route e).walk.edges := by
  classical
  unfold replacement
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · rename_i hnot
    obtain ⟨rfl, rfl⟩ := h.resolve_left hnot
    simp

theorem replacement_nodup (f : G.TrailImmersion H) {e : E} {u v : V}
    (h : G.Joins e u v) : (f.replacement h).edges.Nodup := by
  classical
  unfold replacement
  split
  · rename_i h
    obtain ⟨rfl, rfl⟩ := h
    exact (f.route e).trail
  · rename_i hnot
    obtain ⟨rfl, rfl⟩ := h.resolve_left hnot
    simpa using (f.route e).trail

noncomputable def expand (f : G.TrailImmersion H) :
    {u v : V} → G.EdgeWalk u v → H.EdgeWalk (f.vertex u) (f.vertex v)
  | _, _, .nil u => .nil (f.vertex u)
  | _, _, .cons _ h p => (f.replacement h).append (f.expand p)

theorem mem_expand (f : G.TrailImmersion H) {u v : V} {p : G.EdgeWalk u v} {a : F} :
    a ∈ (f.expand p).edges ↔ ∃ e ∈ p.edges, a ∈ (f.route e).walk.edges := by
  induction p with
  | nil => simp [expand]
  | cons e h p ih =>
    simp only [expand, EdgeWalk.edges_append, List.mem_append, EdgeWalk.edges_cons, List.mem_cons,
      mem_replacement, ih]
    constructor
    · rintro (ha | ⟨g, hg, ha⟩)
      · exact ⟨e, Or.inl rfl, ha⟩
      · exact ⟨g, Or.inr hg, ha⟩
    · rintro ⟨g, rfl | hg, ha⟩
      · exact Or.inl ha
      · exact Or.inr ⟨g, hg, ha⟩

theorem expand_nodup (f : G.TrailImmersion H) {u v : V} {p : G.EdgeWalk u v} (hn : p.edges.Nodup) :
    (f.expand p).edges.Nodup := by
  induction p with
  | nil => simp [expand]
  | cons e h p ih =>
    rw [EdgeWalk.edges_cons, List.nodup_cons] at hn
    rw [expand, EdgeWalk.edges_append, List.nodup_append]
    refine ⟨f.replacement_nodup h, ih hn.2, ?_⟩
    intro a ha b hb heq
    subst b
    obtain ⟨g, hg, ha'⟩ := f.mem_expand.mp hb
    have heg : e ≠ g := fun he => hn.1 (he ▸ hg)
    exact Set.disjoint_left.mp (f.disjoint heg) (f.mem_replacement h |>.mp ha) ha'

theorem expand_nonempty (f : G.TrailImmersion H) {u v : V} {p : G.EdgeWalk u v}
    (hp : p.edges ≠ []) : (f.expand p).edges ≠ [] := by
  intro hn
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil p.edges hp
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (f.route e).nonempty
  have hm := f.mem_expand.mpr ⟨e, he, ha⟩
  rw [hn] at hm
  exact List.not_mem_nil hm

theorem incident_of_contact (f : G.TrailImmersion H) {a : F} {e : E} {x : V}
    (ha : a ∈ (f.route e).walk.edges) (hi : H.Incident a (f.vertex x)) : G.Incident e x := by
  rcases (f.route e).contacts ha ⟨x, rfl⟩ hi with h | h
  · exact Or.inl (f.vertex.injective h).symm
  · exact Or.inr (f.vertex.injective h).symm

variable {K : Multigraph X I}

/-- Compose strong immersions by substituting the edge-disjoint trails. -/
noncomputable def trans (f : G.TrailImmersion H) (g : H.TrailImmersion K) :
    G.TrailImmersion K where
  vertex := f.vertex.trans g.vertex
  route e :=
    { walk := g.expand (f.route e).walk
      nonempty := g.expand_nonempty (f.route e).nonempty
      trail := g.expand_nodup (f.route e).trail
      contacts := by
        intro a x ha hx hi
        obtain ⟨v, rfl⟩ := hx
        obtain ⟨b, hb, ha'⟩ := g.mem_expand.mp ha
        rcases (f.route e).contacts hb ⟨v, rfl⟩ (g.incident_of_contact ha' hi) with h | h
        · exact Or.inl (congrArg g.vertex h)
        · exact Or.inr (congrArg g.vertex h) }
  disjoint := by
    intro e e' h
    rw [Set.disjoint_left]
    intro a ha ha'
    obtain ⟨b, hb, hab⟩ := g.mem_expand.mp ha
    obtain ⟨b', hb', hab'⟩ := g.mem_expand.mp ha'
    have hne : b ≠ b' := fun h' => Set.disjoint_left.mp (f.disjoint h) hb (h' ▸ hb')
    exact Set.disjoint_left.mp (g.disjoint hne) hab hab'

theorem exists_simple (f : G.TrailImmersion H) :
    ∃ g : G.TrailImmersion H, g.vertex = f.vertex ∧
      ∀ e, (G.tail e = G.head e → (g.route e).walk.vertices.tail.Nodup) ∧
        (G.tail e ≠ G.head e → (g.route e).walk.vertices.Nodup) := by
  classical
  choose q hclosed hopen hsub using fun e => (f.route e).exists_simple
  let g : G.TrailImmersion H :=
    ⟨f.vertex, q, fun _ _ h => Set.disjoint_of_subset (hsub _) (hsub _) (f.disjoint h)⟩
  exact ⟨g, rfl, fun e => ⟨(fun h => hclosed e (congrArg f.vertex h)),
    (fun h => hopen e (f.vertex.injective.ne h))⟩⟩

end TrailImmersion


/-- The extension to loops agrees with the original relation on loopless sources. -/
theorem strongImmersionWithLoops_iff {H : Multigraph W F} (hl : G.Loopless) :
    G.StrongImmersionWithLoops H ↔ G.StrongImmersion H :=
  ⟨fun h => ⟨h.some.toImmersion hl⟩, fun h => ⟨TrailImmersion.ofImmersion h.some⟩⟩

end ImmersionAssembly.Multigraph
