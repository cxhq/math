import Multigraph

namespace ImmersionAssembly.Multigraph

variable {V E W F ι : Type*} {G : Multigraph V E} {H : Multigraph W F}

/-- A subgraph with specified vertex and edge sets. Two parts may share vertices
while keeping disjoint edge sets. -/
structure Part (G : Multigraph V E) where
  vertices : Set V
  edges : Set E
  tail_mem : ∀ ⦃e⦄, e ∈ edges → G.tail e ∈ vertices
  head_mem : ∀ ⦃e⦄, e ∈ edges → G.head e ∈ vertices

namespace Route

/-- Change the names of the endpoints without changing the route. -/
def copy {B : Set V} {u v u' v' : V} (p : G.Route B u v)
    (hu : u = u') (hv : v = v') : G.Route B u' v' := hu ▸ hv ▸ p

@[simp] theorem copy_edges {B : Set V} {u v u' v' : V} (p : G.Route B u v)
    (hu : u = u') (hv : v = v') : (p.copy hu hv).edges = p.edges := by
  subst u'
  subst v'
  rfl

@[simp] theorem copy_first {B : Set V} {u v u' v' : V} (p : G.Route B u v)
    (hu : u = u') (hv : v = v') : (p.copy hu hv).first = p.first := by
  subst u'
  subst v'
  rfl

@[simp] theorem copy_last {B : Set V} {u v u' v' : V} (p : G.Route B u v)
    (hu : u = u') (hv : v = v') : (p.copy hu hv).last = p.last := by
  subst u'
  subst v'
  rfl

end Route

namespace Part

def graph (A : G.Part) : Multigraph A.vertices A.edges where
  ends e := (⟨G.tail e, A.tail_mem e.property⟩, ⟨G.head e, A.head_mem e.property⟩)

theorem graph_loopless (A : G.Part) (hG : G.Loopless) : A.graph.Loopless :=
  fun e h => hG e (congrArg Subtype.val h)

theorem incident_iff (A : H.Part) {e : A.edges} {x : A.vertices} :
    A.graph.Incident e x ↔ H.Incident e.val x.val := by
  simp [Incident, graph, tail, head, Subtype.ext_iff]

theorem reaches_image (A : H.Part) {S : Set A.edges} {u v : A.vertices}
    (p : A.graph.Reaches S u v) : H.Reaches (Subtype.val '' S) u.val v.val := by
  apply p.substitute Subtype.val
  intro e he
  exact Reaches.single (Set.mem_image_of_mem _ he) (Or.inl ⟨rfl, rfl⟩)

/-- The subgraph inclusion, preserving every physical edge. -/
def inclusion (A : G.Part) (hG : G.Loopless) : A.graph.Immersion G where
  vertex := Function.Embedding.subtype _
  route e := Route.single (e := e.val) (Or.inl ⟨rfl, rfl⟩) (hG e.val)
  disjoint := fun _ _ h => Set.disjoint_singleton.mpr (fun he => h (Subtype.ext he))

/-- Use a route of a part in the whole graph. The contact hypothesis says that
each global branch vertex in the part is already a branch vertex of the part. -/
def liftRoute (A : H.Part) {B : Set A.vertices} {C : Set W} {u v : A.vertices}
    (p : A.graph.Route B u v) (includeBranch : ∀ x : A.vertices, x.val ∈ C → x ∈ B) :
    H.Route C u.val v.val where
  distinct h := p.distinct (Subtype.ext h)
  edges := Subtype.val '' p.edges
  first := p.first.val
  last := p.last.val
  first_mem := Set.mem_image_of_mem _ p.first_mem
  last_mem := Set.mem_image_of_mem _ p.last_mem
  first_inc := A.incident_iff.mp p.first_inc
  last_inc := A.incident_iff.mp p.last_inc
  reaches := A.reaches_image p.reaches
  contacts := by
    rintro e x ⟨a, ha, rfl⟩ hx hi
    have hmem : x ∈ A.vertices := hi.elim
      (fun h => h ▸ A.tail_mem a.property) (fun h => h ▸ A.head_mem a.property)
    rcases p.contacts ha (includeBranch ⟨x, hmem⟩ hx) (A.incident_iff.mpr hi) with h | h
    · exact Or.inl ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩
    · exact Or.inr ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩

end Part

/-- Assemble the segment comparisons of Proposition 5.8. The compatibility
conditions handle shared boundary vertices, including branch vertices that
are visible from both adjacent parts. -/
noncomputable def glueParts
    (source : ι → G.Part) (host : ι → H.Part)
    (part : E → ι) (edge_cover : ∀ e, e ∈ (source (part e)).edges)
    (vertex_cover : ∀ v, ∃ i, v ∈ (source i).vertices)
    (localImmersion : ∀ i, (source i).graph.Immersion (host i).graph)
    (φ : V → W)
    (agree : ∀ i (v : (source i).vertices), ((localImmersion i).vertex v).val = φ v.val)
    (image_local : ∀ i v, φ v ∈ (host i).vertices → v ∈ (source i).vertices)
    (edge_separate : Pairwise (fun i j => Disjoint (host i).edges (host j).edges)) :
    G.Immersion H := by
  let vertex : V ↪ W := ⟨φ, by
    intro u v huv
    obtain ⟨i, hui⟩ := vertex_cover u
    have hvi : v ∈ (source i).vertices := image_local i v
      (huv ▸ (agree i ⟨u, hui⟩) ▸ ((localImmersion i).vertex ⟨u, hui⟩).property)
    have hloc : (localImmersion i).vertex ⟨u, hui⟩ = (localImmersion i).vertex ⟨v, hvi⟩ :=
      Subtype.ext ((agree i ⟨u, hui⟩).trans (huv.trans (agree i ⟨v, hvi⟩).symm))
    exact congrArg Subtype.val ((localImmersion i).vertex.injective hloc)⟩
  have branch (i : ι) (x : (host i).vertices) (hx : x.val ∈ Set.range vertex) :
      x ∈ Set.range (localImmersion i).vertex := by
    obtain ⟨v, hv⟩ := hx
    change φ v = x.val at hv
    have hm : v ∈ (source i).vertices := image_local i v (hv ▸ x.property)
    exact ⟨⟨v, hm⟩, Subtype.ext ((agree i _).trans hv)⟩
  let route (e : E) : H.Route (Set.range vertex) (vertex (G.tail e)) (vertex (G.head e)) := by
    let i := part e
    let localEdge : (source i).edges := ⟨e, edge_cover e⟩
    have tail_eq : ((localImmersion i).vertex ((source i).graph.tail localEdge)).val =
        vertex (G.tail e) := agree i _
    have head_eq : ((localImmersion i).vertex ((source i).graph.head localEdge)).val =
        vertex (G.head e) := agree i _
    exact ((host i).liftRoute ((localImmersion i).route localEdge) (branch i)).copy
      tail_eq head_eq
  have route_edges (e : E) : (route e).edges =
      Subtype.val '' ((localImmersion (part e)).route ⟨e, edge_cover e⟩).edges :=
    Route.copy_edges _ _ _
  have separate (i j : ι) (e : (source i).edges) (f : (source j).edges) (hne : e.val ≠ f.val) :
      Disjoint (Subtype.val '' ((localImmersion i).route e).edges)
        (Subtype.val '' ((localImmersion j).route f).edges) := by
    rw [Set.disjoint_left]
    rintro a ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, h⟩
    by_cases same : i = j
    · subst j
      exact Set.disjoint_left.mp ((localImmersion i).disjoint (fun he => hne (congrArg Subtype.val he)))
        ha₁ (Subtype.ext h ▸ ha₂)
    · exact Set.disjoint_left.mp (edge_separate same) a₁.property (h ▸ a₂.property)
  refine ⟨vertex, route, ?_⟩
  intro e f hef
  rw [route_edges, route_edges]
  exact separate (part e) (part f) ⟨e, edge_cover e⟩ ⟨f, edge_cover f⟩ hef

namespace Part

theorem incident_vertex (A : G.Part) {e : E} (he : e ∈ A.edges) {v : V}
    (hi : G.Incident e v) : v ∈ A.vertices :=
  hi.elim (fun h => h ▸ A.tail_mem he) (fun h => h ▸ A.head_mem he)

end Part

section GluePartEnds

variable (source : ι → G.Part) (host : ι → H.Part)
    (part : E → ι) (edge_cover : ∀ e, e ∈ (source (part e)).edges)
    (vertex_cover : ∀ v, ∃ i, v ∈ (source i).vertices)
    (localImmersion : ∀ i, (source i).graph.Immersion (host i).graph)
    (φ : V → W)
    (agree : ∀ i (v : (source i).vertices), ((localImmersion i).vertex v).val = φ v.val)
    (image_local : ∀ i v, φ v ∈ (host i).vertices → v ∈ (source i).vertices)
    (edge_separate : Pairwise (fun i j => Disjoint (host i).edges (host j).edges))

theorem glueParts_vertex (v : V) :
    (glueParts source host part edge_cover vertex_cover localImmersion φ agree image_local
      edge_separate).vertex v = φ v := rfl

/-- At each original incidence, the endpoint edge of the assembled route
is exactly the endpoint edge named by the comparison in its part. -/
theorem glueParts_endEdge (e : E) (x : V) (hx : G.Incident e x) :
    (glueParts source host part edge_cover vertex_cover localImmersion φ agree image_local
      edge_separate).endEdge e x =
        ((localImmersion (part e)).endEdge ⟨e, edge_cover e⟩
          ⟨x, (source (part e)).incident_vertex (edge_cover e) hx⟩).val := by
  classical
  unfold Immersion.endEdge
  unfold glueParts
  dsimp only
  have eq : (source (part e)).graph.tail ⟨e, edge_cover e⟩ =
      (⟨x, (source (part e)).incident_vertex (edge_cover e) hx⟩ : (source (part e)).vertices) ↔
        G.tail e = x := Subtype.ext_iff
  by_cases tail : G.tail e = x
  · rw [if_pos tail, if_pos (eq.mpr tail), Route.copy_first]
    rfl
  · rw [if_neg tail, if_neg (fun h => tail (eq.mp h)), Route.copy_last]
    rfl

end GluePartEnds

end ImmersionAssembly.Multigraph
