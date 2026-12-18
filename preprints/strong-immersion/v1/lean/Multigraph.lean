import Mathlib

namespace ImmersionAssembly

/-- Edges have their own identities, so different edges may have the same endpoints.
The orientation of the endpoint pair only serves to name the two ends. -/
structure Multigraph (V E : Type*) where
  ends : E → V × V

namespace Multigraph

variable {V E W F X I : Type*}

def tail (G : Multigraph V E) (e : E) : V := (G.ends e).1

def head (G : Multigraph V E) (e : E) : V := (G.ends e).2

def Loopless (G : Multigraph V E) : Prop := ∀ e, G.tail e ≠ G.head e

def Joins (G : Multigraph V E) (e : E) (u v : V) : Prop :=
  (G.tail e = u ∧ G.head e = v) ∨ (G.tail e = v ∧ G.head e = u)

def Incident (G : Multigraph V E) (e : E) (v : V) : Prop :=
  G.tail e = v ∨ G.head e = v

variable {G : Multigraph V E}

theorem Joins.symm {e u v} (h : G.Joins e u v) : G.Joins e v u := Or.symm h

theorem Joins.left {e u v} (h : G.Joins e u v) : G.Incident e u :=
  h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)

theorem Joins.right {e u v} (h : G.Joins e u v) : G.Incident e v := h.symm.left

theorem Joins.incident_iff {e u v x} (h : G.Joins e u v) :
    G.Incident e x ↔ x = u ∨ x = v := by
  rcases h with h | h <;> simp [Incident, h.1, h.2, eq_comm, or_comm]

/-- Reachability using only the given edge set. -/
def Reaches (G : Multigraph V E) (S : Set E) : V → V → Prop :=
  Relation.ReflTransGen (fun u v => ∃ e ∈ S, G.Joins e u v)

namespace Reaches

variable {S T : Set E} {u v w : V}

theorem refl : G.Reaches S u u := Relation.ReflTransGen.refl

theorem single {e : E} (he : e ∈ S) (h : G.Joins e u v) : G.Reaches S u v :=
  Relation.ReflTransGen.single ⟨e, he, h⟩

theorem trans (p : G.Reaches S u v) (q : G.Reaches S v w) : G.Reaches S u w :=
  Relation.ReflTransGen.trans p q

theorem mono (p : G.Reaches S u v) (hst : S ⊆ T) : G.Reaches T u v :=
  Relation.ReflTransGen.mono (fun _ _ ⟨e, he, hj⟩ => ⟨e, hst he, hj⟩) _ _ p

theorem symm (p : G.Reaches S u v) : G.Reaches S v u := by
  induction p with
  | refl => exact refl
  | tail _ step ih =>
    obtain ⟨e, he, hj⟩ := step
    exact (single he hj.symm).trans ih

/-- Replace a walk's edges by walks in another graph. -/
theorem substitute {H : Multigraph W F} {T : Set F} (p : G.Reaches S u v) (φ : V → W)
    (step : ∀ ⦃e⦄, e ∈ S → H.Reaches T (φ (G.tail e)) (φ (G.head e))) :
    H.Reaches T (φ u) (φ v) := by
  induction p with
  | refl => exact refl
  | tail _ h ih =>
    obtain ⟨e, he, hj⟩ := h
    rcases hj with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact ih.trans (by simpa only [hl, hr] using step he)
    · exact ih.trans (by simpa only [hl, hr] using (step he).symm)

end Reaches

/-- A certificate for a route between distinct branch vertices. The used edges
connect the ends, and the prescribed edges are the only contacts with branch
vertices. Taking a simple path in the edge set preserves these contacts. -/
structure Route (G : Multigraph V E) (branch : Set V) (u v : V) where
  distinct : u ≠ v
  edges : Set E
  first : E
  last : E
  first_mem : first ∈ edges
  last_mem : last ∈ edges
  first_inc : G.Incident first u
  last_inc : G.Incident last v
  reaches : G.Reaches edges u v
  contacts : ∀ ⦃e x⦄, e ∈ edges → x ∈ branch → G.Incident e x →
    (x = u ∧ e = first) ∨ (x = v ∧ e = last)

namespace Route

variable {B : Set V} {u v : V}

theorem at_first (p : G.Route B u v) (hu : u ∈ B)
    {e : E} (he : e ∈ p.edges) (hi : G.Incident e u) : e = p.first :=
  ((p.contacts he hu hi).resolve_right (fun h => p.distinct h.1)).2

theorem at_last (p : G.Route B u v) (hv : v ∈ B)
    {e : E} (he : e ∈ p.edges) (hi : G.Incident e v) : e = p.last :=
  ((p.contacts he hv hi).resolve_left (fun h => p.distinct h.1.symm)).2

def single {e : E} (h : G.Joins e u v) (hne : u ≠ v) : G.Route B u v where
  distinct := hne
  edges := {e}
  first := e
  last := e
  first_mem := rfl
  last_mem := rfl
  first_inc := h.left
  last_inc := h.right
  reaches := .single rfl h
  contacts := by
    intro _ _ he _ hi
    obtain rfl := Set.mem_singleton_iff.mp he
    exact (h.incident_iff.mp hi).imp (fun hu => ⟨hu, rfl⟩) (fun hv => ⟨hv, rfl⟩)

end Route

/-- An edge-disjoint family of strong routes for a loopless source graph. -/
structure Immersion (G : Multigraph V E) (H : Multigraph W F) where
  vertex : V ↪ W
  route : ∀ e, H.Route (Set.range vertex) (vertex (G.tail e)) (vertex (G.head e))
  disjoint : Pairwise (fun e f => Disjoint (route e).edges (route f).edges)

def StrongImmersion (G : Multigraph V E) (H : Multigraph W F) : Prop :=
  Nonempty (G.Immersion H)

namespace Immersion

def refl (G : Multigraph V E) (hl : G.Loopless) : G.Immersion G where
  vertex := Function.Embedding.refl V
  route e := Route.single (e := e) (Or.inl ⟨rfl, rfl⟩) (hl e)
  disjoint := fun _ _ h => Set.disjoint_singleton.mpr h

variable {H : Multigraph W F} {K : Multigraph X I}

/-- The edge of the replacement route incident to the image of a given end. -/
noncomputable def endEdge (g : H.Immersion K) (e : F) (x : W) : I := by
  classical
  exact if H.tail e = x then (g.route e).first else (g.route e).last

theorem endEdge_spec (g : H.Immersion K) {e : F} {x : W} (hx : H.Incident e x) :
    g.endEdge e x ∈ (g.route e).edges ∧ K.Incident (g.endEdge e x) (g.vertex x) := by
  classical
  by_cases h : H.tail e = x
  · subst x
    simpa [endEdge] using ⟨(g.route e).first_mem, (g.route e).first_inc⟩
  · obtain rfl := hx.resolve_left h
    simpa [endEdge, h] using ⟨(g.route e).last_mem, (g.route e).last_inc⟩

theorem incident_of_contact (g : H.Immersion K) {e : F} {f : I} {x : W}
    (hf : f ∈ (g.route e).edges) (hx : K.Incident f (g.vertex x)) : H.Incident e x := by
  rcases (g.route e).contacts hf ⟨x, rfl⟩ hx with h | h
  · exact Or.inl (g.vertex.injective h.1).symm
  · exact Or.inr (g.vertex.injective h.1).symm

theorem contact_eq_endEdge (g : H.Immersion K) (hl : H.Loopless) {e : F} {f : I} {x : W}
    (hf : f ∈ (g.route e).edges) (hx : K.Incident f (g.vertex x)) : f = g.endEdge e x := by
  rcases (g.route e).contacts hf ⟨x, rfl⟩ hx with h | h
  · obtain rfl := g.vertex.injective h.1
    simpa [endEdge] using h.2
  · obtain rfl := g.vertex.injective h.1
    simpa [endEdge, hl e] using h.2

/-- Substitute every edge of a route by its own route, using physical edge
identity to track disjointness and incidence at each branch vertex. -/
noncomputable def trans (f : G.Immersion H) (g : H.Immersion K) (hl : H.Loopless) :
    G.Immersion K where
  vertex := f.vertex.trans g.vertex
  route e :=
    let p := f.route e
    let fst := g.endEdge p.first (f.vertex (G.tail e))
    let lst := g.endEdge p.last (f.vertex (G.head e))
    { distinct := fun h => p.distinct (g.vertex.injective h)
      edges := ⋃ a ∈ p.edges, (g.route a).edges
      first := fst
      last := lst
      first_mem := Set.mem_iUnion₂.mpr ⟨p.first, p.first_mem, (g.endEdge_spec p.first_inc).1⟩
      last_mem := Set.mem_iUnion₂.mpr ⟨p.last, p.last_mem, (g.endEdge_spec p.last_inc).1⟩
      first_inc := (g.endEdge_spec p.first_inc).2
      last_inc := (g.endEdge_spec p.last_inc).2
      reaches := p.reaches.substitute g.vertex (fun a ha =>
        (g.route a).reaches.mono (fun _ hx => Set.mem_iUnion₂.mpr ⟨a, ha, hx⟩))
      contacts := by
        intro a x ha hx hi
        obtain ⟨v, rfl⟩ := hx
        obtain ⟨b, hb, hab⟩ := Set.mem_iUnion₂.mp ha
        rcases p.contacts hb ⟨v, rfl⟩ (g.incident_of_contact hab hi) with h | h
        · obtain ⟨hv, rfl⟩ := h
          exact Or.inl ⟨congrArg g.vertex hv, by simpa only [fst, lst, hv] using g.contact_eq_endEdge hl hab hi⟩
        · obtain ⟨hv, rfl⟩ := h
          exact Or.inr ⟨congrArg g.vertex hv, by simpa only [fst, lst, hv] using g.contact_eq_endEdge hl hab hi⟩ }
  disjoint := by
    intro e e' he
    rw [Set.disjoint_left]
    intro a ha ha'
    obtain ⟨b, hb, hab⟩ := Set.mem_iUnion₂.mp ha
    obtain ⟨b', hb', hab'⟩ := Set.mem_iUnion₂.mp ha'
    have hne : b ≠ b' := fun h => Set.disjoint_left.mp (f.disjoint he) hb (h ▸ hb')
    exact Set.disjoint_left.mp (g.disjoint hne) hab hab'

end Immersion

theorem StrongImmersion.trans {H : Multigraph W F} {K : Multigraph X I}
    (h : G.StrongImmersion H) (h' : H.StrongImmersion K) (hl : H.Loopless) :
    G.StrongImmersion K :=
  ⟨h.some.trans h'.some hl⟩

end Multigraph
end ImmersionAssembly
