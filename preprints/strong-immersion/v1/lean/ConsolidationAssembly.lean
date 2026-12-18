import EdgeReservation
import Multigraph

namespace ImmersionAssembly.Multigraph

variable {V E W : Type*} {G : Multigraph V E}

/-- Consolidation preserves precisely the edges whose endpoints are in
different fibers. In particular, an edge joining two peripheral vertices
keeps one physical edge identity. -/
def TorsoEdge (G : Multigraph V E) (π : V → W) :=
  {e : E // π (G.tail e) ≠ π (G.head e)}

def torso (G : Multigraph V E) (π : V → W) : Multigraph W (G.TorsoEdge π) :=
  ⟨fun e => (π (G.tail e.val), π (G.head e.val))⟩

theorem torso_loopless (G : Multigraph V E) (π : V → W) : (G.torso π).Loopless :=
  fun e => e.property

def expandedEdges {π : V → W} (S : Set (G.TorsoEdge π))
    (tailArm headArm : G.TorsoEdge π → Set E) : Set E :=
  Subtype.val '' S ∪ ⋃ e ∈ S, tailArm e ∪ headArm e

/-- Expand a torso walk along its original edges and the two attachments
at each edge, using zero-length attachments for retained vertices when
appropriate. The representative and attachments may depend on the route. -/
theorem expand_torso_walk {π : V → W} {S : Set (G.TorsoEdge π)} {u v : W}
    (walk : (G.torso π).Reaches S u v) (representative : W → V)
    (tailArm headArm : G.TorsoEdge π → Set E)
    (tailReach : ∀ e ∈ S, G.Reaches (tailArm e) (representative (π (G.tail e.val))) (G.tail e.val))
    (headReach : ∀ e ∈ S, G.Reaches (headArm e) (G.head e.val) (representative (π (G.head e.val)))) :
    G.Reaches (expandedEdges S tailArm headArm) (representative u) (representative v) := by
  apply walk.substitute representative
  intro e he
  let used := expandedEdges S tailArm headArm
  have ht : G.Reaches used (representative (π (G.tail e.val))) (G.tail e.val) :=
    (tailReach e he).mono (fun a ha => Or.inr (Set.mem_iUnion₂.mpr ⟨e, he, Or.inl ha⟩))
  have hm : G.Reaches used (G.tail e.val) (G.head e.val) :=
    Reaches.single (Or.inl (Set.mem_image_of_mem _ he)) (Or.inl ⟨rfl, rfl⟩)
  have hh : G.Reaches used (G.head e.val) (representative (π (G.head e.val))) :=
    (headReach e he).mono (fun a ha => Or.inr (Set.mem_iUnion₂.mpr ⟨e, he, Or.inr ha⟩))
  exact ht.trans (hm.trans hh)

variable {X I : Type*} {H : Multigraph X I}

/-- Assemble a root-torso comparison and the replacements in its sides.
For each source edge, the route certificate comes from the relevant
expansion or matched side. The support equation ensures that torso
edges are accounted for once, including edges between two sides. -/
def stitchTorso (vertex : X ↪ V)
    (route : ∀ e, G.Route (Set.range vertex) (vertex (H.tail e)) (vertex (H.head e)))
    (π : V → W) (outer : I → Set E) (inner : W → I → Set E)
    (edge_use : ∀ e, (route e).edges = outer e ∪ ⋃ p, inner p e)
    (outer_torso : ∀ e, outer e ⊆ {a | π (G.tail a) ≠ π (G.head a)})
    (inner_side : ∀ p e, inner p e ⊆ {a | π (G.tail a) = p ∧ π (G.head a) = p})
    (outer_disjoint : Pairwise (fun e f => Disjoint (outer e) (outer f)))
    (inner_disjoint : ∀ p, Pairwise (fun e f => Disjoint (inner p e) (inner p f))) :
    H.Immersion G where
  vertex := vertex
  route := route
  disjoint := by
    have separate (p : W) : Disjoint {a : E | π (G.tail a) ≠ π (G.head a)}
        {a | π (G.tail a) = p ∧ π (G.head a) = p} := by
      rw [Set.disjoint_left]
      exact fun _ h h' => h (h'.1.trans h'.2.symm)
    have sides : Pairwise (fun p q : W => Disjoint {a : E | π (G.tail a) = p ∧ π (G.head a) = p}
        {a | π (G.tail a) = q ∧ π (G.head a) = q}) := by
      intro p q hpq
      rw [Set.disjoint_left]
      exact fun _ h h' => hpq (h.1.symm.trans h'.1)
    have reservations := stitch_reservations_disjoint _ _ outer inner
      outer_torso inner_side outer_disjoint inner_disjoint separate sides
    intro e f hef
    rw [edge_use, edge_use]
    exact reservations hef

end ImmersionAssembly.Multigraph
