import MarkedHypergraph

namespace ImmersionAssembly.MarkedHypergraph

variable {Q : Type*} {rank : ℕ} {G H : MarkedHypergraph Q rank}

/-- In a free patch, a grouping is specified by the partition of its ends
into complete components. The finite end type contains even isolated ends. -/
abbrev Grouping (H : MarkedHypergraph Q rank) (e : Fin H.edges) :=
  Setoid {v : Fin H.vertices // v ∈ H.ends e}

/-- Adjacency in the union of the chosen groupings of the unused hyperedges.
All vertices of the hypergraph are included, including isolated vertices. -/
def realizationAdj (H : MarkedHypergraph Q rank) (used : Set (Fin H.edges))
    (groups : ∀ e, H.Grouping e) (x y : Fin H.vertices) : Prop :=
  x ≠ y ∧ ∃ e ∉ used, ∃ (hx : x ∈ H.ends e) (hy : y ∈ H.ends e),
    (groups e).r ⟨x, hx⟩ ⟨y, hy⟩

/-- A realizable expansion in the free, rootless, all-marked case of
Graph Minors IV, Section 7. Every source vertex is assigned an exact
component of the graph realized by grouping the unused host edges. -/
structure FreeSimulation [Preorder Q] (G H : MarkedHypergraph Q rank) where
  edge : Fin G.edges ↪ Fin H.edges
  cluster : Fin G.vertices → Set (Fin H.vertices)
  nonempty : ∀ u, (cluster u).Nonempty
  disjoint : Pairwise (fun u v => Disjoint (cluster u) (cluster v))
  labels : ∀ e, G.label e ≤ H.label (edge e)
  arity : ∀ e, (G.ends e).length = (H.ends (edge e)).length
  march : ∀ e (i : ℕ) (hi : i < (G.ends e).length) (hj : i < (H.ends (edge e)).length),
    (H.ends (edge e))[i] ∈ cluster (G.ends e)[i]
  grouping : ∀ e, H.Grouping e
  component : ∀ u x, x ∈ cluster u → ∀ y, y ∈ cluster u ↔
    Relation.ReflTransGen (H.realizationAdj (Set.range edge) grouping) x y

namespace FreeSimulation

variable [Preorder Q]

/-- Forget the grouping choices of a realizable expansion. Its component
paths remain inside the corresponding collapse clusters. -/
def toCollapse (sim : FreeSimulation G H) : Collapse G H where
  edge := sim.edge
  cluster := sim.cluster
  nonempty := sim.nonempty
  disjoint := sim.disjoint
  labels := sim.labels
  positions e := List.forall₂_of_length_eq_of_get (sim.arity e) (sim.march e)
  connected u x y := by
    have walk {z : Fin H.vertices}
        (path : Relation.ReflTransGen (H.realizationAdj (Set.range sim.edge) sim.grouping) x.val z)
        (hz : z ∈ sim.cluster u) :
        Relation.ReflTransGen (fun a b : sim.cluster u => H.Adjacent a.val b.val) x ⟨z, hz⟩ := by
      induction path with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b initial step ih =>
          have ha : a ∈ sim.cluster u := (sim.component u x.val x.property a).mpr initial
          obtain ⟨_, e, _, he, hf, _⟩ := step
          exact (ih ha).tail ⟨e, he, hf⟩
    exact walk ((sim.component u x.val x.property y.val).mp y.property) y.property

end FreeSimulation

namespace Collapse

variable [Preorder Q] (c : Collapse G H)

private theorem source_of_host_end (e : Fin G.edges) {x : Fin H.vertices}
    (hx : x ∈ H.ends (c.edge e)) :
    ∃ i : Fin (G.ends e).length, x ∈ c.cluster ((G.ends e).get i) ∧
      (H.ends (c.edge e)).get (i.cast (c.positions e).length_eq) = x := by
  obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
  let j : Fin (G.ends e).length := ⟨i, (c.positions e).length_eq ▸ hi⟩
  have port := (c.positions e).get j.isLt hi
  change (H.ends (c.edge e))[i] ∈ c.cluster ((G.ends e).get j) at port
  exact ⟨j, hxi ▸ port, hxi⟩

/-- Distinct ends of a selected edge lie in distinct clusters. Hence each
selected hyperedge intersects any single cluster in at most one vertex. -/
theorem selected_edge_ends_eq (e : Fin G.edges) (u : Fin G.vertices)
    {x y : Fin H.vertices} (hx : x ∈ H.ends (c.edge e)) (hy : y ∈ H.ends (c.edge e))
    (hxu : x ∈ c.cluster u) (hyu : y ∈ c.cluster u) : x = y := by
  obtain ⟨i, hxi, eqX⟩ := c.source_of_host_end e hx
  obtain ⟨j, hyj, eqY⟩ := c.source_of_host_end e hy
  have equalCluster {v : Fin G.vertices} {z : Fin H.vertices} (h : z ∈ c.cluster v)
      (hu : z ∈ c.cluster u) : v = u := by
    by_contra diff
    exact Set.disjoint_left.mp (c.disjoint diff) h hu
  have sameEnd : (G.ends e).get i = (G.ends e).get j :=
    (equalCluster hxi hxu).trans (equalCluster hyj hyu).symm
  have sameIndex : i = j := ((G.distinct e).getEquiv).injective (Subtype.ext sameEnd)
  exact eqX.symm.trans (sameIndex ▸ eqY)

private abbrev grouped (e : Fin H.edges) : H.Grouping e where
  r x y := x = y ∨ ∃ u, x.val ∈ c.cluster u ∧ y.val ∈ c.cluster u
  iseqv :=
    { refl := fun x => Or.inl rfl
      symm := by
        rintro x y (same | ⟨u, hx, hy⟩)
        · exact Or.inl same.symm
        · exact Or.inr ⟨u, hy, hx⟩
      trans := by
        rintro x y z (rfl | ⟨u, hx, hy⟩) next
        · exact next
        rcases next with rfl | ⟨v, hv, hz⟩
        · exact Or.inr ⟨u, hx, hy⟩
        have same : u = v := by
          by_contra diff
          exact Set.disjoint_left.mp (c.disjoint diff) hy hv
        exact Or.inr ⟨u, hx, same.symm ▸ hz⟩ }

private theorem stays_in_cluster {u : Fin G.vertices} {x y : Fin H.vertices}
    (hx : x ∈ c.cluster u) (adj : H.realizationAdj (Set.range c.edge) c.grouped x y) :
    y ∈ c.cluster u := by
  obtain ⟨different, e, _, he, hf, group⟩ := adj
  rcases group with same | ⟨v, hv, hw⟩
  · exact (different (congrArg Subtype.val same)).elim
  have same : u = v := by
    by_contra diff
    exact Set.disjoint_left.mp (c.disjoint diff) hx hv
  exact same.symm ▸ hw

private theorem realized_step {u : Fin G.vertices} (x y : c.cluster u)
    (adj : H.Adjacent x.val y.val) :
    Relation.ReflTransGen (H.realizationAdj (Set.range c.edge) c.grouped) x.val y.val := by
  by_cases same : x.val = y.val
  · rw [same]
  obtain ⟨e, hx, hy⟩ := adj
  have unused : e ∉ Set.range c.edge := by
    rintro ⟨f, rfl⟩
    exact same (c.selected_edge_ends_eq f u hx hy x.property y.property)
  exact Relation.ReflTransGen.single ⟨same, e, unused, hx, hy, Or.inr ⟨u, x.property, y.property⟩⟩

/-- The collapse itself determines compatible free groupings on unused
host edges. The realized graph recovers every branch as an exact component. -/
def toFreeSimulation : FreeSimulation G H where
  edge := c.edge
  cluster := c.cluster
  nonempty := c.nonempty
  disjoint := c.disjoint
  labels := c.labels
  arity e := (c.positions e).length_eq
  march e _ hi hj := (c.positions e).get hi hj
  grouping := c.grouped
  component u x hx y := by
    constructor
    · intro hy
      exact Relation.ReflTransGen.lift' Subtype.val (fun a b h => c.realized_step a b h) _ _
        (c.connected u ⟨x, hx⟩ ⟨y, hy⟩)
    · intro path
      induction path with
      | refl => exact hx
      | tail _ step ih => exact c.stays_in_cluster ih step

end Collapse

/-- Marked collapses and free all-marked rootless patchwork simulations
induce exactly the same comparison. -/
theorem freeSimulation_iff_collapse [Preorder Q] :
    Nonempty (FreeSimulation G H) ↔ Nonempty (Collapse G H) :=
  ⟨fun ⟨sim⟩ => ⟨sim.toCollapse⟩, fun ⟨collapse⟩ => ⟨collapse.toFreeSimulation⟩⟩

namespace Collapse

variable [Preorder Q] {K : MarkedHypergraph Q rank}

def refl (G : MarkedHypergraph Q rank) : Collapse G G where
  edge := Function.Embedding.refl _
  cluster u := {u}
  nonempty u := Set.singleton_nonempty u
  disjoint := fun _ _ diff => Set.disjoint_singleton.mpr diff
  connected u x y := by
    have same : x = y := Subtype.ext (x.property.trans y.property.symm)
    rw [same]
  labels _ := le_rfl
  positions _ := List.forall₂_same.mpr fun _ _ => rfl

private theorem host_end_of_source (d : Collapse H K) (e : Fin H.edges) {x : Fin H.vertices}
    (hx : x ∈ H.ends e) :
    ∃ z, z ∈ d.cluster x ∧ z ∈ K.ends (d.edge e) := by
  obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
  have hj : i < (K.ends (d.edge e)).length := (d.positions e).length_eq ▸ hi
  have port : (K.ends (d.edge e))[i] ∈ d.cluster (H.ends e)[i] := (d.positions e).get hi hj
  exact ⟨(K.ends (d.edge e))[i], hxi ▸ port, List.getElem_mem hj⟩

/-- Compose collapses by replacing each intermediate branch vertex with
its final branch. Each intermediate path step lifts through corresponding
ports of the final image of its hyperedge. -/
noncomputable def trans (c : Collapse G H) (d : Collapse H K) : Collapse G K where
  edge := c.edge.trans d.edge
  cluster u := {z | ∃ w ∈ c.cluster u, z ∈ d.cluster w}
  nonempty u := by
    obtain ⟨w, hw⟩ := c.nonempty u
    obtain ⟨z, hz⟩ := d.nonempty w
    exact ⟨z, w, hw, hz⟩
  disjoint := by
    intro u v huv
    apply Set.disjoint_left.mpr
    rintro z ⟨w, hw, hzw⟩ ⟨w', hw', hzw'⟩
    have same : w = w' := by
      by_contra diff
      exact Set.disjoint_left.mp (d.disjoint diff) hzw hzw'
    exact Set.disjoint_left.mp (c.disjoint huv) hw (same.symm ▸ hw')
  connected u x y := by
    let C : Set (Fin K.vertices) := {z | ∃ w ∈ c.cluster u, z ∈ d.cluster w}
    let adj (a b : C) := K.Adjacent a.val b.val
    let includeBranch (w : c.cluster u) (z : d.cluster w.val) : C :=
      ⟨z.val, w.val, w.property, z.property⟩
    let pick (w : c.cluster u) : d.cluster w.val :=
      ⟨(d.nonempty w.val).choose, (d.nonempty w.val).choose_spec⟩
    let representative (w : c.cluster u) : C := includeBranch w (pick w)
    have inside (w : c.cluster u) (a b : d.cluster w.val) :
        Relation.ReflTransGen adj (includeBranch w a) (includeBranch w b) :=
      Relation.ReflTransGen.lift (includeBranch w) (fun _ _ h => h) _ _ (d.connected w.val a b)
    have across (a b : c.cluster u) (step : H.Adjacent a.val b.val) :
        Relation.ReflTransGen adj (representative a) (representative b) := by
      obtain ⟨e, incA, incB⟩ := step
      obtain ⟨p, hp, incP⟩ := d.host_end_of_source e incA
      obtain ⟨q, hq, incQ⟩ := d.host_end_of_source e incB
      have joins : adj (includeBranch a ⟨p, hp⟩) (includeBranch b ⟨q, hq⟩) :=
        ⟨d.edge e, incP, incQ⟩
      exact (inside a (pick a) ⟨p, hp⟩).trans
        ((Relation.ReflTransGen.single joins).trans (inside b ⟨q, hq⟩ (pick b)))
    obtain ⟨a, ha, hx⟩ := x.property
    obtain ⟨b, hb, hy⟩ := y.property
    let A : c.cluster u := ⟨a, ha⟩
    let B : c.cluster u := ⟨b, hb⟩
    have middle := Relation.ReflTransGen.lift' representative across A B (c.connected u A B)
    exact (inside A ⟨x.val, hx⟩ (pick A)).trans (middle.trans (inside B (pick B) ⟨y.val, hy⟩))
  labels e := (c.labels e).trans (d.labels (c.edge e))
  positions e := by
    have first := c.positions e
    have second := d.positions (c.edge e)
    apply List.forall₂_of_length_eq_of_get (first.length_eq.trans second.length_eq)
    intro i hi hj
    have hk : i < (H.ends (c.edge e)).length := first.length_eq ▸ hi
    exact ⟨(H.ends (c.edge e))[i], first.get hi hk, second.get hk hj⟩

end Collapse

instance [Preorder Q] :
    IsPreorder (MarkedHypergraph Q rank) (fun A B => Nonempty (Collapse A B)) where
  refl A := ⟨Collapse.refl A⟩
  trans _ _ _ ab bc := ⟨ab.some.trans bc.some⟩

end ImmersionAssembly.MarkedHypergraph
