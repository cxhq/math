import Components
import Descent
import GraphParts
import Renaming

namespace ImmersionAssembly

namespace Multigraph

variable {V E Q : Type*}

def connectedSetoid (G : Multigraph V E) : Setoid V where
  r := G.Reaches Set.univ
  iseqv := ⟨fun _ => Reaches.refl, fun h => h.symm, fun h g => h.trans g⟩

abbrev Component (G : Multigraph V E) := Quotient G.connectedSetoid

def componentOf (G : Multigraph V E) (x : V) : G.Component :=
  Quotient.mk _ x

variable (G : Multigraph V E)

theorem same_component {u v : V} : G.componentOf u = G.componentOf v ↔ G.Reaches Set.univ u v :=
  ⟨fun h => @Quotient.exact _ G.connectedSetoid u v h,
    fun h => @Quotient.sound _ G.connectedSetoid u v h⟩

theorem edge_same_component (e : E) : G.componentOf (G.tail e) = G.componentOf (G.head e) :=
  G.same_component.mpr (Reaches.single (Set.mem_univ e) (Or.inl ⟨rfl, rfl⟩))

def componentPart (c : G.Component) : G.Part where
  vertices := {x | G.componentOf x = c}
  edges := {e | G.componentOf (G.tail e) = c}
  tail_mem := fun _ h => h
  head_mem := fun e h => (G.edge_same_component e).symm.trans h

theorem componentPart.incident_mem {c : G.Component} {x : V} {e : E}
    (hx : x ∈ (G.componentPart c).vertices) (he : G.Incident e x) :
    e ∈ (G.componentPart c).edges := by
  change G.componentOf (G.tail e) = c
  change G.componentOf x = c at hx
  rcases he with h | h
  · simpa only [h] using hx
  · exact (G.edge_same_component e).trans (h.symm ▸ hx)

theorem componentPart.nonempty (c : G.Component) : Nonempty (G.componentPart c).vertices := by
  refine Quotient.inductionOn c ?_
  exact fun v => ⟨⟨v, rfl⟩⟩

theorem componentPart.reaches (c : G.Component) (u v : (G.componentPart c).vertices) :
    (G.componentPart c).graph.Reaches Set.univ u v := by
  have reaches := G.same_component.mp (u.property.trans v.property.symm)
  have lift {z : V} (walk : G.Reaches Set.univ u.val z) :
      ∀ hz : z ∈ (G.componentPart c).vertices,
        (G.componentPart c).graph.Reaches Set.univ u ⟨z, hz⟩ := by
    induction walk with
    | refl => exact fun _ => Reaches.refl
    | @tail x y before step ih =>
      intro hy
      have hx : x ∈ (G.componentPart c).vertices :=
        (G.same_component.mpr before).symm.trans u.property
      obtain ⟨e, _, he⟩ := step
      have mem := componentPart.incident_mem G hx he.left
      have step' : (G.componentPart c).graph.Joins ⟨e, mem⟩ ⟨x, hx⟩ ⟨y, hy⟩ := by
        rcases he with h | h
        · exact Or.inl ⟨Subtype.ext h.1, Subtype.ext h.2⟩
        · exact Or.inr ⟨Subtype.ext h.1, Subtype.ext h.2⟩
      exact (ih hx).trans (Reaches.single (Set.mem_univ ⟨e, mem⟩) step')
  exact lift reaches v.property

namespace componentPart

variable {G}
variable (c : G.Component)

/-- An incidence list restricted to a connected component. Every incidence
at a vertex in the component is retained. -/
noncomputable def restrictOrder (es : List E) : List (G.componentPart c).edges := by
  classical
  exact es.filterMap (fun e => if h : e ∈ (G.componentPart c).edges then some ⟨e, h⟩ else none)

theorem restrictOrder_val {es : List E} (h : ∀ e ∈ es, e ∈ (G.componentPart c).edges) :
    (restrictOrder c es).map Subtype.val = es := by
  classical
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he := h e (List.mem_cons_self)
    simp only [restrictOrder, List.filterMap_cons, dif_pos he, List.map_cons]
    exact congrArg (List.cons e) (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

noncomputable def decoration (d : G.Decoration Q) : (G.componentPart c).graph.Decoration Q where
  label x := d.label x.val
  order x := (d.order x.val).map (restrictOrder c)
  valid x es h := by
    cases ho : d.order x.val with
    | none => simp [ho] at h
    | some old =>
      have he : restrictOrder c old = es := by simpa only [ho, Option.map_some, Option.some.injEq] using h
      subst es
      obtain ⟨hd, hm⟩ := d.valid _ _ ho
      have retains : ∀ e ∈ old, e ∈ (G.componentPart c).edges := fun e he =>
        componentPart.incident_mem G x.property ((hm e).mp he)
      have projection := restrictOrder_val c retains
      refine ⟨List.Nodup.of_map _ (projection.symm ▸ hd), ?_⟩
      intro e
      rw [(G.componentPart c).incident_iff, ← hm]
      constructor
      · intro h
        have mapped := List.mem_map_of_mem (f := Subtype.val) h
        simpa only [projection] using mapped
      · intro h
        rw [← projection] at h
        obtain ⟨a, ha, he⟩ := List.mem_map.mp h
        exact Subtype.ext he ▸ ha

theorem decoration_boundedMarks {d : G.Decoration Q} {D : ℕ} (h : d.BoundedMarks D) :
    (decoration c d).BoundedMarks D := by
  intro x es he
  cases ho : d.order x.val with
  | none => simp [decoration, ho] at he
  | some old =>
    simp only [decoration, ho, Option.map_some, Option.some.injEq] at he
    subst es
    have hm := (d.valid x.val old ho).2
    have retains : ∀ e ∈ old, e ∈ (G.componentPart c).edges := fun e he =>
      componentPart.incident_mem G x.property ((hm e).mp he)
    have len := congrArg List.length (restrictOrder_val c retains)
    simpa only [List.length_map] using (le_of_eq_of_le len (h x.val old ho))

end componentPart

/-- Identify the disjoint union of the connected components with the original
graph, using the canonical fiber equivalences for its vertices and edges. -/
def componentRenaming :
    (componentUnion (fun c : G.Component => (G.componentPart c).graph)).Renaming G where
  vertex := Equiv.sigmaFiberEquiv G.componentOf
  edge := Equiv.sigmaFiberEquiv (fun e => G.componentOf (G.tail e))
  tail := fun ⟨_, _⟩ => rfl
  head := fun ⟨_, _⟩ => rfl

theorem componentRenaming_decoration (d : G.Decoration Q) :
    G.componentRenaming.decoration
      (componentUnion.decoration (fun c => componentPart.decoration c d)) = d := by
  have labels : ∀ v, (G.componentRenaming.decoration
      (componentUnion.decoration (fun c => componentPart.decoration c d))).label v = d.label v :=
    fun _ => rfl
  have orders : ∀ v, (G.componentRenaming.decoration
      (componentUnion.decoration (fun c => componentPart.decoration c d))).order v = d.order v := by
    intro v
    let c := G.componentOf v
    change ((((d.order v).map (componentPart.restrictOrder c)).map (List.map (Sigma.mk c))).map
      (List.map G.componentRenaming.edge)) = d.order v
    cases h : d.order v with
    | none => simp only [Option.map_none]
    | some es =>
      have hm := (d.valid v es h).2
      have keeps : ∀ e ∈ es, e ∈ (G.componentPart c).edges := fun e he =>
        componentPart.incident_mem G (show v ∈ (G.componentPart c).vertices from rfl) ((hm e).mp he)
      simp only [Option.map_some, List.map_map, Option.some.injEq]
      exact componentPart.restrictOrder_val _ keeps
  generalize he : G.componentRenaming.decoration
      (componentUnion.decoration (fun c => componentPart.decoration c d)) = renamed at labels orders ⊢
  cases renamed
  cases d
  congr
  · exact funext labels
  · exact funext orders

end Multigraph
end ImmersionAssembly

namespace ImmersionAssembly.FiniteGraph

open Multigraph

universe u

noncomputable def component (G : FiniteGraph) (c : G.graph.Component) : FiniteGraph :=
  (G.graph.componentPart c).graph.numberedGraph ((G.graph.componentPart c).graph_loopless G.loopless)

noncomputable def componentNames (G : FiniteGraph) (c : G.graph.Component) :
    (G.graph.componentPart c).graph.Renaming (G.component c).graph :=
  (G.graph.componentPart c).graph.numberedRenaming
    ((G.graph.componentPart c).graph_loopless G.loopless)

theorem component_connected (G : FiniteGraph) (c : G.graph.Component) :
    (G.component c).Connected := by
  let names := G.componentNames c
  constructor
  · haveI := Multigraph.componentPart.nonempty G.graph c
    exact Nat.card_pos
  · intro x y
    have h := names.reaches (Multigraph.componentPart.reaches G.graph c (names.vertex.symm x) (names.vertex.symm y))
    simpa only [Equiv.apply_symm_apply] using h

theorem component_excludes {t : ℕ} {G : FiniteGraph} (h : G.ExcludesClique t)
    (c : G.graph.Component) : (G.component c).ExcludesClique t := by
  intro hc
  let P := G.graph.componentPart c
  have hp := P.graph_loopless G.loopless
  have inP := hc.trans ⟨(G.componentNames c).symm.immersion (G.component c).loopless⟩
    (G.component c).loopless
  exact h (inP.trans ⟨P.inclusion G.loopless⟩ hp)

namespace Decorated

variable {Q : Type u} [Preorder Q] {D : ℕ}

noncomputable def component (d : Decorated Q D) (c : d.carrier.graph.Component) : Decorated Q D :=
  ⟨d.carrier.component c,
    (d.carrier.componentNames c).decoration (Multigraph.componentPart.decoration c d.decoration),
    (d.carrier.componentNames c).boundedMarks (Multigraph.componentPart.decoration_boundedMarks c d.bound)⟩

noncomputable def compareComponents {x y : Decorated Q D}
    {c : x.carrier.graph.Component} {c' : y.carrier.graph.Component}
    (h : x.component c ≤ y.component c') :
    OrderedImmersion (Multigraph.componentPart.decoration c x.decoration)
      (Multigraph.componentPart.decoration c' y.decoration) := by
  let xl := (x.carrier.graph.componentPart c).graph_loopless x.carrier.loopless
  let yl := (y.carrier.graph.componentPart c').graph_loopless y.carrier.loopless
  exact (((x.carrier.componentNames c).ordered xl _).trans h.some (x.carrier.component c).loopless).trans
    ((y.carrier.componentNames c').orderedSymm yl _) (y.carrier.component c').loopless

/-- Assemble the comparison of the original graphs from the comparisons of
their numbered connected components. -/
noncomputable def compareFromComponents {x y : Decorated Q D}
    (place : x.carrier.graph.Component ↪ y.carrier.graph.Component)
    (fit : ∀ c, x.component c ≤ y.component (place c)) :
    OrderedImmersion x.decoration y.decoration := by
  let xUnion := Multigraph.componentUnion.decoration
    (fun c => Multigraph.componentPart.decoration c x.decoration)
  let yUnion := Multigraph.componentUnion.decoration
    (fun c => Multigraph.componentPart.decoration c y.decoration)
  have xl := Multigraph.componentUnion.loopless
    (fun c => (x.carrier.graph.componentPart c).graph_loopless x.carrier.loopless)
  have yl := Multigraph.componentUnion.loopless
    (fun c => (y.carrier.graph.componentPart c).graph_loopless y.carrier.loopless)
  have fromX : OrderedImmersion x.decoration xUnion := by
    simpa only [xUnion, Multigraph.componentRenaming_decoration] using
      x.carrier.graph.componentRenaming.orderedSymm xl xUnion
  have toY : OrderedImmersion yUnion y.decoration := by
    simpa only [yUnion, Multigraph.componentRenaming_decoration] using
      y.carrier.graph.componentRenaming.ordered yl yUnion
  exact (fromX.trans (Multigraph.componentUnion.ordered place (fun c => compareComponents (fit c))) xl).trans
    toY yl

end Decorated

end ImmersionAssembly.FiniteGraph
