import LimbGluing
import GraphDegree

namespace ImmersionAssembly.Multigraph

variable {V E W F Q : Type*} {G : Multigraph V E} {H : Multigraph W F}

theorem Renaming.degree_card (f : G.Renaming H) (v : V) :
    Nat.card {e : F // H.Incident e (f.vertex v)} = Nat.card {e : E // G.Incident e v} :=
  (Nat.card_congr (f.edge.subtypeEquiv (fun _ => f.incident_iff.symm))).symm

/-- Number a decorated graph and carry the mark bound through the renaming. -/
noncomputable def numberedDecoration [Finite V] [Finite E] (G : Multigraph V E)
    (hl : G.Loopless) (d : G.Decoration Q) {m : ℕ} (hm : d.BoundedMarks m) :
    FiniteGraph.Decorated Q m :=
  ⟨G.numberedGraph hl, (G.numberedRenaming hl).decoration d, (G.numberedRenaming hl).boundedMarks hm⟩

namespace Renaming

variable [Preorder Q]

/-- Pull a comparison between numbered decorations back to its physical
vertices and edges. -/
noncomputable def unnumberComparison [Finite V] [Finite E] [Finite W] [Finite F]
    {hl : G.Loopless} {hl' : H.Loopless} {d : G.Decoration Q} {d' : H.Decoration Q}
    {m : ℕ} {hm : d.BoundedMarks m} {hm' : d'.BoundedMarks m}
    (cmp : OrderedImmersion (G.numberedDecoration hl d hm).decoration
      (H.numberedDecoration hl' d' hm').decoration) : OrderedImmersion d d' :=
  (((G.numberedRenaming hl).ordered hl d).trans cmp (G.numberedGraph hl).loopless).trans
    ((H.numberedRenaming hl').orderedSymm hl' d') (H.numberedGraph hl').loopless

@[simp] theorem unnumberComparison_vertex [Finite V] [Finite E] [Finite W] [Finite F]
    {hl : G.Loopless} {hl' : H.Loopless} {d : G.Decoration Q} {d' : H.Decoration Q}
    {m : ℕ} {hm : d.BoundedMarks m} {hm' : d'.BoundedMarks m}
    (cmp : OrderedImmersion (G.numberedDecoration hl d hm).decoration
      (H.numberedDecoration hl' d' hm').decoration) (v : V) :
    (unnumberComparison cmp).vertex v =
      (H.numberedRenaming hl').vertex.symm (cmp.vertex ((G.numberedRenaming hl).vertex v)) := rfl

end Renaming
end ImmersionAssembly.Multigraph

namespace ImmersionAssembly.FiniteGraph

open Multigraph

theorem EdgeConnected.symm {G : FiniteGraph} {k : ℕ} {x y : Fin G.vertices}
    (h : G.EdgeConnected k x y) : G.EdgeConnected k y x := by
  intro S hy hx
  simpa only [cut_compl] using h Sᶜ hx (fun h => h hy)

theorem marked_length_eq_degree {Q : Type*} {G : FiniteGraph} (d : G.graph.Decoration Q)
    {r : Fin G.vertices} {es : List (Fin G.edges)} (he : d.order r = some es) :
    es.length = G.degree r := by
  classical
  have valid := d.valid _ _ he
  have eq : es.toFinset = Finset.univ.filter (G.graph.Incident · r) := by
    ext e
    simpa using valid.2 e
  have card := congrArg Finset.card eq
  rwa [List.toFinset_card_of_nodup valid.1] at card

theorem numbered_connected {V E : Type*} [Finite V] [Finite E] {G : Multigraph V E}
    (loopless : G.Loopless) (x : V)
    (conn : ∀ u v, G.Reaches Set.univ u v) : (G.numberedGraph loopless).Connected := by
  let names := G.numberedRenaming loopless
  refine ⟨(names.vertex x).isLt |> Nat.zero_lt_of_lt, fun u v => ?_⟩
  obtain ⟨u, rfl⟩ := names.vertex.surjective u
  obtain ⟨v, rfl⟩ := names.vertex.surjective v
  exact names.reaches (conn u v)

theorem numbered_exclusion {V E : Type*} [Finite V] [Finite E] {G : Multigraph V E}
    {H : FiniteGraph} {t : ℕ} (hH : H.ExcludesClique t) (loopless : G.Loopless)
    (f : G.StrongImmersion H.graph) : (G.numberedGraph loopless).ExcludesClique t := by
  intro hc
  exact hH ((hc.trans ⟨(G.numberedRenaming loopless).symm.immersion
    (G.numberedGraph loopless).loopless⟩ (G.numberedGraph loopless).loopless).trans f loopless)

end ImmersionAssembly.FiniteGraph
