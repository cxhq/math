import GraphMinor.GM13.Section5
import RSTangleClique

namespace ImmersionAssembly.RobertsonSeymour

open GraphMinor.GM13 GraphMinor.Surface
open Finset

variable {V : Type*}

/-- Use the two ordered copies of each adjacency as directed edge names. -/
private def routingDigraph (K : SimpleGraph V) : Digraph V (V × V) where
  vertexSet := Set.univ
  edgeSet := {e | K.Adj e.1 e.2}
  head := Prod.fst
  tail := Prod.snd
  head_mem := fun {_} _ => Set.mem_univ _
  tail_mem := fun {_} _ => Set.mem_univ _

private theorem induced_vertices (K : SimpleGraph V) (S : Set V) :
    ((routingDigraph K).induce S).vertexSet = S := Set.univ_inter S

private theorem walkInDigraph {K : SimpleGraph V} {S : Set V} {u v : S}
    (walk : (K.induce S).Walk u v) :
    Nonempty (GraphWalk ((routingDigraph K).induce S).toGraph u.val v.val) := by
  induction walk with
  | @nil a => exact ⟨.nil ⟨Set.mem_univ _, a.property⟩⟩
  | @cons a b _ adj _ ih =>
    obtain ⟨rest⟩ := ih
    exact ⟨.cons (e := (a.val, b.val))
      ⟨⟨adj, a.property, b.property⟩, Or.inl ⟨rfl, rfl⟩⟩ rest⟩

private theorem walkInInduced {K : SimpleGraph V} {D : Digraph V (V × V)}
    (sub : D.IsSubdigraph (routingDigraph K)) {u v : V} (walk : GraphWalk D.toGraph u v) :
    (K.induce D.vertexSet).Reachable
      ⟨u, walk.mem_vertexSet_of_mem_support walk.start_mem_support⟩
      ⟨v, walk.mem_vertexSet_of_mem_support walk.end_mem_support⟩ := by
  induction walk with
  | nil => exact ⟨.nil⟩
  | @cons a b _ e link rest ih =>
    obtain ⟨kept⟩ := ih
    refine ⟨.cons (v := ⟨b, link.right_mem⟩) ?_ kept⟩
    change K.Adj a b
    have he : e ∈ D.edgeSet := link.1
    have adj : K.Adj e.1 e.2 := sub.edgeSet_subset he
    have ends : (D.head e = a ∧ D.tail e = b) ∨ (D.head e = b ∧ D.tail e = a) := link.2
    rw [sub.head_eq he, sub.tail_eq he] at ends
    rcases ends with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact ha ▸ hb ▸ adj
    · exact ha ▸ hb ▸ adj.symm

private noncomputable def separationOfDigraph [Fintype V] [DecidableEq V] {K : SimpleGraph V}
    {A B : Digraph V (V × V)} (split : (routingDigraph K).IsSeparation A B) : VertexSeparation K := by
  classical
  refine ⟨A.vertexSet.toFinset, B.vertexSet.toFinset, ?_, ?_⟩
  · ext v
    simp only [Finset.mem_union, Set.mem_toFinset, ← Set.mem_union, split.vertexSet_union]
    simp [routingDigraph]
  · intro a ha b hb adjacency
    have fromA : a ∉ B.vertexSet := fun h => (Finset.mem_sdiff.mp ha).2 (Set.mem_toFinset.mpr h)
    have fromB : b ∉ A.vertexSet := fun h => (Finset.mem_sdiff.mp hb).2 (Set.mem_toFinset.mpr h)
    have edge : (a, b) ∈ (routingDigraph K).edgeSet := adjacency
    rw [← split.edgeSet_union] at edge
    rcases edge with inA | inB
    · apply fromB
      have tail := A.tail_mem inA
      rwa [split.sub_left.tail_eq inA] at tail
    · apply fromA
      have head := B.head_mem inB
      rwa [split.sub_right.head_eq inB] at head

/-- Graph Minors XIII (5.4) supplies the rooted clique partition routing
used in the marked-hypergraph argument. -/
theorem cliquePartitionRouting (V : Type*) [Fintype V] [DecidableEq V] : CliquePartitionRouting V := by
  classical
  intro K n m minor W large noSmall parts nonempty separate cover
  let D := routingDigraph K
  let H (i : Fin n) := D.induce (minor.branch i)
  have finite : D.IsFinite := ⟨Set.toFinite _, Set.toFinite _⟩
  have branchVerts (i : Fin n) : (H i).vertexSet = minor.branch i := induced_vertices K _
  have sub (i : Fin n) : (H i).IsSubdigraph D := D.induce_isSubdigraph _
  have connected (i : Fin n) : (H i).IsConnected := by
    refine ⟨branchVerts i ▸ minor.nonempty i, ?_⟩
    intro u hu v hv
    have here : u ∈ minor.branch i := branchVerts i ▸ hu
    have there : v ∈ minor.branch i := branchVerts i ▸ hv
    obtain ⟨walk⟩ := minor.connected i ⟨u, here⟩ ⟨v, there⟩
    exact walkInDigraph walk
  have disjoint : Pairwise (fun i j => Disjoint (H i).vertexSet (H j).vertexSet) := by
    intro i j ne
    rw [branchVerts, branchVerts]
    exact minor.disjoint ne
  have adjacent (i j : Fin n) (lt : i < j) : D.HasEdgeBetween (H i).vertexSet (H j).vertexSet := by
    obtain ⟨u, hu, v, hv, adj⟩ := minor.adjacent i j lt.ne
    exact ⟨(u, v), adj, Or.inl ⟨branchVerts i ▸ hu, branchVerts j ▸ hv⟩⟩
  have cuts (i : Fin n) (A B : Digraph V (V × V)) (sep : D.IsSeparation A B)
      (left : (↑W : Set V) ⊆ A.vertexSet) (avoids : (D.interSub A (H i)).IsNull) :
      W.card ≤ Digraph.separationOrder A B := by
    let vertexCut := separationOfDigraph sep
    have starts : W ⊆ vertexCut.left := fun _ h => Set.mem_toFinset.mpr (left h)
    have away : Disjoint (↑vertexCut.left : Set V) (minor.branch i) := by
      refine Set.disjoint_left.mpr fun x hx hi => ?_
      have xLeft : x ∈ A.vertexSet := Set.mem_toFinset.mp hx
      have xInter : x ∈ (D.interSub A (H i)).vertexSet :=
        ⟨Set.mem_univ _, xLeft, branchVerts i ▸ hi⟩
      rw [avoids.1] at xInter
      exact xInter
    have enough := noSmall vertexCut starts i away
    change W.card ≤ (A.vertexSet.toFinset ∩ B.vertexSet.toFinset).card at enough
    rw [← Set.toFinset_inter, ← Set.ncard_eq_toFinset_card'] at enough
    exact enough
  obtain ⟨T, tSub, tConn, tDisj, tParts⟩ := theorem_5_4_proof finite
    (Set.subset_univ (↑W : Set V)) (Set.ncard_coe_finset W) (by omega)
    sub connected disjoint adjacent cuts parts nonempty separate cover
  refine ⟨fun i => (T i).vertexSet, fun i => (Set.inter_comm _ _).trans (tParts i), tDisj, ?_⟩
  intro i x y
  obtain ⟨walk⟩ := (tConn i).2 x.val x.property y.val y.property
  exact walkInInduced (tSub i) walk

end ImmersionAssembly.RobertsonSeymour
