import BoundedDegree

namespace ImmersionAssembly

open Multigraph

private theorem component_connected {X : Type*} {r : X → X → Prop}
    (symmetric : ∀ ⦃a b⦄, r a b → r b a) (s : X) (x y : {a // Relation.ReflTransGen r s a}) :
    Relation.ReflTransGen
      (fun a b : {a // Relation.ReflTransGen r s a} => r a.val b.val) x y := by
  let r' := fun a b : {a // Relation.ReflTransGen r s a} => r a.val b.val
  let root : {a // Relation.ReflTransGen r s a} := ⟨s, .refl⟩
  have fromRoot (a : X) (h : Relation.ReflTransGen r s a) :
      Relation.ReflTransGen r' root ⟨a, h⟩ := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ step ih => exact ih.tail step
  have back : Relation.ReflTransGen r' x root :=
    Relation.reflTransGen_swap.mp
      (Relation.ReflTransGen.mono (fun _ _ h => symmetric h) _ _ (fromRoot x.val x.property))
  exact back.trans (fromRoot y.val y.property)

namespace Multigraph

variable {V E W F Q : Type*} {G : Multigraph V E} {H : Multigraph W F}

private def edgeAdjacent (H : Multigraph W F) (e f : F) : Prop :=
  ∃ x, H.Incident e x ∧ H.Incident f x

private theorem edgeAdjacent_symm : ∀ ⦃e f⦄, H.edgeAdjacent e f → H.edgeAdjacent f e :=
  fun _ _ ⟨w, ha, hb⟩ => ⟨w, hb, ha⟩

private theorem lineReaches {S : Set F} {x y : W}
    (walk : H.Reaches S x y) (a b : S) (hx : H.Incident a.val x) (hy : H.Incident b.val y) :
    Relation.ReflTransGen (fun e f : S => H.edgeAdjacent e.val f.val) a b := by
  induction walk generalizing b with
  | refl => exact Relation.ReflTransGen.single ⟨_, hx, hy⟩
  | tail _ step ih =>
      obtain ⟨e, he, hj⟩ := step
      exact (ih ⟨e, he⟩ hj.left).tail ⟨_, hj.right, hy⟩

namespace Route

variable {B : Set W} {x y : W} (p : H.Route B x y)

private def lineCluster : Set F :=
  {e | ∃ he : e ∈ p.edges,
    Relation.ReflTransGen (fun a b : p.edges => H.edgeAdjacent a.val b.val)
      ⟨p.first, p.first_mem⟩ ⟨e, he⟩}

private theorem first_mem_lineCluster : p.first ∈ p.lineCluster :=
  ⟨p.first_mem, .refl⟩

private theorem last_mem_lineCluster : p.last ∈ p.lineCluster :=
  ⟨p.last_mem, lineReaches p.reaches _ _ p.first_inc p.last_inc⟩

private theorem lineCluster_connected (a b : p.lineCluster) :
    Relation.ReflTransGen (fun e f : p.lineCluster => H.edgeAdjacent e.val f.val) a b := by
  let component (e : p.edges) :=
    Relation.ReflTransGen (fun e f : p.edges => H.edgeAdjacent e.val f.val) ⟨p.first, p.first_mem⟩ e
  let lift (e : {e // component e}) : p.lineCluster := ⟨e.val.val, ⟨e.val.property, e.property⟩⟩
  rcases a with ⟨a, ha, hca⟩
  rcases b with ⟨b, hb, hcb⟩
  exact Relation.ReflTransGen.lift (p := fun e f : p.lineCluster => H.edgeAdjacent e.val f.val)
    lift (fun _ _ h => h) _ _
    (component_connected (fun _ _ h => edgeAdjacent_symm h) (⟨p.first, p.first_mem⟩ : p.edges)
      ⟨⟨a, ha⟩, hca⟩ ⟨⟨b, hb⟩, hcb⟩)

end Route

namespace OrderedImmersion

variable [Preorder Q] {a : G.Decoration Q} {b : H.Decoration Q}
    (c : OrderedImmersion a b) (marked : ∀ v, (a.order v).isSome)

private noncomputable def ports (v : V) :
    {e // G.Incident e v} ≃ {e // H.Incident e (c.vertex v)} := by
  let image : {e // G.Incident e v} → {e // H.Incident e (c.vertex v)} :=
    fun e => ⟨c.toImmersion.endEdge e.val v, (c.toImmersion.endEdge_spec e.property).2⟩
  refine Equiv.ofBijective image ⟨?_, ?_⟩
  · intro e f eq
    apply Subtype.ext
    by_contra ne
    have same := congrArg Subtype.val eq
    change c.toImmersion.endEdge e.val v = c.toImmersion.endEdge f.val v at same
    exact Set.disjoint_left.mp (c.toImmersion.disjoint ne)
      (c.toImmersion.endEdge_spec e.property).1 (same.symm ▸ (c.toImmersion.endEdge_spec f.property).1)
  · intro f
    obtain ⟨xs, hs⟩ := Option.isSome_iff_exists.mp (marked v)
    have ht := c.orders v
    rw [hs] at ht
    obtain ⟨e, he, mapped⟩ := List.mem_map.mp ((b.valid _ _ ht.symm).2 f.val |>.mpr f.property)
    refine ⟨⟨e, (a.valid _ _ hs).2 _ |>.mp he⟩, ?_⟩
    exact Subtype.ext mapped

private theorem ports_val (v : V) (e : {e // G.Incident e v}) :
    (c.ports marked v e).val = c.toImmersion.endEdge e.val v := rfl

/-- Every fully marked ordered immersion gives a transpose comparison.
Each cluster consists of the line-graph component of its route's first edge. -/
noncomputable def toMarkedTransposeComparison :
    MarkedTransposeComparison a b where
  collapse :=
    { vertex := c.vertex
      cluster := fun e => (c.route e).lineCluster
      disjoint := by
        intro e f hn
        apply Set.disjoint_left.mpr
        intro i hi hj
        exact Set.disjoint_left.mp (c.toImmersion.disjoint hn) hi.choose hj.choose
      connected := fun e f g => (c.route e).lineCluster_connected f g
      port := c.ports marked
      assigned := by
        intro v e
        rw [ports_val]
        classical
        by_cases ht : G.tail e.val = v
        · simpa only [Immersion.endEdge, if_pos ht] using (c.route e.val).first_mem_lineCluster
        · simpa only [Immersion.endEdge, if_neg ht] using (c.route e.val).last_mem_lineCluster }
  labels := c.labels
  positions v := by
    obtain ⟨xs, hs⟩ := Option.isSome_iff_exists.mp (marked v)
    have ht := c.orders v
    rw [hs] at ht
    rw [hs, ← ht]
    apply Option.Rel.some
    apply List.forall₂_of_length_eq_of_get (List.length_map _).symm
    intro i hi hj
    have he := (a.valid v xs hs).2 _ |>.mp (List.get_mem xs ⟨i, hi⟩)
    exact ⟨he, by simp only [ports_val, List.get_eq_getElem, List.getElem_map]⟩

end OrderedImmersion
end Multigraph

namespace FiniteGraph

universe u

private theorem mem_boundedDegree_of_marked {Q : Type*} {d : ℕ} (a : Decorated Q d)
    (marked : ∀ v, (a.decoration.order v).isSome) : a.carrier ∈ boundedDegree d := by
  classical
  intro v
  obtain ⟨xs, hs⟩ := Option.isSome_iff_exists.mp (marked v)
  obtain ⟨nodup, valid⟩ := a.decoration.valid v xs hs
  have exactIncidences : xs.toFinset = a.allIncidences v := by
    ext e
    simp [Decorated.allIncidences, valid]
  change (a.allIncidences v).card ≤ d
  rw [← exactIncidences, List.toFinset_card_of_nodup nodup]
  exact a.bound v xs hs

/-- The transpose input used by the paper has exactly the strength of the
ordered strong-immersion well-quasi-order theorem for bounded degree. -/
theorem markedTransposeWQO_iff_ordered_boundedDegree :
    MarkedTransposeWQO.{u} ↔ ∀ d, OrderedWQO.{u} (boundedDegree d) := by
  constructor
  · exact Decorated.ordered_bounded_degree_of_marked_transposes
  · intro h Q _ hQ d sequence marked
    let bounded n : {a : Decorated Q d // a.carrier ∈ boundedDegree d} :=
      ⟨sequence n, mem_boundedDegree_of_marked (sequence n) (marked n)⟩
    obtain ⟨i, j, earlier, ⟨cmp⟩⟩ := h d Q hQ d bounded
    exact ⟨i, j, earlier, ⟨cmp.toMarkedTransposeComparison (marked i)⟩⟩

end FiniteGraph
end ImmersionAssembly
