import OrderedWQOSlices
import LayoutIntervalAssembly

namespace ImmersionAssembly.Multigraph.componentUnion

variable {I Q : Type*} {V E : I → Type*} {G : ∀ i, Multigraph (V i) (E i)}

private def indexedEdge (i : I) : E i ↪ Σ j, E j :=
  ⟨Sigma.mk i, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩

/-- Restrict a decoration of a disjoint union to one of its summands. -/
noncomputable def factor (d : (componentUnion G).Decoration Q) (i : I) : (G i).Decoration Q :=
  d.pullback (Sigma.mk i) (indexedEdge i) (fun _ _ =>
    or_congr ⟨congrArg (Sigma.mk i), fun h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
      ⟨congrArg (Sigma.mk i), fun h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩)
    (fun v => d.label ⟨i, v⟩)

theorem factor_bounded (d : (componentUnion G).Decoration Q) (i : I)
    {m : ℕ} (bound : d.BoundedMarks m) : (factor d i).BoundedMarks m := by
  unfold factor
  exact Decoration.pullback_bounded _ _ _ _ _ bound

theorem decoration_factors (d : (componentUnion G).Decoration Q) :
    decoration (fun i => factor d i) = d := by
  classical
  apply Part.compareDecoration (a := decoration (fun i => factor d i)) (b := d) (fun _ => rfl)
  rintro ⟨i, v⟩
  cases he : d.order ⟨i, v⟩ with
  | none => simp [decoration, factor, Decoration.pullback, he]
  | some es =>
    change ((d.order ⟨i, v⟩).map (restrictIncidences (indexedEdge i))).map (List.map (Sigma.mk i)) = _
    rw [he, Option.map_some, Option.map_some, Option.some.injEq]
    change (restrictIncidences (indexedEdge i) es).map (indexedEdge i) = es
    rw [restrictIncidences_project]
    apply List.filter_eq_self.mpr
    rintro ⟨j, e⟩ hm
    have h := (d.valid ⟨i, v⟩ es he).2 ⟨j, e⟩ |>.mp hm
    have eq : j = i := h.elim (congrArg Sigma.fst) (congrArg Sigma.fst)
    subst j
    exact decide_eq_true ⟨e, rfl⟩

end ImmersionAssembly.Multigraph.componentUnion

namespace ImmersionAssembly.FiniteGraph

open Multigraph

universe u

/-- Numbered graphs isomorphic to a finite disjoint union of graphs of
the class, including the empty union. -/
def disjointUnions (C : Set FiniteGraph) : Set FiniteGraph :=
  {G | ∃ l : List C, Nonempty ((componentUnion (fun i : Fin l.length => (l.get i).val.graph)).Renaming G.graph)}

/-- List the numbered connected components as a disjoint union. -/
theorem mem_disjointUnions_of_components {C : Set FiniteGraph} {G : FiniteGraph}
    (h : ∀ c, G.component c ∈ C) : G ∈ disjointUnions C := by
  let names := finiteNames G.graph.Component
  let pieces := List.ofFn (fun i => (⟨G.component (names.symm i), h (names.symm i)⟩ : C))
  let index : Fin pieces.length ≃ G.graph.Component :=
    (finCongr List.length_ofFn).trans names.symm
  let partNames (i : Fin pieces.length) :
      (G.graph.componentPart (index i)).graph.Renaming (pieces.get i).val.graph := by
    have carrier : (pieces.get i).val = G.component (index i) := by
      exact congrArg Subtype.val (List.get_ofFn _ i)
    rw [carrier]
    exact G.componentNames (index i)
  let original := G.graph.componentRenaming
  refine ⟨pieces, ⟨{
    vertex := (Equiv.sigmaCongr index (fun i => (partNames i).vertex.symm)).trans original.vertex
    edge := (Equiv.sigmaCongr index (fun i => (partNames i).edge.symm)).trans original.edge
    tail := ?_
    head := ?_ }⟩⟩
  · rintro ⟨i, e⟩
    exact (original.tail ⟨index i, (partNames i).edge.symm e⟩).trans
      (congrArg (fun v => original.vertex ⟨index i, v⟩) ((partNames i).symm.tail e))
  · rintro ⟨i, e⟩
    exact (original.head ⟨index i, (partNames i).edge.symm e⟩).trans
      (congrArg (fun v => original.vertex ⟨index i, v⟩) ((partNames i).symm.head e))

/-- Lemma 3.3, for arbitrary summands. The orders of the summands come
from the chosen disjoint union representation. -/
theorem OrderedWQOAt.of_disjoint_unions {C : Set FiniteGraph} {m : ℕ}
    (hC : OrderedWQOAt.{u} m C) : OrderedWQOAt.{u} m (disjointUnions C) := by
  classical
  intro Q _ hQ sequence
  choose pieces hp using fun n => (sequence n).property
  let names (n : ℕ) := (hp n).some
  let decoration (n : ℕ) := (names n).symm.decoration (sequence n).val.decoration
  have bounds (n : ℕ) := (names n).symm.boundedMarks (sequence n).val.bound
  let labelled (n : ℕ) (i : Fin (pieces n).length) : {g : Decorated Q m // g.carrier ∈ C} :=
    ⟨⟨((pieces n).get i).val, componentUnion.factor (decoration n) i,
      componentUnion.factor_bounded _ _ (bounds n)⟩, ((pieces n).get i).property⟩
  obtain ⟨i, j, earlier, position, comparisons⟩ :=
    match_indexed_components (hC Q hQ) (fun n => (pieces n).length) labelled
  let c := componentUnion.ordered (a := fun k => (labelled i k).val.decoration)
    (b := fun k => (labelled j k).val.decoration) position (fun k => (comparisons k).some)
  have he (n : ℕ) : componentUnion.decoration (fun k => (labelled n k).val.decoration) = decoration n :=
    componentUnion.decoration_factors _
  let fits : OrderedImmersion (decoration i) (decoration j) := by
    rw [← he i, ← he j]
    exact c
  let start := (names i).symm.ordered (sequence i).val.carrier.loopless (sequence i).val.decoration
  let finish := (names j).symm.orderedSymm (sequence j).val.carrier.loopless (sequence j).val.decoration
  exact ⟨i, j, earlier, ⟨(start.trans fits ((names i).symm.loopless (sequence i).val.carrier.loopless)).trans
    finish ((names j).symm.loopless (sequence j).val.carrier.loopless)⟩⟩

/-- The ordered property passes to graphs whose connected components all
belong to the given class. -/
theorem OrderedWQO.of_components {C : Set FiniteGraph} (hC : OrderedWQO.{u} C) :
    OrderedWQO.{u} {G | ∀ c, G.component c ∈ C} := by
  have unions : OrderedWQO.{u} (disjointUnions C) :=
    orderedWQO_iff_at.mpr (fun m => OrderedWQOAt.of_disjoint_unions (orderedWQO_iff_at.mp hC m))
  exact unions.mono (fun _ h => mem_disjointUnions_of_components h)

/-- The connected fixed-clique class suffices for the ordered fixed-clique theorem. -/
theorem ordered_fixed_clique_of_connected {t : ℕ}
    (connected : OrderedWQO.{u} {G | G.Connected ∧ G.ExcludesClique t}) :
    OrderedWQO.{u} {G | G.ExcludesClique t} :=
  connected.of_components.mono (fun G h c => ⟨G.component_connected c, component_excludes h c⟩)

/-- The loopless part of Theorem 1.1 from the high-connectivity base and the
individual descent steps of Propositions 2.3 and 2.4. -/
theorem loopless_wqo_of_base_and_descent
    (cases : ∀ t ≥ 3, ∃ h ≥ 1, OrderedWQO.{u} (highClass t h h) ∧
      ∀ k, 1 ≤ k → k < h →
        OrderedWQO.{u} (highClass t h (k + 1)) → OrderedWQO.{u} (highClass t h k)) :
    WellQuasiOrdered ((· ≤ ·) : FiniteGraph → FiniteGraph → Prop) := by
  apply wqo_of_ordered_fixed_clique.{u}
  intro t ht
  obtain ⟨h, pos, base, step⟩ := cases t ht
  exact ordered_fixed_clique_of_connected (ordered_connected_of_descent pos base step)

end ImmersionAssembly.FiniteGraph
