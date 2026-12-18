import BoundedDegree
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.NodupEquivFin

namespace ImmersionAssembly

/-- A finite hypergraph with distinct, ordered ends on every hyperedge.
Hyperedges have their own identities, so parallel and empty hyperedges are allowed. -/
structure MarkedHypergraph (Q : Type*) (rank : ℕ) where
  vertices : ℕ
  edges : ℕ
  label : Fin edges → Q
  ends : Fin edges → List (Fin vertices)
  distinct : ∀ e, (ends e).Nodup
  bounded : ∀ e, (ends e).length ≤ rank

namespace MarkedHypergraph

variable {Q : Type*} {rank : ℕ}

/-- Adjacency in the graph on pairs of vertices sharing a hyperedge. -/
def Adjacent (H : MarkedHypergraph Q rank) (u v : Fin H.vertices) : Prop :=
  ∃ e, u ∈ H.ends e ∧ v ∈ H.ends e

/-- The data supplied in the all-marked case of Graph Minors XXIII, Theorem 1.6.
A cluster is the vertex set of a connected subgraph of the host's adjacency graph. -/
structure Collapse [Preorder Q] (G H : MarkedHypergraph Q rank) where
  edge : Fin G.edges ↪ Fin H.edges
  cluster : Fin G.vertices → Set (Fin H.vertices)
  nonempty : ∀ v, (cluster v).Nonempty
  disjoint : Pairwise (fun u v => Disjoint (cluster u) (cluster v))
  connected : ∀ v (x y : cluster v),
    Relation.ReflTransGen (fun a b : cluster v => H.Adjacent a.val b.val) x y
  labels : ∀ e, G.label e ≤ H.label (edge e)
  positions : ∀ e, List.Forall₂ (fun u v => v ∈ cluster u) (G.ends e) (H.ends (edge e))

universe u

/-- The all-marked case of the bounded-rank hypergraph theorem. -/
def CollapseWQO : Prop :=
  ∀ (Q : Type u) [Preorder Q], WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop) →
    ∀ rank, WellQuasiOrdered (fun G H : MarkedHypergraph Q rank => Nonempty (Collapse G H))

namespace Transpose

open FiniteGraph

variable {D : ℕ} (a : Decorated Q D)
variable (marked : ∀ v, (a.decoration.order v).isSome)

private def order (v : Fin a.carrier.vertices) : List (Fin a.carrier.edges) :=
  (a.decoration.order v).get (marked v)

private theorem some_order (v : Fin a.carrier.vertices) :
    a.decoration.order v = some (order a marked v) := by
  cases h : a.decoration.order v with
  | none => exact False.elim (by simpa [h] using marked v)
  | some es => simp [order, h]

private def graph : MarkedHypergraph Q D where
  vertices := a.carrier.edges
  edges := a.carrier.vertices
  label := a.decoration.label
  ends := order a marked
  distinct v := (a.decoration.valid v _ (some_order a marked v)).1
  bounded v := a.bound v _ (some_order a marked v)

private theorem mem_ends {v : Fin a.carrier.vertices} {e : Fin a.carrier.edges} :
    e ∈ (graph a marked).ends v ↔ a.carrier.graph.Incident e v :=
  (a.decoration.valid v _ (some_order a marked v)).2 e

private def endEquiv (v : Fin a.carrier.vertices) :
    Fin ((graph a marked).ends v).length ≃ {e // a.carrier.graph.Incident e v} :=
  (List.Nodup.getEquiv _ ((graph a marked).distinct v)).trans
    (Equiv.subtypeEquivRight fun _ => mem_ends a marked)

variable [Preorder Q] {a} {b : Decorated Q D}
variable {marked} {marked' : ∀ v, (b.decoration.order v).isSome}

private def port (c : Collapse (graph a marked) (graph b marked')) (v : Fin a.carrier.vertices) :
    {e // a.carrier.graph.Incident e v} ≃ {f // b.carrier.graph.Incident f (c.edge v)} :=
  (endEquiv a marked v).symm.trans
    ((Fin.castOrderIso (c.positions v).length_eq).toEquiv.trans (endEquiv b marked' (c.edge v)))

private theorem port_get (c : Collapse (graph a marked) (graph b marked'))
    (v : Fin a.carrier.vertices) (i : Fin ((graph a marked).ends v).length) :
    (port c v (endEquiv a marked v i)).val =
      ((graph b marked').ends (c.edge v)).get (i.cast (c.positions v).length_eq) := by
  simp only [port, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

private def toComparison (c : Collapse (graph a marked) (graph b marked')) :
    MarkedTransposeComparison a.decoration b.decoration where
  collapse :=
    { vertex := c.edge
      cluster := c.cluster
      disjoint := c.disjoint
      connected := by
        intro e f g
        exact Relation.ReflTransGen.mono
          (r := fun x y : c.cluster e => (graph b marked').Adjacent x.val y.val)
          (by
            intro x y h
            obtain ⟨v, hx, hy⟩ := h
            exact ⟨v, (mem_ends b marked').mp hx, (mem_ends b marked').mp hy⟩) f g (c.connected e f g)
      port := port c
      assigned := by
        intro v e
        let i := (endEquiv a marked v).symm e
        have hi := (endEquiv a marked v).apply_symm_apply e
        have belongs : (port c v (endEquiv a marked v i)).val ∈
            c.cluster (endEquiv a marked v i).val :=
          (port_get c v i).symm ▸ (c.positions v).get i.isLt (i.cast (c.positions v).length_eq).isLt
        exact hi ▸ belongs }
  labels := c.labels
  positions v := by
    change Option.Rel (List.Forall₂ (fun e f =>
      ∃ he : a.carrier.graph.Incident e v, (port c v ⟨e, he⟩).val = f))
      (a.decoration.order v) (b.decoration.order (c.edge v))
    rw [some_order a marked v, some_order b marked' (c.edge v)]
    apply Option.Rel.some
    apply List.forall₂_of_length_eq_of_get (c.positions v).length_eq
    intro i hi hj
    exact ⟨(endEquiv a marked v ⟨i, hi⟩).property, port_get c v ⟨i, hi⟩⟩

end Transpose

/-- Apply the all-marked hypergraph theorem to transposed incidences. -/
theorem markedTransposeWQO_of_collapseWQO (wqo : CollapseWQO.{u}) :
    FiniteGraph.MarkedTransposeWQO.{u} := by
  intro Q _ hQ D f marked
  obtain ⟨i, j, hij, ⟨collapse⟩⟩ :=
    wqo Q hQ D (fun n => Transpose.graph (f n) (marked n))
  exact ⟨i, j, hij, ⟨Transpose.toComparison collapse⟩⟩

end MarkedHypergraph
end ImmersionAssembly
