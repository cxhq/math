import Descent
import EqualityLabels
import Transpose

namespace ImmersionAssembly

open Multigraph

/-- The data certified by a marked transpose collapse on an earlier and
later graph. All incidences are accounted for by the port bijections. -/
structure MarkedTransposeComparison {V E W F Q : Type*} [Preorder Q]
    {G : Multigraph V E} {H : Multigraph W F} (a : G.Decoration Q) (b : H.Decoration Q) where
  collapse : G.TransposeCollapse H
  labels : ∀ v, a.label v ≤ b.label (collapse.vertex v)
  positions : ∀ v, Option.Rel (List.Forall₂
    (fun e f => ∃ he : G.Incident e v, (collapse.port v ⟨e, he⟩).val = f))
    (a.order v) (b.order (collapse.vertex v))

namespace FiniteGraph

universe u

/-- The bounded-rank, all-marked transpose instance of Robertson–Seymour
Graph Minors XXIII, Theorem 1.6. This is the precise external input to the
bounded-degree argument below. -/
def MarkedTransposeWQO : Prop :=
  ∀ (Q : Type u) [Preorder Q], WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop) →
    ∀ D (f : ℕ → Decorated Q D),
      (∀ i v, ((f i).decoration.order v).isSome) →
      ∃ i j, i < j ∧ Nonempty (MarkedTransposeComparison (f i).decoration (f j).decoration)

/-- All degrees are bounded by `d`, with parallel edges counted separately. -/
def boundedDegree (d : ℕ) : Set FiniteGraph :=
  {G | ∀ v : Fin G.vertices, G.degree v ≤ d}

namespace Decorated

variable {Q : Type*} {D d : ℕ} (a : Decorated Q D)

noncomputable def allIncidences (v : Fin a.carrier.vertices) : Finset (Fin a.carrier.edges) := by
  classical
  exact Finset.univ.filter (fun e => a.carrier.graph.Incident e v)

private theorem allIncidences_card (v : Fin a.carrier.vertices) :
    (a.allIncidences v).card = a.carrier.degree v := rfl

private theorem allIncidences_mem (v : Fin a.carrier.vertices) (e : Fin a.carrier.edges) :
    e ∈ a.allIncidences v ↔ a.carrier.graph.Incident e v := by
  classical
  simp [allIncidences]

/-- Retain every original incidence order and choose one at every previously
unmarked vertex. The original mark bit is kept in the label. -/
noncomputable def fullOrder (v : Fin a.carrier.vertices) : List (Fin a.carrier.edges) :=
  (a.decoration.order v).getD ((a.allIncidences v).sort (· ≤ ·))

private theorem fullOrder_valid (v : Fin a.carrier.vertices) :
    (a.fullOrder v).Nodup ∧ ∀ e, e ∈ a.fullOrder v ↔ a.carrier.graph.Incident e v := by
  unfold fullOrder
  cases h : a.decoration.order v with
  | none =>
    exact ⟨Finset.sort_nodup _ _, fun e => (Finset.mem_sort _).trans (a.allIncidences_mem v e)⟩
  | some es => exact a.decoration.valid v es h

private theorem fullOrder_length (v : Fin a.carrier.vertices) :
    (a.fullOrder v).length = a.carrier.degree v := by
  classical
  obtain ⟨nd, mem⟩ := a.fullOrder_valid v
  have asFinset : (a.fullOrder v).toFinset = a.allIncidences v := by
    ext e
    simpa only [List.mem_toFinset, a.allIncidences_mem] using mem e
  rw [← a.allIncidences_card v, ← asFinset, List.toFinset_card_of_nodup nd]

noncomputable def markAll (bound : a.carrier ∈ boundedDegree d) :
    Decorated (Q × EqualityTag Bool) d :=
  ⟨a.carrier,
    { label := fun v => (a.decoration.label v, ⟨(a.decoration.order v).isSome⟩)
      order := fun v => some (a.fullOrder v)
      valid := fun v es eq => Option.some.inj eq ▸ a.fullOrder_valid v },
    fun v es eq => by
      obtain rfl := Option.some.inj eq
      rw [a.fullOrder_length]
      exact bound v⟩

variable [Preorder Q]

private noncomputable def eraseExtraMarks {a b : Decorated Q D}
    {da : a.carrier ∈ boundedDegree d} {db : b.carrier ∈ boundedDegree d}
    (c : OrderedImmersion (a.markAll da).decoration (b.markAll db).decoration) :
    OrderedImmersion a.decoration b.decoration where
  toImmersion := c.toImmersion
  labels v := (c.labels v).1
  orders v := by
    have same : (a.decoration.order v).isSome = (b.decoration.order (c.vertex v)).isSome :=
      (c.labels v).2
    cases ha : a.decoration.order v with
    | none =>
      cases hb : b.decoration.order (c.vertex v) with
      | none => rfl
      | some bs => simp [ha, hb] at same
    | some as =>
      cases hb : b.decoration.order (c.vertex v) with
      | none => simp [ha, hb] at same
      | some bs =>
        have orders := c.orders v
        change (some (a.fullOrder v)).map (List.map _) = some (b.fullOrder (c.vertex v)) at orders
        have left : a.fullOrder v = as := by
          unfold fullOrder
          rw [ha]
          rfl
        have right : b.fullOrder (c.vertex v) = bs := by
          unfold fullOrder
          rw [hb]
          rfl
        rw [left, right] at orders
        exact orders

/-- The marked transpose theorem gives the ordered property for bounded
maximum degree, with the original marks retained exactly. -/
theorem ordered_bounded_degree_of_marked_transposes (marked : MarkedTransposeWQO.{u}) (d : ℕ) :
    OrderedWQO.{u} (boundedDegree d) := by
  intro Q _ hQ D sequence
  let full n := (sequence n).val.markAll (sequence n).property
  have wqo : WellQuasiOrdered (fun x y : Q × EqualityTag Bool => x ≤ y) :=
    hQ.prod (Finite.wellQuasiOrdered (· ≤ ·))
  obtain ⟨i, j, earlier, ⟨c⟩⟩ := marked (Q × EqualityTag Bool) wqo d full (fun _ _ => by simp [full, markAll])
  exact ⟨i, j, earlier, ⟨eraseExtraMarks (c.collapse.ordered (sequence i).val.carrier.loopless
    c.labels c.positions)⟩⟩

end Decorated
end FiniteGraph
end ImmersionAssembly
