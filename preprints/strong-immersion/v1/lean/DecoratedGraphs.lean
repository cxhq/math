import FiniteGraphs

namespace ImmersionAssembly

namespace Multigraph

variable {V E W F X I Q : Type*}
variable {G : Multigraph V E} {H : Multigraph W F} {K : Multigraph X I}

namespace Immersion

@[simp] theorem refl_endEdge (hG : G.Loopless) (e : E) (x : V) :
    (Immersion.refl G hG).endEdge e x = e := by
  classical
  unfold endEdge
  split <;> rfl

theorem trans_endEdge (f : G.Immersion H) (g : H.Immersion K) (hH : H.Loopless)
    {e : E} {x : V} (hx : G.Incident e x) :
    (f.trans g hH).endEdge e x = g.endEdge (f.endEdge e x) (f.vertex x) := by
  classical
  by_cases h : G.tail e = x
  · have left : (f.trans g hH).endEdge e x = ((f.trans g hH).route e).first := by
      unfold endEdge
      exact if_pos h
    have right : f.endEdge e x = (f.route e).first := by
      unfold endEdge
      exact if_pos h
    rw [left, right, ← h]
    rfl
  · have hh := hx.resolve_left h
    have left : (f.trans g hH).endEdge e x = ((f.trans g hH).route e).last := by
      unfold endEdge
      exact if_neg h
    have right : f.endEdge e x = (f.route e).last := by
      unfold endEdge
      exact if_neg h
    rw [left, right, ← hh]
    rfl

end Immersion

/-- A marked vertex has the list of incident edges in its prescribed order.
An unmarked vertex has no such list. -/
structure Decoration (G : Multigraph V E) (Q : Type*) where
  label : V → Q
  order : V → Option (List E)
  valid : ∀ v es, order v = some es → es.Nodup ∧ ∀ e, e ∈ es ↔ G.Incident e v

def Decoration.BoundedMarks (D : ℕ) (d : G.Decoration Q) : Prop :=
  ∀ v es, d.order v = some es → es.length ≤ D

structure OrderedImmersion [Preorder Q] (d : G.Decoration Q) (d' : H.Decoration Q)
    extends G.Immersion H where
  labels : ∀ v, d.label v ≤ d'.label (vertex v)
  orders : ∀ v,
    (d.order v).map (List.map (fun e => toImmersion.endEdge e v)) = d'.order (vertex v)

namespace OrderedImmersion

variable [Preorder Q] {a : G.Decoration Q} {b : H.Decoration Q} {c : K.Decoration Q}

noncomputable def refl (a : G.Decoration Q) (hG : G.Loopless) : OrderedImmersion a a where
  toImmersion := Immersion.refl G hG
  labels := fun _ => le_rfl
  orders v := by
    change (a.order v).map (List.map (fun e => (Immersion.refl G hG).endEdge e v)) = a.order v
    simp

noncomputable def trans (f : OrderedImmersion a b) (g : OrderedImmersion b c)
    (hH : H.Loopless) : OrderedImmersion a c where
  toImmersion := f.toImmersion.trans g.toImmersion hH
  labels v := (f.labels v).trans (g.labels (f.vertex v))
  orders v := by
    change _ = c.order (g.vertex (f.vertex v))
    rw [← g.orders, ← f.orders, Option.map_map]
    cases h : a.order v with
    | none => rfl
    | some es =>
      simp only [Option.map_some, Function.comp_apply, List.map_map, Option.some.injEq]
      apply List.map_congr_left
      intro e he
      exact f.toImmersion.trans_endEdge g.toImmersion hH ((a.valid v es h).2 e |>.mp he)

end OrderedImmersion

/-- Use a constant label and leave every vertex unmarked. -/
def unmarked (G : Multigraph V E) (q : Q) : G.Decoration Q where
  label _ := q
  order _ := none
  valid _ _ h := by cases h

end Multigraph

namespace FiniteGraph

universe u

/-- Decorated graphs with one uniform bound on the marked degrees. -/
structure Decorated (Q : Type*) (D : ℕ) where
  carrier : FiniteGraph
  decoration : carrier.graph.Decoration Q
  bound : decoration.BoundedMarks D

namespace Decorated

variable {Q : Type*} [Preorder Q] {D : ℕ}

instance : Preorder (Decorated Q D) where
  le G H := Nonempty (Multigraph.OrderedImmersion G.decoration H.decoration)
  le_refl G := ⟨Multigraph.OrderedImmersion.refl G.decoration G.carrier.loopless⟩
  le_trans _ H _ f g := ⟨f.some.trans g.some H.carrier.loopless⟩

theorem carrier_le {G H : Decorated Q D} (h : G ≤ H) : G.carrier ≤ H.carrier :=
  ⟨h.some.toImmersion⟩

end Decorated

/-- The ordered property of a class, for labels in universe `u`.
The label universe can be instantiated independently at each use. -/
def OrderedWQO (C : Set FiniteGraph) : Prop :=
  ∀ (Q : Type u) [Preorder Q], WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop) →
    ∀ D, WellQuasiOrdered (fun G H : {G : Decorated Q D // G.carrier ∈ C} => G.val ≤ H.val)

theorem OrderedWQO.undecorated {C : Set FiniteGraph} (h : OrderedWQO.{u} C) :
    WellQuasiOrdered (fun G H : C => G.val ≤ H.val) := by
  intro f
  let d : ℕ → {G : Decorated PUnit.{u + 1} 0 // G.carrier ∈ C} := fun n =>
    ⟨⟨(f n).val, (f n).val.graph.unmarked PUnit.unit, fun _ _ h => by cases h⟩, (f n).property⟩
  obtain ⟨i, j, hij, hle⟩ := h PUnit (Finite.wellQuasiOrdered (· ≤ ·)) 0 d
  exact ⟨i, j, hij, Decorated.carrier_le hle⟩

theorem OrderedWQO.mono {A B : Set FiniteGraph} (hB : OrderedWQO.{u} B) (hAB : A ⊆ B) :
    OrderedWQO.{u} A := by
  intro Q _ hQ D f
  exact hB Q hQ D (fun n => ⟨(f n).val, hAB (f n).property⟩)

/-- Finite unions of ordered classes preserve the ordered property. -/
theorem OrderedWQO.union {A B : Set FiniteGraph} (hA : OrderedWQO.{u} A)
    (hB : OrderedWQO.{u} B) : OrderedWQO.{u} (A ∪ B) := by
  intro Q _ hQ D
  let r : Decorated Q D → Decorated Q D → Prop := (· ≤ ·)
  have left : {d : Decorated Q D | d.carrier ∈ A}.PartiallyWellOrderedOn r := hA Q hQ D
  have right : {d : Decorated Q D | d.carrier ∈ B}.PartiallyWellOrderedOn r := hB Q hQ D
  exact left.union right

/-- The reduction from the ordered fixed-exclusion theorem to the
undecorated loopless theorem. -/
theorem wqo_of_ordered_fixed_clique
    (fixed : ∀ t ≥ 3, OrderedWQO.{u} {G | ExcludesClique t G}) :
    WellQuasiOrdered ((· ≤ ·) : FiniteGraph → FiniteGraph → Prop) :=
  wqo_of_fixed_clique (fun t ht => (fixed t ht).undecorated)

end FiniteGraph
end ImmersionAssembly
