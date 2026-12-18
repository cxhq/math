import ConnectedComponents

namespace ImmersionAssembly.FiniteGraph

universe u

/-- The ordered property at a single bound on the degrees of marked vertices. -/
def OrderedWQOAt (m : ℕ) (C : Set FiniteGraph) : Prop :=
  ∀ (Q : Type u) [Preorder Q], WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop) →
    WellQuasiOrdered (fun G H : {G : Decorated Q m // G.carrier ∈ C} => G.val ≤ H.val)

theorem orderedWQO_iff_at {C : Set FiniteGraph} :
    OrderedWQO.{u} C ↔ ∀ m, OrderedWQOAt.{u} m C :=
  ⟨fun h m Q _ hQ => h Q hQ m, fun h Q _ hQ m => h m Q hQ⟩

theorem OrderedWQOAt.restrict {C : Set FiniteGraph} {d m : ℕ} (hm : OrderedWQOAt.{u} m C)
    (hd : d ≤ m) : OrderedWQOAt.{u} d C := by
  intro Q _ hQ sequence
  exact hm Q hQ (fun i => ⟨⟨(sequence i).val.carrier, (sequence i).val.decoration,
    fun v es he => ((sequence i).val.bound v es he).trans hd⟩, (sequence i).property⟩)

end ImmersionAssembly.FiniteGraph
