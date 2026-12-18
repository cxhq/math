import FiniteGraphs
import ConsolidationSplit
import MultistarReduction

namespace ImmersionAssembly.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} (G : Multigraph V E) {center : V}

/-- Two named edges eligible for splitting at a vertex. The other
endpoints can coincide, in which case the split discards the loop. -/
structure SplitPair (center : V) where
  first : E
  second : E
  different : first ≠ second
  left : V
  right : V
  first_joins : G.Joins first center left
  second_joins : G.Joins second center right

namespace SplitPair

variable {G} (p : G.SplitPair center)

abbrev RemainingEdges := {e : E // e ≠ p.first ∧ e ≠ p.second}

/-- The retained edge copies and the possible new edge. -/
abbrev Edges := p.RemainingEdges ⊕ Subtype (fun _ : Unit => p.left ≠ p.right)

def graph : Multigraph V p.Edges where
  ends
    | .inl e => G.ends e.val
    | .inr _ => (p.left, p.right)

theorem loopless (hl : G.Loopless) : p.graph.Loopless
  | .inl e => hl e.val
  | .inr e => e.property

/-- Expand the possible new edge through the old split center. A split
away from the protected vertices can therefore be lifted through a fan. -/
def relativeImmersion {B : Set V} (hl : G.Loopless) (outside : center ∉ B) :
    p.graph.RelativeImmersion G B := by
  have outside_image : center ∉ (Function.Embedding.refl V : V → V) '' B := by
    rintro ⟨x, hx, rfl⟩
    exact outside hx
  let route (e : p.Edges) : G.Route ((Function.Embedding.refl V : V → V) '' B)
      (p.graph.tail e) (p.graph.head e) :=
    match e with
    | .inl old => Route.single (e := old.val) (Or.inl ⟨rfl, rfl⟩) (hl old.val)
    | .inr new => Route.two p.first_joins.symm p.second_joins outside_image new.property
  refine ⟨Function.Embedding.refl V, route, ?_⟩
  intro e f different
  cases e with
  | inl e =>
    cases f with
    | inl f =>
      exact Set.disjoint_singleton.mpr (fun h => different (congrArg Sum.inl (Subtype.ext h)))
    | inr f =>
      exact Set.disjoint_left.mpr fun x hx hf => by
        obtain rfl := Set.mem_singleton_iff.mp hx
        exact (Set.mem_insert_iff.mp hf).elim e.property.1
          (fun h => e.property.2 (Set.mem_singleton_iff.mp h))
  | inr e =>
    cases f with
    | inl f =>
      exact Set.disjoint_left.mpr fun x he hx => by
        obtain rfl := Set.mem_singleton_iff.mp hx
        exact (Set.mem_insert_iff.mp he).elim f.property.1
          (fun h => f.property.2 (Set.mem_singleton_iff.mp h))
    | inr f =>
      exact (different (congrArg Sum.inr (Subsingleton.elim e f))).elim

private noncomputable def cutIndicator {F : Type*} (H : Multigraph V F) (S : Set V) (e : F) : ℕ := by
  classical
  exact if ¬ (H.tail e ∈ S ↔ H.head e ∈ S) then 1 else 0

private theorem cutCard_eq_sum {F : Type*} [Fintype F] (H : Multigraph V F) (S : Set V) :
    (H.cut ∅ S).card = ∑ e : F, cutIndicator H S e := by
  classical
  rw [cut, Finset.card_filter]
  simp [cutIndicator]

private theorem remaining_cut_sum [Fintype E] (S : Set V) :
    (G.cut ∅ S).card =
      (∑ e : p.RemainingEdges, cutIndicator G S e.val) +
        cutIndicator G S p.first + cutIndicator G S p.second := by
  classical
  rw [cutCard_eq_sum]
  have hfirst : p.first ∈ (Finset.univ : Finset E) := Finset.mem_univ _
  have hsecond : p.second ∈ (Finset.univ.erase p.first : Finset E) := by
    simp [p.different.symm]
  calc
    _ = (∑ e ∈ (Finset.univ.erase p.first).erase p.second, cutIndicator G S e) +
        cutIndicator G S p.second + cutIndicator G S p.first := by
      rw [← Finset.sum_erase_add _ _ hfirst, ← Finset.sum_erase_add _ _ hsecond]
    _ = _ := by
      rw [Finset.sum_subtype ((Finset.univ.erase p.first).erase p.second)
        (p := fun e => e ≠ p.first ∧ e ≠ p.second) (fun e => by simp [and_comm]) (cutIndicator G S)]
      ac_rfl

private theorem new_cut_sum [Fintype E] (S : Set V) :
    (p.graph.cut ∅ S).card =
      (∑ e : p.RemainingEdges, cutIndicator G S e.val) +
        if ¬ (p.left ∈ S ↔ p.right ∈ S) then 1 else 0 := by
  classical
  rw [cutCard_eq_sum, Fintype.sum_sum_type]
  have same : (∑ e : p.RemainingEdges, cutIndicator p.graph S (.inl e)) =
      ∑ e : p.RemainingEdges, cutIndicator G S e.val := rfl
  rw [same]
  by_cases neq : p.left = p.right
  · simp [neq]
  · letI : Unique (Subtype (fun _ : Unit => p.left ≠ p.right)) :=
      { default := ⟨(), neq⟩, uniq := fun _ => Subtype.ext (Subsingleton.elim _ _) }
    rw [Fintype.sum_unique (fun e : Subtype (fun _ : Unit => p.left ≠ p.right) =>
      cutIndicator p.graph S (.inr e))]
    rfl

/-- Splitting reduces a cut by two exactly when both other endpoints are on
the shore opposite the center. This identity counts parallel edge copies. -/
theorem cut_card [Fintype E] (S : Set V) (off : center ∉ S) :
    (G.cut ∅ S).card =
      (p.graph.cut ∅ S).card + if p.left ∈ S ∧ p.right ∈ S then 2 else 0 := by
  classical
  have first : cutIndicator G S p.first = if p.left ∈ S then 1 else 0 := by
    rcases p.first_joins with h | h <;> simp [cutIndicator, h.1, h.2, off]
  have second : cutIndicator G S p.second = if p.right ∈ S then 1 else 0 := by
    rcases p.second_joins with h | h <;> simp [cutIndicator, h.1, h.2, off]
  rw [p.remaining_cut_sum, p.new_cut_sum, first, second]
  by_cases h : p.left ∈ S <;> by_cases k : p.right ∈ S <;> simp [h, k, Nat.add_assoc]

/-- The only cuts to check when testing whether a split preserves a required
edge-connectivity between vertices different from the split center. -/
theorem preserves_cutBound_iff [Fintype E] {u v : V} {k : ℕ}
    (before : ∀ S : Set V, u ∈ S → v ∉ S → k ≤ (G.cut ∅ S).card) :
    (∀ S : Set V, u ∈ S → v ∉ S → k ≤ (p.graph.cut ∅ S).card) ↔
      ∀ S : Set V, center ∉ S → p.left ∈ S → p.right ∈ S →
        (u ∈ S ∧ v ∉ S ∨ v ∈ S ∧ u ∉ S) → k + 2 ≤ (G.cut ∅ S).card := by
  classical
  constructor
  · intro after S off left right sep
    rw [p.cut_card S off, if_pos ⟨left, right⟩]
    rcases sep with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact Nat.add_le_add_right (after S hu hv) _
    · have h := after Sᶜ hu (by simpa using hv)
      rw [cut_compl] at h
      exact Nat.add_le_add_right h _
  · intro safe S hu hv
    have cut_safe (T : Set V) (off : center ∉ T)
        (sep : u ∈ T ∧ v ∉ T ∨ v ∈ T ∧ u ∉ T) : k ≤ (p.graph.cut ∅ T).card := by
      by_cases marked : p.left ∈ T ∧ p.right ∈ T
      · have h := safe T off marked.1 marked.2 sep
        rw [p.cut_card T off, if_pos marked] at h
        omega
      · have h : k ≤ (G.cut ∅ T).card := by
          rcases sep with ⟨hu', hv'⟩ | ⟨hv', hu'⟩
          · exact before T hu' hv'
          · have h := before Tᶜ hu' (by simpa using hv')
            rwa [cut_compl] at h
        simpa [p.cut_card T off, marked] using h
    by_cases off : center ∈ S
    · have h := cut_safe Sᶜ (by simpa using off) (Or.inr ⟨hv, by simpa using hu⟩)
      rwa [cut_compl] at h
    · exact cut_safe S off (Or.inl ⟨hu, hv⟩)

/-- Splitting an edge of a bundle of at least `k + 1` parallel edges with
an edge to a different neighbor preserves all existing cut bounds of `k`. -/
theorem preserves_cutBound_of_parallel [Fintype E] {u v : V} {k : ℕ}
    (different : p.left ≠ p.right)
    (parallel : k + 1 ≤ Nat.card {e : E // G.Joins e center p.left})
    (before : ∀ S : Set V, u ∈ S → v ∉ S → k ≤ (G.cut ∅ S).card) :
    ∀ S : Set V, u ∈ S → v ∉ S → k ≤ (p.graph.cut ∅ S).card := by
  classical
  apply (p.preserves_cutBound_iff before).mpr
  intro S off left right _
  let bundle := Finset.univ.filter fun e => G.Joins e center p.left
  have size : k + 1 ≤ bundle.card := by
    let equivalence : {e : E // G.Joins e center p.left} ≃ bundle :=
      Equiv.subtypeEquivProp (funext fun e => propext (by simp [bundle]))
    have card := Nat.card_congr equivalence
    rw [Nat.card_eq_fintype_card (α := ↥bundle), Fintype.card_coe] at card
    exact parallel.trans_eq card
  have extra : p.second ∉ bundle := by
    intro h
    have joins := (Finset.mem_filter.mp h).2
    apply different
    rcases joins with h | h <;> rcases p.second_joins with h' | h'
    · exact h.2.symm.trans h'.2
    · exact h.2.symm.trans (h'.2.trans (h.1.symm.trans h'.1))
    · exact h.1.symm.trans (h'.1.trans (h.2.symm.trans h'.2))
    · exact h.1.symm.trans h'.1
  have crossing {e : E} {x : V} (joins : G.Joins e center x) (inside : x ∈ S) :
      e ∈ G.cut ∅ S := by
    rcases joins with h | h <;> simp [h.1, h.2, off, inside]
  have included : insert p.second bundle ⊆ G.cut ∅ S := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact crossing p.second_joins right
    · exact crossing (Finset.mem_filter.mp he).2 left
  have bound := Finset.card_le_card included
  rw [Finset.card_insert_of_notMem extra] at bound
  omega

end SplitPair
end ImmersionAssembly.Multigraph
