import BandCuts

namespace ImmersionAssembly.Multigraph

open Finset

private def cutIndicator (omitTail omitHead tailIn headIn : Bool) : ℕ :=
  if !omitTail && !omitHead && (tailIn != headIn) then 1 else 0

/-- The submodular identity with two different vertices deleted from the
two cuts. Endpoint tags record membership in the left and right shores. -/
private theorem uncrossIndicators :
    ∀ a₀ a₁ b₀ b₁ s₀ s₁ t₀ t₁ : Bool,
      (a₀ = true → s₀ = false ∧ t₀ = true) →
      (a₁ = true → s₁ = false ∧ t₁ = true) →
      (b₀ = true → s₀ = false ∧ t₀ = false) →
      (b₁ = true → s₁ = false ∧ t₁ = false) →
      cutIndicator a₀ a₁ (s₀ && t₀) (s₁ && t₁) + cutIndicator b₀ b₁ (s₀ || t₀) (s₁ || t₁) ≤
        cutIndicator a₀ a₁ s₀ s₁ + cutIndicator b₀ b₁ t₀ t₁ := by
  decide

variable {V E : Type*} (G : Multigraph V E) [Fintype E]

private theorem cut_indicator (a : V) (S : Set V) (e : E) :
    (by
      classical
      exact if e ∈ G.cut {a} S then (1 : ℕ) else 0) =
    (by
      classical
      exact cutIndicator
        (decide (G.tail e = a)) (decide (G.head e = a))
        (decide (G.tail e ∈ S)) (decide (G.head e ∈ S))) := by
  classical
  by_cases a₀ : G.tail e = a <;> by_cases a₁ : G.head e = a <;>
    by_cases s₀ : G.tail e ∈ S <;> by_cases s₁ : G.head e ∈ S <;>
      simp [cutIndicator, a₀, a₁, s₀, s₁]

/-- Uncross the two shores after deleting their respective sites. This
uses the fact that the earlier site is in the later shore, and that
neither shore contains the later site. -/
theorem separator_uncross {a b : V} {S T : Set V}
    (sa : a ∉ S) (ta : a ∈ T) (sb : b ∉ S) (tb : b ∉ T) :
    (G.cut {a} (S ∩ T)).card + (G.cut {b} (S ∪ T)).card ≤
      (G.cut {a} S).card + (G.cut {b} T).card := by
  classical
  have asSum (v : V) (U : Set V) : (G.cut {v} U).card =
      ∑ e, if e ∈ G.cut {v} U then (1 : ℕ) else 0 := by
    simp [cut]
  rw [asSum a (S ∩ T), asSum b (S ∪ T), asSum a S, asSum b T, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  rw [G.cut_indicator, G.cut_indicator, G.cut_indicator, G.cut_indicator]
  have earlier (v : V) (h : decide (v = a) = true) :
      decide (v ∈ S) = false ∧ decide (v ∈ T) = true := by
    have eq : v = a := of_decide_eq_true h
    subst v
    simp [sa, ta]
  have later (v : V) (h : decide (v = b) = true) :
      decide (v ∈ S) = false ∧ decide (v ∈ T) = false := by
    have eq : v = b := of_decide_eq_true h
    subst v
    simp [sb, tb]
  have andBool (x : V) : decide (x ∈ S ∧ x ∈ T) = (decide (x ∈ S) && decide (x ∈ T)) := by
    by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [hs, ht]
  have orBool (x : V) : decide (x ∈ S ∨ x ∈ T) = (decide (x ∈ S) || decide (x ∈ T)) := by
    by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [hs, ht]
  simpa only [Set.mem_inter_iff, Set.mem_union, andBool, orBool] using
    uncrossIndicators (decide (G.tail e = a)) (decide (G.head e = a))
      (decide (G.tail e = b)) (decide (G.head e = b))
      (decide (G.tail e ∈ S)) (decide (G.head e ∈ S))
      (decide (G.tail e ∈ T)) (decide (G.head e ∈ T))
      (earlier (G.tail e)) (earlier (G.head e)) (later (G.tail e)) (later (G.head e))

/-- Minimum cut size followed by minimum shore cardinality forces the
earlier shore to be contained in the later shore. The two comparison
inequalities assert that the uncrossed shores are admissible separators. -/
theorem minimum_separators_nested [DecidableEq V] {a b : V} {S T : Finset V}
    (sa : a ∉ S) (ta : a ∈ T) (sb : b ∉ S) (tb : b ∉ T)
    (earlier : (G.cut {a} (↑S : Set V)).card ≤ (G.cut {a} (↑(S ∩ T) : Set V)).card)
    (later : (G.cut {b} (↑T : Set V)).card ≤ (G.cut {b} (↑(S ∪ T) : Set V)).card)
    (tie : (G.cut {a} (↑(S ∩ T) : Set V)).card = (G.cut {a} (↑S : Set V)).card → S.card ≤ (S ∩ T).card) :
    S ⊆ T := by
  have le := G.separator_uncross (S := (↑S : Set V)) (T := (↑T : Set V)) sa ta sb tb
  rw [← Finset.coe_inter, ← Finset.coe_union] at le
  have stays := tie (by omega)
  have hi : S ∩ T = S := eq_of_subset_of_card_le inter_subset_left stays
  exact hi ▸ inter_subset_right

end ImmersionAssembly.Multigraph
