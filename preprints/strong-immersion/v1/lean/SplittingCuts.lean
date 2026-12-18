import MultistarSplitPairs
import ConsolidationCuts

/-!
# Cut requirements for splitting

Local edge-connectivity determines the requirement of a shore. The cut
identities and the skew supermodularity of this requirement give two ways to
uncross the excess of cut size over requirement.
-/

namespace ImmersionAssembly.Multigraph
namespace Splitting

open scoped Classical
open Finset

variable {V E : Type*} (G : Multigraph V E) [Fintype E]

/-- The order of an ordinary edge cut. -/
noncomputable abbrev order (X : Set V) : ℕ := (G.cut ∅ X).card

/-- The number of edges between two sets. -/
noncomputable abbrev edgesBetween (X Y : Set V) : ℕ := (G.between ∅ X Y).card

theorem order_compl (X : Set V) : order G Xᶜ = order G X := congrArg Finset.card (G.cut_compl X)

theorem order_inter_union (X Y : Set V) :
    order G X + order G Y = order G (X ∩ Y) + order G (X ∪ Y) +
      2 * edgesBetween G (X \ Y) (Y \ X) := by
  have cutSum (S : Set V) :
      order G S = ∑ e : E, if e ∈ G.cut ∅ S then (1 : ℕ) else 0 := by
    change (G.cut ∅ S).card = _
    simp only [cut, Finset.card_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.notMem_empty]
  have betweenSum (S T : Set V) :
      edgesBetween G S T = ∑ e : E, if e ∈ G.between ∅ S T then (1 : ℕ) else 0 := by
    change (G.between ∅ S T).card = _
    simp [between]
  rw [cutSum, cutSum, cutSum, cutSum, betweenSum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases a : G.tail e ∈ X <;> by_cases b : G.tail e ∈ Y <;>
    by_cases c : G.head e ∈ X <;> by_cases d : G.head e ∈ Y <;>
      simp [a, b, c, d]

theorem order_sdiff (X Y : Set V) :
    order G X + order G Y = order G (X \ Y) + order G (Y \ X) +
      2 * edgesBetween G (X ∩ Y) (X ∪ Y)ᶜ := by
  have h := order_inter_union G X Yᶜ
  rw [order_compl, ← order_compl G (X ∪ Yᶜ)] at h
  have first : X ∩ Yᶜ = X \ Y := rfl
  have second : (X ∪ Yᶜ)ᶜ = Y \ X := by ext v; simp; tauto
  have third : X \ Yᶜ = X ∩ Y := by ext v; simp
  have fourth : Yᶜ \ X = (X ∪ Y)ᶜ := by ext v; simp; tauto
  rwa [first, second, third, fourth] at h

theorem cutLinked_symm {x y : V} {k : ℕ} (h : G.CutLinked x y k) :
    G.CutLinked y x k := by
  intro X hy hx
  simpa using h Xᶜ hx (by simpa using hy)

/-- The minimum order of a cut separating two distinct vertices. -/
noncomputable def localOrder (x y : V) : ℕ :=
  if h : ∃ n, ∃ X : Set V, x ∈ X ∧ y ∉ X ∧ order G X = n then Nat.find h else 0

theorem localOrder_le {x y : V} {X : Set V} (hx : x ∈ X) (hy : y ∉ X) :
    localOrder G x y ≤ order G X := by
  have h : ∃ n, ∃ S : Set V, x ∈ S ∧ y ∉ S ∧ order G S = n :=
    ⟨_, X, hx, hy, rfl⟩
  rw [localOrder, dite_eq_left h]
  exact Nat.find_min' h ⟨X, hx, hy, rfl⟩

theorem localOrder_attained {x y : V} (hne : x ≠ y) :
    ∃ X : Set V, x ∈ X ∧ y ∉ X ∧ order G X = localOrder G x y := by
  have h : ∃ n, ∃ S : Set V, x ∈ S ∧ y ∉ S ∧ order G S = n :=
    ⟨_, {x}, by simp, by simpa using hne.symm, rfl⟩
  rw [localOrder, dite_eq_left h]
  exact Nat.find_spec h

theorem cutLinked_localOrder (x y : V) : G.CutLinked x y (localOrder G x y) :=
  fun _ hx hy => localOrder_le G hx hy

theorem le_localOrder {x y : V} {k : ℕ} (hne : x ≠ y) (h : G.CutLinked x y k) :
    k ≤ localOrder G x y := by
  obtain ⟨X, hx, hy, hX⟩ := localOrder_attained G hne
  exact (h X hx hy).trans_eq hX

theorem localOrder_symm (x y : V) : localOrder G x y = localOrder G y x := by
  by_cases h : x = y
  · rw [h]
  exact le_antisymm (le_localOrder G (Ne.symm h) (cutLinked_symm G (cutLinked_localOrder G x y)))
    (le_localOrder G h (cutLinked_symm G (cutLinked_localOrder G y x)))

/-- The largest local edge-connectivity of an off-centre pair separated by a shore. -/
noncomputable def requirement (s : V) (X : Set V) : ℕ :=
  Nat.findGreatest (fun k => k = 0 ∨ ∃ x y, x ≠ s ∧ y ≠ s ∧
    x ∈ X ∧ y ∉ X ∧ k = localOrder G x y) (order G X)

theorem requirement_le_order (s : V) (X : Set V) : requirement G s X ≤ order G X :=
  Nat.findGreatest_le _

theorem requirement_witness {s : V} {X : Set V} :
    requirement G s X = 0 ∨ ∃ x y, x ≠ s ∧ y ≠ s ∧
      x ∈ X ∧ y ∉ X ∧ requirement G s X = localOrder G x y := by
  let P (k : ℕ) := k = 0 ∨ ∃ x y, x ≠ s ∧ y ≠ s ∧ x ∈ X ∧ y ∉ X ∧ k = localOrder G x y
  exact Nat.findGreatest_spec (P := P) (Nat.zero_le (order G X)) (Or.inl rfl)

theorem localOrder_le_requirement {s x y : V} {X : Set V}
    (xs : x ≠ s) (ys : y ≠ s) (hx : x ∈ X) (hy : y ∉ X) :
    localOrder G x y ≤ requirement G s X :=
  Nat.le_findGreatest (localOrder_le G hx hy) (Or.inr ⟨x, y, xs, ys, hx, hy, rfl⟩)

theorem requirement_le {s : V} {X : Set V} {k : ℕ}
    (h : ∀ x y, x ≠ s → y ≠ s → x ∈ X → y ∉ X → localOrder G x y ≤ k) :
    requirement G s X ≤ k := by
  rcases requirement_witness G (s := s) (X := X) with hzero | ⟨x, y, xs, ys, hx, hy, he⟩
  · simp [hzero]
  · rw [he]
    exact h x y xs ys hx hy

/-- The shore opposite a set when the centre is excluded from both. -/
def opposite (s : V) (X : Set V) : Set V := {x | x ≠ s ∧ x ∉ X}

theorem requirement_opposite (s : V) (X : Set V) :
    requirement G s (opposite s X) = requirement G s X := by
  apply le_antisymm <;> apply requirement_le
  · intro x y xs ys hx hy
    rw [localOrder_symm G x y]
    exact localOrder_le_requirement G ys xs (by by_contra h; exact hy ⟨ys, h⟩) hx.2
  · intro x y xs ys hx hy
    rw [localOrder_symm G x y]
    exact localOrder_le_requirement G ys xs ⟨ys, hy⟩ (fun h => h.2 hx)

theorem requirement_compl (s : V) (X : Set V) :
    requirement G s Xᶜ = requirement G s X := by
  apply le_antisymm <;> apply requirement_le
  · intro x y xs ys hx hy
    rw [localOrder_symm G x y]
    exact localOrder_le_requirement G ys xs (by simpa using hy) hx
  · intro x y xs ys hx hy
    rw [localOrder_symm G x y]
    exact localOrder_le_requirement G ys xs hy (by simpa using hx)

private theorem requirement_inter_or_sdiff (s : V) (X Y : Set V) :
    requirement G s Y ≤ requirement G s (X ∩ Y) ∨
      requirement G s Y ≤ requirement G s (Y \ X) := by
  rcases requirement_witness G (s := s) (X := Y) with hzero | ⟨x, y, xs, ys, hx, hy, he⟩
  · exact Or.inl (hzero ▸ Nat.zero_le _)
  rw [he]
  by_cases h : x ∈ X
  · exact Or.inl (localOrder_le_requirement G xs ys ⟨h, hx⟩ (fun h' => hy h'.2))
  · exact Or.inr (localOrder_le_requirement G xs ys ⟨hx, h⟩ (fun h' => hy h'.1))

private theorem requirement_uncross_oriented {s : V} {X Y : Set V}
    (larger : requirement G s Y ≤ requirement G s X)
    {x y : V} (xs : x ≠ s) (ys : y ≠ s) (hx : x ∈ X) (hy : y ∉ X)
    (hxY : x ∉ Y) (maximal : requirement G s X ≤ localOrder G x y) :
    requirement G s X + requirement G s Y ≤
        requirement G s (X ∩ Y) + requirement G s (X ∪ Y) ∨
      requirement G s X + requirement G s Y ≤
        requirement G s (X \ Y) + requirement G s (Y \ X) := by
  have left := maximal.trans
    (localOrder_le_requirement G xs ys (X := X \ Y) ⟨hx, hxY⟩ (fun h => hy h.1))
  by_cases h : y ∈ Y
  · have right := localOrder_le_requirement G ys xs (X := Y \ X) ⟨h, hy⟩ (fun hi => hxY hi.1)
    rw [← localOrder_symm G x y] at right
    exact Or.inr (by omega)
  · have union := maximal.trans
      (localOrder_le_requirement G xs ys (X := X ∪ Y) (Or.inl hx)
        (fun hi => hi.elim hy h))
    rcases requirement_inter_or_sdiff G s X Y with inter | diff
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

theorem requirement_uncross (s : V) (X Y : Set V) :
    requirement G s X + requirement G s Y ≤
        requirement G s (X ∩ Y) + requirement G s (X ∪ Y) ∨
      requirement G s X + requirement G s Y ≤
        requirement G s (X \ Y) + requirement G s (Y \ X) := by
  have ordered (A B : Set V) (h : requirement G s B ≤ requirement G s A) :
      requirement G s A + requirement G s B ≤
          requirement G s (A ∩ B) + requirement G s (A ∪ B) ∨
        requirement G s A + requirement G s B ≤
          requirement G s (A \ B) + requirement G s (B \ A) := by
    rcases requirement_witness G (s := s) (X := A) with hz | ⟨x, y, xs, ys, hx, hy, he⟩
    · exact Or.inl (by omega)
    by_cases hxB : x ∈ B
    · have h' := requirement_uncross_oriented G (Y := Bᶜ)
        (by rwa [requirement_compl]) xs ys hx hy (by simpa) he.le
      rw [requirement_compl] at h'
      have eq : A ∪ Bᶜ = (B \ A)ᶜ := by ext v; simp; tauto
      have eq' : Bᶜ \ A = (A ∪ B)ᶜ := by ext v; simp; tauto
      rw [eq, eq', requirement_compl, requirement_compl] at h'
      simpa only [Set.sdiff_eq, compl_compl] using h'.symm
    · exact requirement_uncross_oriented G h xs ys hx hy hxB he.le
  rcases le_total (requirement G s Y) (requirement G s X) with h | h
  · exact ordered X Y h
  · simpa only [add_comm, Set.inter_comm, Set.union_comm] using ordered Y X h

/-- The surplus of a shore above its required order. -/
noncomputable def surplus (s : V) (X : Set V) : ℕ := order G X - requirement G s X

theorem surplus_add_requirement (s : V) (X : Set V) :
    surplus G s X + requirement G s X = order G X :=
  Nat.sub_add_cancel (requirement_le_order G s X)

theorem surplus_inter_union {s : V} {X Y : Set V}
    (h : requirement G s X + requirement G s Y ≤
      requirement G s (X ∩ Y) + requirement G s (X ∪ Y)) :
    surplus G s (X ∩ Y) + surplus G s (X ∪ Y) + 2 * edgesBetween G (X \ Y) (Y \ X) ≤
      surplus G s X + surplus G s Y := by
  have h₁ := order_inter_union G X Y
  have := surplus_add_requirement G s X
  have := surplus_add_requirement G s Y
  have := surplus_add_requirement G s (X ∩ Y)
  have := surplus_add_requirement G s (X ∪ Y)
  omega

theorem surplus_sdiff {s : V} {X Y : Set V}
    (h : requirement G s X + requirement G s Y ≤
      requirement G s (X \ Y) + requirement G s (Y \ X)) :
    surplus G s (X \ Y) + surplus G s (Y \ X) + 2 * edgesBetween G (X ∩ Y) (X ∪ Y)ᶜ ≤
      surplus G s X + surplus G s Y := by
  have h₁ := order_sdiff G X Y
  have := surplus_add_requirement G s X
  have := surplus_add_requirement G s Y
  have := surplus_add_requirement G s (X \ Y)
  have := surplus_add_requirement G s (Y \ X)
  omega

end Splitting
end ImmersionAssembly.Multigraph
