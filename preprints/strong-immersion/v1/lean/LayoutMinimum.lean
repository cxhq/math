import LayoutShore
import SeparatorMinima

namespace ImmersionAssembly.Multigraph.Layout

open Finset

variable {V E : Type*} [Fintype V] [Fintype E] {n : ℕ}

private theorem choose_size_minimal (admissible : Finset V → Prop) (cost : Finset V → ℕ)
    (someChoice : ∃ S, admissible S) :
    ∃ S, admissible S ∧ (∀ T, admissible T → cost S ≤ cost T) ∧
      ∀ T, admissible T → cost S = cost T → S.card ≤ T.card := by
  classical
  let choices := (univ : Finset (Finset V)).filter admissible
  let weight (S : Finset V) := cost S * (Fintype.card V + 1) + S.card
  obtain ⟨S, hS, hmin⟩ := choices.exists_min_image weight (by
    obtain ⟨T, ht⟩ := someChoice
    exact ⟨T, mem_filter.mpr ⟨mem_univ _, ht⟩⟩)
  have lower (T : Finset V) (ht : admissible T) : weight S ≤ weight T :=
    hmin T (mem_filter.mpr ⟨mem_univ _, ht⟩)
  refine ⟨S, (mem_filter.mp hS).2, ?_, ?_⟩
  · intro T ht
    by_contra! h
    have hc := Nat.mul_le_mul_right (Fintype.card V + 1) h
    have hs := lower T ht
    have card := T.card_le_univ
    dsimp only [weight] at hs
    rw [Nat.succ_mul] at hc
    omega
  · intro T ht tie
    have hs := lower T ht
    dsimp only [weight] at hs
    rwa [tie, Nat.add_le_add_iff_left] at hs

variable (G : Multigraph V E) (x : Fin (n + 1) ↪ V)

/-- The vertex set is an admissible shore for the stated site index. -/
def IsSiteSeparator (i : Fin (n + 1)) (S : Set V) : Prop :=
  ∀ j, x j ∈ S ↔ j < i

omit [Fintype V] in
private theorem site_first : IsSiteSeparator x 0 ∅ := by
  intro j
  simp

omit [Fintype V] in
private theorem site_last : IsSiteSeparator x (Fin.last n) {x (Fin.last n)}ᶜ := by
  intro j
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, x.apply_eq_iff_eq]
  exact ⟨lt_of_le_of_ne (Fin.le_last j), ne_of_lt⟩

omit [Fintype V] in
private theorem end_cut (v : V) : G.cut {v} {v}ᶜ = ∅ := by
  ext e
  simp only [mem_cut, Set.mem_singleton_iff, Set.mem_compl_iff, notMem_empty]
  tauto

/-- If a selected site order has narrow separators, it has nested ones
that minimize the width at each site. This is the uncrossing step of the
layout theorem. The endpoint shores can be prescribed as in (L2). -/
theorem exists_minimum_layout (hn : 0 < n) {w : ℕ} (hw : 0 < w)
    (available : ∀ i : Fin (n + 1), i ≠ 0 → i ≠ Fin.last n →
      ∃ S : Set V, IsSiteSeparator x i S ∧ (G.cut {x i} S).card < w) :
    ∃ L : Parts V n, L.site = x ∧ L.Minimum G w := by
  classical
  let admissible (i : Fin (n + 1)) (S : Finset V) := IsSiteSeparator x i (↑S : Set V)
  let cost (i : Fin (n + 1)) (S : Finset V) := (G.cut {x i} (↑S : Set V)).card
  have candidate (i : Fin (n + 1)) : ∃ S : Finset V, admissible i S ∧ cost i S < w := by
    by_cases first : i = 0
    · subst i
      refine ⟨∅, ?_, ?_⟩
      · simpa only [admissible, coe_empty] using site_first x
      · simp only [cost, coe_empty]
        have empty : G.cut {x 0} (∅ : Set V) = ∅ := by ext e; simp
        simpa [empty] using hw
    · by_cases last : i = Fin.last n
      · subst i
        refine ⟨({x (Fin.last n)}ᶜ : Set V).toFinset, ?_, ?_⟩
        · simpa only [admissible, Set.coe_toFinset] using site_last x
        · simpa only [cost, Set.coe_toFinset, end_cut, card_empty] using hw
      · obtain ⟨S, valid, narrow⟩ := available i first last
        exact ⟨S.toFinset, by simpa only [admissible, Set.coe_toFinset] using valid,
          by simpa only [cost, Set.coe_toFinset] using narrow⟩
  have minimizes (i : Fin (n + 1)) :
      ∃ S, admissible i S ∧ (∀ T, admissible i T → cost i S ≤ cost i T) ∧
        ∀ T, admissible i T → cost i S = cost i T → S.card ≤ T.card := by
    apply choose_size_minimal
    obtain ⟨S, hs, _⟩ := candidate i
    exact ⟨S, hs⟩
  choose best valid minimal tie using minimizes
  let S (i : Fin (n + 1)) : Set V :=
    if i = 0 then ∅ else if i = Fin.last n then {x (Fin.last n)}ᶜ else ↑(best i)
  have hl : (Fin.last n : Fin (n + 1)) ≠ 0 := by
    intro h
    have eq := congrArg Fin.val h
    change n = 0 at eq
    omega
  have correct (i : Fin (n + 1)) : IsSiteSeparator x i (S i) := by
    by_cases first : i = 0
    · subst i
      simpa [S] using site_first x
    · by_cases last : i = Fin.last n
      · subst i
        simpa [S, hl] using site_last x
      · simpa [S, first, last] using valid i
  have minimum (i : Fin (n + 1)) (T : Set V) (ht : IsSiteSeparator x i T) :
      (G.cut {x i} (S i)).card ≤ (G.cut {x i} T).card := by
    by_cases first : i = 0
    · subst i
      have empty : G.cut {x 0} (∅ : Set V) = ∅ := by ext e; simp
      simp [S, empty]
    · by_cases last : i = Fin.last n
      · subst i
        simp [S, hl, end_cut]
      · simpa only [S, if_neg first, if_neg last, cost, Set.coe_toFinset] using
          minimal i T.toFinset (by simpa only [admissible, Set.coe_toFinset] using ht)
  have wide (i : Fin (n + 1)) : (G.cut {x i} (S i)).card < w := by
    obtain ⟨T, validT, goodT⟩ := candidate i
    exact (minimum i T validT).trans_lt goodT
  have nests (i j : Fin (n + 1)) (ij : i < j) : S i ⊆ S j := by
    have ni : i ≠ Fin.last n := fun h => (not_lt_of_ge (Fin.le_last j)) (h ▸ ij)
    have nj : j ≠ 0 := fun h => (not_lt_of_ge (Fin.zero_le i)) (h ▸ ij)
    by_cases hi : i = 0
    · subst i
      simp [S]
    · by_cases hj : j = Fin.last n
      · subst j
        have excludes : x (Fin.last n) ∉ S i :=
          fun h => ni (Fin.le_antisymm (Fin.le_last i) ((correct i (Fin.last n)).mp h).le)
        simpa [S, hl] using (show S i ⊆ {x (Fin.last n)}ᶜ from
          fun v hv he => excludes (he ▸ hv))
      · have si : x i ∉ best i := fun h => lt_irrefl i ((valid i i).mp h)
        have ti : x i ∈ best j := (valid j i).mpr ij
        have sj : x j ∉ best i := fun h => (not_lt_of_ge ij.le) ((valid i j).mp h)
        have tj : x j ∉ best j := fun h => lt_irrefl j ((valid j j).mp h)
        have left : admissible i (best i ∩ best j) := by
          intro k
          change x k ∈ best i ∩ best j ↔ k < i
          rw [mem_inter]
          exact ⟨fun h => (valid i k).mp h.1,
            fun h => ⟨(valid i k).mpr h, (valid j k).mpr (h.trans ij)⟩⟩
        have right : admissible j (best i ∪ best j) := by
          intro k
          change x k ∈ best i ∪ best j ↔ k < j
          rw [mem_union]
          exact ⟨fun h => h.elim (fun h => ((valid i k).mp h).trans ij) ((valid j k).mp),
            fun h => Or.inr ((valid j k).mpr h)⟩
        have nested := G.minimum_separators_nested si ti sj tj (minimal i _ left) (minimal j _ right)
          (fun eq => tie i _ left eq.symm)
        simpa only [S, if_neg hi, if_neg ni, if_neg nj, if_neg hj, coe_subset] using nested
  let layout : NestedShore V n :=
    ⟨x, S, correct, by simp [S], by simp [S, hl], fun i => by
      have adjacent : Parts.leftSite i < Parts.rightSite i := by
        change i.val < i.val + 1
        omega
      exact Set.union_subset (nests _ _ adjacent)
        (Set.singleton_subset_iff.mpr ((correct _ _).mpr adjacent))⟩
  refine ⟨layout.parts, rfl, ⟨?_, ?_⟩⟩
  · intro i
    rw [layout.parts_shore]
    exact wide i
  · intro i T ht
    rw [layout.parts_shore]
    exact minimum i T ht

end ImmersionAssembly.Multigraph.Layout
