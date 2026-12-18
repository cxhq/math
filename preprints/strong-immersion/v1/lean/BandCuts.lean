import Multigraph

namespace ImmersionAssembly

open Finset

namespace Multigraph

variable {V E : Type*} (G : Multigraph V E) [Fintype E]

/-- Edges of the cut after deleting `A`, counted with their original identities. -/
noncomputable def cut (A S : Set V) : Finset E := by
  classical
  exact univ.filter (fun e =>
    G.tail e ∉ A ∧ G.head e ∉ A ∧ ¬ (G.tail e ∈ S ↔ G.head e ∈ S))

@[simp] theorem mem_cut {A S : Set V} {e : E} :
    e ∈ G.cut A S ↔ G.tail e ∉ A ∧ G.head e ∉ A ∧ ¬ (G.tail e ∈ S ↔ G.head e ∈ S) := by
  classical
  simp [cut]

theorem cut_diff_subset [DecidableEq E] {A S T : Set V}
    (noDeletion : ∀ e : E, ¬ (G.tail e ∈ T \ S ↔ G.head e ∈ T \ S) →
      G.tail e ∉ A ∧ G.head e ∉ A) :
    G.cut ∅ (T \ S) ⊆ G.cut A S ∪ G.cut A T := by
  intro e he
  obtain ⟨_, _, hcross⟩ := (G.mem_cut).mp he
  obtain ⟨ht, hh⟩ := noDeletion e hcross
  simp only [mem_union, mem_cut, ht, hh, not_false_eq_true, true_and]
  by_contra! h
  exact hcross (and_congr h.2 (not_congr h.1))

/-- The edges between two sets after deleting the specified vertices. -/
noncomputable def between (A X Y : Set V) : Finset E := by
  classical
  exact univ.filter (fun e => G.tail e ∉ A ∧ G.head e ∉ A ∧
    ((G.tail e ∈ X ∧ G.head e ∈ Y) ∨ (G.tail e ∈ Y ∧ G.head e ∈ X)))

@[simp] theorem mem_between {A X Y : Set V} {e : E} :
    e ∈ G.between A X Y ↔ G.tail e ∉ A ∧ G.head e ∉ A ∧
      ((G.tail e ∈ X ∧ G.head e ∈ Y) ∨ (G.tail e ∈ Y ∧ G.head e ∈ X)) := by
  classical
  simp [between]

/-- Moving a disjoint set onto a shore exchanges the two sets of cut edges
incident with the moved vertices. The other cut edges cancel. -/
theorem separator_move_balance {A L Z : Set V} (disjoint : Disjoint L Z) :
    (G.cut A L).card + (G.between A Z (L ∪ Z)ᶜ).card =
      (G.cut A (L ∪ Z)).card + (G.between A L Z).card := by
  classical
  let R := (L ∪ Z)ᶜ
  have aside (v : V) : ¬ (v ∈ L ∧ v ∈ Z) :=
    fun h => Set.disjoint_left.mp disjoint h.1 h.2
  have old : G.cut A L = G.between A L Z ∪ G.between A L R := by
    ext e
    simp only [mem_cut, mem_union, mem_between, R, Set.mem_compl_iff, Set.mem_union]
    have ht := aside (G.tail e)
    have hh := aside (G.head e)
    tauto
  have new : G.cut A (L ∪ Z) = G.between A Z R ∪ G.between A L R := by
    ext e
    simp only [mem_cut, mem_union, mem_between, R, Set.mem_compl_iff, Set.mem_union]
    tauto
  have oldSeparate : Disjoint (G.between A L Z) (G.between A L R) := by
    rw [Finset.disjoint_left]
    intro e
    simp only [mem_between, R, Set.mem_compl_iff, Set.mem_union]
    have ht := aside (G.tail e)
    have hh := aside (G.head e)
    tauto
  have newSeparate : Disjoint (G.between A Z R) (G.between A L R) := by
    rw [Finset.disjoint_left]
    intro e
    simp only [mem_between, R, Set.mem_compl_iff, Set.mem_union]
    have ht := aside (G.tail e)
    have hh := aside (G.head e)
    tauto
  rw [old, new, card_union_of_disjoint oldSeparate, card_union_of_disjoint newSeparate]
  change (G.between A L Z).card + (G.between A L R).card + (G.between A Z R).card =
    (G.between A Z R).card + (G.between A L R).card + (G.between A L Z).card
  omega

/-- Moving a set `Z` to a minimum separator shore does not decrease the
number of cut edges. Cancel the unchanged edges to obtain the mixed-cut
inequality used for the wire arcs in Lemma 5.2. -/
theorem separator_min_move {A L Z : Set V} (disjoint : Disjoint L Z)
    (minimal : (G.cut A L).card ≤ (G.cut A (L ∪ Z)).card) :
    (G.between A L Z).card ≤ (G.between A Z (L ∪ Z)ᶜ).card := by
  have balance := G.separator_move_balance (A := A) disjoint
  omega

/-- The order on the bands gives at most one more unexceptional block than
there are exceptional bands. This is the counting step of Lemma 5.7. -/
theorem count_bad_bands (bad exceptional : Finset ℕ)
    (separate : ∀ i ∈ bad \ exceptional, ∀ j ∈ bad \ exceptional, i < j →
      ∃ k ∈ exceptional, i ≤ k ∧ k < j) :
    bad.card ≤ 2 * exceptional.card + 1 := by
  classical
  let before (i : ℕ) := (exceptional.filter (fun k => k < i)).card
  have maps : Set.MapsTo before (bad \ exceptional : Finset ℕ)
      (range (exceptional.card + 1) : Finset ℕ) := by
    intro i _
    exact mem_range.mpr (Nat.lt_succ_of_le (card_le_card (filter_subset _ _)))
  have strict {i j : ℕ} (hi : i ∈ bad \ exceptional) (hj : j ∈ bad \ exceptional)
      (hij : i < j) : before i < before j := by
    obtain ⟨k, hk, hki, hkj⟩ := separate i hi j hj hij
    apply card_lt_card
    have sub : exceptional.filter (fun k => k < i) ⊆ exceptional.filter (fun k => k < j) :=
      fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans hij⟩
    have right : k ∈ exceptional.filter (fun k => k < j) := mem_filter.mpr ⟨hk, hkj⟩
    have left : k ∉ exceptional.filter (fun k => k < i) :=
      fun hk' => (not_lt_of_ge hki) (mem_filter.mp hk').2
    exact Finset.ssubset_iff_subset_ne.mpr ⟨sub, fun eq => left (eq.symm ▸ right)⟩
  have inj : (↑(bad \ exceptional) : Set ℕ).InjOn before := by
    intro i hi j hj he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact ((strict hi hj hij).ne he).elim
    · exact hij
    · exact ((strict hj hi hij).ne he.symm).elim
  have hblocks := card_le_card_of_injOn before maps inj
  have hsplit := card_le_card_sdiff_add_card (s := bad) (t := exceptional)
  rw [card_range] at hblocks
  omega

/-- Two bad bands cannot occur in the same interval disjoint from the exceptional
bands. The bound assumes the two endpoint cut-size estimates established by
the layout and the exclusion of deleted neighbors in such an interval. -/
theorem bad_band_bound (bad exceptional : Finset ℕ) (U : ℕ → Set V)
    (x : ℕ → V) (A : Set V) {b w h a p : ℕ}
    (exceptional_card : exceptional.card ≤ 2 * a * p)
    (small : ∀ i ∈ bad, (G.cut A (U i)).card < b + 2 * w)
    (wide : 2 * (b + 2 * w) ≤ h)
    (between : ∀ i ∈ bad, ∀ j ∈ bad, i < j →
      x (i + 1) ∈ U j \ U i ∧ x i ∉ U j \ U i)
    (safe : ∀ i j, i < j → (∀ k ∈ exceptional, i ≤ k → k < j → False) →
      ∀ e : E, ¬ (G.tail e ∈ U j \ U i ↔ G.head e ∈ U j \ U i) →
        G.tail e ∉ A ∧ G.head e ∉ A)
    (linked : ∀ i ∈ bad, ∀ S : Set V, x (i + 1) ∈ S → x i ∉ S → h ≤ (G.cut ∅ S).card) :
    bad.card ≤ 4 * a * p + 1 := by
  classical
  have separate (i : ℕ) (hi : i ∈ bad \ exceptional)
      (j : ℕ) (hj : j ∈ bad \ exceptional) (hij : i < j) :
      ∃ k ∈ exceptional, i ≤ k ∧ k < j := by
    have hi' := (mem_sdiff.mp hi).1
    have hj' := (mem_sdiff.mp hj).1
    by_contra! absent
    have noException k hk hik hkj := (not_lt_of_ge (absent k hk hik)) hkj
    have cutLe := card_le_card (G.cut_diff_subset (safe i j hij noException))
    have sumLe := card_union_le (G.cut A (U i)) (G.cut A (U j))
    obtain ⟨hinside, houtside⟩ := between i hi' j hj' hij
    have enough := linked i hi' (U j \ U i) hinside houtside
    have smallI := small i hi'
    have smallJ := small j hj'
    omega
  calc
    bad.card ≤ 2 * exceptional.card + 1 := count_bad_bands bad exceptional separate
    _ ≤ 4 * a * p + 1 := by
      have eq : 2 * (2 * a * p) = 4 * a * p := by ring
      rw [← eq]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 exceptional_card) 1

end Multigraph
end ImmersionAssembly
