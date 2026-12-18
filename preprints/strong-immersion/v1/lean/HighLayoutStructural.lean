import VertexDeletion
import GraphDegree
import LayoutMinimum

namespace ImmersionAssembly.Multigraph.Layout

open scoped BigOperators

variable {V E : Type*} [Fintype E] {n : ℕ}

/-- The separators selected in the proof of the Dvořák–Wollan theorem.
Interior shores minimize cut size and then shore size. The endpoint
shores are prescribed. No nesting is assumed. -/
structure SelectedSeparators (G : Multigraph V E) (x : Fin (n + 1) ↪ V) (w : ℕ) where
  shore : Fin (n + 1) → Set V
  first : shore 0 = ∅
  last : shore (Fin.last n) = {x (Fin.last n)}ᶜ
  valid : ∀ i, IsSiteSeparator x i (shore i)
  narrow : ∀ i, i ≠ 0 → i ≠ Fin.last n → (G.cut {x i} (shore i)).card < w
  minimal : ∀ i, i ≠ 0 → i ≠ Fin.last n → ∀ S, IsSiteSeparator x i S →
    (G.cut {x i} (shore i)).card ≤ (G.cut {x i} S).card
  smallest : ∀ i, i ≠ 0 → i ≠ Fin.last n → ∀ S, IsSiteSeparator x i S →
    (G.cut {x i} (shore i)).card = (G.cut {x i} S).card → Nat.card (shore i) ≤ Nat.card S

namespace SelectedSeparators

variable {G : Multigraph V E} {x : Fin (n + 1) ↪ V} {w : ℕ} (cuts : SelectedSeparators G x w)

/-- The parts before applying the uncrossing lemma, indexed by site or bag rank. -/
def HasRank (v : V) (r : ℕ) : Prop :=
  (∃ i, v = x i ∧ r = 2 * i.val) ∨
    ∃ i : Fin n, v ∈ cuts.shore (Parts.rightSite i) \ (cuts.shore (Parts.leftSite i) ∪ {x (Parts.leftSite i)}) ∧
      r = 2 * i.val + 1

variable [Finite V]

private theorem nested {i j : Fin (n + 1)} (ij : i < j) : cuts.shore i ⊆ cuts.shore j := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  by_cases first : i = 0
  · simp [first, cuts.first]
  by_cases last : j = Fin.last n
  · subst j
    rw [cuts.last, Set.subset_compl_comm, Set.singleton_subset_iff]
    exact fun h => (not_lt_of_ge (Fin.le_last i)) ((cuts.valid i (Fin.last n)).mp h)
  have iLast : i ≠ Fin.last n := fun h => (not_lt_of_ge (Fin.le_last j)) (h ▸ ij)
  have jFirst : j ≠ 0 := fun h => (not_lt_of_ge (Fin.zero_le i)) (h ▸ ij)
  let S := (cuts.shore i).toFinset
  let T := (cuts.shore j).toFinset
  have si : x i ∉ S := fun h => lt_irrefl i ((cuts.valid i i).mp (Set.mem_toFinset.mp h))
  have ti : x i ∈ T := Set.mem_toFinset.mpr ((cuts.valid j i).mpr ij)
  have sj : x j ∉ S := fun h => (not_lt_of_ge ij.le) ((cuts.valid i j).mp (Set.mem_toFinset.mp h))
  have tj : x j ∉ T := fun h => lt_irrefl j ((cuts.valid j j).mp (Set.mem_toFinset.mp h))
  have meet : IsSiteSeparator x i (cuts.shore i ∩ cuts.shore j) := by
    intro k
    rw [Set.mem_inter_iff, cuts.valid, cuts.valid]
    exact and_iff_left_of_imp (fun h => h.trans ij)
  have join : IsSiteSeparator x j (cuts.shore i ∪ cuts.shore j) := by
    intro k
    rw [Set.mem_union, cuts.valid, cuts.valid]
    exact or_iff_right_of_imp (fun h => h.trans ij)
  have toSetS : (S : Set V) = cuts.shore i := Set.coe_toFinset _
  have toSetT : (T : Set V) = cuts.shore j := Set.coe_toFinset _
  have le : S ⊆ T := G.minimum_separators_nested si ti sj tj
    (by simpa only [Finset.coe_inter, toSetS, toSetT] using cuts.minimal i first iLast _ meet)
    (by simpa only [Finset.coe_union, toSetS, toSetT] using cuts.minimal j jFirst last _ join)
    (fun eq => by
      have equal : (G.cut {x i} (cuts.shore i)).card =
          (G.cut {x i} (cuts.shore i ∩ cuts.shore j)).card := by
        simpa only [Finset.coe_inter, toSetS, toSetT] using eq.symm
      have tied := cuts.smallest i first iLast _ meet equal
      rw [← toSetS, ← toSetT, ← Finset.coe_inter, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset, Set.ncard_coe_finset] at tied
      exact tied)
  simpa only [← toSetS, ← toSetT, Finset.coe_subset] using le

/-- Keep the original selected shores, including their resulting bags. -/
def nestedShore : NestedShore V n where
  site := x
  shore := cuts.shore
  site_mem := cuts.valid
  first := cuts.first
  last := cuts.last
  next i := by
    have adjacent : Parts.leftSite i < Parts.rightSite i := by
      change i.val < i.val + 1
      omega
    exact Set.union_subset (cuts.nested adjacent)
      (Set.singleton_subset_iff.mpr ((cuts.valid _ _).mpr adjacent))

noncomputable def parts : Parts V n := cuts.nestedShore.parts

@[simp] theorem parts_site : cuts.parts.site = x := rfl

omit [Finite V] in
private theorem end_cut (v : V) : G.cut {v} {v}ᶜ = ∅ := by
  ext e
  simp only [mem_cut, Set.mem_singleton_iff, Set.mem_compl_iff, Finset.notMem_empty]
  tauto

omit [Finite V] in
private theorem first_cut (v : V) : G.cut {v} ∅ = ∅ := by
  ext e
  simp

/-- The selected shores give a narrow minimum layout by uncrossing. -/
theorem minimum (positive : 0 < w) : cuts.parts.Minimum G w := by
  constructor
  · intro i
    rw [parts, cuts.nestedShore.parts_shore]
    change (G.cut {x i} (cuts.shore i)).card < w
    by_cases first : i = 0
    · simpa [first, cuts.first, first_cut] using positive
    by_cases last : i = Fin.last n
    · simpa [last, cuts.last, end_cut] using positive
    exact cuts.narrow i first last
  · intro i S valid
    rw [parts, cuts.nestedShore.parts_shore]
    change (G.cut {x i} (cuts.shore i)).card ≤ (G.cut {x i} S).card
    by_cases first : i = 0
    · simp [first, cuts.first, first_cut]
    by_cases last : i = Fin.last n
    · simp [last, cuts.last, end_cut]
    exact cuts.minimal i first last S valid

theorem rank_eq_of_hasRank {v : V} {r : ℕ} (h : cuts.HasRank v r) : cuts.parts.rank v = r := by
  rcases h with ⟨i, rfl, rfl⟩ | ⟨i, hv, rfl⟩
  · exact cuts.parts.rank_site i
  · change v ∈ cuts.parts.bag i
    rw [parts, cuts.nestedShore.parts_bag]
    exact hv

theorem hasRank_parts_rank (v : V) : cuts.HasRank v (cuts.parts.rank v) := by
  let r := cuts.parts.rank v
  have hr : r ≤ 2 * n := cuts.parts.rank_le v
  by_cases even : r % 2 = 0
  · let i : Fin (n + 1) := ⟨r / 2, by omega⟩
    have eqRank : r = 2 * i.val := by change r = 2 * (r / 2); omega
    exact Or.inl ⟨i, (cuts.parts.eq_site i v).mp eqRank, eqRank⟩
  · let i : Fin n := ⟨r / 2, by omega⟩
    have eqRank : r = 2 * i.val + 1 := by change r = 2 * (r / 2) + 1; omega
    have hv : v ∈ cuts.nestedShore.parts.bag i := eqRank
    rw [cuts.nestedShore.parts_bag] at hv
    exact Or.inr ⟨i, hv, eqRank⟩

set_option maxHeartbeats 1000000 in
/-- In a nonfinal bag, each component contains a neighbor of one of
its two adjacent sites (Claim 4 of Dvořák–Wollan). -/
theorem reaches_adjacentSite (positive : 0 < w) (i : Fin n)
    (nonfinal : Parts.rightSite i ≠ Fin.last n) {v : V} (hv : v ∈ cuts.parts.bag i) :
    ∃ z, G.Reaches {e | G.tail e ∈ cuts.parts.bag i ∧ G.head e ∈ cuts.parts.bag i} v z ∧
      ∃ e, G.Joins e z (x (Parts.leftSite i)) ∨ G.Joins e z (x (Parts.rightSite i)) := by
  classical
  let a := Parts.leftSite i
  let b := Parts.rightSite i
  let L := cuts.shore a
  let T := cuts.shore b
  let B := cuts.parts.bag i
  let inside : Set E := {e | G.tail e ∈ B ∧ G.head e ∈ B}
  let C : Set V := {z | G.Reaches inside v z}
  by_contra absent
  have avoid {u : V} (hu : u ∈ C) (e : E) :
      ¬ G.Joins e u (x a) ∧ ¬ G.Joins e u (x b) := by
    constructor <;> intro step
    · exact absent ⟨u, hu, e, Or.inl step⟩
    · exact absent ⟨u, hu, e, Or.inr step⟩
  have vertex_mem : C ⊆ B := by
    intro u hu
    change G.Reaches inside v u at hu
    induction hu with
    | refl => exact hv
    | tail _ step _ =>
      obtain ⟨e, he, hj⟩ := step
      rcases hj with ⟨_, h⟩ | ⟨h, _⟩
      · exact h ▸ he.2
      · exact h ▸ he.1
  have bag_eq : B = T \ (L ∪ {x a}) := cuts.nestedShore.parts_bag i
  have split_bag {u : V} (hu : u ∈ B) : u ∈ T ∧ u ∉ L := by
    rw [bag_eq] at hu
    exact ⟨hu.1, fun h => hu.2 (Or.inl h)⟩
  have leftDisjoint : Disjoint L C := Set.disjoint_left.mpr
    (fun _ huL huC => (split_bag (vertex_mem huC)).2 huL)
  have rightDisjoint : Disjoint Tᶜ C := Set.disjoint_left.mpr
    (fun _ huT huC => huT (split_bag (vertex_mem huC)).1)
  have excludeLeft (z : V) : z ∈ L → z ∉ C :=
    fun hL hC => Set.disjoint_left.mp leftDisjoint hL hC
  have excludeRight (z : V) : z ∉ T → z ∉ C :=
    fun hT hC => Set.disjoint_left.mp rightDisjoint hT hC
  have noSite {u : V} (hu : u ∈ C) (j : Fin (n + 1)) : u ≠ x j :=
    cuts.parts.bag_no_site (vertex_mem hu)
  have from_component {e : E} {u z : V} (hu : u ∈ C) (hz : z ∉ C)
      (hj : G.Joins e u z) : (z ∈ L ∨ z ∉ T) ∧ z ≠ x a ∧ z ≠ x b := by
    have avoids := avoid hu e
    have na : z ≠ x a := fun h => avoids.1 (h ▸ hj)
    have nb : z ≠ x b := fun h => avoids.2 (h ▸ hj)
    refine ⟨?_, na, nb⟩
    by_contra! h
    have hzB : z ∈ B := by
      rw [bag_eq]
      exact ⟨h.2, fun bad => bad.elim h.1 na⟩
    have he : e ∈ inside := by
      rcases hj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        change G.tail e ∈ B ∧ G.head e ∈ B <;> rw [h₁, h₂]
      · exact ⟨vertex_mem hu, hzB⟩
      · exact ⟨hzB, vertex_mem hu⟩
    exact hz (Reaches.trans hu (Reaches.single he hj))
  have compare {e : E} (u z : V) (hj : G.Joins e u z) :
      u ∈ C → z ∉ C → (z ∈ L ↔ z ∈ T) ∧ u ≠ x a ∧ u ≠ x b ∧ z ≠ x a ∧ z ≠ x b := by
    intro hu hz
    obtain ⟨boundary, na, nb⟩ := from_component hu hz hj
    have left_subset : L ⊆ T := cuts.nested (by change i.val < i.val + 1; omega)
    exact ⟨⟨fun h => left_subset h, fun h => boundary.resolve_right fun bad => bad h⟩,
      noSite hu a, noSite hu b, na, nb⟩
  have backward : G.between {x a} L C = G.between {x b} C (Tᶜ ∪ C)ᶜ := by
    ext e
    simp only [mem_between, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_union]
    have hc₁ := compare (G.tail e) (G.head e) (Or.inl ⟨rfl, rfl⟩)
    have hc₂ := compare (G.head e) (G.tail e) (Or.inr ⟨rfl, rfl⟩)
    have ht := excludeLeft (G.tail e)
    have hh := excludeLeft (G.head e)
    clear * - hc₁ hc₂ ht hh
    tauto
  have forward : G.between {x a} C (L ∪ C)ᶜ = G.between {x b} Tᶜ C := by
    ext e
    simp only [mem_between, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_union]
    have hc₁ := compare (G.tail e) (G.head e) (Or.inl ⟨rfl, rfl⟩)
    have hc₂ := compare (G.head e) (G.tail e) (Or.inr ⟨rfl, rfl⟩)
    have ht := excludeRight (G.tail e)
    have hh := excludeRight (G.head e)
    clear * - hc₁ hc₂ ht hh
    tauto
  have weak := cuts.parts.left_move G (cuts.minimum positive) i vertex_mem
  change (G.between {x a} (cuts.parts.shore a) C).card ≤
    (G.between {x a} C (cuts.parts.shore a ∪ C)ᶜ).card at weak
  rw [show cuts.parts.shore a = L from cuts.nestedShore.parts_shore a] at weak
  have rightValid : IsSiteSeparator x b (T \ C) := by
    intro j
    exact and_iff_left_of_imp (fun _ hC => noSite hC j rfl) |>.trans (cuts.valid b j)
  have bNonzero : b ≠ 0 := by
    intro h
    have eq := congrArg Fin.val h
    change i.val + 1 = 0 at eq
    omega
  have strict : (G.cut {x b} T).card < (G.cut {x b} (T \ C)).card := by
    refine lt_of_le_of_ne (cuts.minimal b bNonzero nonfinal _ rightValid) ?_
    intro eq
    have cardLe := cuts.smallest b bNonzero nonfinal _ rightValid eq
    have proper : T \ C ⊂ T := Set.ssubset_iff_subset_ne.mpr ⟨Set.sdiff_subset, fun h => by
      have hvC : v ∈ C := Reaches.refl
      have hvT := (split_bag hv).1
      have : v ∈ T \ C := h.symm ▸ hvT
      exact this.2 hvC⟩
    have cardLt := Set.ncard_lt_ncard proper
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at cardLe
    exact (not_le_of_gt cardLt) cardLe
  have cutCompl (X : Set V) : G.cut {x b} Xᶜ = G.cut {x b} X := by
    ext e
    simp only [mem_cut, Set.mem_compl_iff]
    tauto
  have moveCompl : (Tᶜ ∪ C)ᶜ = T \ C := by
    ext u
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff]
    tauto
  have balance := G.separator_move_balance (A := {x b}) rightDisjoint
  rw [cutCompl T, ← backward, ← forward, ← cutCompl (Tᶜ ∪ C), moveCompl] at balance
  omega

end SelectedSeparators

/-- Choose the lexicographically minimal separators required by the
structural theorem, given a narrow admissible separator at each interior site. -/
theorem exists_selectedSeparators [Finite V] (G : Multigraph V E) (x : Fin (n + 1) ↪ V)
    {w : ℕ} (hn : 0 < n)
    (available : ∀ i, i ≠ 0 → i ≠ Fin.last n →
      ∃ S : Set V, IsSiteSeparator x i S ∧ (G.cut {x i} S).card < w) :
    Nonempty (SelectedSeparators G x w) := by
  classical
  have lexMin (i : Fin (n + 1)) (hfirst : i ≠ 0) (hlast : i ≠ Fin.last n) :
      ∃ S, IsSiteSeparator x i S ∧ (G.cut {x i} S).card < w ∧
        (∀ T, IsSiteSeparator x i T → (G.cut {x i} S).card ≤ (G.cut {x i} T).card) ∧
        ∀ T, IsSiteSeparator x i T → (G.cut {x i} S).card = (G.cut {x i} T).card →
          Nat.card S ≤ Nat.card T := by
    let cost (S : Set V) := (G.cut {x i} S).card
    obtain ⟨U, hU, wide⟩ := available i hfirst hlast
    have cuts : ∃ k, ∃ S, IsSiteSeparator x i S ∧ cost S = k :=
      ⟨cost U, U, hU, rfl⟩
    obtain ⟨T, validT, costT⟩ := Nat.find_spec cuts
    have sizes : ∃ k, ∃ S, IsSiteSeparator x i S ∧ cost S = Nat.find cuts ∧ Nat.card S = k :=
      ⟨Nat.card T, T, validT, costT, rfl⟩
    obtain ⟨S, validS, costS, sizeS⟩ := Nat.find_spec sizes
    have minimum (T : Set V) (ht : IsSiteSeparator x i T) : cost S ≤ cost T := by
      rw [costS]
      exact Nat.find_min' cuts ⟨T, ht, rfl⟩
    refine ⟨S, validS, (minimum U hU).trans_lt wide, minimum, ?_⟩
    intro T ht same
    change cost S = cost T at same
    rw [sizeS]
    exact Nat.find_min' sizes ⟨T, ht, same.symm.trans costS, rfl⟩
  choose interior valid narrow minimal smallest using lexMin
  have last_ne_zero : (Fin.last n : Fin (n + 1)) ≠ 0 := by
    intro h
    exact hn.ne' (congrArg Fin.val h)
  let shore (i : Fin (n + 1)) : Set V :=
    if hfirst : i = 0 then ∅
    else if hlast : i = Fin.last n then {x (Fin.last n)}ᶜ
    else interior i hfirst hlast
  have lastValue : shore (Fin.last n) = {x (Fin.last n)}ᶜ := by
    simp [shore, last_ne_zero]
  refine ⟨⟨shore, by simp [shore], lastValue, ?_, ?_, ?_, ?_⟩⟩
  · intro i j
    by_cases hfirst : i = 0
    · subst i
      simp [shore]
    by_cases hlast : i = Fin.last n
    · subst i
      rw [lastValue, Set.mem_compl_iff, Set.mem_singleton_iff, x.apply_eq_iff_eq]
      exact ⟨lt_of_le_of_ne (Fin.le_last j), ne_of_lt⟩
    simpa only [shore, dif_neg hfirst, dif_neg hlast] using valid i hfirst hlast j
  · intro i hfirst hlast
    simpa only [shore, dif_neg hfirst, dif_neg hlast] using narrow i hfirst hlast
  · intro i hfirst hlast T hT
    simpa only [shore, dif_neg hfirst, dif_neg hlast] using minimal i hfirst hlast T hT
  · intro i hfirst hlast T hT same
    have same' : (G.cut {x i} (interior i hfirst hlast)).card = (G.cut {x i} T).card := by
      simpa only [shore, dif_neg hfirst, dif_neg hlast] using same
    simpa only [shore, dif_neg hfirst, dif_neg hlast] using smallest i hfirst hlast T hT same'

set_option maxHeartbeats 600000 in
/-- A mixed vertex-and-edge separator from a deleted vertex to the sites
bounds the number of parts meeting its neighborhood. Only the final bag
is exempt from the adjacent-site reachability argument. -/
theorem footprint_of_mixed_separator [Finite V] (G : Multigraph V E) (A : Set V)
    {x : Fin (n + 1) ↪ (G.deleteSetPart A).vertices} {w : ℕ}
    (cuts : SelectedSeparators (G.deleteSetPart A).graph x w) (positive : 0 < w)
    {c : V} (hc : c ∈ A) (Y : Finset (Fin (n + 1))) (K : Finset E)
    (separates : ∀ i, ¬ G.Reaches
      {e | e ∉ K ∧ (∀ j ∈ Y, G.tail e ≠ (x j).val) ∧ (∀ j ∈ Y, G.head e ≠ (x j).val)}
      c (x i).val) :
    ∃ footprint : Finset ℕ, footprint.card ≤ 3 * Y.card + 2 * K.card + 1 ∧
      ∀ z : (G.deleteSetPart A).vertices, ∀ e : E, G.Incident e c → G.Incident e z.val →
        cuts.parts.rank z ∈ footprint := by
  classical
  let J := G.deleteSetPart A
  let rank (v : V) : ℕ :=
    if h : v ∈ J.vertices then cuts.parts.rank ⟨v, h⟩ else 0
  let siteRanks (i : Fin (n + 1)) : Finset ℕ := {2 * i.val - 1, 2 * i.val, 2 * i.val + 1}
  let edgeRanks (e : E) : Finset ℕ := {rank (G.tail e), rank (G.head e)}
  let footprint := insert (2 * n - 1) (Y.biUnion siteRanks ∪ K.biUnion edgeRanks)
  let allowed : Set E :=
    {e | e ∉ K ∧ (∀ j ∈ Y, G.tail e ≠ (x j).val) ∧ (∀ j ∈ Y, G.head e ≠ (x j).val)}
  have rank_val (v : J.vertices) : rank v.val = cuts.parts.rank v := by
    simp only [rank, dif_pos v.property, Subtype.coe_eta]
  have sitesCard : (Y.biUnion siteRanks).card ≤ 3 * Y.card := calc
    _ ≤ ∑ j ∈ Y, (siteRanks j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Y, 3 := Finset.sum_le_sum fun _ _ => Finset.card_le_three
    _ = _ := by simp [Nat.mul_comm]
  have edgesCard : (K.biUnion edgeRanks).card ≤ 2 * K.card := calc
    _ ≤ ∑ e ∈ K, (edgeRanks e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ K, 2 := Finset.sum_le_sum fun _ _ => Finset.card_le_two
    _ = _ := by simp [Nat.mul_comm]
  refine ⟨footprint, ?_, ?_⟩
  · have unionCard := Finset.card_union_le (Y.biUnion siteRanks) (K.biUnion edgeRanks)
    have insertCard := Finset.card_insert_le (2 * n - 1) (Y.biUnion siteRanks ∪ K.biUnion edgeRanks)
    exact insertCard.trans (by omega)
  have site_mem {j : Fin (n + 1)} {r : ℕ} (hj : j ∈ Y) (hr : r ∈ siteRanks j) :
      r ∈ footprint := Finset.mem_insert.mpr
        (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨j, hj, hr⟩))))
  have edge_safe {r : ℕ} (hr : r ∉ footprint) {e : E} {u : V}
      (hu : rank u = r) (he : G.Incident e u) : e ∉ K := by
    intro heK
    have atEdge : r ∈ edgeRanks e := by
      unfold edgeRanks
      rcases he with eq | eq
      · exact Finset.mem_insert.mpr (Or.inl (hu.symm.trans (congrArg rank eq).symm))
      · exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_singleton.mpr (hu.symm.trans (congrArg rank eq).symm)))
    exact hr (Finset.mem_insert.mpr
      (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨e, heK, atEdge⟩)))))
  have step {r : ℕ} (hr : r ∉ footprint) {e : E} {u v : V}
      (joining : G.Joins e u v) (atRank : rank u = r ∨ rank v = r)
      (leftSafe : ∀ j ∈ Y, u ≠ (x j).val) (rightSafe : ∀ j ∈ Y, v ≠ (x j).val) :
      G.Reaches allowed u v := by
    apply Reaches.single (e := e) _ joining
    refine ⟨atRank.elim (fun h => edge_safe hr h joining.left)
      (fun h => edge_safe hr h joining.right), ?_⟩
    rcases joining with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨fun j hj => h₁ ▸ leftSafe j hj, fun j hj => h₂ ▸ rightSafe j hj⟩
    · exact ⟨fun j hj => h₁ ▸ rightSafe j hj, fun j hj => h₂ ▸ leftSafe j hj⟩
  intro z e atC atZ
  let r := cuts.parts.rank z
  by_contra absent
  have rootSafe (j : Fin (n + 1)) : c ≠ (x j).val :=
    fun eq => (x j).property (eq ▸ hc)
  have attach : G.Joins e c z.val := by
    have distinct : c ≠ z.val := fun eq => z.property (eq ▸ hc)
    unfold Incident at atC atZ
    unfold Joins
    rcases atC with h₁ | h₁ <;> rcases atZ with h₂ | h₂
    · exact (distinct (h₁.symm.trans h₂)).elim
    · exact Or.inl ⟨h₁, h₂⟩
    · exact Or.inr ⟨h₂, h₁⟩
    · exact (distinct (h₁.symm.trans h₂)).elim
  rcases cuts.hasRank_parts_rank z with ⟨i, zSite, eqRank⟩ | ⟨i, hm, eqRank⟩
  · change r = 2 * i.val at eqRank
    have notY : i ∉ Y := by
      intro hi
      exact absent (site_mem (r := r) hi (by simp [siteRanks, eqRank]))
    have targetSafe : ∀ j ∈ Y, z.val ≠ (x j).val := by
      intro j hj eq
      have same : i = j := x.injective (zSite.symm.trans (Subtype.ext eq))
      exact notY (same.symm ▸ hj)
    exact separates i (zSite ▸ step absent attach (Or.inr (rank_val z))
      (fun j _ => rootSafe j) targetSafe)
  · change r = 2 * i.val + 1 at eqRank
    have zBag : z ∈ cuts.parts.bag i := eqRank
    have nonfinal : Parts.rightSite i ≠ Fin.last n := by
      intro eq
      have indices := congrArg Fin.val eq
      change i.val + 1 = n at indices
      exact absent (show r ∈ footprint from by
        have he : r = 2 * n - 1 := by omega
        rw [he]
        exact Finset.mem_insert_self _ _)
    have bagSafe {v : J.vertices} (hv : v ∈ cuts.parts.bag i) :
        ∀ j ∈ Y, v.val ≠ (x j).val :=
      fun _ _ eq => cuts.parts.bag_no_site hv (Subtype.ext eq)
    have bagRank {v : J.vertices} (hv : v ∈ cuts.parts.bag i) : rank v.val = r :=
      (rank_val v).trans (hv.trans zBag.symm)
    obtain ⟨u, walk, f, edge⟩ := cuts.reaches_adjacentSite positive i nonfinal zBag
    have uBag : u ∈ cuts.parts.bag i := by
      induction walk with
      | refl => exact zBag
      | tail _ h _ =>
        obtain ⟨g, hg, join⟩ := h
        rcases join with ⟨_, eq⟩ | ⟨eq, _⟩
        · exact eq ▸ hg.2
        · exact eq ▸ hg.1
    have start := step absent attach (Or.inr (rank_val z)) (fun j _ => rootSafe j) (bagSafe zBag)
    have middle : G.Reaches allowed z.val u.val := by
      apply Multigraph.Reaches.substitute walk Subtype.val
      intro g hg
      exact step absent (Or.inl ⟨rfl, rfl⟩) (Or.inl (bagRank hg.1))
        (bagSafe hg.1) (bagSafe hg.2)
    have finish (j : Fin (n + 1)) (nextRank : r ∈ siteRanks j)
        (join : J.graph.Joins f u (x j)) : False := by
      have hj : j ∉ Y := fun h => absent (site_mem h nextRank)
      have targetSafe (k : Fin (n + 1)) (hk : k ∈ Y) : (x j).val ≠ (x k).val :=
        fun eq => hj ((x.injective (Subtype.ext eq)).symm ▸ hk)
      have joins : G.Joins f.val u.val (x j).val := by
        rcases join with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl ⟨congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩
        · exact Or.inr ⟨congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩
      exact separates j (start.trans (middle.trans
        (step absent joins (Or.inl (bagRank uBag)) (bagSafe uBag) targetSafe)))
    rcases edge with edge | edge
    · exact finish (Parts.leftSite i) (by
        have he : r = 2 * (Parts.leftSite i).val + 1 := zBag
        simp [siteRanks, he]) edge
    · exact finish (Parts.rightSite i) (by
        have he : r = 2 * (Parts.rightSite i).val - 1 := by
          change r = 2 * (i.val + 1) - 1
          omega
        simp [siteRanks, he]) edge

end ImmersionAssembly.Multigraph.Layout

namespace ImmersionAssembly.FiniteGraph

open Multigraph Finset

/-- The structural data from the proof before forming the nested layout.
The neighborhood bound concerns the parts specified by its selected separators. -/
def DvorakWollanLayoutData (t a w p : ℕ) : Prop :=
  ∀ (G : FiniteGraph) (W : Finset (Fin G.vertices)), G.ExcludesClique t →
    (∀ x ∈ W, ∀ y ∈ W, x ≠ y → G.EdgeConnected w x y) →
    ∃ A : Finset (Fin G.vertices), A ⊆ W ∧ A.card ≤ a ∧
      ((W \ A).card ≤ 2 ∨
        let J := G.graph.deleteSetPart (A : Set (Fin G.vertices))
        ∃ (n : ℕ) (x : Fin (n + 1) ↪ J.vertices)
          (cuts : Layout.SelectedSeparators J.graph x w),
          2 ≤ n ∧ Set.range x = {v | v.val ∈ W} ∧
          ∃ footprint : Fin G.vertices → Finset ℕ,
            (∀ u ∈ A, (footprint u).card ≤ p) ∧
            (∀ u ∈ A, ∀ z : J.vertices, ∀ e : Fin G.edges,
              G.graph.Incident e u → G.graph.Incident e z.val →
                ∃ r ∈ footprint u, cuts.HasRank z r))

/-- The order and narrow separators from Lemmas 7–9 of Dvořák–Wollan.
The separators here need neither be nested nor attain any minimum. -/
def DvorakWollanNarrowOrder (t a w : ℕ) : Prop :=
  ∀ (G : FiniteGraph) (W : Finset (Fin G.vertices)), G.ExcludesClique t →
    (∀ x ∈ W, ∀ y ∈ W, x ≠ y → G.EdgeConnected w x y) →
    ∃ A : Finset (Fin G.vertices), A ⊆ W ∧ A.card ≤ a ∧
      ((W \ A).card ≤ 2 ∨
        let J := G.graph.deleteSetPart (A : Set (Fin G.vertices))
        ∃ (n : ℕ) (x : Fin (n + 1) ↪ J.vertices),
          2 ≤ n ∧ Set.range x = {v | v.val ∈ W} ∧
          ∀ i, i ≠ 0 → i ≠ Fin.last n →
            ∃ S : Set J.vertices, Layout.IsSiteSeparator x i S ∧
              (J.graph.cut {x i} S).card < w)

/-- The mixed separator input from Dvořák–Klimošová, expressed on an
indexed terminal set. The weights suffice for the footprint estimate. -/
def MixedTerminalSeparatorBound (t w p : ℕ) : Prop :=
  ∀ (G : FiniteGraph) (q : ℕ) (site : Fin q ↪ Fin G.vertices) (c : Fin G.vertices),
    G.ExcludesClique t → c ∉ Set.range site → (∀ i, G.EdgeConnected w c (site i)) →
    ∃ (Y : Finset (Fin q)) (K : Finset (Fin G.edges)),
      3 * Y.card + 2 * K.card + 1 ≤ p ∧
      ∀ i, ¬ G.graph.Reaches
        {e | e ∉ K ∧ (∀ j ∈ Y, G.graph.tail e ≠ site j) ∧ (∀ j ∈ Y, G.graph.head e ≠ site j)}
        c (site i)

/-- Narrow separators and the mixed separator theorem give the chosen
minimum separators and the required footprint for every deleted vertex. -/
theorem DvorakWollanNarrowOrder.to_layoutData {t a w p : ℕ}
    (order : DvorakWollanNarrowOrder t a w) (mixed : MixedTerminalSeparatorBound t w p)
    (positive : 0 < w) : DvorakWollanLayoutData t a w p := by
  classical
  intro G W exclusion linkage
  obtain ⟨A, inside, budget, few | ⟨n, x, hn, sites, available⟩⟩ := order G W exclusion linkage
  · exact ⟨A, inside, budget, Or.inl few⟩
  let J := G.graph.deleteSetPart (A : Set (Fin G.vertices))
  obtain ⟨cuts⟩ := Layout.exists_selectedSeparators J.graph x (by omega) available
  let site : Fin (n + 1) ↪ Fin G.vertices := x.trans (Function.Embedding.subtype (· ∈ J.vertices))
  have local_footprint (u : Fin G.vertices) (hu : u ∈ A) :
      ∃ footprint : Finset ℕ, footprint.card ≤ p ∧
        ∀ z : J.vertices, ∀ e : Fin G.edges, G.graph.Incident e u → G.graph.Incident e z.val →
          ∃ r ∈ footprint, cuts.HasRank z r := by
    have outside : u ∉ Set.range site := by
      rintro ⟨i, eq⟩
      change (x i).val = u at eq
      exact (x i).property (eq.symm ▸ (show u ∈ (A : Set (Fin G.vertices)) from hu))
    have linked (i : Fin (n + 1)) : G.EdgeConnected w u (site i) := by
      have mem : x i ∈ Set.range x := Set.mem_range_self i
      rw [sites] at mem
      exact linkage u (inside hu) (site i) mem
        (fun eq => outside ⟨i, eq.symm⟩)
    obtain ⟨Y, K, cost, separated⟩ := mixed G (n + 1) site u exclusion outside linked
    obtain ⟨footprint, bound, hits⟩ :=
      Layout.footprint_of_mixed_separator G.graph (A : Set (Fin G.vertices)) cuts positive
        hu Y K separated
    exact ⟨footprint, bound.trans cost,
      fun z e h₁ h₂ => ⟨cuts.parts.rank z, hits z e h₁ h₂, cuts.hasRank_parts_rank z⟩⟩
  choose footprint bound hits using local_footprint
  let allFootprints (u : Fin G.vertices) : Finset ℕ :=
    if h : u ∈ A then footprint u h else ∅
  refine ⟨A, inside, budget, Or.inr ⟨n, x, cuts, hn, sites, allFootprints, ?_, ?_⟩⟩
  · intro u hu
    simpa only [allFootprints, dif_pos hu] using bound u hu
  · intro u hu z e h₁ h₂
    simpa only [allFootprints, dif_pos hu] using hits u hu z e h₁ h₂

/-- The selected-separator form of the structural input for all excluded cliques. -/
def DvorakWollanLayoutDataTheorem : Prop :=
  ∀ t ≥ 3, ∃ a w p : ℕ, 1 ≤ a ∧ 1 ≤ w ∧ 1 ≤ p ∧ DvorakWollanLayoutData t a w p

end ImmersionAssembly.FiniteGraph
