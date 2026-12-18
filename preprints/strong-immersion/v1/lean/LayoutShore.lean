import LayoutWires

namespace ImmersionAssembly.Multigraph.Layout

variable {V E : Type*} {n : ℕ}

/-- The separator shores in layout order. The conditions say which sites
each separator contains, and give the initial, terminal and adjacent shores. -/
structure NestedShore (V : Type*) (n : ℕ) where
  site : Fin (n + 1) ↪ V
  shore : Fin (n + 1) → Set V
  site_mem : ∀ i j, site j ∈ shore i ↔ j < i
  first : shore 0 = ∅
  last : shore (Fin.last n) = {site (Fin.last n)}ᶜ
  next : ∀ i : Fin n, shore (Parts.leftSite i) ∪ {site (Parts.leftSite i)} ⊆ shore (Parts.rightSite i)

namespace NestedShore

variable (S : NestedShore V n)

theorem monotone : Monotone S.shore :=
  Fin.monotone_iff_le_succ.mpr fun i => (Set.subset_union_left.trans (S.next i))

private def enters (v : V) (k : ℕ) : Prop :=
  ∃ h : k < n + 1, v ∈ S.shore ⟨k, h⟩

private theorem eventually_enters (v : V) (hv : v ∉ Set.range S.site) : ∃ k, S.enters v k := by
  refine ⟨n, by omega, ?_⟩
  change v ∈ S.shore (Fin.last n)
  rw [S.last]
  exact fun h => hv ⟨Fin.last n, h.symm⟩

private noncomputable def entry (v : V) (hv : v ∉ Set.range S.site) : ℕ := by
  classical
  exact Nat.find (S.eventually_enters v hv)

private theorem entry_spec (v : V) (hv : v ∉ Set.range S.site) :
    S.enters v (S.entry v hv) :=
  @Nat.find_spec _ (Classical.decPred _) _

private theorem entry_pos (v : V) (hv : v ∉ Set.range S.site) : 0 < S.entry v hv := by
  by_contra! h
  have he : S.entry v hv = 0 := by omega
  obtain ⟨_, hm⟩ := he ▸ S.entry_spec v hv
  change v ∈ S.shore 0 at hm
  simp [S.first] at hm

private theorem entry_le (v : V) (hv : v ∉ Set.range S.site) : S.entry v hv ≤ n := by
  obtain ⟨h, _⟩ := S.entry_spec v hv
  omega

private theorem mem_shore_iff_entry_le (v : V) (hv : v ∉ Set.range S.site) (i : Fin (n + 1)) :
    v ∈ S.shore i ↔ S.entry v hv ≤ i.val := by
  classical
  constructor
  · intro hm
    exact Nat.find_min' (S.eventually_enters v hv) (show S.enters v i.val from ⟨i.isLt, hm⟩)
  · intro hi
    obtain ⟨h, hv'⟩ := S.entry_spec v hv
    exact S.monotone (show (⟨S.entry v hv, h⟩ : Fin (n + 1)) ≤ i from hi) hv'

private noncomputable def rank (v : V) : ℕ := by
  classical
  exact if h : v ∈ Set.range S.site then 2 * h.choose.val else 2 * S.entry v h - 1

private theorem rank_le (v : V) : S.rank v ≤ 2 * n := by
  classical
  unfold rank
  split
  · rename_i h
    have := h.choose.isLt
    omega
  · rename_i h
    have := S.entry_le v h
    omega

private theorem rank_eq_site (i : Fin (n + 1)) (v : V) :
    S.rank v = 2 * i.val ↔ v = S.site i := by
  classical
  unfold rank
  split
  · rename_i h
    constructor
    · intro he
      have hj : h.choose = i := Fin.ext (by omega)
      exact h.choose_spec.symm.trans (congrArg S.site hj)
    · intro he
      have hj : h.choose = i := S.site.injective (h.choose_spec.trans he)
      simp [hj]
  · rename_i h
    constructor
    · intro he
      have := S.entry_pos v h
      omega
    · intro he
      exact (h ⟨i, he.symm⟩).elim

/-- Recover the rank of each site or bag vertex from the nested shores.
A nonsite vertex first enters at the right boundary of its bag. -/
noncomputable def parts : Parts V n :=
  ⟨S.rank, S.site, S.rank_le, S.rank_eq_site⟩

theorem parts_shore (i : Fin (n + 1)) : S.parts.shore i = S.shore i := by
  classical
  ext v
  change S.rank v < 2 * i.val ↔ v ∈ S.shore i
  unfold rank
  split
  · rename_i h
    have hm := S.site_mem i h.choose
    rw [h.choose_spec] at hm
    rw [hm]
    change 2 * h.choose.val < 2 * i.val ↔ h.choose.val < i.val
    omega
  · rename_i h
    rw [S.mem_shore_iff_entry_le v h i]
    have := S.entry_pos v h
    omega

theorem parts_bag (i : Fin n) :
    S.parts.bag i = S.shore (Parts.rightSite i) \ (S.shore (Parts.leftSite i) ∪
      {S.site (Parts.leftSite i)}) := by
  rw [← S.parts_shore (Parts.rightSite i), ← S.parts_shore (Parts.leftSite i)]
  ext v
  change S.parts.rank v = 2 * i.val + 1 ↔
    v ∈ S.parts.shore (Parts.rightSite i) ∧ v ∉ S.parts.shore (Parts.leftSite i) ∪
      {S.parts.site (Parts.leftSite i)}
  simp only [Parts.shore, Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff, ← S.parts.eq_site]
  omega

end NestedShore

namespace Parts

variable (L : Parts V n)

def IsSeparator (i : Fin (n + 1)) (X : Set V) : Prop :=
  ∀ j, L.site j ∈ X ↔ j < i

variable (G : Multigraph V E) [Fintype E]

/-- The narrow minimizing shore condition, in the coordinates of the parts. -/
structure Minimum (width : ℕ) : Prop where
  narrow : ∀ i, (G.cut {L.site i} (L.shore i)).card < width
  min : ∀ i X, L.IsSeparator i X → (G.cut {L.site i} (L.shore i)).card ≤ (G.cut {L.site i} X).card

theorem wire_card_lt {w : ℕ} (h : L.Minimum G w) (i : Fin (n + 1)) :
    Nat.card (L.WireAt G i) < w := by
  rw [L.wire_card G]
  exact h.narrow i

theorem bag_no_site {i : Fin n} {v : V} (hv : v ∈ L.bag i) {j : Fin (n + 1)} :
    v ≠ L.site j := by
  intro he
  have hr : L.rank v = 2 * i.val + 1 := hv
  have hs : L.rank v = 2 * j.val := (L.eq_site j v).mpr he
  omega

theorem left_move {w : ℕ} (h : L.Minimum G w) (i : Fin n) {Z : Set V} (hZ : Z ⊆ L.bag i) :
    (G.between {L.site (leftSite i)} (L.shore (leftSite i)) Z).card ≤
    (G.between {L.site (leftSite i)} Z (L.shore (leftSite i) ∪ Z)ᶜ).card := by
  apply G.separator_min_move
  · rw [Set.disjoint_left]
    intro v hv hz
    have hl : L.rank v < 2 * i.val := hv
    have hr : L.rank v = 2 * i.val + 1 := hZ hz
    omega
  · apply h.min
    intro j
    rw [Set.mem_union, L.mem_prefix_site]
    exact or_iff_left_of_imp (fun he => (L.bag_no_site (hZ he) rfl).elim)

theorem right_move {w : ℕ} (h : L.Minimum G w) (i : Fin n) {Z : Set V} (hZ : Z ⊆ L.bag i) :
    (G.between {L.site (rightSite i)} (L.shore (rightSite i))ᶜ Z).card ≤
    (G.between {L.site (rightSite i)} Z ((L.shore (rightSite i))ᶜ ∪ Z)ᶜ).card := by
  have cut_complement (A X : Set V) : G.cut A Xᶜ = G.cut A X := by
    ext e
    simp only [mem_cut, Set.mem_compl_iff]
    tauto
  apply G.separator_min_move
  · rw [Set.disjoint_left]
    intro v hv hz
    have hr : L.rank v = 2 * i.val + 1 := hZ hz
    have hl : ¬ L.rank v < 2 * (i.val + 1) := hv
    omega
  · have he : ((L.shore (rightSite i))ᶜ ∪ Z)ᶜ = L.shore (rightSite i) \ Z := by
      ext v
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_sdiff]
      tauto
    rw [cut_complement _ (L.shore (rightSite i)), ← cut_complement _ ((L.shore (rightSite i))ᶜ ∪ Z), he]
    apply h.min
    intro j
    rw [Set.mem_sdiff, L.mem_prefix_site]
    exact and_iff_left_of_imp (fun _ hz => L.bag_no_site (hZ hz) rfl)

end Parts
end ImmersionAssembly.Multigraph.Layout
