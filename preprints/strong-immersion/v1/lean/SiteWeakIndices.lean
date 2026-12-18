import SiteStructural

namespace ImmersionAssembly.Multigraph.Layout.PathLike

open Finset

variable {V E : Type*} [Fintype E] {G : Multigraph V E} {w : ℕ} (L : PathLike G w)

private theorem clip_inter (x : V) {S T : Set V} (hs : x ∉ S) (ht : x ∉ T) :
    (G.cut ∅ (S ∩ T)).card ≤ (G.cut ∅ S).card + (G.cut {x} T).card := by
  classical
  refine (card_le_card (show G.cut ∅ (S ∩ T) ⊆ G.cut ∅ S ∪ G.cut {x} T from ?_)).trans
    (card_union_le _ _)
  intro e he
  simp only [mem_cut, Set.notMem_empty, not_false_eq_true, true_and, Set.mem_inter_iff] at he
  simp only [mem_union, mem_cut, Set.notMem_empty, not_false_eq_true, true_and, Set.mem_singleton_iff]
  have hl : G.tail e = x → G.tail e ∉ S ∧ G.tail e ∉ T := fun h => ⟨h ▸ hs, h ▸ ht⟩
  have hr : G.head e = x → G.head e ∉ S ∧ G.head e ∉ T := fun h => ⟨h ▸ hs, h ▸ ht⟩
  tauto

private theorem clip_union (x : V) {S T : Set V} (hs : x ∈ S) :
    (G.cut ∅ (S ∪ T ∪ {x})).card ≤ (G.cut ∅ S).card + (G.cut {x} T).card := by
  classical
  have hx : ({x} : Set V) ⊆ S ∪ T := Set.singleton_subset_iff.mpr (Or.inl hs)
  rw [Set.union_eq_left.mpr hx]
  refine (card_le_card (show G.cut ∅ (S ∪ T) ⊆ G.cut ∅ S ∪ G.cut {x} T from ?_)).trans
    (card_union_le _ _)
  intro e he
  simp only [mem_cut, Set.notMem_empty, not_false_eq_true, true_and, Set.mem_union] at he
  simp only [mem_union, mem_cut, Set.notMem_empty, not_false_eq_true, true_and, Set.mem_singleton_iff]
  have hl : G.tail e = x → G.tail e ∈ S := fun h => h ▸ hs
  have hr : G.head e = x → G.head e ∈ S := fun h => h ▸ hs
  tauto

/-- Localize a weak cut to its one bag, using the two width bounds. -/
theorem Weak.exists_local_shore {i : L.Band} (weak : L.Weak i) :
    ∃ Z : Set V, L.preceding (L.left i) ∪ {L.site (L.left i)} ⊆ Z ∧
      Z ⊆ L.preceding (L.right i) ∧ (G.cut ∅ Z).card < 4 * w := by
  obtain ⟨U, initial, small⟩ := weak
  let l := L.left i
  let r := L.right i
  have adjacent : l < r := by change i.val < i.val + 1; omega
  have rightOut : L.site r ∉ U := fun h => (not_le_of_gt adjacent) ((initial r).mp h)
  have rightOut' : L.site r ∉ L.preceding r := fun h => (lt_irrefl r) ((L.site_mem_prefix r r).mp h)
  have leftIn : L.site l ∈ U ∩ L.preceding r :=
    ⟨(initial l).mpr le_rfl, (L.site_mem_prefix r l).mpr adjacent⟩
  let Z := (U ∩ L.preceding r) ∪ L.preceding l ∪ {L.site l}
  have within : L.preceding l ⊆ L.preceding r := by
    intro z hz
    change L.rank z < 2 * l.val + 1 at hz
    change L.rank z < 2 * r.val + 1
    have vals : l.val < r.val := adjacent
    omega
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro z hz
    exact hz.elim (fun h => Or.inl (Or.inr h)) Or.inr
  · exact Set.union_subset (Set.union_subset Set.inter_subset_right within)
      (Set.singleton_subset_iff.mpr leftIn.2)
  · have a := clip_inter (G := G) (L.site r) rightOut rightOut'
    have b := clip_union (G := G) (T := L.preceding l) (L.site l) leftIn
    have wl := L.width l
    have wr := L.width r
    change (G.cut {L.site l} (L.preceding l)).card < w at wl
    change (G.cut {L.site r} (L.preceding r)).card < w at wr
    change (G.cut ∅ Z).card < 4 * w
    unfold Z
    omega

private theorem count_local_intervals {n : ℕ} (weak : Finset (Fin n)) (affected : Finset ℕ)
    (hit : ∀ i ∈ weak, ∀ j ∈ weak, i < j →
      ∃ r ∈ affected, 2 * i.val + 2 ≤ r ∧ r ≤ 2 * j.val + 2) :
    weak.card ≤ 2 * affected.card + 1 := by
  let order := weak.orderEmbOfFin rfl
  let left (k : Fin (weak.card - 1)) : Fin weak.card := ⟨k.val, by have := k.isLt; omega⟩
  let right (k : Fin (weak.card - 1)) : Fin weak.card := ⟨k.val + 1, by have := k.isLt; omega⟩
  have has (k : Fin (weak.card - 1)) :=
    hit (order (left k)) (weak.orderEmbOfFin_mem rfl (left k))
      (order (right k)) (weak.orderEmbOfFin_mem rfl (right k))
      (order.strictMono (show left k < right k by change k.val < k.val + 1; omega))
  choose rank inRanks bounds using has
  let charge (k : Fin (weak.card - 1)) : affected × Fin 2 :=
    (⟨rank k, inRanks k⟩, ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩)
  have monotone_gap {i j : Fin (weak.card - 1)} (gap : i.val + 1 < j.val) :
      rank i < rank j := by
    have ordered := order.strictMono (show right i < left j from gap)
    have lo := (bounds j).1
    have hi := (bounds i).2
    change (order (right i)).val < (order (left j)).val at ordered
    omega
  have inj : Function.Injective charge := by
    intro i j he
    have ranks : rank i = rank j := congrArg (fun p : affected × Fin 2 => p.1.val) he
    have parity : i.val % 2 = j.val % 2 := congrArg (fun p : affected × Fin 2 => p.2.val) he
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact (ne_of_lt (monotone_gap (show i.val + 1 < j.val by omega))) ranks
    · exact (ne_of_lt (monotone_gap (show j.val + 1 < i.val by omega))) ranks.symm
  have bound := Fintype.card_le_of_injective charge inj
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe] at bound
  omega

end ImmersionAssembly.Multigraph.Layout.PathLike

namespace ImmersionAssembly.FiniteGraph

open Multigraph Multigraph.Layout Finset

/-- Lemma 5.3. Successive local weak cuts must enclose a part with a
neighbour in the deleted set. Each such part is charged at most twice. -/
theorem weak_indices_bound {G : FiniteGraph} {w h a p : ℕ}
    (A : Finset (Fin G.vertices)) (L : PathLike (G.graph.deleteSetPart (A : Set _)).graph w)
    (threshold : 8 * w ≤ h) (size : A.card ≤ a) (footprint : Fin G.vertices → Finset ℕ)
    (smallFootprint : ∀ u ∈ A, (footprint u).card ≤ p)
    (near : ∀ u ∈ A, ∀ z : (G.graph.deleteSetPart (A : Set _)).vertices, ∀ e : Fin G.edges,
      G.graph.Incident e u → G.graph.Incident e z.val → L.rank z ∈ footprint u)
    (linked : ∀ i : L.Band, G.EdgeConnected h (L.site (L.right i)).val (L.site (L.left i)).val) :
    L.weakIndices.card ≤ 2 * a * p + 1 := by
  classical
  let J := G.graph.deleteSetPart (A : Set _)
  let touched := A.biUnion footprint
  have touchedBound : touched.card ≤ a * p := calc
    _ ≤ ∑ u ∈ A, (footprint u).card := card_biUnion_le
    _ ≤ ∑ _u ∈ A, p := sum_le_sum smallFootprint
    _ = A.card * p := by simp
    _ ≤ a * p := Nat.mul_le_mul_right _ size
  have hit (i : L.Band) (hi : i ∈ L.weakIndices) (j : L.Band) (hj : j ∈ L.weakIndices) (ij : i < j) :
      ∃ r ∈ touched, 2 * i.val + 2 ≤ r ∧ r ≤ 2 * j.val + 2 := by
    obtain ⟨S, Sl, Sr, smallS⟩ := PathLike.Weak.exists_local_shore L ((L.mem_weakIndices i).mp hi)
    obtain ⟨T, Tl, Tr, smallT⟩ := PathLike.Weak.exists_local_shore L ((L.mem_weakIndices j).mp hj)
    let X : Set (Fin G.vertices) := Subtype.val '' S
    let Y : Set (Fin G.vertices) := Subtype.val '' T
    have diff : Y \ X = Subtype.val '' (T \ S) := (Set.image_sdiff Subtype.val_injective _ _).symm
    by_contra! noHit
    have outA (u : Fin G.vertices) (hu : u ∈ A) : u ∉ Y \ X := by
      rw [diff]
      rintro ⟨z, _, rfl⟩
      exact z.property hu
    have untouched (z : J.vertices) (hz : z ∈ T \ S) : L.rank z ∉ touched := by
      intro belongs
      have lower : 2 * i.val + 1 ≤ L.rank z := by
        by_contra! h
        exact hz.2 (Sl (Or.inl h))
      have ne : L.rank z ≠ 2 * i.val + 1 := fun eq => hz.2
        (Sl (Or.inr ((L.rank_site (L.left i) z).mp eq)))
      have upper := Tr hz.1
      change L.rank z < 2 * (j.val + 1) + 1 at upper
      have past := noHit _ belongs (show 2 * i.val + 2 ≤ L.rank z by omega)
      omega
    have safe (e : Fin G.edges) (he : ¬ (G.graph.tail e ∈ Y \ X ↔ G.graph.head e ∈ Y \ X)) :
        G.graph.tail e ∉ (A : Set _) ∧ G.graph.head e ∉ (A : Set _) := by
      constructor
      · intro ht
        have hh : G.graph.head e ∈ Y \ X := by
          by_contra hn
          exact he (iff_of_false (outA _ ht) hn)
        rw [diff] at hh
        obtain ⟨z, hz, eq⟩ := hh
        exact untouched z hz (mem_biUnion.mpr ⟨_, ht, near _ ht z e (Or.inl rfl) (Or.inr eq.symm)⟩)
      · intro hh
        have ht : G.graph.tail e ∈ Y \ X := by
          by_contra hn
          exact he (iff_of_false hn (outA _ hh))
        rw [diff] at ht
        obtain ⟨z, hz, eq⟩ := ht
        exact untouched z hz (mem_biUnion.mpr ⟨_, hh, near _ hh z e (Or.inr rfl) (Or.inl eq.symm)⟩)
    have rightIn : (L.site (L.right i)).val ∈ Y \ X := by
      rw [diff]
      have order : L.right i ≤ L.left j := by
        change i.val + 1 ≤ j.val
        exact ij
      refine ⟨_, ⟨Tl ?_, fun h => (lt_irrefl _) ((L.site_mem_prefix _ _).mp (Sr h))⟩, rfl⟩
      rcases lt_or_eq_of_le order with smaller | eq
      · exact Or.inl ((L.site_mem_prefix _ _).mpr smaller)
      · exact Or.inr (congrArg L.site eq)
    have leftOut : (L.site (L.left i)).val ∉ Y \ X :=
      fun h => h.2 ⟨_, Sl (Or.inr rfl), rfl⟩
    have lower := linked i (Y \ X) rightIn leftOut
    have upper := card_le_card (G.graph.cut_diff_subset (A := (A : Set _)) (S := X) (T := Y) safe)
    have sum := card_union_le (G.graph.cut (A : Set _) X) (G.graph.cut (A : Set _) Y)
    rw [← G.graph.deleteSetPart_cut_card (A : Set _) S] at sum
    rw [← G.graph.deleteSetPart_cut_card (A : Set _) T] at sum
    change ((G.graph.cut (A : Set _) X) ∪ (G.graph.cut (A : Set _) Y)).card ≤ _ at sum
    omega
  have localBound := PathLike.count_local_intervals L.weakIndices touched hit
  have scale := Nat.mul_le_mul_left 2 touchedBound
  rw [← Nat.mul_assoc] at scale
  omega

end ImmersionAssembly.FiniteGraph
