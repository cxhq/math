import HighLayoutStructural

namespace ImmersionAssembly.Multigraph

open Finset

variable {V E : Type*} (G : Multigraph V E)

/-- Physical edges surviving deletion of specified vertices and edges. -/
def remaining (avoid : Set V) (remove : Set E) : Set E :=
  {e | e ∉ remove ∧ ∀ z ∈ avoid, ¬ G.Incident e z}

theorem remaining_anti {A B : Set V} {K L : Set E} (vertices : A ⊆ B) (edges : K ⊆ L) :
    G.remaining B L ⊆ G.remaining A K :=
  fun _ h => ⟨fun hK => h.1 (edges hK), fun z hz => h.2 z (vertices hz)⟩

/-- Truncate at the first contact with a set of terminals. -/
theorem reaches_first_contact {S : Set E} {B : Set V} {u v : V} (hu : u ∉ B) (hv : v ∈ B)
    (reach : G.Reaches S u v) :
    ∃ z ∈ B, G.Reaches (S ∩ G.remaining (B \ {z}) ∅) u z := by
  suffices ∀ v, G.Reaches S u v →
    (v ∉ B ∧ G.Reaches (S ∩ G.remaining B ∅) u v) ∨
      ∃ z ∈ B, G.Reaches (S ∩ G.remaining (B \ {z}) ∅) u z by
    exact (this v reach).resolve_left (fun h => h.1 hv)
  intro v p
  induction p with
  | refl => exact Or.inl ⟨hu, Reaches.refl⟩
  | @tail x y prior step ih =>
    obtain ⟨e, he, hj⟩ := step
    rcases ih with ⟨hx, p⟩ | done
    · by_cases hy : y ∈ B
      · refine Or.inr ⟨y, hy, (p.mono ?_).trans (Reaches.single ?_ hj)⟩
        · exact Set.inter_subset_inter_right _ (G.remaining_anti Set.sdiff_subset (fun _ h => h))
        · exact ⟨he, Set.notMem_empty _, fun z hz incident =>
            ((hj.incident_iff).mp incident).elim (fun eq => hx (eq ▸ hz.1)) hz.2⟩
      · exact Or.inl ⟨hy, p.trans (Reaches.single
          ⟨he, Set.notMem_empty _, fun z hz incident =>
            ((hj.incident_iff).mp incident).elim (fun eq => hx (eq ▸ hz)) (fun eq => hy (eq ▸ hz))⟩ hj)⟩
    · exact Or.inr done

/-- If removed edges separate two sets, the reachable shore has a cut made
up of those edges. This makes the reachability and cut versions compatible. -/
theorem exists_cut_subset_of_no_reaches [Fintype E] {A X Y : Set V} {K : Finset E}
    (avoid : Disjoint X A)
    (separated : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Reaches (G.remaining A ↑K) x y) :
    ∃ S : Set V, X ⊆ S ∧ Disjoint Y S ∧ G.cut A S ⊆ K := by
  let S : Set V := {v | v ∉ A ∧ ∃ x ∈ X, G.Reaches (G.remaining A ↑K) x v}
  refine ⟨S, fun x hx => ⟨fun ha => Set.disjoint_left.mp avoid hx ha, x, hx, Reaches.refl⟩,
    Set.disjoint_left.mpr fun y hy h => ?_, ?_⟩
  · obtain ⟨_, x, hx, p⟩ := h
    exact separated x hx y hy p
  · intro e he
    obtain ⟨ht, hh, cross⟩ := (G.mem_cut).mp he
    by_contra absent
    have allowed : e ∈ G.remaining A ↑K := ⟨absent, fun z hz incident =>
      incident.elim (fun h => ht (h.symm ▸ hz)) (fun h => hh (h.symm ▸ hz))⟩
    apply cross
    constructor
    · rintro ⟨_, x, hx, p⟩
      exact ⟨hh, x, hx, p.trans (Reaches.single allowed (Or.inl ⟨rfl, rfl⟩))⟩
    · rintro ⟨_, x, hx, p⟩
      exact ⟨ht, x, hx, p.trans (Reaches.single allowed (Or.inr ⟨rfl, rfl⟩))⟩

theorem reaches_of_small_edge_deletion [Fintype E] {u v : V} {w : ℕ} {K : Finset E}
    (connected : ∀ S : Set V, u ∈ S → v ∉ S → w ≤ (G.cut ∅ S).card)
    (small : K.card < w) : G.Reaches (G.remaining ∅ ↑K) u v := by
  by_contra absent
  obtain ⟨S, on, off, cut⟩ := G.exists_cut_subset_of_no_reaches (X := {u}) (Y := {v})
    (A := ∅) (by simp) (by simpa using absent)
  exact (not_lt_of_ge ((connected S (on rfl) (Set.disjoint_left.mp off rfl)).trans
    (Finset.card_le_card cut))) small

end ImmersionAssembly.Multigraph

namespace ImmersionAssembly.FiniteGraph

open Multigraph Finset

variable (G : FiniteGraph)

/-- Terminal adjacency with the other terminals removed. The cut and
edge-disjoint-path descriptions agree by edge Menger. -/
def terminalGraph (W : Finset (Fin G.vertices)) (m : ℕ) : SimpleGraph (Fin G.vertices) where
  Adj x y := x ∈ W ∧ y ∈ W ∧ x ≠ y ∧
    ∀ K : Finset (Fin G.edges), K.card < m →
      G.graph.Reaches (G.graph.remaining ((↑W : Set _) \ {x, y}) ↑K) x y
  symm := by
    constructor
    intro x y h
    refine ⟨h.2.1, h.1, h.2.2.1.symm, fun K hK => ?_⟩
    simpa only [Set.pair_comm x y] using (h.2.2.2 K hK).symm
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

/-- A mixed separator with an unweighted size bound, which suffices for
the cut construction. -/
def SmallTerminalSeparators (t w s : ℕ) : Prop :=
  ∀ (G : FiniteGraph) (T : Finset (Fin G.vertices)) (x : Fin G.vertices),
    G.ExcludesClique t → x ∉ T → (∀ y ∈ T, G.EdgeConnected w x y) →
    ∃ (Y : Finset (Fin G.vertices)) (K : Finset (Fin G.edges)),
      Y ⊆ T ∧ Y.card + K.card ≤ s ∧
      ∀ y ∈ T, ¬ G.graph.Reaches (G.graph.remaining ↑Y ↑K) x y

theorem MixedTerminalSeparatorBound.small {t w s : ℕ} (mixed : MixedTerminalSeparatorBound t w s) :
    SmallTerminalSeparators t w s := by
  classical
  intro G T x excluded outside linked
  let names := (Fintype.equivFin (↑T : Type)).symm
  let site : Fin (Fintype.card (↑T : Type)) ↪ Fin G.vertices :=
    names.toEmbedding.trans (Function.Embedding.subtype (· ∈ T))
  have image : Set.range site = (↑T : Set _) := by
    ext y
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (names i).property, fun hy => ⟨names.symm ⟨y, hy⟩, by
      change (names (names.symm ⟨y, hy⟩)).val = y
      exact congrArg Subtype.val (names.apply_symm_apply ⟨y, hy⟩)⟩⟩
  obtain ⟨Y, K, cost, separated⟩ := mixed G _ site x excluded (image.symm ▸ outside)
    (fun i => linked _ (show (site i) ∈ (↑T : Set _) from image ▸ Set.mem_range_self i))
  refine ⟨Y.map site, K, ?_, by rw [Finset.card_map]; omega, ?_⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
    exact (show (site i) ∈ (↑T : Set _) from image ▸ Set.mem_range_self i)
  · intro y hy
    obtain ⟨i, rfl⟩ : y ∈ Set.range site := image.symm ▸ (show y ∈ (↑T : Set _) from hy)
    intro p
    apply separated i
    apply p.mono
    intro e he
    refine ⟨he.1, (fun j hj eq => ?_), (fun j hj eq => ?_)⟩
    · exact he.2 _ (Finset.mem_map.mpr ⟨j, hj, rfl⟩) (Or.inl eq)
    · exact he.2 _ (Finset.mem_map.mpr ⟨j, hj, rfl⟩) (Or.inr eq)

theorem SmallTerminalSeparators.mono_connectivity {t w w' s : ℕ}
    (h : SmallTerminalSeparators t w s) (hw : w ≤ w') : SmallTerminalSeparators t w' s :=
  fun G T x excluded outside linked => h G T x excluded outside
    (fun y hy S hx ht => hw.trans (linked y hy S hx ht))

private theorem biUnion_bound {U T : Type*} [DecidableEq T] (A : Finset U) (parts : U → Finset T)
    (s : ℕ) (bound : ∀ u ∈ A, (parts u).card ≤ s) : (A.biUnion parts).card ≤ A.card * s := by
  refine (Finset.card_biUnion_le).trans ?_
  calc
    ∑ u ∈ A, (parts u).card ≤ ∑ _u ∈ A, s := Finset.sum_le_sum bound
    _ = A.card * s := by simp

private structure TerminalGroups {V : Type*} [DecidableEq V]
    (W A X Y : Finset V) : Prop where
  cover : W \ A = X ∪ Y
  disjoint : Disjoint X Y

namespace TerminalGroups

variable {V : Type*} [DecidableEq V] {W A X Y : Finset V} (part : TerminalGroups W A X Y)

include part

theorem left {x : V} (hx : x ∈ X) : x ∈ W ∧ x ∉ A := by
  exact Finset.mem_sdiff.mp (part.cover.symm ▸ (Finset.mem_union.mpr (Or.inl hx)))

theorem right {y : V} (hy : y ∈ Y) : y ∈ W ∧ y ∉ A := by
  exact Finset.mem_sdiff.mp (part.cover.symm ▸ (Finset.mem_union.mpr (Or.inr hy)))

theorem split {z : V} (hz : z ∈ W) : z ∈ A ∨ z ∈ X ∨ z ∈ Y := by
  by_cases ha : z ∈ A
  · exact Or.inl ha
  · exact Or.inr (Finset.mem_union.mp (part.cover ▸ Finset.mem_sdiff.mpr ⟨hz, ha⟩))

theorem swap : TerminalGroups W A Y X := ⟨part.cover.trans (Finset.union_comm X Y), part.disjoint.symm⟩

end TerminalGroups

private def sideBound (m s : ℕ) := s + s * s + s * (s * m)

private theorem not_mem_left_of_mem_right {V : Type*} {X Y : Finset V}
    (disjoint : Disjoint X Y) {y : V} (hy : y ∈ Y) : y ∉ X :=
  fun hx => Finset.disjoint_left.mp disjoint hx hy

private theorem pair_cut {W X Y : Finset (Fin G.vertices)} {m : ℕ}
    (subX : X ⊆ W) (subY : Y ⊆ W) (disjoint : Disjoint X Y)
    (separated : ∀ x ∈ X, ∀ y ∈ Y, ¬ (G.terminalGraph W m).Adj x y)
    {x y : Fin G.vertices} (hx : x ∈ X) (hy : y ∈ Y) :
    ∃ K : Finset (Fin G.edges), K.card < m ∧
      ¬ G.graph.Reaches (G.graph.remaining ((↑W : Set _) \ {x, y}) ↑K) x y := by
  classical
  by_contra! existsReach
  exact separated x hx y hy ⟨subX hx, subY hy,
    fun eq => not_mem_left_of_mem_right disjoint hy (eq ▸ hx), existsReach⟩

/-- Separate one prescribed terminal from the opposite side. Only the
bounded mixed separators around that terminal and their endpoints enter
the union of edge deletions. -/
private theorem separate_one_side {t w m s : ℕ} (mixed : SmallTerminalSeparators t w s)
    {W A X Y : Finset (Fin G.vertices)} (part : TerminalGroups W A X Y)
    (excluded : G.ExcludesClique t)
    (linked : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → G.EdgeConnected w x y)
    (separated : ∀ x ∈ X, ∀ y ∈ Y, ¬ (G.terminalGraph W m).Adj x y)
    {x : Fin G.vertices} (hx : x ∈ X) :
    ∃ K : Finset (Fin G.edges), K.card ≤ sideBound m s ∧
      ∀ y ∈ Y, ¬ G.graph.Reaches (G.graph.remaining (↑A : Set _) ↑K) x y := by
  classical
  have xY : x ∉ Y := fun hy => Finset.disjoint_left.mp part.disjoint hx hy
  obtain ⟨Y₀, K₀, hY₀, hcost₀, hsep₀⟩ := mixed G Y x excluded xY
    (fun z hz => linked x (part.left hx).1 z (part.right hz).1 (fun eq => xY (eq ▸ hz)))
  have perY (y : ↑Y₀) := mixed G X y.val excluded
    (not_mem_left_of_mem_right part.disjoint (hY₀ y.property))
    (fun z hz => linked y.val (part.right (hY₀ y.property)).1 z (part.left hz).1
      (fun eq => not_mem_left_of_mem_right part.disjoint (hY₀ y.property) (eq.symm ▸ hz)))
  choose X₁ K₁ incl₁ cost₁ sep₁ using perY
  have perPair (y : ↑Y₀) (z : ↑(X₁ y)) :=
    G.pair_cut (by intro _ hx; exact (part.left hx).1)
      (by intro _ hy; exact (part.right hy).1) part.disjoint separated
      (incl₁ y z.property) (hY₀ y.property)
  choose K₂ cost₂ sep₂ using perPair
  let firstUnion := Y₀.attach.biUnion K₁
  let secondUnion := Y₀.attach.biUnion (fun y => (X₁ y).attach.biUnion (K₂ y))
  let K := K₀ ∪ firstUnion ∪ secondUnion
  have K₁_le (y : ↑Y₀) : K₁ y ⊆ K := fun e he => mem_union.mpr (Or.inl (mem_union.mpr
    (Or.inr (Finset.mem_biUnion.mpr ⟨y, mem_attach _ _, he⟩))))
  have K₂_le (y : ↑Y₀) (z : ↑(X₁ y)) : K₂ y z ⊆ K := fun e he => mem_union.mpr
    (Or.inr (Finset.mem_biUnion.mpr ⟨y, mem_attach _ _, Finset.mem_biUnion.mpr ⟨z, mem_attach _ _, he⟩⟩))
  have costFirst : firstUnion.card ≤ s * s := by
    refine (biUnion_bound _ _ s (fun y _ => by have := cost₁ y; omega)).trans ?_
    simpa only [Finset.card_attach] using Nat.mul_le_mul_right s (show Y₀.card ≤ s by omega)
  have costSecond : secondUnion.card ≤ s * (s * m) := by
    refine (biUnion_bound _ _ (s * m) (fun y _ => ?_)).trans ?_
    · refine (biUnion_bound _ _ m (fun z _ => (cost₂ y z).le)).trans ?_
      simpa only [Finset.card_attach] using Nat.mul_le_mul_right m (show (X₁ y).card ≤ s by have := cost₁ y; omega)
    · simpa only [Finset.card_attach] using Nat.mul_le_mul_right (s * m) (show Y₀.card ≤ s by omega)
  refine ⟨K, ?_, ?_⟩
  · have card := (Finset.card_union_le (K₀ ∪ firstUnion) secondUnion).trans
      (Nat.add_le_add_right (Finset.card_union_le K₀ firstUnion) _)
    change K.card ≤ _ at card
    unfold sideBound
    omega
  · intro y hy route
    obtain ⟨target, htY, first⟩ := G.graph.reaches_first_contact (B := (↑Y : Set _)) xY hy route
    have targetY₀ : target ∈ Y₀ := by
      by_contra absent
      apply hsep₀ target htY
      apply first.mono
      intro e he
      have no₀ : e ∉ K₀ := fun hc => he.1.1 (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl hc))))
      exact ⟨no₀, fun z hz => he.2.2 z ⟨hY₀ hz, fun eq => absent (eq ▸ hz)⟩⟩
    let target₀ : ↑Y₀ := ⟨target, targetY₀⟩
    obtain ⟨source, hsX, last⟩ := G.graph.reaches_first_contact (B := (↑X : Set _))
      (not_mem_left_of_mem_right part.disjoint htY) hx first.symm
    have sourceX₁ : source ∈ X₁ target₀ := by
      by_contra absent
      apply sep₁ target₀ source hsX
      apply last.mono
      intro e he
      exact ⟨fun hk => he.1.1.1 (K₁_le target₀ hk), fun z hz =>
        he.2.2 z ⟨incl₁ target₀ hz, fun eq => absent (eq ▸ hz)⟩⟩
    apply sep₂ target₀ ⟨source, sourceX₁⟩
    apply last.symm.mono
    intro e he
    refine ⟨fun hk => he.1.1.1 (K₂_le target₀ ⟨source, sourceX₁⟩ hk), fun z hz => ?_⟩
    rcases part.split hz.1 with hA | hX | hY
    · exact he.1.1.2 z hA
    · exact he.2.2 z ⟨hX, fun eq => hz.2 (Or.inl eq)⟩
    · exact he.1.2.2 z ⟨hY, fun eq => hz.2 (Or.inr eq)⟩

private theorem reaches_deleted {t w m s : ℕ} (mixed : SmallTerminalSeparators t w s)
    {W A X Y : Finset (Fin G.vertices)} (part : TerminalGroups W A X Y)
    (excluded : G.ExcludesClique t)
    (linked : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → G.EdgeConnected w x y)
    (separated : ∀ x ∈ X, ∀ y ∈ Y, ¬ (G.terminalGraph W m).Adj x y)
    (budget : sideBound m s + A.card * s < w) (Ynonempty : Y.Nonempty)
    {x : Fin G.vertices} (hx : x ∈ X) :
    ∃ a ∈ A, ∀ K : Finset (Fin G.edges), K.card ≤ s →
      G.graph.Reaches (G.graph.remaining (((↑A : Set _) ∪ ↑Y) \ {a}) ↑K) x a := by
  classical
  by_contra! noConnector
  have fails (a : ↑A) := noConnector a.val a.property
  choose cuts small failsReach using fails
  obtain ⟨K₀, small₀, blocks₀⟩ := G.separate_one_side mixed part excluded linked separated hx
  let joined := A.attach.biUnion cuts
  let K := K₀ ∪ joined
  have smallJoined : joined.card ≤ A.card * s := by
    simpa only [Finset.card_attach] using biUnion_bound A.attach cuts s (fun a _ => small a)
  have smallK : K.card < w := (Finset.card_union_le _ _).trans_lt ((Nat.add_le_add small₀ smallJoined).trans_lt budget)
  obtain ⟨y, hy⟩ := Ynonempty
  have route := G.graph.reaches_of_small_edge_deletion (u := x) (v := y)
    (linked x (part.left hx).1 y (part.right hy).1
      (fun eq => (not_mem_left_of_mem_right part.disjoint hy) (eq ▸ hx))) smallK
  have outside : x ∉ (↑A : Set _) ∪ (↑Y : Set _) := fun h => h.elim (part.left hx).2
    (fun hxY => not_mem_left_of_mem_right part.disjoint hxY hx)
  obtain ⟨z, hz, reaches⟩ := G.graph.reaches_first_contact outside (Or.inr hy) route
  rcases hz with hA | hY
  · let a : ↑A := ⟨z, hA⟩
    apply failsReach a
    apply reaches.mono
    intro e he
    refine ⟨fun hk => he.1.1 (mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨a, mem_attach _ _, hk⟩))),
      he.2.2⟩
  · apply blocks₀ z hY
    apply reaches.mono
    intro e he
    refine ⟨fun hk => he.1.1 (mem_union.mpr (Or.inl hk)), fun u hu => ?_⟩
    exact he.2.2 u ⟨Or.inl hu, fun eq => (part.right hY).2 (eq ▸ hu)⟩

/-- A degree-independent threshold for the terminal separation lemma. -/
def terminalSeparationThreshold (a m s : ℕ) : ℕ :=
  sideBound m s + a * s + a * (s * sideBound m s) + 1

/-- Dvořák–Wollan's terminal separation lemma (Lemma 7). The proof uses
unions of separating edge sets, so it only needs the reachability form
of mixed terminal separation. -/
theorem terminal_separation {t w m s : ℕ} (mixed : SmallTerminalSeparators t w s)
    {W A X Y : Finset (Fin G.vertices)} (deleted : A ⊆ W)
    (cover : W \ A = X ∪ Y) (disjoint : Disjoint X Y)
    (excluded : G.ExcludesClique t)
    (linked : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → G.EdgeConnected w x y)
    (separated : ∀ x ∈ X, ∀ y ∈ Y, ¬ (G.terminalGraph W m).Adj x y)
    (budget : terminalSeparationThreshold A.card m s ≤ w) :
    ∃ S : Set (Fin G.vertices), (↑X : Set _) ⊆ S ∧ Disjoint (↑Y : Set _) S ∧
      (G.graph.cut (↑A : Set _) S).card < w := by
  classical
  let part : TerminalGroups W A X Y := ⟨cover, disjoint⟩
  have perA (a : ↑A) := mixed G Y a.val excluded (fun ha => (part.right ha).2 a.property)
    (fun y hy => linked a.val (deleted a.property) y (part.right hy).1
      (fun eq => (part.right hy).2 (eq ▸ a.property)))
  choose endpoints firstCuts subsetEndpt firstCost firstBlocks using perA
  have perY (a : ↑A) (y : ↑(endpoints a)) := G.separate_one_side mixed part.swap excluded linked
    (fun y hy x hx edge => separated x hx y hy edge.symm) (subsetEndpt a y.property)
  choose secondCuts secondCost secondBlocks using perY
  let firstUnion := A.attach.biUnion firstCuts
  let secondUnion := A.attach.biUnion (fun a => (endpoints a).attach.biUnion (secondCuts a))
  let K := firstUnion ∪ secondUnion
  have first_le (a : ↑A) : firstCuts a ⊆ K := fun e he => mem_union.mpr
    (Or.inl (Finset.mem_biUnion.mpr ⟨a, mem_attach _ _, he⟩))
  have second_le (a : ↑A) (y : ↑(endpoints a)) : secondCuts a y ⊆ K := fun e he => mem_union.mpr
    (Or.inr (Finset.mem_biUnion.mpr ⟨a, mem_attach _ _, Finset.mem_biUnion.mpr ⟨y, mem_attach _ _, he⟩⟩))
  have smallFirst : firstUnion.card ≤ A.card * s := by
    simpa only [Finset.card_attach] using biUnion_bound A.attach firstCuts s
      (fun a _ => by have := firstCost a; omega)
  have smallSecond : secondUnion.card ≤ A.card * (s * sideBound m s) := by
    rw [← Finset.card_attach (s := A)]
    apply biUnion_bound
    intro a _
    refine (biUnion_bound _ _ (sideBound m s) (fun y _ => secondCost a y)).trans ?_
    simpa only [Finset.card_attach] using Nat.mul_le_mul_right (sideBound m s)
      (show (endpoints a).card ≤ s by have := firstCost a; omega)
  have smallK : K.card < w := by
    have h := (Finset.card_union_le firstUnion secondUnion).trans (Nat.add_le_add smallFirst smallSecond)
    change K.card ≤ _ at h
    unfold terminalSeparationThreshold at budget
    omega
  have smallConnector : sideBound m s + A.card * s < w := by
    unfold terminalSeparationThreshold at budget
    omega
  have blocked (x : Fin G.vertices) (hx : x ∈ X) (y : Fin G.vertices) (hy : y ∈ Y) :
      ¬ G.graph.Reaches (G.graph.remaining (↑A : Set _) ↑K) x y := by
    intro route
    obtain ⟨z, hz, reaches⟩ := G.graph.reaches_first_contact (B := (↑Y : Set _))
      (fun h => Finset.disjoint_left.mp disjoint hx h) hy route
    obtain ⟨a, ha, connector⟩ := G.reaches_deleted mixed part excluded linked separated smallConnector ⟨y, hy⟩ hx
    let a₀ : ↑A := ⟨a, ha⟩
    have selected : z ∈ endpoints a₀ := by
      by_contra absent
      apply firstBlocks a₀ z hz
      refine ((connector (firstCuts a₀) (by have := firstCost a₀; omega)).symm.mono ?_).trans (reaches.mono ?_)
      · intro e he
        exact ⟨he.1, fun u hu => he.2 u ⟨Or.inr (subsetEndpt a₀ hu),
          fun eq => (part.right (subsetEndpt a₀ hu)).2 (eq ▸ ha)⟩⟩
      · intro e he
        exact ⟨fun hk => he.1.1 (first_le a₀ hk), fun u hu =>
          he.2.2 u ⟨subsetEndpt a₀ hu, fun eq => absent (eq ▸ hu)⟩⟩
    apply secondBlocks a₀ ⟨z, selected⟩ x hx
    exact reaches.symm.mono (fun _ he => ⟨fun hk => he.1.1 (second_le a₀ ⟨z, selected⟩ hk), he.1.2⟩)
  obtain ⟨S, left, right, cut⟩ := G.graph.exists_cut_subset_of_no_reaches (K := K)
    (Set.disjoint_left.mpr fun _ h => (part.left h).2) blocked
  exact ⟨S, left, right, (Finset.card_le_card cut).trans_lt smallK⟩

/-- Linearize the auxiliary graph by deleting a bounded set of terminals.
Only its surviving adjacency restriction is needed in the cut argument. -/
def TerminalLinearizationBound (t w m a : ℕ) : Prop :=
  ∀ (G : FiniteGraph) (W : Finset (Fin G.vertices)), G.ExcludesClique t →
    (∀ x ∈ W, ∀ y ∈ W, x ≠ y → G.EdgeConnected w x y) →
    ∃ A : Finset (Fin G.vertices), A ⊆ W ∧ A.card ≤ a ∧
      ((W \ A).card ≤ 2 ∨ ∃ (n : ℕ) (order : Fin (n + 1) ↪ Fin G.vertices),
        2 ≤ n ∧ Set.range order = (↑(W \ A) : Set _) ∧
        ∀ i j, (G.terminalGraph W m).Adj (order i) (order j) →
          i.val + 1 = j.val ∨ j.val + 1 = i.val)

theorem terminalSeparationThreshold_mono {a a' m s : ℕ} (h : a ≤ a') :
    terminalSeparationThreshold a m s ≤ terminalSeparationThreshold a' m s := by
  unfold terminalSeparationThreshold
  gcongr

private theorem cut_delete_omit {V E : Type*} [Fintype E] (G : Multigraph V E) (A S : Set V)
    (x : (G.deleteSetPart A).vertices) :
    ((G.deleteSetPart A).graph.cut {x} (Subtype.val ⁻¹' (S \ {x.val}))).card ≤
      (G.cut (insert x.val A) S).card := by
  classical
  let J := G.deleteSetPart A
  let emb : J.edges ↪ E := Function.Embedding.subtype (· ∈ J.edges)
  rw [← Finset.card_map emb]
  apply Finset.card_le_card
  intro e he
  obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
  obtain ⟨ht, hh, cross⟩ := (J.graph.mem_cut).mp hf
  have tail : G.tail f.val ≠ x.val := fun h => ht (Subtype.ext h)
  have head : G.head f.val ≠ x.val := fun h => hh (Subtype.ext h)
  refine (G.mem_cut).mpr ⟨fun h => h.elim tail f.property.1,
    fun h => h.elim head f.property.2, fun same => cross ?_⟩
  change (G.tail f.val ∈ S ∧ G.tail f.val ≠ x.val) ↔ (G.head f.val ∈ S ∧ G.head f.val ≠ x.val)
  exact and_congr same (iff_of_true tail head)

/-- The final ordering step of Dvořák–Wollan's layout theorem. Combine
linearization of the auxiliary terminal graph with Lemma 7, applied
after deleting each internal site in turn. -/
theorem TerminalLinearizationBound.narrow_order {t w m a s : ℕ}
    (linearize : TerminalLinearizationBound t w m a) (mixed : SmallTerminalSeparators t w s)
    (budget : terminalSeparationThreshold (a + 1) m s ≤ w) : DvorakWollanNarrowOrder t a w := by
  classical
  intro G W excluded linked
  obtain ⟨A, hA, cardinal, few | ⟨n, x, hn, sites, adjacent⟩⟩ := linearize G W excluded linked
  · exact ⟨A, hA, cardinal, Or.inl few⟩
  let J := G.graph.deleteSetPart (↑A : Set _)
  have live (j : Fin (n + 1)) : x j ∈ W ∧ x j ∉ A := by
    have mem : x j ∈ (↑(W \ A) : Set _) := sites ▸ Set.mem_range_self j
    exact Finset.mem_sdiff.mp mem
  let lift : Fin (n + 1) ↪ J.vertices := ⟨fun j => ⟨x j, (live j).2⟩,
    fun _ _ h => x.injective (congrArg Subtype.val h)⟩
  refine ⟨A, hA, cardinal, Or.inr ⟨n, lift, hn, ?_, ?_⟩⟩
  · ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact (live i).1
    · intro hv
      have mem : v.val ∈ (↑(W \ A) : Set _) := Finset.mem_sdiff.mpr ⟨hv, v.property⟩
      obtain ⟨i, hi⟩ : v.val ∈ Set.range x := sites.symm ▸ mem
      exact ⟨i, Subtype.ext hi⟩
  · intro j _ _
    let X : Finset (Fin G.vertices) := (univ.filter fun i => i < j).map x
    let Y : Finset (Fin G.vertices) := (univ.filter fun i => j < i).map x
    have xIn (i : Fin (n + 1)) : x i ∈ X ↔ i < j := by simp [X]
    have yIn (i : Fin (n + 1)) : x i ∈ Y ↔ j < i := by simp [Y]
    have cover : W \ insert (x j) A = X ∪ Y := by
      ext v
      constructor
      · intro hv
        obtain ⟨hvW, hN⟩ := Finset.mem_sdiff.mp hv
        have mem : v ∈ (↑(W \ A) : Set _) := Finset.mem_sdiff.mpr ⟨hvW,
          fun h => hN (Finset.mem_insert_of_mem h)⟩
        obtain ⟨i, rfl⟩ : v ∈ Set.range x := sites.symm ▸ mem
        have different : i ≠ j := fun eq => hN (eq.symm ▸ Finset.mem_insert_self _ _)
        exact Finset.mem_union.mpr ((lt_or_gt_of_ne different).imp (xIn i).mpr (yIn i).mpr)
      · rw [Finset.mem_union]
        rintro (mem | mem)
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp mem
          refine Finset.mem_sdiff.mpr ⟨(live i).1, fun h => ?_⟩
          exact (Finset.mem_insert.mp h).elim
            (fun he => (ne_of_lt ((Finset.mem_filter.mp hi).2)) (x.injective he)) (live i).2
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp mem
          refine Finset.mem_sdiff.mpr ⟨(live i).1, fun h => ?_⟩
          exact (Finset.mem_insert.mp h).elim
            (fun he => (ne_of_gt ((Finset.mem_filter.mp hi).2)) (x.injective he)) (live i).2
    have disjoint : Disjoint X Y := Finset.disjoint_left.mpr (by
      intro v hx hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      exact (lt_asymm ((Finset.mem_filter.mp hi).2) ((yIn i).mp hy)))
    have noCross : ∀ u ∈ X, ∀ v ∈ Y, ¬ (G.terminalGraph W m).Adj u v := by
      intro u hu v hv edge
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hv
      have h₁ : i.val < j.val := (Finset.mem_filter.mp hi).2
      have h₂ : j.val < k.val := (Finset.mem_filter.mp hk).2
      rcases adjacent i k edge with h | h <;> omega
    have deleted : insert (x j) A ⊆ W := Finset.insert_subset_iff.mpr ⟨(live j).1, hA⟩
    have cost : terminalSeparationThreshold (insert (x j) A).card m s ≤ w :=
      (terminalSeparationThreshold_mono ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right cardinal 1))).trans budget
    obtain ⟨S, left, right, cut⟩ := G.terminal_separation mixed deleted cover disjoint excluded linked noCross cost
    let T : Set J.vertices := Subtype.val ⁻¹' (S \ {x j})
    refine ⟨T, ?_, ?_⟩
    · intro i
      constructor
      · intro h
        exact lt_of_le_of_ne (le_of_not_gt (fun gt => Set.disjoint_left.mp right ((yIn i).mpr gt) h.1))
          (fun eq => h.2 (congrArg x eq))
      · intro lt
        exact ⟨left ((xIn i).mpr lt), fun eq => (ne_of_lt lt) (x.injective eq)⟩
    · have h := cut_delete_omit G.graph (↑A : Set _) S (lift j)
      exact h.trans_lt (by simpa only [Finset.coe_insert, lift, Function.Embedding.coeFn_mk] using cut)

end ImmersionAssembly.FiniteGraph
