import DvorakWollanLeaves
import DvorakWollanLinearForest
import DvorakWollanPathOrder

namespace ImmersionAssembly.FiniteGraph

open Multigraph Finset SimpleGraph

/-- Linearize the auxiliary terminal graph by bounding the leaves of
its spanning trees, then enumerate its surviving path components. -/
theorem terminalLinearization_from_mixed {t w s : ℕ} (ht : 3 ≤ t)
    (mixed : SmallTerminalSeparators t w s)
    (budget : terminalSeparationThreshold 0 (t * (t - 1)) s ≤ w) :
    TerminalLinearizationBound t w (t * (t - 1)) ((2 * t) * (t + 1)) := by
  classical
  intro G W excluded linked
  by_cases few : W.card ≤ 2
  · exact ⟨∅, empty_subset _, by simp, Or.inl (by simpa using few)⟩
  have occupied : W.Nonempty := Finset.card_pos.mp (by omega)
  let H := (G.terminalGraph W (t * (t - 1))).induce (↑W : Set _)
  have connected : H.Connected := G.terminal_graph_connected mixed W occupied excluded linked budget
  have leaves (T : SimpleGraph (↑W : Type)) (sub : T ≤ H) (tree : T.IsTree) : T.leafVertices.card < t := by
    have bound := G.terminal_tree_few_leaves ht le_rfl excluded W T tree sub
    have leafEq : T.leafVertices = (Finset.univ : Finset (↑W : Type)).filter (fun v => T.degree v = 1) := by
      ext v
      simp only [SimpleGraph.mem_leafVertices, Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
    rwa [leafEq]
  obtain ⟨Z, small, acyclic, degrees⟩ := SimpleGraph.forest_of_bounded_spanning_tree_leaves H connected
    (fun v => G.terminal_degree_lt ht le_rfl excluded W v) leaves
  · let underlying : (↑W : Type) ↪ Fin G.vertices := Function.Embedding.subtype (· ∈ W)
    let A := Z.map underlying
    have hA : A ⊆ W := by
      intro x hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
      exact v.property
    have hsize : A.card ≤ (2 * t) * (t + 1) := by simpa only [A, Finset.card_map] using small
    by_cases smallRemaining : (W \ A).card ≤ 2
    · exact ⟨A, hA, hsize, Or.inl smallRemaining⟩
    let U : Set (↑W : Type) := (↑Z : Set (↑W : Type))ᶜ
    have inA (v : ↑W) : v.val ∈ A ↔ v ∈ Z := by
      constructor
      · intro hv
        obtain ⟨z, hz, eq⟩ := Finset.mem_map.mp hv
        exact (Subtype.ext eq : z = v) ▸ hz
      · intro hv
        exact Finset.mem_map.mpr ⟨v, hv, rfl⟩
    let parts : (↑U : Type) ≃ ↑(W \ A) :=
      { toFun := fun v => ⟨v.val.val, Finset.mem_sdiff.mpr
          ⟨v.val.property, fun h => v.property ((inA v.val).mp h)⟩⟩
        invFun := fun v =>
          let u : ↑W := ⟨v.val, (Finset.mem_sdiff.mp v.property).1⟩
          ⟨u, fun h => (Finset.mem_sdiff.mp v.property).2 ((inA u).mpr h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have count : Nat.card (↑U : Type) = (W \ A).card := (Nat.card_congr parts).trans
      (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))
    let n := Nat.card (↑U : Type) - 1
    have nsize : n + 1 = Nat.card (↑U : Type) := by omega
    obtain ⟨nodes, consecutive⟩ := (H.induce U).exists_consecutive_order_of_forest acyclic degrees
    let names : Fin (n + 1) ≃ ↑(W \ A) := (finCongr nsize).trans (nodes.trans parts)
    let order : Fin (n + 1) ↪ Fin G.vertices := names.toEmbedding.trans
      (Function.Embedding.subtype (· ∈ (W \ A)))
    refine ⟨A, hA, hsize, Or.inr ⟨n, order, by omega, ?_, ?_⟩⟩
    · ext v
      constructor
      · rintro ⟨i, rfl⟩
        exact (names i).property
      · intro hv
        obtain ⟨i, hi⟩ := names.surjective ⟨v, hv⟩
        exact ⟨i, congrArg Subtype.val hi⟩
    · intro i j adjacent
      exact consecutive (finCongr nsize i) (finCongr nsize j) adjacent
/-- The narrow-order input follows from a mixed separator bound at a fixed
connectivity. Raising the connectivity pays for the repeated deletions. -/
theorem narrow_order_from_mixed {t k p : ℕ} (ht : 3 ≤ t)
    (mixed : MixedTerminalSeparatorBound t k p) :
    ∃ a w, 1 ≤ a ∧ 1 ≤ w ∧ k ≤ w ∧ DvorakWollanNarrowOrder t a w := by
  let a := (2 * t) * (t + 1)
  let m := t * (t - 1)
  let threshold := terminalSeparationThreshold (a + 1) m p
  let w := max k threshold
  have hk : k ≤ w := le_max_left _ _
  have budget : terminalSeparationThreshold (a + 1) m p ≤ w := le_max_right _ _
  have h₀ : terminalSeparationThreshold 0 m p ≤ w :=
    (terminalSeparationThreshold_mono (Nat.zero_le (a + 1))).trans budget
  have small := mixed.small.mono_connectivity hk
  have aPositive : 1 ≤ a := by
    dsimp only [a]
    exact Nat.one_le_of_lt (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
  have wPositive : 1 ≤ w := by
    have positive : 1 ≤ terminalSeparationThreshold (a + 1) m p := by
      unfold terminalSeparationThreshold
      omega
    exact positive.trans budget
  exact ⟨a, w, aPositive, wPositive, hk, (terminalLinearization_from_mixed ht small h₀).narrow_order small budget⟩

/-- The Dvořák–Wollan layout theorem with its exact selected-separator
data follows from the clique case of multistar extraction. -/
theorem dvorakWollanLayoutData_of_multistarExtraction_at {t magnitude : ℕ} (ht : 3 ≤ t)
    (positive : 1 ≤ magnitude) (extraction : CliqueMultistarExtraction t (max 3 (t - 1)) magnitude) :
    ∃ a w p : ℕ, 1 ≤ a ∧ 1 ≤ w ∧ 1 ≤ p ∧ DvorakWollanLayoutData t a w p := by
  let k := max 3 (t - 1)
  have wide : t - 1 ≤ k := le_max_right _ _
  have kp : 0 < k := (by decide : 0 < 3).trans_le (le_max_left _ _)
  have small := extraction.to_mixedTerminalSeparatorBound wide kp (le_refl k)
  obtain ⟨a, w, ha, hw, kw, order⟩ := narrow_order_from_mixed ht small
  exact ⟨a, w, 3 * magnitude, ha, hw, by omega,
    order.to_layoutData (extraction.to_mixedTerminalSeparatorBound wide kp kw) hw⟩

theorem dvorakWollanLayoutData_of_multistarExtraction
    (extract : ∀ t ≥ 3, ∃ magnitude ≥ 1, CliqueMultistarExtraction t (max 3 (t - 1)) magnitude) :
    DvorakWollanLayoutDataTheorem := by
  intro t ht
  obtain ⟨magnitude, positive, extraction⟩ := extract t ht
  exact dvorakWollanLayoutData_of_multistarExtraction_at ht positive extraction

end ImmersionAssembly.FiniteGraph
