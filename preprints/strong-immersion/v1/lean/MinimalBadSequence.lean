import Mathlib

namespace ImmersionAssembly

variable {α : Type*} [Preorder α]

def Bad (f : ℕ → α) : Prop :=
  ∀ i j, i < j → ¬ f i ≤ f j

noncomputable def nextBad (size : α → ℕ) (n : ℕ) (f : {f : ℕ → α // Bad f}) :
    {g : {g : ℕ → α // Bad g} //
      (∀ i < n, g.1 i = f.1 i) ∧
      ∀ g' : {g' : ℕ → α // Bad g'}, (∀ i < n, g'.1 i = f.1 i) →
        size (g.1 n) ≤ size (g'.1 n)} := by
  classical
  let P (s : ℕ) := ∃ g : {g : ℕ → α // Bad g},
    (∀ i < n, g.1 i = f.1 i) ∧ size (g.1 n) = s
  have ex : ∃ s, P s := ⟨size (f.1 n), f, fun _ _ => rfl, rfl⟩
  exact ⟨Classical.choose (Nat.find_spec ex), (Classical.choose_spec (Nat.find_spec ex)).1,
    fun g' agree => (Classical.choose_spec (Nat.find_spec ex)).2.le.trans
      (Nat.find_min' ex ⟨g', agree, rfl⟩)⟩

noncomputable def stages (size : α → ℕ) (f : {f : ℕ → α // Bad f}) :
    ℕ → {g : ℕ → α // Bad g}
  | 0 => f
  | n + 1 => (nextBad size n (stages size f n)).1

lemma stages_agree (size : α → ℕ) (f : {f : ℕ → α // Bad f})
    {i n : ℕ} (h : i < n) :
    (stages size f n).1 i = (stages size f (i + 1)).1 i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : i = n
    · subst i
      rfl
    · have hi : i < n := by omega
      exact ((nextBad size n (stages size f n)).2.1 i hi).trans (ih hi)

theorem exists_minimal_bad (size : α → ℕ) {f : ℕ → α} (bad : Bad f) :
    ∃ m : ℕ → α, Bad m ∧
      ∀ n (g : ℕ → α), Bad g → (∀ i < n, g i = m i) → size (m n) ≤ size (g n) := by
  let initial : {f : ℕ → α // Bad f} := ⟨f, bad⟩
  let m (i : ℕ) := (stages size initial (i+1)).1 i
  refine ⟨m, ?_, ?_⟩
  · intro i j hij
    have hi := stages_agree size initial (i := i) (n := j+1) (by omega)
    simpa only [m, hi] using (stages size initial (j+1)).2 i j hij
  · intro n g gbad agree
    exact (nextBad size n (stages size initial n)).2.2 ⟨g, gbad⟩ (fun i hi =>
      (agree i hi).trans (stages_agree size initial hi).symm)

/-- Lemma 3.1 for arbitrary child sets. Pick a child with the least
parent index and splice its bad tail after the preceding parents. -/
theorem exists_bad_with_wqo_children {A : Type*} [Preorder A]
    (size : A → ℕ) (children : A → Set A)
    (smaller : ∀ x y, y ∈ children x → size y < size x)
    (below : ∀ x y, y ∈ children x → y ≤ x)
    (bad : ¬ WellQuasiOrdered ((· ≤ ·) : A → A → Prop)) :
    ∃ f : ℕ → A, Bad f ∧
      WellQuasiOrdered (fun x y : {a : A // ∃ i, a ∈ children (f i)} => x.val ≤ y.val) := by
  classical
  have existsBad : ∃ f : ℕ → A, Bad f := by
    simpa only [WellQuasiOrdered, Bad, not_forall, not_exists, not_and] using bad
  obtain ⟨f, hf⟩ := existsBad
  obtain ⟨seq, hs, minimal⟩ := exists_minimal_bad size hf
  refine ⟨seq, hs, ?_⟩
  unfold WellQuasiOrdered
  by_contra! childBad
  obtain ⟨z, hz⟩ := childBad
  let value (n : ℕ) := (z n).val
  choose parent child using fun n => (z n).property
  let occurs (i : ℕ) := ∃ n, parent n = i
  have someParent : ∃ i, occurs i := ⟨parent 0, 0, rfl⟩
  let first := Nat.find someParent
  obtain ⟨start, atFirst⟩ := Nat.find_spec someParent
  have first_le (n : ℕ) : first ≤ parent n := Nat.find_min' someParent ⟨n, rfl⟩
  let g (i : ℕ) := if i < first then seq i else value (start + (i - first))
  have splice : Bad g := by
    intro i j ij comp
    by_cases hj : j < first
    · exact hs i j ij (by simpa only [g, if_pos (ij.trans hj), if_pos hj] using comp)
    · by_cases hi : i < first
      · have comp' : seq i ≤ value (start + (j - first)) := by
          simpa only [g, if_pos hi, if_neg hj] using comp
        exact hs i (parent (start + (j - first))) (hi.trans_le (first_le _))
          (comp'.trans (below _ _ (child _)))
      · have idx : start + (i - first) < start + (j - first) := by omega
        exact hz _ _ idx (by simpa only [g, if_neg hi, if_neg hj] using comp)
  have same (i : ℕ) (hi : i < first) : g i = seq i := if_pos hi
  have noSmaller := minimal first g splice same
  have small : size (value start) < size (seq first) := by
    change size (value start) < size (seq (Nat.find someParent))
    rw [← atFirst]
    exact smaller _ _ (child start)
  have gFirst : g first = value start := by simp [g]
  rw [gFirst] at noSmaller
  exact (not_le_of_gt small) noSmaller

variable (size : α → ℕ) (children : α → Finset α)

def ChildSet (f : ℕ → α) : Set α := {x | ∃ n, x ∈ children (f n)}

theorem wqo_by_finite_child_assembly
    (smaller : ∀ x y, y ∈ children x → size y < size x)
    (below : ∀ x y, y ∈ children x → y ≤ x)
    (combine : ∀ f : ℕ → α,
      WellQuasiOrdered (fun a b : ChildSet children f => a.1 ≤ b.1) →
      ∃ i j, i < j ∧ f i ≤ f j) : WellQuasiOrdered ((· ≤ ·) : α → α → Prop) := by
  by_contra bad
  obtain ⟨f, hf, childrenWQO⟩ :=
    exists_bad_with_wqo_children size (fun x => (children x : Set α)) smaller below bad
  obtain ⟨i, j, earlier, fits⟩ := combine f childrenWQO
  exact hf i j earlier fits

end ImmersionAssembly
