import Mathlib

namespace ImmersionAssembly

theorem wqo_sum {A B : Type*} [Preorder A] [Preorder B]
    (ha : WellQuasiOrdered ((· ≤ ·) : A → A → Prop))
    (hb : WellQuasiOrdered ((· ≤ ·) : B → B → Prop)) :
    WellQuasiOrdered ((· ≤ ·) : A ⊕ B → A ⊕ B → Prop) := by
  let left : Set (A ⊕ B) := Set.range Sum.inl
  let right : Set (A ⊕ B) := Set.range Sum.inr
  have hl : left.PartiallyWellOrderedOn (· ≤ ·) := by
    simpa only [Set.image_univ] using
      (Set.partiallyWellOrderedOn_of_wellQuasiOrdered ha Set.univ).image_of_monotone_on
        (fun _ _ _ _ h => Sum.inl_mono h : ∀ a ∈ (Set.univ : Set A), ∀ b ∈ (Set.univ : Set A),
          a ≤ b → (Sum.inl a : A ⊕ B) ≤ Sum.inl b)
  have hr : right.PartiallyWellOrderedOn (· ≤ ·) := by
    simpa only [Set.image_univ] using
      (Set.partiallyWellOrderedOn_of_wellQuasiOrdered hb Set.univ).image_of_monotone_on
        (fun _ _ _ _ h => Sum.inr_mono h : ∀ a ∈ (Set.univ : Set B), ∀ b ∈ (Set.univ : Set B),
          a ≤ b → (Sum.inr a : A ⊕ B) ≤ Sum.inr b)
  have all : left ∪ right = Set.univ := by
    ext x
    cases x <;> simp [left, right]
  exact Set.partiallyWellOrderedOn_univ_iff.mp (all ▸ hl.union hr)

/-- A tag compared by equality. -/
structure EqualityTag (A : Type*) where
  value : A

instance {A : Type*} : Preorder (EqualityTag A) where
  le a b := a.value = b.value
  le_refl _ := rfl
  le_trans _ _ _ ab bc := ab.trans bc

instance {A : Type*} [Finite A] : Finite (EqualityTag A) :=
  Finite.of_injective EqualityTag.value (fun a b h => by cases a; cases b; cases h; rfl)

theorem EqualityTag.le_iff {A : Type*} (a b : EqualityTag A) :
    a ≤ b ↔ a.value = b.value := Iff.rfl

/-- Adjoining a greatest element preserves a WQO. -/
theorem wellQuasiOrdered_withTop {A : Type*} [Preorder A]
    (h : WellQuasiOrdered ((· ≤ ·) : A → A → Prop)) :
    WellQuasiOrdered ((· ≤ ·) : WithTop A → WithTop A → Prop) := by
  classical
  intro sequence
  by_cases later : ∃ j, 0 < j ∧ sequence j = ⊤
  · obtain ⟨j, hj, top⟩ := later
    exact ⟨0, j, hj, by rw [top]; exact le_top⟩
  · have fromBase (i : ℕ) : ∃ a : A, (a : WithTop A) = sequence (i + 1) := by
      cases eq : sequence (i + 1) using WithTop.recTopCoe with
      | top => exact (later ⟨i + 1, by omega, eq⟩).elim
      | coe a => exact ⟨a, rfl⟩
    choose base hbase using fromBase
    obtain ⟨i, j, earlier, comp⟩ := h base
    refine ⟨i + 1, j + 1, by omega, ?_⟩
    rw [← hbase i, ← hbase j]
    exact WithTop.coe_le_coe.mpr comp

end ImmersionAssembly
