import Mathlib

namespace ImmersionAssembly

open Set

variable {E Demand Port Piece : Type*}

/-- Pairwise disjoint grounding arms can be used in any disjoint allocation of ports. -/
theorem grounding_arms_disjoint (arm : Port → Set E) (ports : Demand → Set Port)
    (ha : Pairwise (fun p q => Disjoint (arm p) (arm q))) (hp : Pairwise (fun d e => Disjoint (ports d) (ports e))) :
    Pairwise (fun d e => Disjoint (⋃ v ∈ ports d, arm v) (⋃ v ∈ ports e, arm v)) := by
  intro d₁ d₂ hd
  rw [Set.disjoint_left]
  intro e he₁ he₂
  simp only [Set.mem_iUnion, exists_prop] at he₁ he₂
  obtain ⟨p₁, h₁, he₁⟩ := he₁
  obtain ⟨p₂, h₂, he₂⟩ := he₂
  by_cases heq : p₁ = p₂
  · exact (Set.disjoint_left.mp (hp hd)) h₁ (heq ▸ h₂)
  · exact (Set.disjoint_left.mp (ha heq)) he₁ he₂

/-- Reserve actual torso edges once and add only edges internal to each side. -/
theorem stitch_reservations_disjoint
    (torso : Set E) (sector : Piece → Set E)
    (outer : Demand → Set E) (inner : Piece → Demand → Set E)
    (ho : ∀ d, outer d ⊆ torso) (hi : ∀ p d, inner p d ⊆ sector p)
    (hor : Pairwise (fun d e => Disjoint (outer d) (outer e))) (hin : ∀ p, Pairwise (fun d e => Disjoint (inner p d) (inner p e)))
    (hs : ∀ p, Disjoint torso (sector p)) (hss : Pairwise (fun p q => Disjoint (sector p) (sector q))) :
    Pairwise (fun d e => Disjoint (outer d ∪ ⋃ p, inner p d) (outer e ∪ ⋃ p, inner p e)) := by
  intro d₁ d₂ hd
  rw [Set.disjoint_left]
  intro e he₁ he₂
  simp only [Set.mem_union, Set.mem_iUnion] at he₁ he₂
  rcases he₁ with he₁ | ⟨p₁, he₁⟩ <;> rcases he₂ with he₂ | ⟨p₂, he₂⟩
  · exact (Set.disjoint_left.mp (hor hd)) he₁ he₂
  · exact (Set.disjoint_left.mp (hs p₂)) (ho _ he₁) (hi _ _ he₂)
  · exact (Set.disjoint_left.mp (hs p₁)) (ho _ he₂) (hi _ _ he₁)
  · by_cases heq : p₁ = p₂
    · subst p₂
      exact (Set.disjoint_left.mp (hin p₁ hd)) he₁ he₂
    · exact (Set.disjoint_left.mp (hss heq)) (hi _ _ he₁) (hi _ _ he₂)

end ImmersionAssembly
