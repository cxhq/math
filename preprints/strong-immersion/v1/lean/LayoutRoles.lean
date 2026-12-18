import LayoutWires

namespace ImmersionAssembly.Multigraph.Layout.Parts

variable {V E : Type*} {n : ℕ} (L : Parts V n) (G : Multigraph V E)

/-- The endpoint role relative to an interval, in its actual layout coordinates. -/
def intervalRole (i j : Fin (n + 1)) (v : L.WiredVertex G) : Fin 4 :=
  if L.vertexRank G v = 2 * i.val then 0 else if L.vertexRank G v = 2 * j.val then 1 else 2

def bandRole (i : Fin n) (v : L.WiredVertex G) : Fin 4 :=
  L.intervalRole G (leftSite i) (rightSite i) v

theorem intervalRole_left {i j : Fin (n + 1)} {v : L.WiredVertex G} :
    L.intervalRole G i j v = 0 ↔ v ∈ L.boundary G i := by
  change L.intervalRole G i j v = 0 ↔ L.vertexRank G v = 2 * i.val
  by_cases h : L.vertexRank G v = 2 * i.val
  · simp [intervalRole, h]
  · by_cases h' : L.vertexRank G v = 2 * j.val <;> simp [intervalRole, h, h']

theorem intervalRole_right {i j : Fin (n + 1)} (distinct : i ≠ j) {v : L.WiredVertex G} :
    L.intervalRole G i j v = 1 ↔ v ∈ L.boundary G j := by
  change L.intervalRole G i j v = 1 ↔ L.vertexRank G v = 2 * j.val
  by_cases h : L.vertexRank G v = 2 * i.val
  · have hn : L.vertexRank G v ≠ 2 * j.val := by
      intro hj
      apply distinct
      apply Fin.ext
      omega
    rw [intervalRole, if_pos h]
    exact iff_of_false (by decide) hn
  · rw [intervalRole, if_neg h]
    by_cases h' : L.vertexRank G v = 2 * j.val
    · rw [if_pos h']
      exact iff_of_true rfl h'
    · rw [if_neg h']
      exact iff_of_false (by decide) h'

theorem bandRole_left {i : Fin n} {v : L.WiredVertex G} :
    L.bandRole G i v = 0 ↔ v ∈ L.boundary G (leftSite i) := L.intervalRole_left G

theorem bandRole_right {i : Fin n} {v : L.WiredVertex G} :
    L.bandRole G i v = 1 ↔ v ∈ L.boundary G (rightSite i) := by
  apply L.intervalRole_right G
  intro eq
  have hi := congrArg Fin.val eq
  change i.val = i.val + 1 at hi
  omega

end ImmersionAssembly.Multigraph.Layout.Parts
