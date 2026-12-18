import Descent

namespace ImmersionAssembly.FiniteGraph

open Multigraph Finset

/-- Count physical edge identities at a vertex. -/
theorem degree_eq_card (G : FiniteGraph) (v : Fin G.vertices) :
    G.degree v = Nat.card {e : Fin G.edges // G.graph.Incident e v} := by
  classical
  let edges : Finset (Fin G.edges) := univ.filter (fun e => G.graph.Incident e v)
  have ex : (↑edges : Type) ≃ {e : Fin G.edges // G.graph.Incident e v} :=
    Equiv.subtypeEquivRight (fun _ => by simp [edges])
  change edges.card = _
  rw [← Nat.card_congr ex, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Vertices of degree at least the threshold in the original graph. -/
noncomputable def highVertices (G : FiniteGraph) (h : ℕ) : Finset (Fin G.vertices) := by
  classical
  exact univ.filter fun v => h ≤ G.degree v

@[simp] theorem mem_highVertices {G : FiniteGraph} {h : ℕ} {v : Fin G.vertices} :
    v ∈ G.highVertices h ↔ h ≤ G.degree v := by
  classical
  simp [highVertices]

end ImmersionAssembly.FiniteGraph
