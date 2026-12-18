import BandCuts
import DecoratedGraphs
import Packing

namespace ImmersionAssembly

open Multigraph

namespace FiniteGraph

variable (G : FiniteGraph)

noncomputable def degree (v : Fin G.vertices) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e => G.graph.Incident e v)).card

def Connected : Prop :=
  0 < G.vertices ∧ ∀ u v, G.graph.Reaches Set.univ u v

def EdgeConnected (k : ℕ) (u v : Fin G.vertices) : Prop :=
  ∀ S : Set (Fin G.vertices), u ∈ S → v ∉ S → k ≤ (G.graph.cut ∅ S).card

theorem Connected.edgeConnected_one {G : FiniteGraph} (h : G.Connected) (u v : Fin G.vertices) :
    G.EdgeConnected 1 u v := by
  intro S hu hv
  obtain ⟨e, _, he⟩ := (h.2 u v).hits_cut hu hv
  exact Nat.succ_le_iff.mpr (Finset.card_pos.mpr ⟨e, he⟩)

/-- The connected classes `G_t^k` in Section 2, using degree threshold `h`. -/
def highClass (t h k : ℕ) : Set FiniteGraph :=
  {G | G.Connected ∧ G.ExcludesClique t ∧
    ∀ u v, h ≤ G.degree u → h ≤ G.degree v → G.EdgeConnected k u v}

theorem highClass_one (t h : ℕ) :
    highClass t h 1 = {G | G.Connected ∧ G.ExcludesClique t} := by
  ext G
  constructor
  · exact fun hg => ⟨hg.1, hg.2.1⟩
  · intro hg
    exact ⟨hg.1, hg.2, fun u v _ _ => hg.1.edgeConnected_one u v⟩

universe u

/-- Iterate the descent from Proposition 2.3 through Proposition 2.4.
The base and the individual descent step are hypotheses of this reduction. -/
theorem ordered_connected_of_descent {t h : ℕ} (hpos : 1 ≤ h)
    (base : OrderedWQO.{u} (highClass t h h))
    (step : ∀ k, 1 ≤ k → k < h →
      OrderedWQO.{u} (highClass t h (k + 1)) → OrderedWQO.{u} (highClass t h k)) :
    OrderedWQO.{u} {G | G.Connected ∧ G.ExcludesClique t} := by
  have descend (d : ℕ) (hd : d < h) : OrderedWQO.{u} (highClass t h (h - d)) := by
    induction d with
    | zero => simpa only [Nat.sub_zero] using base
    | succ d ih =>
      apply step _ (by omega) (by omega)
      rw [show h - (d + 1) + 1 = h - d by omega]
      exact ih (by omega)
  rw [← highClass_one t h]
  simpa only [show h - (h - 1) = 1 by omega] using descend (h - 1) (by omega)

end FiniteGraph
end ImmersionAssembly
