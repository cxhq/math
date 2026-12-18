import Renaming
import BandCuts

namespace ImmersionAssembly.Multigraph

namespace Renaming

variable {V E W F X Y : Type*} {G : Multigraph V E} {H : Multigraph W F} {J : Multigraph X Y}

def trans (f : G.Renaming H) (g : H.Renaming J) : G.Renaming J where
  vertex := f.vertex.trans g.vertex
  edge := f.edge.trans g.edge
  tail e := (g.tail (f.edge e)).trans (congrArg g.vertex (f.tail e))
  head e := (g.head (f.edge e)).trans (congrArg g.vertex (f.head e))

theorem incidence_card (f : G.Renaming H) (v : V) :
    Nat.card {e : F // H.Incident e (f.vertex v)} = Nat.card {e : E // G.Incident e v} :=
  (Nat.card_congr (f.edge.subtypeEquiv (fun _ => f.incident_iff.symm))).symm

theorem cut_card_preimage [Fintype E] [Fintype F] (f : G.Renaming H) (A S : Set W) :
    (H.cut A S).card = (G.cut (f.vertex ⁻¹' A) (f.vertex ⁻¹' S)).card := by
  classical
  have mapped : (G.cut (f.vertex ⁻¹' A) (f.vertex ⁻¹' S)).map f.edge.toEmbedding = H.cut A S := by
    ext e
    obtain ⟨e, rfl⟩ := f.edge.surjective e
    change f.edge.toEmbedding e ∈ _ ↔ _
    rw [Finset.mem_map']
    simp [mem_cut, f.tail e, f.head e]
  rw [← mapped, Finset.card_map]

end Renaming

end ImmersionAssembly.Multigraph
