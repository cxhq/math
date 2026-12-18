import Packing
import GraphParts

namespace ImmersionAssembly.Multigraph

open Finset

variable {V E : Type*}

/-- Delete a set of vertices while keeping the identities of the remaining
edges. -/
def deleteSetPart (G : Multigraph V E) (A : Set V) : G.Part where
  vertices := Aᶜ
  edges := {e | G.tail e ∉ A ∧ G.head e ∉ A}
  tail_mem := fun _ h => h.1
  head_mem := fun _ h => h.2

noncomputable instance (G : Multigraph V E) (A : Set V) [Fintype E] : Fintype (G.deleteSetPart A).edges :=
  Fintype.ofFinite _

theorem deleteSetPart_cut_card (G : Multigraph V E) [Fintype E] (A : Set V)
    (X : Set (G.deleteSetPart A).vertices) :
    (((G.deleteSetPart A).graph).cut ∅ X).card = (G.cut A (Subtype.val '' X)).card := by
  classical
  let J := G.deleteSetPart A
  have he : (J.graph.cut ∅ X).map (Function.Embedding.subtype (· ∈ J.edges)) =
      G.cut A (Subtype.val '' X) := by
    ext e
    by_cases h : e ∈ J.edges
    · let f : J.edges := ⟨e, h⟩
      change ((Function.Embedding.subtype (· ∈ J.edges)) f ∈ _) ↔ _
      rw [mem_map']
      have htl : (J.graph.tail f).val ∉ A := h.1
      have hhd : (J.graph.head f).val ∉ A := h.2
      have ht : (J.graph.tail f).val = G.tail e := rfl
      have hh : (J.graph.head f).val = G.head e := rfl
      simp only [mem_cut, Set.notMem_empty, not_false_eq_true, true_and, ← ht, ← hh, htl, hhd,
        Subtype.val_injective.mem_set_image]
    · have hnot : e ∉ (J.graph.cut ∅ X).map (Function.Embedding.subtype (· ∈ J.edges)) := by
        intro he
        obtain ⟨f, _, rfl⟩ := mem_map.mp he
        exact h f.property
      have hnot' : e ∉ G.cut A (Subtype.val '' X) := fun he' => h ⟨(G.mem_cut.mp he').1, (G.mem_cut.mp he').2.1⟩
      exact iff_of_false hnot hnot'
  rw [← he, card_map]

end ImmersionAssembly.Multigraph
