import RSVertexMenger

namespace ImmersionAssembly.RobertsonSeymour.Separation

open Finset SimpleGraph

variable {Q : Type*} {rank : ℕ} {G : MarkedHypergraph Q rank}

private theorem reachable_of_chain_last {V : Type*} {K : SimpleGraph V} {u v : V} {tail : List V}
    (chain : (u :: tail).IsChain K.Adj) (last : (u :: tail).getLast? = some v) : K.Reachable u v := by
  induction tail generalizing u with
  | nil =>
    have eq : u = v := by simpa using last
    subst v
    exact ⟨Walk.nil⟩
  | cons a rest ih =>
    have h := List.isChain_cons.mp chain
    have step : K.Adj u a := h.1 _ rfl
    exact step.reachable.trans (ih h.2 (by simpa using last))

/-- The selected edge and disjoint paths in (7.3)(iii) realize every grouping
on the boundary that leaves the common interface isolated, as used in
Graph Minors XXIII, (8.2)(i). The graph uses only pairs that share an edge
in the left subhypergraph. -/
theorem BoundaryPaths.realize_grouping {s : Separation G} {X : Finset (Fin G.vertices)} {e : Fin G.edges}
    (P : s.BoundaryPaths X e) (he : e ∈ s.leftEdges)
    (grouping : SimpleGraph ↥s.boundary) (isolated : ∀ a : s.boundary, a.val ∈ X → ∀ b, ¬ grouping.Adj a b) :
    ∃ K : SimpleGraph (Fin G.vertices), K ≤ s.leftSkeletonAvoiding ∅ ∧
      (∀ u ∈ X, ∀ v, ¬ K.Adj u v) ∧
      ∀ a b : s.boundary, K.Reachable a.val b.val ↔ grouping.Reachable a b := by
  classical
  let source (a : s.boundary) (ha : a.val ∉ X) : ↥(s.boundary \ X) := ⟨a, mem_sdiff.mpr ⟨a.property, ha⟩⟩
  let belongs (a : s.boundary) (v : Fin G.vertices) : Prop :=
    if ha : a.val ∈ X then v = a.val else v ∈ a.val :: P.tail (source a ha)
  have rootIn (a : s.boundary) : belongs a a.val := by
    unfold belongs
    split <;> simp
  have outside {a : s.boundary} (ha : a.val ∉ X) {v : Fin G.vertices} (h : belongs a v) : v ∉ X := by
    have hp : v ∈ a.val :: P.tail (source a ha) := by simpa only [belongs, dif_neg ha] using h
    exact (mem_sdiff.mp (P.outside (source a ha) v hp)).2
  have unique {a b : s.boundary} {v : Fin G.vertices} (ha : belongs a v) (hb : belongs b v) : a = b := by
    by_cases inA : a.val ∈ X <;> by_cases inB : b.val ∈ X
    · have h₁ : v = a.val := by simpa only [belongs, dif_pos inA] using ha
      have h₂ : v = b.val := by simpa only [belongs, dif_pos inB] using hb
      exact Subtype.ext (h₁.symm.trans h₂)
    · have h₁ : v = a.val := by simpa only [belongs, dif_pos inA] using ha
      exact (outside inB hb (h₁.symm ▸ inA)).elim
    · have h₂ : v = b.val := by simpa only [belongs, dif_pos inB] using hb
      exact (outside inA ha (h₂.symm ▸ inB)).elim
    · by_contra ne
      have sNe : source a inA ≠ source b inB := fun h => ne (Subtype.ext
        (congrArg (fun z : ↥(s.boundary \ X) => z.val) h))
      exact P.disjoint _ _ sNe (by simpa only [belongs, dif_neg inA] using ha)
        (by simpa only [belongs, dif_neg inB] using hb)
  let K : SimpleGraph (Fin G.vertices) := {
    Adj := fun u v => s.LeftAdjacent u v ∧ ∃ a b, belongs a u ∧ belongs b v ∧ grouping.Reachable a b
    symm := ⟨fun _ _ ⟨⟨ne, j, hj, hu, hv⟩, a, b, hau, hbv, hab⟩ =>
      ⟨⟨ne.symm, j, hj, hv, hu⟩, b, a, hbv, hau, hab.symm⟩⟩
    loopless := ⟨fun _ h => h.1.1 rfl⟩ }
  refine ⟨K, fun _ _ h => ⟨h.1, by simp, by simp⟩, ?_, ?_⟩
  · intro u hu v h
    obtain ⟨adj, a, b, ha, hb, ⟨p⟩⟩ := h
    have inA : a.val ∈ X := by
      by_contra n
      exact outside n ha hu
    cases p with
    | nil =>
      have eq₁ : u = a.val := by simpa only [belongs, dif_pos inA] using ha
      have eq₂ : v = a.val := by simpa only [belongs, dif_pos inA] using hb
      exact adj.1 (eq₁.trans eq₂.symm)
    | cons h _ => exact isolated a inA _ h
  have preserve {u v : Fin G.vertices} (p : K.Walk u v) (a b : s.boundary)
      (ha : belongs a u) (hb : belongs b v) : grouping.Reachable a b := by
    induction p generalizing a b with
    | nil =>
      have eq := unique ha hb
      subst b
      exact ⟨Walk.nil⟩
    | cons step _ ih =>
      obtain ⟨_, c, d, hc, hd, walk⟩ := step
      have eq := unique ha hc
      subst c
      exact walk.trans (ih d b hd hb)
  have reachEnd (a : s.boundary) (ha : a.val ∉ X) :
      ∃ v ∈ G.ends e, belongs a v ∧ K.Reachable a.val v := by
    obtain ⟨v, hv, last⟩ := P.ends (source a ha)
    have hmem : v ∈ a.val :: P.tail (source a ha) := by
      have ne : a.val :: P.tail (source a ha) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast ne] at last
      exact (Option.some.inj last) ▸ List.getLast_mem ne
    have chain : (a.val :: P.tail (source a ha)).IsChain K.Adj := by
      apply (P.adjacent (source a ha)).imp_of_mem_imp
      intro u v hu hv hadj
      exact ⟨hadj, a, a, by simpa only [belongs, dif_neg ha] using hu,
        by simpa only [belongs, dif_neg ha] using hv, ⟨Walk.nil⟩⟩
    exact ⟨v, hv, by simpa only [belongs, dif_neg ha] using hmem, reachable_of_chain_last chain last⟩
  have edgeLift {a b : s.boundary} (adj : grouping.Adj a b) : K.Reachable a.val b.val := by
    have ha : a.val ∉ X := fun h => isolated a h b adj
    have hb : b.val ∉ X := fun h => isolated b h a adj.symm
    obtain ⟨u, hu, au, ru⟩ := reachEnd a ha
    obtain ⟨v, hv, bv, rv⟩ := reachEnd b hb
    have ne : u ≠ v := fun eq => adj.ne (unique au (eq.symm ▸ bv))
    have bridge : K.Adj u v := ⟨⟨ne, e, he, hu, hv⟩, a, b, au, bv, adj.reachable⟩
    exact ru.trans (bridge.reachable.trans rv.symm)
  intro a b
  refine ⟨fun ⟨p⟩ => preserve p a b (rootIn a) (rootIn b), fun ⟨p⟩ => ?_⟩
  induction p with
  | nil => exact ⟨Walk.nil⟩
  | cons adj p ih => exact (edgeLift adj).trans (ih ⟨p⟩)

end ImmersionAssembly.RobertsonSeymour.Separation
