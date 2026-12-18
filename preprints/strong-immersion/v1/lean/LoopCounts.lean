import FiniteMultigraphs
import Renaming
import SectionThree

namespace ImmersionAssembly

open Multigraph

namespace Multigraph

variable {V E W : Type*} [LinearOrder W]

private def moveTrail {G : Multigraph V E} {C : Set V} {x y x' y' : V}
    (p : G.TrailRoute C x y) (hx : x = x') (hy : y = y') : G.TrailRoute C x' y' :=
  hx ▸ hy ▸ p

@[simp] private theorem moveTrail_edges {G : Multigraph V E} {C : Set V} {x y x' y' : V}
    (p : G.TrailRoute C x y) (hx : x = x') (hy : y = y') :
    (moveTrail p hx hy).walk.edges = p.walk.edges := by
  subst x' y'
  rfl

/-- Route each nonloop through one private clique vertex and each loop
through two private vertices in a triangle. -/
noncomputable def immerseWithLoopsInComplete (G : Multigraph V E) (name : V ⊕ (E ⊕ E) ↪ W) :
    G.TrailImmersion (complete W) := by
  classical
  let φ : V ↪ W := Function.Embedding.inl.trans name
  let a (e : E) := name (.inr (.inl e))
  let b (e : E) := name (.inr (.inr e))
  have va (v : V) (e : E) : φ v ≠ a e := fun eq => Sum.inl_ne_inr (name.injective eq)
  have vb (v : V) (e : E) : φ v ≠ b e := fun eq => Sum.inl_ne_inr (name.injective eq)
  have ab (e f : E) : a e ≠ b f := fun eq => Sum.inl_ne_inr (Sum.inr.inj (name.injective eq))
  have ai : Function.Injective a := fun _ _ eq => Sum.inl.inj (Sum.inr.inj (name.injective eq))
  have bi : Function.Injective b := fun _ _ eq => Sum.inr.inj (Sum.inr.inj (name.injective eq))
  let first (e : E) := complete.edge (φ (G.tail e)) (a e) (va _ _)
  let other (e : E) := complete.edge (a e) (φ (G.head e)) (va _ _).symm
  let mid (e : E) := complete.edge (a e) (b e) (ab _ _)
  let last (e : E) := complete.edge (b e) (φ (G.head e)) (vb _ _).symm
  have j₁ (e : E) : (complete W).Joins (first e) (φ (G.tail e)) (a e) := complete.joins_edge _ _ _
  have j₂ (e : E) : (complete W).Joins (other e) (a e) (φ (G.head e)) := complete.joins_edge _ _ _
  have j₃ (e : E) : (complete W).Joins (mid e) (a e) (b e) := complete.joins_edge _ _ _
  have j₄ (e : E) : (complete W).Joins (last e) (b e) (φ (G.head e)) := complete.joins_edge _ _ _
  let walk (e : E) : (complete W).EdgeWalk (φ (G.tail e)) (φ (G.head e)) :=
    .cons (first e) (j₁ e) (if G.tail e = G.head e then
      .cons (mid e) (j₃ e) (.cons (last e) (j₄ e) (.nil _))
      else .cons (other e) (j₂ e) (.nil _))
  have used (e : E) {f} (hf : f ∈ (walk e).edges) :
      f = first e ∨ f = other e ∨ f = mid e ∨ f = last e := by
    by_cases h : G.tail e = G.head e <;> simp [walk, h] at hf <;> tauto
  have privateUse (e f : E) {c} (hc : c ∈ (walk e).edges)
      (hi : (complete W).Incident c (a f) ∨ (complete W).Incident c (b f)) : e = f := by
    rcases used e hc with rfl | rfl | rfl | rfl
    · simp only [(j₁ e).incident_iff, (va _ _).symm, (vb _ _).symm, (ab _ _).symm,
        false_or, or_false] at hi
      exact (ai hi).symm
    · simp only [(j₂ e).incident_iff, (va _ _).symm, (vb _ _).symm, (ab _ _).symm,
        or_false] at hi
      exact (ai hi).symm
    · simp only [(j₃ e).incident_iff, ab, (ab _ _).symm, false_or, or_false] at hi
      exact hi.elim (fun h => (ai h).symm) (fun h => (bi h).symm)
    · simp only [(j₄ e).incident_iff, (va _ _).symm, (vb _ _).symm, ab,
        false_or, or_false] at hi
      exact (bi hi).symm
  let route (e : E) : (complete W).TrailRoute (Set.range φ) (φ (G.tail e)) (φ (G.head e)) := by
    refine ⟨walk e, by simp [walk], ?_, ?_⟩
    · by_cases h : G.tail e = G.head e
      · have fm : first e ≠ mid e := fun eq => by
          have atB : (complete W).Incident (first e) (b e) := eq ▸ (j₃ e).right
          exact ((j₁ e).incident_iff.mp atB).elim (vb _ _).symm (ab _ _).symm
        have fl : first e ≠ last e := fun eq => by
          have atB : (complete W).Incident (first e) (b e) := eq ▸ (j₄ e).left
          exact ((j₁ e).incident_iff.mp atB).elim (vb _ _).symm (ab _ _).symm
        have ml : mid e ≠ last e := fun eq => by
          have atV : (complete W).Incident (mid e) (φ (G.head e)) := eq ▸ (j₄ e).right
          exact ((j₃ e).incident_iff.mp atV).elim (va _ _) (vb _ _)
        simp [walk, h, fm, fl, ml]
      · have ne : first e ≠ other e := fun eq => by
          have atV : (complete W).Incident (other e) (φ (G.tail e)) := eq ▸ (j₁ e).left
          exact ((j₂ e).incident_iff.mp atV).elim (va _ _) (fun e' => h (φ.injective e'))
        simp [walk, h, ne]
    · rintro c _ hc ⟨v, rfl⟩ hi
      rcases used e hc with rfl | rfl | rfl | rfl
      · exact Or.inl (((j₁ e).incident_iff.mp hi).resolve_right (va _ _))
      · exact Or.inr (((j₂ e).incident_iff.mp hi).resolve_left (va _ _))
      · exact (((j₃ e).incident_iff.mp hi).elim (va _ _) (vb _ _)).elim
      · exact Or.inr (((j₄ e).incident_iff.mp hi).resolve_left (vb _ _))
  refine ⟨φ, route, fun e f ne => Set.disjoint_left.mpr ?_⟩
  intro c he hf
  apply ne (privateUse e f he ?_)
  rcases used f hf with rfl | rfl | rfl | rfl
  · exact Or.inl (j₁ f).right
  · exact Or.inl (j₂ f).left
  · exact Or.inl (j₃ f).left
  · exact Or.inr (j₄ f).left

end Multigraph

namespace FiniteMultigraph

theorem immerseInClique (G : FiniteMultigraph) {t : ℕ} (ht : G.vertices + 2 * G.edges ≤ t) :
    G.graph.StrongImmersionWithLoops (complete (Fin t)) := by
  classical
  have size : Fintype.card (Fin G.vertices ⊕ (Fin G.edges ⊕ Fin G.edges)) ≤ Fintype.card (Fin t) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨name⟩ := Function.Embedding.nonempty_of_card_le size
  exact ⟨G.graph.immerseWithLoopsInComplete name⟩

private abbrev Nonloop (G : FiniteMultigraph) := {e : Fin G.edges // G.graph.tail e ≠ G.graph.head e}

private noncomputable def nonloopNames (G : FiniteMultigraph) := finiteNames G.Nonloop

/-- Delete just the loops, keeping the original vertex numbers. -/
noncomputable def deleteLoops (G : FiniteMultigraph) : FiniteGraph where
  vertices := G.vertices
  edges := Nat.card G.Nonloop
  graph := ⟨fun e => G.graph.ends (G.nonloopNames.symm e).val⟩
  loopless := fun e => (G.nonloopNames.symm e).property

private def LoopAt (G : FiniteMultigraph) (v : Fin G.vertices) :=
  {e : Fin G.edges // G.graph.tail e = v ∧ G.graph.head e = v}

private instance (G : FiniteMultigraph) (v : Fin G.vertices) : Finite (G.LoopAt v) :=
  inferInstanceAs (Finite {e : Fin G.edges // G.graph.tail e = v ∧ G.graph.head e = v})

/-- The vertex label after deleting the loops. -/
noncomputable def loopCount (G : FiniteMultigraph) (v : Fin G.vertices) : ℕ := Nat.card (G.LoopAt v)

noncomputable def loopLabels (G : FiniteMultigraph) : FiniteGraph.Decorated ℕ 0 :=
  ⟨G.deleteLoops, ⟨G.loopCount, fun _ => none, fun _ _ h => by cases h⟩, fun _ _ h => by cases h⟩

private noncomputable def includeNonloops (G : FiniteMultigraph) : G.deleteLoops.graph.Immersion G.graph where
  vertex := Function.Embedding.refl _
  route e := Route.single (e := (G.nonloopNames.symm e).val) (Or.inl ⟨rfl, rfl⟩)
    (G.nonloopNames.symm e).property
  disjoint := fun _ _ ne => Set.disjoint_singleton.mpr (Subtype.val_injective.comp
    G.nonloopNames.symm.injective |>.ne ne)

theorem deleteLoops_excludes {G : FiniteMultigraph} {t : ℕ}
    (hex : ¬ (complete (Fin t)).StrongImmersionWithLoops G.graph) :
    G.deleteLoops.ExcludesClique t := by
  rintro ⟨f⟩
  exact hex ⟨TrailImmersion.ofImmersion (f.trans G.includeNonloops G.deleteLoops.loopless)⟩

/-- A comparison of the loopless graphs with the loop counts as labels
extends by assigning distinct target loops at each vertex image. -/
theorem loopLabels_reflect {G H : FiniteMultigraph} (compare : G.loopLabels ≤ H.loopLabels) : G ≤ H := by
  classical
  let cmp := compare.some
  let f := cmp.toImmersion.trans H.includeNonloops H.deleteLoops.loopless
  have counts (v : Fin G.vertices) : Nat.card (G.LoopAt v) ≤ Nat.card (H.LoopAt (f.vertex v)) :=
    cmp.labels v
  have fits (v : Fin G.vertices) : Nonempty (G.LoopAt v ↪ H.LoopAt (f.vertex v)) := by
    letI := Fintype.ofFinite (G.LoopAt v)
    letI := Fintype.ofFinite (H.LoopAt (f.vertex v))
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Nat.card_eq_fintype_card] using counts v
  let assign (v : Fin G.vertices) := (fits v).some
  let loop (e : Fin G.edges) (he : G.graph.tail e = G.graph.head e) :=
    assign (G.graph.tail e) ⟨e, rfl, he.symm⟩
  let nonloop (e : Fin G.edges) (he : G.graph.tail e ≠ G.graph.head e) :=
    G.nonloopNames ⟨e, he⟩
  let route (e : Fin G.edges) :
      H.graph.TrailRoute (Set.range f.vertex) (f.vertex (G.graph.tail e)) (f.vertex (G.graph.head e)) :=
    if he : G.graph.tail e = G.graph.head e then
      TrailRoute.single (e := (loop e he).val)
        (Or.inl ⟨(loop e he).property.1, (loop e he).property.2.trans (congrArg f.vertex he)⟩)
    else moveTrail ((f.route (nonloop e he)).toTrailRoute)
      (congrArg (fun z => f.vertex (G.graph.tail z)) (congrArg Subtype.val
        (G.nonloopNames.symm_apply_apply ⟨e, he⟩)))
      (congrArg (fun z => f.vertex (G.graph.head z)) (congrArg Subtype.val
        (G.nonloopNames.symm_apply_apply ⟨e, he⟩)))
  have loopEdges (e : Fin G.edges) (he : G.graph.tail e = G.graph.head e) :
      (route e).walk.edges = [(loop e he).val] := by simp [route, he, TrailRoute.single]
  have nonloopEdges (e : Fin G.edges) (he : G.graph.tail e ≠ G.graph.head e) :
      (route e).walk.edges = (f.route (nonloop e he)).toTrailRoute.walk.edges := by simp [route, he]
  have noLoops (e : Fin G.deleteLoops.edges) {a : Fin H.edges} (ha : a ∈ (f.route e).edges) :
      H.graph.tail a ≠ H.graph.head a := by
    obtain ⟨b, _, hb⟩ := Set.mem_iUnion₂.mp ha
    obtain rfl : a = (H.nonloopNames.symm b).val := Set.mem_singleton_iff.mp hb
    exact (H.nonloopNames.symm b).property
  refine ⟨⟨f.vertex, route, fun e g ne => Set.disjoint_left.mpr ?_⟩⟩
  intro a he hg
  by_cases eLoop : G.graph.tail e = G.graph.head e <;> by_cases gLoop : G.graph.tail g = G.graph.head g
  · have eq : (loop e eLoop).val = (loop g gLoop).val := by
      rw [loopEdges _ eLoop] at he
      rw [loopEdges _ gLoop] at hg
      exact (List.mem_singleton.mp he).symm.trans (List.mem_singleton.mp hg)
    have v : G.graph.tail e = G.graph.tail g := f.vertex.injective
      ((loop e eLoop).property.1.symm.trans ((congrArg H.graph.tail eq).trans (loop g gLoop).property.1))
    have same {u v : Fin G.vertices} (uv : u = v) (a : G.LoopAt u) (b : G.LoopAt v)
        (eq : (assign u a).val = (assign v b).val) : a.val = b.val := by
      subst v
      exact congrArg Subtype.val ((assign u).injective (Subtype.ext eq))
    exact ne (same v ⟨e, rfl, eLoop.symm⟩ ⟨g, rfl, gLoop.symm⟩ eq)
  · rw [loopEdges _ eLoop] at he
    rw [nonloopEdges _ gLoop] at hg
    obtain rfl := List.mem_singleton.mp he
    exact noLoops _ ((f.route _).toTrailRoute_subset _ hg)
      ((loop e eLoop).property.1.trans (loop e eLoop).property.2.symm)
  · rw [nonloopEdges _ eLoop] at he
    rw [loopEdges _ gLoop] at hg
    obtain rfl := List.mem_singleton.mp hg
    exact noLoops _ ((f.route _).toTrailRoute_subset _ he)
      ((loop g gLoop).property.1.trans (loop g gLoop).property.2.symm)
  · rw [nonloopEdges _ eLoop] at he
    rw [nonloopEdges _ gLoop] at hg
    have ne' : nonloop e eLoop ≠ nonloop g gLoop := fun h =>
      ne (congrArg Subtype.val (G.nonloopNames.injective h))
    exact Set.disjoint_left.mp (f.disjoint ne')
      ((f.route _).toTrailRoute_subset _ he) ((f.route _).toTrailRoute_subset _ hg)

/-- Theorem 1.1 from fixed-clique ordered comparison, using the original
first graph to choose the clique and loop counts to compare the tail. -/
theorem wqo_of_loop_counts
    (fixed : ∀ t ≥ 3, FiniteGraph.OrderedWQO.{0} {G | G.ExcludesClique t}) :
    WellQuasiOrdered ((· ≤ ·) : FiniteMultigraph → FiniteMultigraph → Prop) := by
  classical
  intro sequence
  by_contra! bad
  let t := max 3 ((sequence 0).vertices + 2 * (sequence 0).edges)
  have first := (sequence 0).immerseInClique (le_max_right 3 _ : _ ≤ t)
  have excludes (i : ℕ) : (sequence (i + 1)).deleteLoops.ExcludesClique t := by
    apply deleteLoops_excludes
    intro clique
    exact bad 0 (i + 1) (by omega) ((composition (Q := Unit)).1 first clique)
  obtain ⟨i, j, hij, cmp⟩ := fixed t (le_max_left 3 _) ℕ wellQuasiOrdered_le 0
    (fun i => ⟨(sequence (i + 1)).loopLabels, excludes i⟩)
  exact bad (i + 1) (j + 1) (by omega) (loopLabels_reflect cmp)

end FiniteMultigraph
end ImmersionAssembly
