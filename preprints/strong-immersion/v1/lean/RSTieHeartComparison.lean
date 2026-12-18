import RSTieMarkerHeart
import RSOrdinalShadows
import MarkedMinorSimulation
import MarkedMinorFreePorts
import RSInternalHeartComparison

namespace ImmersionAssembly.RobertsonSeymour

open Finset

universe u v

variable {Q : Type u} {R : Type v} [Preorder Q] [Preorder R] {oldRank rank : ℕ}

/-- A completed single-patch heart whose inherited edges come from ordinary
marked edges of the old graph. -/
structure TieHeartCompletion (P : MarkedHypergraph (MarkerLabel Q ℕ Empty) oldRank)
    (old : MarkerLabel Q ℕ Empty →o R) (rank : ℕ) where
  graph : MarkedHypergraph R rank
  patch : Fin graph.edges
  origin : {e : Fin graph.edges // e ≠ patch} → Fin P.edges
  ordinary : ∀ e, ∃ q, P.label (origin e) = .original q
  agrees : ∀ e, graph.label e.val = old (P.label (origin e))
  arity : ∀ e, (graph.ends e.val).length = (P.ends (origin e)).length

namespace TieHeartCompletion

variable {P P' : MarkedHypergraph (MarkerLabel Q ℕ Empty) oldRank}
  {old : MarkerLabel Q ℕ Empty →o R}
  (C : TieHeartCompletion P old rank) (D : TieHeartCompletion P' old rank)

/-- Keep the inherited geometry and recover the old labels and rank. -/
noncomputable def inherited : MarkedHypergraph (MarkerLabel Q ℕ Empty) oldRank where
  vertices := C.graph.vertices
  edges := (C.graph.eraseEdge C.patch).edges
  label e := P.label (C.origin (C.graph.erasedEdgeEquiv C.patch e))
  ends := (C.graph.eraseEdge C.patch).ends
  distinct := (C.graph.eraseEdge C.patch).distinct
  bounded e := (C.arity (C.graph.erasedEdgeEquiv C.patch e)).trans_le (P.bounded _)

private theorem inherited_ordinary (e : Fin C.inherited.edges) (m : ℕ ⊕ Empty) :
    C.inherited.label e ≠ MarkerLabel.auxiliary m := by
  obtain ⟨q, label⟩ := C.ordinary (C.graph.erasedEdgeEquiv C.patch e)
  change P.label _ ≠ MarkerLabel.auxiliary m
  rw [label]
  intro eq
  cases eq

private def liftInheritedCollapse (c : MarkedHypergraph.Collapse C.inherited D.inherited) :
    MarkedHypergraph.Collapse (C.graph.eraseEdge C.patch) (D.graph.eraseEdge D.patch) where
  edge := c.edge
  cluster := c.cluster
  nonempty := c.nonempty
  disjoint := c.disjoint
  connected := c.connected
  positions := c.positions
  labels e := by
    change C.graph.label (C.graph.erasedEdgeEquiv C.patch e).val ≤
      D.graph.label (D.graph.erasedEdgeEquiv D.patch (c.edge e)).val
    rw [C.agrees, D.agrees]
    exact old.monotone (c.labels e)

private abbrev patchPorts {k : ℕ} (size : (C.graph.ends C.patch).length = k)
    (i : Fin k) : Fin C.graph.vertices :=
  (C.graph.ends C.patch).get (i.cast size.symm)

/-- Replace the unique new patch by named ties in the old label order. -/
noncomputable def tied {k : ℕ} (size : (C.graph.ends C.patch).length = k) (marks : Fin k ↪ ℕ)
    (bound : Fin k → 1 ≤ oldRank) : MarkedHypergraph (MarkerLabel Q ℕ Empty) oldRank :=
  MarkerLabel.attachNamedTies C.inherited (C.patchPorts size) marks bound

/-- After comparison with the patches replaced by ties, restore the actual
patches and use the original completion labels. The unique host patch is
selected by the resulting simulation. -/
theorem compare_of_ties {k : ℕ} (sizeC : (C.graph.ends C.patch).length = k)
    (sizeD : (D.graph.ends D.patch).length = k) (marks : Fin k ↪ ℕ)
    (bound : Fin k → 1 ≤ oldRank) (ordered : C.graph.label C.patch ≤ D.graph.label D.patch)
    (compares : Nonempty (MarkedHypergraph.Collapse (C.tied sizeC marks bound)
      (D.tied sizeD marks bound))) :
    ∃ sim : MarkedHypergraph.FreeSimulation C.graph D.graph, sim.edge C.patch = D.patch := by
  classical
  obtain ⟨comparison⟩ := compares
  let canonical := MarkerLabel.collapse_namedTies (G := C.inherited) (H := D.inherited)
    (u := C.patchPorts sizeC) (v := D.patchPorts sizeD) (marks := marks)
    C.inherited_ordinary D.inherited_ordinary comparison
  let reduced := C.liftInheritedCollapse D canonical.dropTies
  have aligned : List.Forall₂ (fun x y => y ∈ reduced.cluster x)
      (C.graph.ends C.patch) (D.graph.ends D.patch) := by
    apply List.forall₂_of_length_eq_of_get (sizeC.trans sizeD.symm)
    intro i hi _
    exact canonical.tied_ports_mem ⟨i, sizeC ▸ hi⟩
  let restored := reduced.restoreEdge ordered aligned
  exact ⟨restored.toFreeSimulation, by simp [restored, MarkedHypergraph.Collapse.toFreeSimulation,
    MarkedHypergraph.Collapse.restoreEdge]⟩

private theorem ordinary_origin {k : ℕ} {size : (C.graph.ends C.patch).length = k}
    {marks : Fin k ↪ ℕ} {bound : Fin k → 1 ≤ oldRank}
    {e : Fin (C.tied size marks bound).edges} {q : Q}
    (label : (C.tied size marks bound).label e = .original q) :
    ∃ a : Fin P.edges, P.label a = .original q ∧
      (P.ends a).length = ((C.tied size marks bound).ends e).length := by
  obtain ⟨side, rfl⟩ := (finSumFinEquiv (m := C.inherited.edges) (n := k)).surjective e
  cases side with
  | inl e' =>
    let retained := C.graph.erasedEdgeEquiv C.patch e'
    have same : C.inherited.label e' = .original q := by
      simpa only [tied, MarkerLabel.attachNamedTies, Equiv.symm_apply_apply] using label
    refine ⟨C.origin retained, same, (C.arity retained).symm.trans ?_⟩
    simp only [tied, MarkerLabel.attachNamedTies, MarkedHypergraph.tiePorts, Equiv.symm_apply_apply]
    rfl
  | inr i =>
    simp [tied, MarkerLabel.attachNamedTies, MarkerLabel.auxiliary] at label

end TieHeartCompletion

namespace AllMarkedBadSequence

variable (S : AllMarkedBadSequence.{u})

/-- Single-patch tie hearts can be compared under any WQO order of
completion labels extending the old comparisons. The strict comparison
uses the original label order and fewer tie names. -/
theorem compare_tieHeartFamily (minimal : ∀ T : AllMarkedBadSequence.{u}, ¬ T.measure.Less S.measure)
    (wqoR : WellQuasiOrdered ((· ≤ ·) : R → R → Prop))
    (old : MarkerLabel S.Label ℕ Empty →o R) (origin : ℕ → ℕ)
    (C : ∀ i, TieHeartCompletion (S.graph (origin i)) old rank)
    (small : ∀ i, ((C i).graph.ends (C i).patch).length < S.shadow.ties.card)
    (stable : ∀ a ∈ S.shadow.ties, ∀ i,
      ∃ e : Fin (S.graph (origin i)).edges, (S.graph (origin i)).label e = MarkerLabel.auxiliary (.inl a)) :
    ∃ i j, i < j ∧ ∃ sim : MarkedHypergraph.FreeSimulation (C i).graph (C j).graph,
      sim.edge (C i).patch = (C j).patch := by
  classical
  let ties := S.shadow.ties
  let sizes (i : ℕ) : Fin ties.card := ⟨((C i).graph.ends (C i).patch).length, small i⟩
  have finiteEq : WellQuasiOrdered ((· = ·) : Fin ties.card → Fin ties.card → Prop) :=
    Finite.wellQuasiOrdered _
  obtain ⟨first, equalSize⟩ := finiteEq.exists_monotone_subseq sizes
  let k := (sizes (first 0)).val
  have few : k < ties.card := (sizes (first 0)).isLt
  have constantSize (i : ℕ) : ((C (first i)).graph.ends (C (first i)).patch).length = k :=
    congrArg Fin.val (equalSize 0 i (Nat.zero_le i)).symm
  obtain ⟨second, monotoneLabels⟩ := wqoR.exists_monotone_subseq
    (fun i => (C (first i)).graph.label (C (first i)).patch)
  let idx (i : ℕ) := first (second i)
  have chosenSize (i : ℕ) : ((C (idx i)).graph.ends (C (idx i)).patch).length = k :=
    constantSize (second i)
  have kCard : k ≤ Fintype.card ↥ties := by simpa only [Fintype.card_coe] using few.le
  let name (i : Fin k) : ties := (Fintype.equivFin ↥ties).symm (Fin.castLE kCard i)
  let marks : Fin k ↪ ℕ := ⟨fun i => (name i).val, fun _ _ eq =>
    (Fin.castLE_injective kCard) ((Fintype.equivFin ↥ties).symm.injective (Subtype.ext eq))⟩
  have belongs (i : Fin k) : marks i ∈ S.shadow.ties := (name i).property
  have inPool (i : Fin k) : marks i ∈ S.ties := (mem_filter.mp (belongs i)).1
  have bound (i : Fin k) : 1 ≤ S.rank := by
    obtain ⟨e, label⟩ := stable (marks i) (belongs i) 0
    exact (S.proper (origin 0)).tieArity e (marks i) label ▸ (S.graph (origin 0)).bounded e
  let tied (i : ℕ) := (C (idx i)).tied (chosenSize i) marks bound
  have proper (i : ℕ) : MarkerLabel.Proper ∅ S.ties (tied i) :=
    MarkerLabel.attachNamedTies_proper _ marks bound (C (idx i)).inherited_ordinary inPool
  have normTie (i : ℕ) {e : Fin (tied i).edges} {m : ℕ ⊕ Empty}
      (label : (tied i).label e = MarkerLabel.auxiliary m) : ∃ a : Fin k, m = .inl (marks a) := by
    obtain ⟨a, _, eq⟩ := MarkerLabel.marker_of_attachNamedTies (C (idx i)).inherited_ordinary label
    exact ⟨a, eq⟩
  let tiedShadow := (MarkerLabel.trace ∅ S.ties tied).observe ∅ S.ties id
  have fewer : tiedShadow.ties.card ≤ k := by
    have sub : tiedShadow.ties ⊆ univ.image marks := by
      intro t ht
      obtain ⟨_, i, hp⟩ := mem_filter.mp ht
      obtain ⟨_, e, label⟩ := mem_filter.mp hp
      obtain ⟨a, eq⟩ := normTie i label
      exact mem_image.mpr ⟨a, mem_univ _, (Sum.inl.inj eq).symm⟩
    exact (card_le_card sub).trans (by simpa using
      (card_image_le (s := (univ : Finset (Fin k))) (f := marks)))
  have smaller : tiedShadow.Less S.shadow := by
    apply Shadow.Trace.less_of_observations_drop ∅ S.ties (origin ∘ idx)
    · intro _ _ he
      exact he
    · intro a i lab hlab
      obtain ⟨e, label, len⟩ := hlab
      obtain ⟨d, hl, hlen⟩ := (C (idx i)).ordinary_origin
        (size := chosenSize i) (marks := marks) (bound := bound) label
      exact ⟨d, hl, hlen.trans len⟩
    · intro i marker has
      obtain ⟨_, e, label⟩ := mem_filter.mp has
      obtain ⟨_, eq⟩ := normTie i label
      nomatch eq
    · intro i marker has
      obtain ⟨pool, e, label⟩ := mem_filter.mp has
      obtain ⟨a, eq⟩ := normTie i label
      have member : marker ∈ S.shadow.ties := (Sum.inl.inj eq).symm ▸ belongs a
      obtain ⟨f, uses⟩ := stable marker member (idx i)
      exact mem_filter.mpr ⟨pool, f, uses⟩
    · right
      intro eq
      have same : tiedShadow.ties = ties := eq
      exact (Nat.not_le_of_lt few) (by simpa only [same] using fewer)
  obtain ⟨i, j, earlier, comparison⟩ := S.good_below_same_labels minimal tied proper smaller
  obtain ⟨sim, selected⟩ := (C (idx i)).compare_of_ties (C (idx j)) (chosenSize i) (chosenSize j)
    marks bound (monotoneLabels i j earlier.le) comparison
  exact ⟨idx i, idx j, first.strictMono (second.strictMono earlier), sim, selected⟩

end AllMarkedBadSequence

namespace Tangle.Location

variable {P : MarkedHypergraph (MarkerLabel Q ℕ Empty) oldRank}
  {theta h : ℕ} {T : Tangle P theta} {J : Finset (Fin P.edges)} {W : Finset (Fin P.vertices)}
  {D : Type u} [Preorder D]

/-- Use the native numbering for a completion of a one-part location that
covers all old markers. Its one replacement edge is the designated patch. -/
noncomputable def tieCompletion (L : T.Location J W h) (old : MarkerLabel Q ℕ Empty →o D)
    (fresh : L.members → D) (patch : L.members) (only : L.members = {patch.val})
    (coversMarkers : MarkerLabel.markerEdges P ⊆ J) (oldBound : oldRank ≤ rank)
    (newBound : W.card + h ≤ rank) : TieHeartCompletion P old rank := by
  let rich := L.internalCompletion old fresh oldBound newBound
  let selected : Fin rich.graph.edges := L.edgeNames (.inr patch)
  have oldOrigin (e : {e : Fin rich.graph.edges // e ≠ selected}) :
      ∃ origin : Fin P.edges, rich.origin e.val = some origin := by
    cases shape : L.edgeNames.symm e.val with
    | inl a =>
      exact ⟨a.val, by simp only [rich, internalCompletion, shape]⟩
    | inr s =>
      have same : s = patch := Subtype.ext (Set.mem_singleton_iff.mp (only ▸ s.property))
      exact (e.property ((L.edgeNames.apply_symm_apply e.val).symm.trans
        (congrArg L.edgeNames (shape.trans (congrArg Sum.inr same))))).elim
  refine ⟨rich.graph, selected, fun e => (oldOrigin e).choose, ?_, ?_, ?_⟩
  · intro e
    let a := (oldOrigin e).choose
    have core : a ∈ L.coreEdges :=
      L.internalCompletion_origin_mem_core old fresh oldBound newBound (oldOrigin e).choose_spec
    cases label : P.label a with
    | original q => exact ⟨q, rfl⟩
    | fresh tag =>
      exact (L.required_not_mem_core (coversMarkers (MarkerLabel.mem_markerEdges.mpr
        ⟨tag.value, label⟩)) core).elim
  · intro e
    exact rich.agrees e.val _ (oldOrigin e).choose_spec
  · intro e
    exact rich.arity e.val _ (oldOrigin e).choose_spec

theorem tieCompletion_patch_small (L : T.Location J W h) (old : MarkerLabel Q ℕ Empty →o D)
    (fresh : L.members → D) (patch : L.members) (only : L.members = {patch.val})
    (coversMarkers : MarkerLabel.markerEdges P ⊆ J) (oldBound : oldRank ≤ rank)
    (newBound : W.card + h ≤ rank) :
    let C := L.tieCompletion old fresh patch only coversMarkers oldBound newBound
    (C.graph.ends C.patch).length < W.card + h := by
  change ((L.internalCompletion old fresh oldBound newBound).graph.ends (L.edgeNames (.inr patch))).length
    < W.card + h
  apply (L.internalCompletion old fresh oldBound newBound).small
  simp only [internalCompletion, Equiv.symm_apply_apply]

end Tangle.Location
end ImmersionAssembly.RobertsonSeymour
