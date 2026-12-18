import RSUpstreamCollapse
import RSUpstreamGrouping
import MarkedMinorGraphMinorCanonicalHeart
import RSUpstreamPatchProfiles
import RSUpstreamHeartCompletion

set_option backward.isDefEq.respectTransparency false

namespace ImmersionAssembly.RobertsonSeymour.AllMarkedBadSequence

open GraphMinor GraphMinor.GM04 GraphMinor.GM20
open MarkerLabel MarkedHypergraph Finset UpstreamProfiles

universe u

variable (S : AllMarkedBadSequence.{u}) [Inhabited S.Omega]

/-- The actual GM XVIII hearts of all internal-restriction locations for
one ordinary label and arity. Their interface size is uniformly bounded. -/
def internalHearts (xi : S.Label) (h : ℕ) :
    Set (GM18.PartialPatchwork S.Omega Carrier.{u} Carrier.{u}) :=
  {Q | ∃ (i theta : ℕ) (T : Tangle (S.graph i) theta) (J : Finset (Fin (S.graph i).edges))
      (X : Finset (Fin (S.graph i).vertices)) (L : T.Location J X h),
      X.card ≤ (S.comparisonCliqueSize + h) ^ (h + 1) ∧
      (∀ e q, ((S.graph i).ends e).length = h → (S.graph i).label e = .original q → xi ≤ q → e ∈ J) ∧
      L.HasBoundaryPaths ∧ ∃ H : L.ExportedHeart (S.vertexNames i) (S.edgeNames i) (S.patchwork i),
        H.heartPatchwork = Q}

/-- Every native internal-restriction location has a heart in the class. -/
theorem internalUpstreamHeart_of_location (i : ℕ) {theta : ℕ} (T : Tangle (S.graph i) theta)
    {f : Fin (S.graph i).edges} {xi : S.Label} {h isolation : ℕ}
    (location : T.InternalRestrictionLocation f (.original xi) S.comparisonCliqueSize h isolation) :
    ∃ (J : Finset (Fin (S.graph i).edges)) (X : Finset (Fin (S.graph i).vertices))
      (L : T.Location J X h), L.Isolates T f isolation ∧
      ∃ Q ∈ S.internalHearts xi h,
        GM18.HasPlaceHeart (S.partialPatchwork i) (L.exportRootedLocation (S.vertexNames i) (S.edgeNames i)) Q := by
  obtain ⟨J, eligible, X, small, L, paths, _, isolates, _, _, _⟩ := location
  obtain ⟨H⟩ := L.exists_exportedHeart (S.vertexNames i) (S.edgeNames i) (S.patchwork i) rfl
  refine ⟨J, X, L, isolates, H.heartPatchwork, ?_, H.isHeart⟩
  refine ⟨i, theta, T, J, X, L, small, ?_, paths, H, rfl⟩
  intro e q arity label ordered
  exact (eligible e).mpr ⟨arity, label.symm ▸ ordered⟩

end ImmersionAssembly.RobertsonSeymour.AllMarkedBadSequence

namespace ImmersionAssembly.RobertsonSeymour.Tangle.Location.ExportedHeart

open GraphMinor GraphMinor.GM04 GraphMinor.GM18
open MarkedHypergraph UpstreamProfiles Finset

universe u

variable {A B W Q R : Type u} [Preorder Q] [Preorder W] [Preorder R]
  {rank theta h : ℕ} {G : MarkedHypergraph (MarkerLabel Q ℕ Empty) rank}
  {T : Tangle G theta} {J : Finset (Fin G.edges)} {X : Finset (Fin G.vertices)}
  {L : T.Location J X h} {vertices : Fin G.vertices ↪ A} {edges : Fin G.edges ↪ B}
  {P : Patchwork W A B} (H : L.ExportedHeart vertices edges P)

/-- An isolated-interface grouping is feasible in the actual replacement
patch of a completed internal heart. -/
theorem completed_replacement_feasible {r : ℕ} (oldBound : rank ≤ r) (newBound : X.card + h ≤ r)
    {ι : W ↪o R} {C : Patchwork R A B} (completion : IsCompletion ι H.heartPatchwork C)
    (oldLabel : MarkerLabel Q ℕ Empty →o W) (baseLabels : ∀ a, P.φ (edges a) = oldLabel (G.label a))
    (paths : L.HasBoundaryPaths) (baseFree : ∀ e, (P.Δ e).IsFree)
    (pres : PatchworkPresentation (H.completedGraph C oldBound newBound) C H.vertexIndex H.edgeIndex)
    {e : Fin (H.completedGraph C oldBound newBound).edges} {s : L.members}
    (shape : L.edgeNames.symm e = .inr s) (group : (H.completedGraph C oldBound newBound).Grouping e)
    (isolated : ∀ (i : Fin X.card) (x y : {a : Fin (H.completedGraph C oldBound newBound).vertices //
      a ∈ (H.completedGraph C oldBound newBound).ends e}),
      x.val = (H.toInternalCompletion oldBound newBound completion oldLabel baseLabels).ports i →
        group.r x y → x = y) :
    (H.completedGraph C oldBound newBound).exportGrouping H.vertexIndex e group ∈ C.Δ (H.edgeIndex e) := by
  classical
  let N := H.completedGraph C oldBound newBound
  let δ := N.exportGrouping H.vertexIndex e group
  let piece := L.rootedPiece vertices edges s
  let original := (GM18.PartialPatchwork.ofPatchwork P).restrict piece
  have patchEq : C.Δ (H.edgeIndex e) = feasibleGroupings original := by
    change C.Δ (H.edgeName (L.edgeNames.symm e)) = _
    rw [shape, H.completed_patch completion, H.newPatch]
  change δ ∈ C.Δ (H.edgeIndex e)
  rw [patchEq]
  have exactVerts : δ.verts = original.G.rootSet := by
    rw [← show (feasibleGroupings original).verts = original.G.rootSet from rfl, ← patchEq]
    exact (pres.patch_verts e).symm
  have valid : IsGrouping original.G.rootSet δ := by
    rw [← exactVerts]
    exact N.exportedGrouping_isGrouping H.vertexIndex e group
  have freeLocal : ∀ e ∈ original.G.edgeSet, (original.Δ e).IsFree := by
    intro a _
    change (if a ∈ P.G.edgeSet ∧ piece.ends a = P.G.ends a then P.Δ a else freePatch (piece.ends a)).IsFree
    split
    · exact baseFree a
    · exact freePatch_isFree _
  apply L.feasible_grouping_of_boundary_paths vertices edges s paths original rfl freeLocal δ valid exactVerts
  intro v hv w step
  obtain ⟨neq, a, b, ha, hb, rel⟩ := step
  obtain ⟨i, port⟩ := L.internalCompletion_covers_interface
    ((withFreeProfileHom r).comp (ι.toOrderHom.comp oldLabel)) (H.profiledFresh C r) oldBound newBound hv
  have hit : H.vertexIndex ((H.toInternalCompletion oldBound newBound completion oldLabel baseLabels).ports i) =
      vertices v := by
    change H.vertexIndex ((L.internalCompletion ((withFreeProfileHom r).comp (ι.toOrderHom.comp oldLabel))
      (H.profiledFresh C r) oldBound newBound).ports i) = vertices v
    rw [port]
    change vertices (L.vertexNames.symm (L.vertexNames ⟨v, L.interface_mem_core hv⟩)).val = vertices v
    rw [Equiv.symm_apply_apply]
  have atPort := H.vertexIndex.injective (ha.trans hit.symm)
  have ab := isolated i a b atPort rel
  exact neq (ha.symm.trans ((congrArg (fun x => H.vertexIndex x.val) ab).trans hb))

end ImmersionAssembly.RobertsonSeymour.Tangle.Location.ExportedHeart

namespace ImmersionAssembly.RobertsonSeymour.AllMarkedBadSequence

open GraphMinor GraphMinor.GM04 GraphMinor.GM20
open MarkerLabel MarkedHypergraph Finset UpstreamProfiles

universe u

variable (S : AllMarkedBadSequence.{u}) [Inhabited S.Omega]

private theorem export_march {U A B : Type*} [Inhabited U] {r : ℕ} (G : MarkedHypergraph U r)
    (vertices : Fin G.vertices ↪ A) (edges : Fin G.edges ↪ B) (e : Fin G.edges) :
    (G.exportPatchwork vertices edges).μ (edges e) = (G.ends e).map vertices := by
  classical
  let he : edges e ∈ Set.range edges := Set.mem_range_self _
  change (if h : edges e ∈ Set.range edges then (G.ends h.choose).map vertices else []) = _
  rw [dite_eq_left he, edges.injective he.choose_spec]

private theorem export_label {U A B : Type*} [Inhabited U] {r : ℕ} (G : MarkedHypergraph U r)
    (vertices : Fin G.vertices ↪ A) (edges : Fin G.edges ↪ B) (e : Fin G.edges) :
    (G.exportPatchwork vertices edges).φ (edges e) = G.label e := by
  classical
  let he : edges e ∈ Set.range edges := Set.mem_range_self _
  change (if h : edges e ∈ Set.range edges then G.label h.choose else default) = _
  rw [dite_eq_left he, edges.injective he.choose_spec]

private theorem base_march (i : ℕ) (e : Fin (S.graph i).edges) :
    (S.patchwork i).μ (S.edgeNames i e) = ((S.graph i).ends e).map (S.vertexNames i) :=
  export_march (activeGraph (S.proper i)) (S.vertexNames i) (S.edgeNames i) e

private theorem base_label (i : ℕ) (e : Fin (S.graph i).edges) :
    (S.patchwork i).φ (S.edgeNames i e) = projectActive default ((S.graph i).label e) :=
  (export_label (activeGraph (S.proper i)) (S.vertexNames i) (S.edgeNames i) e).trans
    (projectActive_val _ ((activeGraph (S.proper i)).label e)).symm

/-- The actual GM XVIII class of internal-restriction hearts is well-behaved
for arbitrary well-quasi-ordered completion labels. -/
theorem internalHearts_wellBehaved
    (minimal : ∀ D : AllMarkedBadSequence.{u}, ¬ D.measure.Less S.measure) {xi : S.Label} {h : ℕ}
    (hit : ∃ n e q, ((S.graph n).ends e).length = h ∧ (S.graph n).label e = .original q ∧ xi ≤ q)
    (hPositive : 0 < h) (hLe : h ≤ S.rank) : GM18.WellBehaved (S.internalHearts xi h) := by
  classical
  intro R orderR ι wqoClass completed choices
  choose Q member completes using choices
  simp only [internalHearts, Set.mem_ofPred_eq] at member
  choose origin theta T J X L width required paths H heartEq using member
  have completion (i : ℕ) : GM18.IsCompletion ι (H i).heartPatchwork (completed i) := by
    rw [heartEq i]
    exact completes i
  let w := (S.comparisonCliqueSize + h) ^ (h + 1)
  let r := max S.rank (w + h)
  have oldBound : S.rank ≤ r := le_max_left _ _
  have newBound (i : ℕ) : (X i).card + h ≤ r :=
    (Nat.add_le_add_right (width i) h).trans (le_max_right _ _)
  have bound : 1 ≤ r := (Nat.succ_le_of_lt hPositive).trans (hLe.trans oldBound)
  let oldLabel : MarkerLabel S.Label ℕ Empty →o S.Omega := projectActive default
  let old : MarkerLabel S.Label ℕ Empty →o ProfileLabel R r := (withFreeProfileHom r).comp (ι.toOrderHom.comp oldLabel)
  let C (i : ℕ) := (H i).toInternalCompletion oldBound (newBound i) (completion i) oldLabel (S.base_label (origin i))
  let N (i : ℕ) := (H i).completedGraph (completed i) oldBound (newBound i)
  have presentation (i : ℕ) : PatchworkPresentation (N i) (completed i) (H i).vertexIndex (H i).edgeIndex :=
    (H i).completedPresentation oldBound (newBound i) (completion i) rfl (fun e => Set.mem_range_self e)
      rfl (S.base_march (origin i))
  have avoids (i : ℕ) (e : Fin (C i).graph.edges) (f : Fin (S.graph (origin i)).edges) (q : S.Label)
      (inherited : (C i).origin e = some f) (arity : ((S.graph (origin i)).ends f).length = h)
      (label : (S.graph (origin i)).label f = .original q) : ¬ xi ≤ q :=
    (L i).internalCompletion_avoids old ((H i).profiledFresh (completed i) r) oldBound (newBound i)
      (required i) inherited arity label
  obtain ⟨i, j, earlier, sim, kind, isolation⟩ :=
    S.compare_internalCompletionFamily_boundedWidth minimal (profileLabel_wqo r wqoClass.1) old
      origin (fun i => (X i).card) width C hPositive hLe bound xi hit avoids
  have originView (a : ℕ) (e : Fin (N a).edges) : (C a).origin e =
      (match (L a).edgeNames.symm e with | .inl b => some b.val | .inr _ => none) := by
    cases shape : (L a).edgeNames.symm e <;>
      simp [C, Tangle.Location.ExportedHeart.toInternalCompletion, Tangle.Location.internalCompletion, shape]
  have underlyingLabels (a : ℕ) (e : Fin (N a).edges) : ((C a).graph.label e).1 = (N a).label e :=
    (H a).profiledCompletedGraph_value (completed a) oldBound (newBound a) e
  let unprofiled : FreeSimulation (N i) (N j) := {
    edge := sim.edge
    cluster := sim.cluster
    nonempty := sim.nonempty
    disjoint := sim.disjoint
    labels := by
      intro e
      have le := (sim.labels e).1
      rw [underlyingLabels i e, underlyingLabels j (sim.edge e)] at le
      exact le
    arity := sim.arity
    march := sim.march
    grouping := sim.grouping
    component := sim.component }
  have inheritedFree {a : ℕ} {e : Fin (N a).edges} {f : (L a).coreEdges}
      (shape : (L a).edgeNames.symm e = .inl f) : ((completed a).Δ ((H a).edgeIndex e)).IsFree := by
    change ((completed a).Δ ((H a).edgeName ((L a).edgeNames.symm e))).IsFree
    rw [shape, (H a).completed_patch (completion a), (H a).corePatch]
    exact MarkedHypergraph.exportPatchwork_free _ _ _ _
  have newProfile {a : ℕ} {e : Fin (N a).edges} {s : (L a).members} (shape : (L a).edgeNames.symm e = .inr s) :
      ((C a).graph.label e).2.value = patchCode r ((completed a).μ ((H a).edgeIndex e))
        ((completed a).Δ ((H a).edgeIndex e)) := by
    have nativeIndex : e = (L a).edgeNames (.inr s) :=
      ((L a).edgeNames.apply_symm_apply e).symm.trans (congrArg (L a).edgeNames shape)
    have named : (H a).edgeIndex e = (H a).edgeName (.inr s) :=
      congrArg (H a).edgeName shape
    have label : (C a).graph.label e = (H a).profiledFresh (completed a) r s := by
      rw [nativeIndex]
      exact (H a).profiledCompletedGraph_newLabel (completed a) oldBound (newBound a) s
    rw [label, named]
    rfl
  have maps (e : Fin (N i).edges) : Set.MapsTo
      (marchMapSubgraph ((completed i).μ ((H i).edgeIndex e)) ((completed j).μ ((H j).edgeIndex (sim.edge e))))
      ((completed i).Δ ((H i).edgeIndex e)).groupings ((completed j).Δ ((H j).edgeIndex (sim.edge e))).groupings := by
    have hi : (H i).edgeIndex e ∈ (completed i).dom := (presentation i).ordered.symm ▸ Set.mem_range_self _
    have hj : (H j).edgeIndex (sim.edge e) ∈ (completed j).dom :=
      (presentation j).ordered.symm ▸ Set.mem_range_self _
    have arity : ((completed i).μ ((H i).edgeIndex e)).length =
        ((completed j).μ ((H j).edgeIndex (sim.edge e))).length := by
      have sourceLen := congrArg List.length ((presentation i).march e)
      have targetLen := congrArg List.length ((presentation j).march (sim.edge e))
      have sourceMap : (((N i).ends e).map (H i).vertexIndex).length = ((N i).ends e).length := List.length_map _
      have targetMap : (((N j).ends (sim.edge e)).map (H j).vertexIndex).length =
          ((N j).ends (sim.edge e)).length := List.length_map _
      exact sourceLen.trans (sourceMap.trans ((sim.arity e).trans (targetMap.symm.trans targetLen.symm)))
    have vi := (completed i).patch_verts_march hi
    have vj := (completed j).patch_verts_march hj
    have ni := (completed i).μ_nodup _ hi
    have nj := (completed j).μ_nodup _ hj
    cases target : (L j).edgeNames.symm (sim.edge e) with
    | inl f => exact mapsTo_of_free_target arity ni nj vi vj (inheritedFree target)
    | inr t =>
      cases source : (L i).edgeNames.symm e with
      | inl f =>
        have same := kind e
        rw [originView i e, originView j (sim.edge e), source, target] at same
        cases same
      | inr s =>
        have same := same_profile_of_comparison (sim.labels e)
        rw [newProfile source, newProfile target] at same
        have marchLen := congrArg List.length ((presentation i).march e)
        have mapLen : (((N i).ends e).map (H i).vertexIndex).length = ((N i).ends e).length := List.length_map _
        have size : ((completed i).μ ((H i).edgeIndex e)).length ≤ r :=
          (marchLen.trans mapLen).le.trans ((N i).bounded e)
        exact mapsTo_of_same_patchCode size arity ni nj vi vj same
  have feasible (e : Fin (N j).edges) (_ : e ∉ Set.range sim.edge) :
      (N j).exportGrouping (H j).vertexIndex e (sim.grouping e) ∈ (completed j).Δ ((H j).edgeIndex e) := by
    cases shape : (L j).edgeNames.symm e with
    | inl f => exact (presentation j).exportGrouping_mem_free e (sim.grouping e) (inheritedFree shape)
    | inr s =>
        have noOrigin : (C j).origin e = none := (originView j e).trans (by rw [shape])
        exact (H j).completed_replacement_feasible oldBound (newBound j) (completion j) oldLabel
          (S.base_label (origin j)) (paths j) (fun _ => MarkedHypergraph.exportPatchwork_free _ _ _ _)
          (presentation j) shape (sim.grouping e) (isolation e noOrigin)
  exact ⟨i, j, earlier, unprofiled.toUpstream (presentation i) (presentation j) maps feasible⟩

end ImmersionAssembly.RobertsonSeymour.AllMarkedBadSequence
