import RSUpstreamCollapse
import RSTieHeartComparison
import MarkedMinorGraphMinorCanonicalHeart
import RSUpstreamPatchProfiles
import RSUpstreamSimulation
import RSUpstreamGrouping
import RSUpstreamHeartCompletion

namespace ImmersionAssembly.RobertsonSeymour.AllMarkedBadSequence

open GraphMinor GraphMinor.GM04 GraphMinor.GM18
open MarkedHypergraph MarkerLabel

universe u

variable (S : AllMarkedBadSequence.{u}) [Inhabited S.Omega]

/-- A tie-marker heart presented by its native single-part location and by
its actual upstream heart on the original carrier. -/
structure TieHeartWitness (P : PartialPatchwork S.Omega Carrier.{u} Carrier.{u}) where
  index : ℕ
  order : ℕ
  tangle : Tangle (S.graph index) order
  width : ℕ
  location : tangle.Location (markerEdges (S.graph index)) ∅ width
  patch : location.members
  only : location.members = {patch.val}
  widthBound : width ≤ S.shadow.ties.card
  small : (location.heartMarch (.inr patch)).length < S.shadow.ties.card
  exported : location.ExportedHeart (S.vertexNames index) (S.edgeNames index) (S.patchwork index)
  same : exported.heartPatchwork = P

/-- The actual upstream hearts of the one-part tie-marker locations. -/
def tieHearts : Set (PartialPatchwork S.Omega Carrier.{u} Carrier.{u}) :=
  {P | Nonempty (S.TieHeartWitness P)}

/-- The native tie-marker outcome contributes an actual member of the
upstream heart class, with its genuine feasible replacement patch. -/
theorem exists_tieHeart {i theta width : ℕ} {T : Tangle (S.graph i) theta}
    (L : T.Location (markerEdges (S.graph i)) ∅ width)
    (patch : L.members) (only : L.members = {patch.val}) (widthBound : width ≤ S.shadow.ties.card)
    (small : (L.heartMarch (.inr patch)).length < S.shadow.ties.card) :
    ∃ P ∈ S.tieHearts, HasPlaceHeart (S.partialPatchwork i)
      (L.exportRootedLocation (S.vertexNames i) (S.edgeNames i)) P := by
  obtain ⟨heart⟩ := L.exists_exportedHeart (S.vertexNames i) (S.edgeNames i) (S.patchwork i) rfl
  exact ⟨heart.heartPatchwork, ⟨⟨i, theta, T, width, L, patch, only, widthBound, small, heart, rfl⟩⟩,
    heart.isHeart⟩

private noncomputable def tieHeartRank : ℕ := max S.rank S.shadow.ties.card

private noncomputable def tieOldLabels {R : Type u} [Preorder R] (ι : S.Omega ↪o R) :
    MarkerLabel S.Label ℕ Empty →o R := ι.toOrderHom.comp (projectActive default)

omit [Inhabited S.Omega] in
private theorem tieHeartRank_oldBound : S.rank ≤ S.tieHeartRank := by
  unfold tieHeartRank
  exact le_max_left _ _

namespace TieHeartWitness

variable {S} {P : PartialPatchwork S.Omega Carrier.{u} Carrier.{u}} (W : S.TieHeartWitness P)

private theorem newBound : (∅ : Finset (Fin (S.graph W.index).vertices)).card + W.width ≤ S.tieHeartRank := by
  unfold tieHeartRank
  simpa only [Finset.card_empty, Nat.zero_add] using W.widthBound.trans (le_max_right S.rank _)

private noncomputable abbrev selected : Fin (Nat.card W.location.HeartEdge) :=
  W.location.edgeNames (.inr W.patch)

private theorem coreOf {e : Fin (Nat.card W.location.HeartEdge)} (off : e ≠ W.selected) :
    ∃ a : W.location.coreEdges, W.location.edgeNames.symm e = .inl a := by
  cases shape : W.location.edgeNames.symm e with
  | inl a => exact ⟨a, rfl⟩
  | inr s =>
    have same : s = W.patch := Subtype.ext (Set.mem_singleton_iff.mp (W.only ▸ s.property))
    exact (off ((W.location.edgeNames.apply_symm_apply e).symm.trans
      (congrArg W.location.edgeNames (shape.trans (congrArg Sum.inr same))))).elim

private theorem baseLabel (a : Fin (S.graph W.index).edges) :
    (S.patchwork W.index).φ (S.edgeNames W.index a) = (activeGraph (S.proper W.index)).label a :=
  MarkedHypergraph.exported_label (activeGraph (S.proper W.index)) (S.vertexNames W.index) (S.edgeNames W.index) a

private theorem baseMarch (a : Fin (S.graph W.index).edges) :
    (S.patchwork W.index).μ (S.edgeNames W.index a) = ((S.graph W.index).ends a).map (S.vertexNames W.index) :=
  MarkedHypergraph.exported_march (activeGraph (S.proper W.index)) (S.vertexNames W.index) (S.edgeNames W.index) a

private noncomputable abbrev nativeGraph {R : Type u} (C : Patchwork R Carrier.{u} Carrier.{u}) :=
  W.exported.completedGraph C S.tieHeartRank_oldBound W.newBound

/-- Present the actual completion with a common rank and mark its sole new
edge so that the native comparison must select it. -/
noncomputable def nativeCompletion {R : Type u} [Preorder R] (ι : S.Omega ↪o R)
    (C : Patchwork R Carrier.{u} Carrier.{u}) (κ : IsCompletion ι W.exported.heartPatchwork C) :
    TieHeartCompletion (S.graph W.index) (S.tieOldLabels ι) S.tieHeartRank := by
  let orig (e : {e : Fin (W.nativeGraph C).edges // e ≠ W.selected}) := (W.coreOf e.property).choose
  have found (e : {e : Fin (W.nativeGraph C).edges // e ≠ W.selected}) :
      W.location.edgeNames.symm e.val = Sum.inl (orig e) := (W.coreOf e.property).choose_spec
  refine ⟨W.nativeGraph C, W.selected, fun e => (orig e).val, ?_, ?_, ?_⟩
  · intro e
    let a := (orig e).val
    have ordinary : a ∉ markerEdges (S.graph W.index) :=
      fun marked => W.location.required_not_mem_core marked (orig e).property
    cases label : (S.graph W.index).label a with
    | original q => exact ⟨q, rfl⟩
    | fresh tag => exact (ordinary (mem_markerEdges.mpr ⟨tag.value, label⟩)).elim
  · intro e
    change C.φ (W.exported.edgeName (W.location.edgeNames.symm e.val)) = _
    rw [found e, W.exported.completed_coreLabel κ, W.baseLabel]
    change ι ((activeGraph (S.proper W.index)).label (orig e).val) =
      ι (projectActive default ((activeGraph (S.proper W.index)).label (orig e).val).val)
    rw [projectActive_val]
  · intro e
    change ((W.location.heartMarch (W.location.edgeNames.symm e.val)).map W.location.vertexNames).length = _
    rw [found e, List.length_map]
    simpa only [List.length_map] using congrArg List.length (W.location.heartMarch_old (orig e))

private theorem nativePatch_small {R : Type u} [Preorder R] (ι : S.Omega ↪o R)
    (C : Patchwork R Carrier.{u} Carrier.{u}) (κ : IsCompletion ι W.exported.heartPatchwork C) :
    ((W.nativeCompletion ι C κ).graph.ends (W.nativeCompletion ι C κ).patch).length < S.shadow.ties.card := by
  change ((W.location.heartMarch (W.location.edgeNames.symm (W.location.edgeNames (.inr W.patch)))).map
    W.location.vertexNames).length < S.shadow.ties.card
  rw [Equiv.symm_apply_apply, List.length_map]
  exact W.small

private theorem presentation {R : Type u} [Preorder R] (ι : S.Omega ↪o R)
    (C : Patchwork R Carrier.{u} Carrier.{u}) (κ : IsCompletion ι W.exported.heartPatchwork C) :
    MarkedHypergraph.PatchworkPresentation (W.nativeCompletion ι C κ).graph C
      W.exported.vertexIndex W.exported.edgeIndex :=
  W.exported.completedPresentation S.tieHeartRank_oldBound W.newBound κ rfl
    (fun e => Set.mem_range_self e) rfl W.baseMarch

private theorem oldPatchFree {R : Type u} [Preorder R] (ι : S.Omega ↪o R)
    (C : Patchwork R Carrier.{u} Carrier.{u}) (κ : IsCompletion ι W.exported.heartPatchwork C)
    {e : Fin (W.nativeCompletion ι C κ).graph.edges} (old : e ≠ (W.nativeCompletion ι C κ).patch) :
    (C.Δ (W.exported.edgeIndex e)).IsFree := by
  change e ≠ W.selected at old
  obtain ⟨a, name⟩ := W.coreOf old
  change (C.Δ (W.exported.edgeName (W.location.edgeNames.symm e))).IsFree
  rw [name, W.exported.completed_patch κ, W.exported.corePatch]
  exact MarkedHypergraph.exportPatchwork_free _ _ _ _

end TieHeartWitness
open UpstreamProfiles in
/-- The actual upstream one-part tie hearts are well-behaved. The single
replacement patch is selected; its finite patch code transports the
allowed groupings. All unselected edges inherit free patches. -/
theorem tieHearts_wellBehaved
    (minimal : ∀ T : AllMarkedBadSequence.{u}, ¬ T.measure.Less S.measure)
    (stable : ∀ i, (trace ∅ S.ties S.graph).tieMarkers i = S.shadow.ties) :
    WellBehaved S.tieHearts := by
  classical
  intro R order ι wqo seq belongs
  choose P member completion using belongs
  let W (i : ℕ) : S.TieHeartWitness (P i) := Classical.choice (member i)
  have exactCompletion (i : ℕ) : IsCompletion ι (W i).exported.heartPatchwork (seq i) :=
    (W i).same.symm ▸ completion i
  let C (i : ℕ) := (W i).nativeCompletion ι (seq i) (exactCompletion i)
  have presentation (i : ℕ) := (W i).presentation ι (seq i) (exactCompletion i)
  have spare (i : ℕ) {e : Fin (C i).graph.edges} (old : e ≠ (C i).patch) :=
    (W i).oldPatchFree ι (seq i) (exactCompletion i) old
  let code (i : ℕ) : PatchProfile S.tieHeartRank :=
    let edge := (W i).exported.edgeIndex (C i).patch
    GraphMinor.GM20.patchCode S.tieHeartRank ((seq i).μ edge) ((seq i).Δ edge)
  have equalWQO : WellQuasiOrdered ((· = ·) : PatchProfile S.tieHeartRank → PatchProfile S.tieHeartRank → Prop) :=
    Finite.wellQuasiOrdered _
  obtain ⟨sub, sameCode⟩ := equalWQO.exists_monotone_subseq code
  have stableOccurrence (a : ℕ) (among : a ∈ S.shadow.ties) (i : ℕ) :
      ∃ e : Fin (S.graph (W (sub i)).index).edges,
        (S.graph (W (sub i)).index).label e = auxiliary (.inl a) := by
    have present : a ∈ (trace ∅ S.ties S.graph).tieMarkers (W (sub i)).index :=
      (stable (W (sub i)).index).symm ▸ among
    simp only [trace, Finset.mem_filter] at present
    exact present.2
  obtain ⟨i, j, earlier, sim, chosen⟩ := S.compare_tieHeartFamily minimal wqo.wqo
    (S.tieOldLabels ι) (fun i => (W (sub i)).index) (fun i => C (sub i))
    (fun i => (W (sub i)).nativePatch_small ι (seq (sub i)) (exactCompletion (sub i))) stableOccurrence
  let a := sub i
  let b := sub j
  refine ⟨a, b, sub.strictMono earlier,
    sim.toUpstream (presentation a) (presentation b) ?_ ?_⟩
  · intro e
    let source := (W a).exported.edgeIndex e
    let target := (W b).exported.edgeIndex (sim.edge e)
    have sourceDom : source ∈ (seq a).dom := by
      rw [(presentation a).ordered]
      exact Set.mem_range_self _
    have targetDom : target ∈ (seq b).dom := by
      rw [(presentation b).ordered]
      exact Set.mem_range_self _
    have marchSource : (seq a).μ source = ((C a).graph.ends e).map (W a).exported.vertexIndex :=
      (presentation a).march e
    have marchTarget : (seq b).μ target = ((C b).graph.ends (sim.edge e)).map (W b).exported.vertexIndex :=
      (presentation b).march (sim.edge e)
    have sourceLen : ((seq a).μ source).length = ((C a).graph.ends e).length :=
      (congrArg List.length marchSource).trans (List.length_map _)
    have targetLen : ((seq b).μ target).length = ((C b).graph.ends (sim.edge e)).length :=
      (congrArg List.length marchTarget).trans (List.length_map _)
    have arity : ((seq a).μ source).length = ((seq b).μ target).length :=
      sourceLen.trans ((sim.arity e).trans targetLen.symm)
    by_cases selected : e = (C a).patch
    · subst e
      have equal : code a = code b := sameCode i j earlier.le
      have codeMatch : GraphMinor.GM20.patchCode S.tieHeartRank ((seq a).μ source) ((seq a).Δ source) =
          GraphMinor.GM20.patchCode S.tieHeartRank ((seq b).μ target) ((seq b).Δ target) := by
        have matchNames : target = (W b).exported.edgeIndex (C b).patch :=
          congrArg (W b).exported.edgeIndex chosen
        rw [matchNames]
        exact equal
      have bounded : ((seq a).μ source).length ≤ S.tieHeartRank :=
        sourceLen.trans_le ((C a).graph.bounded _)
      exact mapsTo_of_same_patchCode bounded arity ((seq a).μ_nodup _ sourceDom)
        ((seq b).μ_nodup _ targetDom) ((seq a).patch_verts_march sourceDom)
        ((seq b).patch_verts_march targetDom) codeMatch
    · have kept : sim.edge e ≠ (C b).patch := fun same => selected (sim.edge.injective (same.trans chosen.symm))
      exact mapsTo_of_free_target arity ((seq a).μ_nodup _ sourceDom) ((seq b).μ_nodup _ targetDom)
        ((seq a).patch_verts_march sourceDom) ((seq b).patch_verts_march targetDom) (spare b kept)
  · intro e unused
    have kept : e ≠ (C b).patch := fun same => unused ⟨(C a).patch, chosen.trans same.symm⟩
    exact (presentation b).exportGrouping_mem_free e (sim.grouping e) (spare b kept)

end ImmersionAssembly.RobertsonSeymour.AllMarkedBadSequence
