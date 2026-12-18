import MarkedMinorGraphMinorCanonicalHeart
import RSUpstreamSimulation
import RSUpstreamPatchProfiles
import RSInternalHeartComparison

namespace ImmersionAssembly.RobertsonSeymour.Tangle.Location.ExportedHeart

open GraphMinor GraphMinor.GM04 GraphMinor.GM18
open UpstreamProfiles

universe u

variable {A B W Q : Type*} {R : Type u} {rank : ℕ} {G : MarkedHypergraph Q rank}
variable {theta : ℕ} {T : Tangle G theta} {J : Finset (Fin G.edges)}
variable {X : Finset (Fin G.vertices)} {h : ℕ}
variable {vertices : Fin G.vertices ↪ A} {edges : Fin G.edges ↪ B} {L : T.Location J X h}
variable {P : Patchwork W A B} (H : L.ExportedHeart vertices edges P)

/-- Ambient vertex names indexed by the native enumeration of the heart. -/
noncomputable def vertexIndex (_ : L.ExportedHeart vertices edges P) :
    Fin (Nat.card L.coreVertices) ↪ A :=
  L.vertexNames.symm.toEmbedding.trans
    ((⟨Subtype.val, Subtype.val_injective⟩ : L.coreVertices ↪ Fin G.vertices).trans vertices)

/-- Ambient edge names indexed by the native enumeration of the heart. -/
noncomputable def edgeIndex : Fin (Nat.card L.HeartEdge) ↪ B :=
  L.edgeNames.symm.toEmbedding.trans H.edgeName

theorem range_vertexIndex : Set.range H.vertexIndex = vertices '' L.coreVertices := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(L.vertexNames.symm i).val, (L.vertexNames.symm i).property, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨L.vertexNames ⟨v, hv⟩, by simp [vertexIndex]⟩

theorem range_edgeIndex : Set.range H.edgeIndex = Set.range H.edgeName := by
  ext e
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨L.edgeNames.symm i, rfl⟩
  · rintro ⟨part, rfl⟩
    exact ⟨L.edgeNames part, by simp [edgeIndex]⟩

/-- Regard arbitrary completion labels as labels of the numbered native
heart. The finite incidence order is independent of the completion. -/
noncomputable def completedGraph (C : Patchwork R A B) {r : ℕ}
    (oldBound : rank ≤ r) (newBound : X.card + h ≤ r) : MarkedHypergraph R r :=
  let geometry := L.completeHeart (fun _ => ())
  { vertices := geometry.vertices
    edges := geometry.edges
    label := fun i => C.φ (H.edgeIndex i)
    ends := geometry.ends
    distinct := geometry.distinct
    bounded := fun e => (geometry.bounded e).trans (max_le oldBound newBound) }

/-- Retain the actual new-edge completion label and the entire finite
ordered profile of its feasible patch. -/
noncomputable def profiledFresh (C : Patchwork R A B) (r : ℕ) (s : L.members) :
    ProfileLabel R r :=
  let name := H.edgeName (.inr s)
  withPatchProfile (k := r) (C.φ name) (C.μ name) (C.Δ name)

/-- Tag actual completion labels with the complete finite patch profile
on replacement edges. Inherited edges carry the free-profile tag. -/
noncomputable def profiledCompletedGraph (C : Patchwork R A B) {r : ℕ}
    (oldBound : rank ≤ r) (newBound : X.card + h ≤ r) : MarkedHypergraph (ProfileLabel R r) r :=
  let geometry := H.completedGraph C oldBound newBound
  { geometry with
    label := fun e => match L.edgeNames.symm e with
      | .inl _ => withFreeProfile (k := r) (geometry.label e)
      | .inr s => H.profiledFresh C r s }

variable [Preorder W] [Preorder R] {ι : W ↪o R} {C : Patchwork R A B}

theorem completed_coreLabel (completion : IsCompletion ι H.heartPatchwork C) (e : L.coreEdges) :
    C.φ (H.edgeName (.inl e)) = ι (P.φ (edges e.val)) := by
  apply completion.φ_eq
  · rw [H.edgeSet_eq]
    exact Set.mem_range_self _
  · exact H.coreLabel e

theorem completed_patch (completion : IsCompletion ι H.heartPatchwork C) (e : L.HeartEdge) :
    C.Δ (H.edgeName e) = H.heartPatchwork.Δ (H.edgeName e) :=
  completion.Δ_eq (H.edgeSet_eq.symm ▸ Set.mem_range_self _)

theorem profiledCompletedGraph_coreLabel {r : ℕ} (oldBound : rank ≤ r) (newBound : X.card + h ≤ r)
    (completion : IsCompletion ι H.heartPatchwork C) (e : L.coreEdges) :
    (H.profiledCompletedGraph C oldBound newBound).label (L.edgeNames (.inl e)) =
      withFreeProfile (k := r) (ι (P.φ (edges e.val))) := by
  change (match L.edgeNames.symm (L.edgeNames (.inl e)) with
    | .inl _ => withFreeProfile (k := r) (C.φ (H.edgeIndex (L.edgeNames (.inl e))))
    | .inr s => H.profiledFresh C r s) = _
  rw [Equiv.symm_apply_apply]
  change withFreeProfile (k := r) (C.φ (H.edgeName (L.edgeNames.symm (L.edgeNames (.inl e))))) = _
  rw [Equiv.symm_apply_apply, H.completed_coreLabel completion e]

/-- The unprofiled graph presents the actual completion, with no change
to its patches. The native and upstream marches use the same positions. -/
theorem completedPresentation {r : ℕ} (oldBound : rank ≤ r) (newBound : X.card + h ≤ r)
    (completion : IsCompletion ι H.heartPatchwork C) (full : P.dom = P.G.edgeSet)
    (baseEdge : ∀ e : Fin G.edges, edges e ∈ P.G.edgeSet)
    (rootless : P.G.roots = [])
    (baseMarch : ∀ e : Fin G.edges, P.μ (edges e) = (G.ends e).map vertices) :
    MarkedHypergraph.PatchworkPresentation (H.completedGraph C oldBound newBound) C H.vertexIndex H.edgeIndex := by
  let N := H.completedGraph C oldBound newBound
  have edgesRange : C.G.edgeSet = Set.range H.edgeIndex := by
    rw [completion.G_eq, H.edgeSet_eq, H.range_edgeIndex]
  have verticesRange : C.G.vertexSet = Set.range H.vertexIndex := by
    rw [completion.G_eq, H.vertexSet_eq, H.range_vertexIndex]
  have ordered : C.dom = Set.range H.edgeIndex := by
    rw [completion.dom_eq, H.ordered full, H.edgeSet_eq, H.range_edgeIndex]
  have matchMarch (i : Fin N.edges) : C.μ (H.edgeIndex i) = (N.ends i).map H.vertexIndex := by
    have oldDom : H.edgeIndex i ∈ H.heartPatchwork.dom := by
      rw [H.ordered full, H.edgeSet_eq, ← H.range_edgeIndex]
      exact Set.mem_range_self _
    rw [completion.μ_eq oldDom]
    change H.heartPatchwork.μ (H.edgeName (L.edgeNames.symm i)) =
      ((L.heartMarch (L.edgeNames.symm i)).map L.vertexNames).map H.vertexIndex
    have cancelNames : H.vertexIndex ∘ L.vertexNames = vertices ∘ Subtype.val := by
      funext a
      simp [vertexIndex, Function.comp_def]
    rw [List.map_map, cancelNames, ← List.map_map]
    cases shape : L.edgeNames.symm i with
    | inl e =>
        rw [L.heartMarch_old]
        exact (H.coreMarch e (full.symm ▸ baseEdge e.val)).trans (baseMarch e.val)
    | inr s =>
        rw [L.heartMarch_new]
        exact H.newMarch s
  refine ⟨?_, ordered, matchMarch, fun _ => rfl⟩
  apply GraphMinor.RootedHypergraph.ext
  · refine GraphMinor.Hypergraph.ext verticesRange edgesRange ?_
    funext e v
    apply propext
    constructor
    · intro incidence
      obtain ⟨i, rfl⟩ : e ∈ Set.range H.edgeIndex := edgesRange ▸ C.G.edge_mem_of_inc incidence
      have he : H.edgeIndex i ∈ C.dom := ordered.symm ▸ Set.mem_range_self _
      have asPort : v ∈ C.μ (H.edgeIndex i) := by
        change v ∈ {y | y ∈ C.μ (H.edgeIndex i)}
        rw [C.μ_set _ he]
        exact incidence
      rw [matchMarch i] at asPort
      obtain ⟨j, hj, hjv⟩ := List.mem_map.mp asPort
      exact ⟨i, j, rfl, hjv, hj⟩
    · rintro ⟨i, j, rfl, rfl, hit⟩
      have he : H.edgeIndex i ∈ C.dom := ordered.symm ▸ Set.mem_range_self _
      have inMarch : H.vertexIndex j ∈ C.μ (H.edgeIndex i) :=
        (matchMarch i).symm ▸ List.mem_map.mpr ⟨j, hit, rfl⟩
      exact (show H.vertexIndex j ∈ C.G.ends (H.edgeIndex i) from C.μ_set _ he ▸ inMarch)
  · exact (congrArg GraphMinor.RootedHypergraph.roots completion.G_eq).trans (H.roots_eq.trans rootless)

omit [Preorder W] [Preorder R] in
theorem profiledCompletedGraph_newLabel (C : Patchwork R A B) {r : ℕ}
    (oldBound : rank ≤ r) (newBound : X.card + h ≤ r) (s : L.members) :
    (H.profiledCompletedGraph C oldBound newBound).label (L.edgeNames (.inr s)) =
      H.profiledFresh C r s := by
  change (match L.edgeNames.symm (L.edgeNames (.inr s)) with
    | .inl _ => _
    | .inr a => H.profiledFresh C r a) = _
  rw [Equiv.symm_apply_apply]

omit [Preorder W] [Preorder R] in
theorem profiledCompletedGraph_value (C : Patchwork R A B) {r : ℕ}
    (oldBound : rank ≤ r) (newBound : X.card + h ≤ r)
    (i : Fin (H.completedGraph C oldBound newBound).edges) :
    ((H.profiledCompletedGraph C oldBound newBound).label i).1 =
      (H.completedGraph C oldBound newBound).label i := by
  change (match L.edgeNames.symm i with
    | .inl _ => withFreeProfile (k := r) (C.φ (H.edgeIndex i))
    | .inr s => H.profiledFresh C r s).1 = _
  cases shape : L.edgeNames.symm i with
  | inl e => rfl
  | inr s =>
      change C.φ (H.edgeName (.inr s)) = C.φ (H.edgeName (L.edgeNames.symm i))
      rw [shape]

section NativeInternalCompletion

variable {Q' : Type u} [Preorder Q']
variable {G' : MarkedHypergraph (MarkerLabel Q' ℕ Empty) rank}
variable {T' : Tangle G' theta} {J' : Finset (Fin G'.edges)} {X' : Finset (Fin G'.vertices)}
variable {vertices' : Fin G'.vertices ↪ A} {edges' : Fin G'.edges ↪ B}
variable {L' : T'.Location J' X' h}
variable (H' : L'.ExportedHeart vertices' edges' P)

/-- View an actual profiled completion as the native internal heart
completion for the sharp-shadow proof. Its graph is exactly the profiled
version of the completed graph. -/
noncomputable def toInternalCompletion {r : ℕ} (oldBound : rank ≤ r) (newBound : X'.card + h ≤ r)
    (completion : IsCompletion ι H'.heartPatchwork C)
    (oldLabel : MarkerLabel Q' ℕ Empty →o W)
    (baseLabels : ∀ a, P.φ (edges' a) = oldLabel (G'.label a)) :
    InternalHeartCompletion G' ((withFreeProfileHom r).comp (ι.toOrderHom.comp oldLabel))
      r X'.card h := by
  let model := L'.internalCompletion ((withFreeProfileHom r).comp (ι.toOrderHom.comp oldLabel))
    (H'.profiledFresh C r) oldBound newBound
  refine { model with graph := H'.profiledCompletedGraph C oldBound newBound, agrees := ?_ }
  intro i a ha
  cases shape : L'.edgeNames.symm i with
  | inr _ => simp [model, Tangle.Location.internalCompletion, shape] at ha
  | inl e =>
      have same : e.val = a := by simpa [model, Tangle.Location.internalCompletion, shape] using ha
      have index : i = L'.edgeNames (.inl e) :=
        (L'.edgeNames.apply_symm_apply i).symm.trans (congrArg L'.edgeNames shape)
      rw [index, H'.profiledCompletedGraph_coreLabel oldBound newBound completion e, baseLabels, same]
      rfl

end NativeInternalCompletion

end ImmersionAssembly.RobertsonSeymour.Tangle.Location.ExportedHeart
