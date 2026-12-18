import GraphMinor.GM20.Section11a
import RSActiveLabels
import RSUpstreamClique

namespace ImmersionAssembly.RobertsonSeymour.AllMarkedBadSequence

open GraphMinor GraphMinor.GM04
open MarkerLabel MarkedHypergraph

universe u

variable (S : AllMarkedBadSequence.{u})

abbrev Carrier := ULift.{u} ℕ

def finiteNames (n : ℕ) : Fin n ↪ Carrier.{u} :=
  Fin.valEmbedding.trans Equiv.ulift.symm.toEmbedding

abbrev vertexNames (i : ℕ) := finiteNames.{u} (S.graph i).vertices
abbrev edgeNames (i : ℕ) := finiteNames.{u} (S.graph i).edges

abbrev Omega := ActiveLabel S.Label S.ties

noncomputable abbrev patchwork [Inhabited S.Omega] (i : ℕ) : Patchwork S.Omega Carrier.{u} Carrier.{u} :=
  (activeGraph (S.proper i)).exportPatchwork (S.vertexNames i) (S.edgeNames i)

noncomputable abbrev partialPatchwork [Inhabited S.Omega] (i : ℕ) := GM18.PartialPatchwork.ofPatchwork (S.patchwork i)

/-- The native heart requirement for applying Graph Minors XX (11.2) to
the tail of a bad sequence with finite active ties. -/
def IsolatingHearts [Inhabited S.Omega] (family : Set (GM18.PartialPatchwork S.Omega Carrier.{u} Carrier.{u})) : Prop :=
  ∀ i, 0 < i → ∀ (f : Fin (S.graph i).edges) {theta : ℕ} (T : Tangle (S.graph i) theta),
    S.isolationThreshold ≤ theta →
    ∀ model : CliqueModel (markedSkeleton (S.graph i)) S.comparisonCliqueSize, T.ControlsClique model →
      ∃ (J : Finset (Fin (S.graph i).edges)) (X : Finset (Fin (S.graph i).vertices)) (h : ℕ)
        (L : T.Location J X h), L.Isolates T f S.isolationThreshold ∧
        ∃ Q ∈ family, GM18.HasPlaceHeart (S.partialPatchwork i)
          (L.exportRootedLocation (S.vertexNames i) (S.edgeNames i)) Q

/-- A well-behaved family covering the two native location outcomes
contradicts a bad sequence by the actual Graph Minors XX theorem. -/
theorem false_of_isolatingHearts [Inhabited S.Omega]
    (hasEdges : ∀ i, 0 < (S.graph i).edges)
    {family : Set (GM18.PartialPatchwork S.Omega Carrier.{u} Carrier.{u})}
    (wellBehaved : GM18.WellBehaved family) (hearts : S.IsolatingHearts family) : False := by
  classical
  let t (i : ℕ) : Fin (S.graph i).edges := ⟨0, hasEdges i⟩
  choose lam base compare using fun i => EdgeTieBreaker.exists_exported_edgeBased (S.vertexNames i) (S.edgeNames i) (t i)
  have wqo : WellQuasiOrderedLE S.Omega := ⟨active_wqo S.wqo S.ties⟩
  let P (i : ℕ) := S.patchwork (i + 1)
  have free : ∀ i, GM20.IsFree (P i) := fun i e _ => MarkedHypergraph.exportPatchwork_free _ _ _ e
  have rootless : ∀ i, GM18.IsRootless (P i) := by
    intro i
    change {v | v ∈ ([] : List Carrier.{u})} = ∅
    simp
  have edgeBased : ∀ i, GM20.IsEdgeBased (P i).G.toHypergraph (lam (i + 1)) := fun i => base (i + 1)
  obtain ⟨i, j, earlier, sim⟩ := GM20.theorem_11_2_proof wqo wellBehaved S.isolationThreshold_pos
    S.comparisonCliqueSize P free rootless (fun i => lam (i + 1)) edgeBased (by
      intro i theta family isTangle large controls
      let a := i + 1
      let v := S.vertexNames a
      let e := S.edgeNames a
      let T := Tangle.importTangle v e isTangle
      have controlled : GM17.ControlsMinor ((S.graph a).exportHypergraph v e) family
          (GM10.completeGraph S.comparisonCliqueSize) := controls
      obtain ⟨model, hc⟩ := cliqueModel_of_imported_controlsMinor v e isTangle controlled
      obtain ⟨J, X, h, L, isolates, Q, mem, isHeart⟩ :=
        hearts a (Nat.succ_pos _) (t a) T large model hc
      let rooted := L.exportRootedLocation v e
      have omegaPlace : GM18.IsOmegaPlace (S.partialPatchwork a) rooted :=
        ⟨fun _ _ => WithBot.coe_ne_bot, L.isRootedLocation v e⟩
      have iso := L.exportIsolates v e (t a) (lam a) (compare a) isolates
      rw [Tangle.export_importTangle v e isTangle] at iso
      exact ⟨rooted, omegaPlace, ⟨Q, mem, isHeart⟩, iso⟩)
  have c := collapse_of_exported_simulation (G := activeGraph (S.proper (i + 1)))
    (H := activeGraph (S.proper (j + 1))) (S.vertexNames (i + 1)) (S.edgeNames (i + 1))
    (S.vertexNames (j + 1)) (S.edgeNames (j + 1)) sim
  obtain ⟨c⟩ := c
  exact S.bad (i + 1) (j + 1) (Nat.add_lt_add_right earlier 1) ⟨collapse_of_activeGraph c⟩

theorem wellBehaved_finset_union {ι : Type*} {Ω A B : Type*} [Preorder Ω]
    (families : ι → Set (GM18.PartialPatchwork Ω A B)) (I : Finset ι)
    (each : ∀ i ∈ I, GM18.WellBehaved (families i)) :
    GM18.WellBehaved {P | ∃ i ∈ I, P ∈ families i} := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro R _ embed hw Q hQ
    obtain ⟨P, ⟨i, hi, _⟩, _⟩ := hQ 0
    exact (Finset.notMem_empty i hi).elim
  | @insert a I ha ih =>
    have eq : {P | ∃ i ∈ insert a I, P ∈ families i} = families a ∪ {P | ∃ i ∈ I, P ∈ families i} := by
      ext P
      simp only [Set.mem_ofPred_eq, Finset.mem_insert, Set.mem_union]
      constructor
      · rintro ⟨i, rfl | hi, p⟩
        · exact Or.inl p
        · exact Or.inr ⟨i, hi, p⟩
      · rintro (p | ⟨i, hi, p⟩)
        · exact ⟨a, Or.inl rfl, p⟩
        · exact ⟨i, Or.inr hi, p⟩
    rw [eq]
    exact (each a (Finset.mem_insert_self _ _)).union (ih (fun i hi => each i (Finset.mem_insert_of_mem hi)))

theorem wellBehaved_iUnion_finite {ι : Type*} [Finite ι] {Ω A B : Type*} [Preorder Ω]
    (families : ι → Set (GM18.PartialPatchwork Ω A B))
    (each : ∀ i, GM18.WellBehaved (families i)) : GM18.WellBehaved (⋃ i, families i) := by
  classical
  let _ := Fintype.ofFinite ι
  have eq : (⋃ i, families i) = {P | ∃ i ∈ (Finset.univ : Finset ι), P ∈ families i} := by ext; simp
  rw [eq]
  exact wellBehaved_finset_union families Finset.univ (fun i _ => each i)

end ImmersionAssembly.RobertsonSeymour.AllMarkedBadSequence
