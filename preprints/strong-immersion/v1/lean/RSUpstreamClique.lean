import MarkedMinorGraphMinorTangle
import GraphMinor.GM17.Defs
import RSTangleClique

namespace ImmersionAssembly.RobertsonSeymour

open GraphMinor
open Sym2

variable {Q A B : Type*} {rank theta n : ℕ} {G : MarkedHypergraph Q rank}
variable (vertices : Fin G.vertices ↪ A) (edges : Fin G.edges ↪ B)

/-- The exported skeleton restricted along the vertex embedding has the same
adjacency relation as the native all-marked skeleton. -/
private theorem native_skeleton_adj {u v : Fin G.vertices}
    (adj : (G.exportHypergraph vertices edges).skeleton.Adj (vertices u) (vertices v)) :
    (markedSkeleton G).Adj u v := by
  obtain ⟨different, e, ⟨a, x, ha, hx, ex⟩, ⟨b, y, hb, hy, ey⟩⟩ := adj
  have nativeEdge : b = a := edges.injective (hb.trans ha.symm)
  have nativeU : x = u := vertices.injective hx
  have nativeV : y = v := vertices.injective hy
  have left : u ∈ G.ends a := nativeU ▸ ex
  have right : v ∈ G.ends a := nativeEdge ▸ nativeV ▸ ey
  exact ⟨⟨fun h => different (congrArg vertices h), a, Finset.mem_univ _, left, right⟩,
    Set.notMem_empty _, Set.notMem_empty _⟩

private theorem connected_exported_branch {S : Set A} {F : Set (Sym2 A)}
    (within : S ⊆ Set.range vertices) (edgeSubset : F ⊆ (G.exportHypergraph vertices edges).skeleton.edgeSet)
    (endsInside : ∀ a b, s(a, b) ∈ F → a ∈ S ∧ b ∈ S)
    {u v : vertices ⁻¹' S} (p : Relation.ReflTransGen (fun a b => s(a, b) ∈ F) (vertices u.val) (vertices v.val)) :
    ((markedSkeleton G).induce (vertices ⁻¹' S)).Reachable u v := by
  suffices ∀ z, Relation.ReflTransGen (fun a b => s(a, b) ∈ F) (vertices u.val) z →
      ∀ (w : vertices ⁻¹' S), vertices w.val = z →
        ((markedSkeleton G).induce (vertices ⁻¹' S)).Reachable u w by
    exact this _ p _ rfl
  intro z reach
  induction reach with
  | refl =>
    intro w same
    obtain rfl : w = u := Subtype.ext (vertices.injective same)
    exact SimpleGraph.Reachable.refl _
  | @tail a b _ step ih =>
    intro w same
    obtain ⟨aHere, bHere⟩ := endsInside a b step
    obtain ⟨x, hx⟩ := within aHere
    let z : vertices ⁻¹' S := ⟨x, by change vertices x ∈ S; rwa [hx]⟩
    have previous := ih z hx
    have extAdj := (G.exportHypergraph vertices edges).skeleton.mem_edgeSet.mp (edgeSubset step)
    have adj : ((markedSkeleton G).induce (vertices ⁻¹' S)).Adj z w := by
      change (markedSkeleton G).Adj x w.val
      apply native_skeleton_adj vertices edges
      rwa [hx, same]
    exact previous.trans adj.reachable

/-- The upstream controlled complete-minor model gives native connected
branches and the same control predicate for the exported tangle. -/
theorem cliqueModel_of_exported_controlsMinor (T : Tangle G theta)
    (controlled : GM17.ControlsMinor (G.exportHypergraph vertices edges)
      (T.exportFamily vertices edges) (GM10.completeGraph n)) :
    ∃ model : CliqueModel (markedSkeleton G) n, T.ControlsClique model := by
  obtain ⟨_, av, ae', ae, branches, separate, edgesExist, _, links, _, noSmall⟩ := controlled
  have branchData (i : Fin n) := branches i (Set.mem_univ i)
  let model : CliqueModel (markedSkeleton G) n := {
    branch := fun i => vertices ⁻¹' av i
    nonempty := fun i => by
      obtain ⟨x, xHere⟩ := (branchData i).1
      obtain ⟨v, eq⟩ := (branchData i).2.1 xHere
      exact ⟨v, by change vertices v ∈ av i; rwa [eq]⟩
    connected := fun i u v => connected_exported_branch vertices edges (branchData i).2.1
      (branchData i).2.2.1 (branchData i).2.2.2.1
      ((branchData i).2.2.2.2 (vertices u.val) u.property (vertices v.val) v.property)
    disjoint := fun i j different =>
      (separate i (Set.mem_univ i) j (Set.mem_univ j) different).preimage vertices
    adjacent := fun i j different => by
      have edge : s(i, j) ∈ (GM10.completeGraph n).edgeSet :=
        fun h => different (Sym2.mk_isDiag_iff.mp h)
      obtain ⟨x, xHere, y, yHere, equal⟩ := links s(i, j) edge i j different
        ⟨edge, Sym2.mem_mk_left _ _⟩ ⟨edge, Sym2.mem_mk_right _ _⟩
      obtain ⟨u, hu⟩ := (branchData i).2.1 xHere
      obtain ⟨v, hv⟩ := (branchData j).2.1 yHere
      have extAdj : (G.exportHypergraph vertices edges).skeleton.Adj (vertices u) (vertices v) := by
        apply (G.exportHypergraph vertices edges).skeleton.mem_edgeSet.mp
        rw [hu, hv, ← equal]
        exact edgesExist _ edge
      exact ⟨u, by change vertices u ∈ av i; rwa [hu], v,
        by change vertices v ∈ av j; rwa [hv], native_skeleton_adj vertices edges extAdj⟩ }
  refine ⟨model, ?_⟩
  intro s small order i covered
  have membership : s.exportSeparation vertices edges ∈ T.exportFamily vertices edges :=
    ⟨s, small, rfl⟩
  have low : Hypergraph.separationOrder (s.exportSeparation vertices edges).1
      (s.exportSeparation vertices edges).2 < (GM10.completeGraph n).vertexSet.ncard := by
    rw [s.export_order vertices edges]
    change s.order < (Set.univ : Set (Fin n)).ncard
    simpa using order
  apply noSmall membership low i (Set.mem_univ i)
  intro x here
  obtain ⟨v, hv⟩ := (branchData i).2.1 here
  have inBranch : v ∈ model.branch i := by
    change vertices v ∈ av i
    rwa [hv]
  exact ⟨v, covered inBranch, hv⟩

/-- Transport the controlled complete minor of an upstream tangle to the
native tangle obtained by importing its separations. -/
theorem cliqueModel_of_imported_controlsMinor {external : Set (Hypergraph A B × Hypergraph A B)}
    (isTangle : GM10.IsTangle (G.exportHypergraph vertices edges) theta external)
    (controlled : GM17.ControlsMinor (G.exportHypergraph vertices edges) external (GM10.completeGraph n)) :
    ∃ model : CliqueModel (markedSkeleton G) n,
      (Tangle.importTangle vertices edges isTangle).ControlsClique model := by
  rw [← Tangle.export_importTangle vertices edges isTangle] at controlled
  exact cliqueModel_of_exported_controlsMinor vertices edges _ controlled

end ImmersionAssembly.RobertsonSeymour
