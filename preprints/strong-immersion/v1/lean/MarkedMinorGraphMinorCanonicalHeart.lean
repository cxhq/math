import MarkedMinorGraphMinorHeart
import GraphMinor.GM18.Section6Part2

namespace ImmersionAssembly.RobertsonSeymour.Tangle.Location

open GraphMinor GraphMinor.GM04 GraphMinor.GM18

variable {A B W Q : Type*} {rank : ℕ} {G : MarkedHypergraph Q rank}
variable {theta : ℕ} {T : Tangle G theta} {J : Finset (Fin G.edges)}
variable {X : Finset (Fin G.vertices)} {h : ℕ}
variable (vertices : Fin G.vertices ↪ A) (edges : Fin G.edges ↪ B) (L : T.Location J X h)

/-- Agreement between the finite native heart presentation and an actual
Graph Minors XVIII heart. The latter keeps its exact feasible patches. -/
structure ExportedHeart (P : Patchwork W A B) where
  heartPatchwork : PartialPatchwork W A B
  isHeart : HasPlaceHeart (PartialPatchwork.ofPatchwork P) (L.exportRootedLocation vertices edges) heartPatchwork
  edgeName : L.HeartEdge ↪ B
  vertexSet_eq : heartPatchwork.G.vertexSet = vertices '' L.coreVertices
  edgeSet_eq : heartPatchwork.G.edgeSet = Set.range edgeName
  roots_eq : heartPatchwork.G.roots = P.G.roots
  ordered : P.dom = P.G.edgeSet → heartPatchwork.dom = heartPatchwork.G.edgeSet
  coreName : ∀ e : L.coreEdges, edgeName (.inl e) = edges e.val
  newName : ∀ s : L.members, edgeName (.inr s) ∉ P.G.edgeSet
  coreEnds : ∀ e : L.coreEdges, heartPatchwork.G.ends (edgeName (.inl e)) = P.G.ends (edges e.val)
  newEnds : ∀ s : L.members, heartPatchwork.G.ends (edgeName (.inr s)) = vertices '' (s.val.boundary : Set _)
  coreMarch : ∀ e : L.coreEdges, edges e.val ∈ P.dom → heartPatchwork.μ (edgeName (.inl e)) = P.μ (edges e.val)
  newMarch : ∀ s : L.members, heartPatchwork.μ (edgeName (.inr s)) = (boundaryOrder s.val X).map vertices
  corePatch : ∀ e : L.coreEdges, heartPatchwork.Δ (edgeName (.inl e)) = P.Δ (edges e.val)
  newPatch : ∀ s : L.members, heartPatchwork.Δ (edgeName (.inr s)) =
    feasibleGroupings ((PartialPatchwork.ofPatchwork P).restrict (L.rootedPiece vertices edges s))
  coreLabel : ∀ e : L.coreEdges, heartPatchwork.φ (edgeName (.inl e)) = (P.φ (edges e.val) : WithBot W)
  newLabel : ∀ s : L.members, heartPatchwork.φ (edgeName (.inr s)) = ⊥

/-- With infinitely many available names, a native location admits an
actual upstream heart preserving its finite vertex and edge identities. -/
theorem exists_exportedHeart [Infinite B] (P : Patchwork W A B)
    (aligned : P.G = (G.exportHypergraph vertices edges).toRooted) :
    Nonempty (L.ExportedHeart vertices edges P) := by
  let loc := L.exportRootedLocation vertices edges
  have rootLoc : IsRootedLocation P.G loc := by
    rw [aligned]
    exact L.isRootedLocation vertices edges
  obtain ⟨newEdge, P', heart, fresh⟩ := exists_fresh_isPlaceHeart (PartialPatchwork.ofPatchwork P) rootLoc
  have isMember (s : L.members) : L.rootedPiece vertices edges s ∈ loc :=
    Set.mem_range_self _
  let names : L.HeartEdge → B :=
    Sum.elim (fun e => edges e.val) (fun s => newEdge (L.rootedPiece vertices edges s))
  have injective : Function.Injective names := by
    rintro (e | s) (f | t) same
    · exact congrArg Sum.inl (Subtype.ext (edges.injective same))
    · have he : edges e.val ∈ P.G.edgeSet := by rw [aligned]; exact Set.mem_range_self _
      change edges e.val = newEdge (L.rootedPiece vertices edges t) at same
      apply fresh (isMember t) |>.elim
      change newEdge (L.rootedPiece vertices edges t) ∈ P.G.edgeSet
      rwa [← same]
    · have hf : edges f.val ∈ P.G.edgeSet := by rw [aligned]; exact Set.mem_range_self _
      change newEdge (L.rootedPiece vertices edges s) = edges f.val at same
      apply fresh (isMember s) |>.elim
      change newEdge (L.rootedPiece vertices edges s) ∈ P.G.edgeSet
      rwa [same]
    · exact congrArg Sum.inr (L.rootedPiece_injective vertices edges
        (heart.injOn_newEdge (isMember s) (isMember t) same))
  have coreA : (rootedLocationCore P.G loc).vertexSet = vertices '' L.coreVertices := by
    rw [aligned]
    exact L.exported_core_vertices vertices edges
  have coreB : (rootedLocationCore P.G loc).edgeSet = edges '' L.coreEdges := by
    rw [aligned]
    exact L.exported_core_edges vertices edges
  have oldMem (e : L.coreEdges) : edges e.val ∈ (rootedLocationCore P.G loc).edgeSet := by
    rw [coreB]
    exact ⟨e.val, e.property, rfl⟩
  refine ⟨{
    heartPatchwork := P'
    isHeart := ⟨newEdge, heart⟩
    edgeName := ⟨names, injective⟩
    vertexSet_eq := heart.vertexSet_eq.trans coreA
    edgeSet_eq := ?_
    roots_eq := heart.roots_eq
    ordered := ?_
    coreName := fun _ => rfl
    newName := fun s => fresh (isMember s)
    coreEnds := fun e => heart.ends_core (oldMem e)
    newEnds := fun s => (heart.ends_newEdge (isMember s)).trans (L.rootedPiece_rootSet vertices edges s)
    coreMarch := fun e he => heart.μ_core ⟨oldMem e, he⟩
    newMarch := fun s => heart.μ_newEdge (isMember s)
    corePatch := fun e => heart.Δ_core (oldMem e)
    newPatch := fun s => heart.Δ_newEdge (isMember s)
    coreLabel := fun e => heart.φ_core (oldMem e)
    newLabel := fun s => heart.φ_newEdge (isMember s) }⟩
  · change P'.G.edgeSet = Set.range names
    rw [heart.edgeSet_eq]
    change (rootedLocationCore P.G loc).edgeSet ∪ newEdge '' loc = _
    rw [coreB]
    ext e
    constructor
    · rintro (⟨old, core, eq⟩ | ⟨_, ⟨s, rfl⟩, eq⟩)
      · exact ⟨.inl ⟨old, core⟩, eq⟩
      · exact ⟨.inr s, eq⟩
    · rintro ⟨(old | s), rfl⟩
      · exact Or.inl ⟨old.val, old.property, rfl⟩
      · exact Or.inr ⟨L.rootedPiece vertices edges s, isMember s, rfl⟩
  · intro full
    rw [heart.dom_eq, heart.edgeSet_eq]
    change ((rootedLocationCore P.G loc).edgeSet ∩ P.dom) ∪ newEdge '' loc =
      (rootedLocationCore P.G loc).edgeSet ∪ newEdge '' loc
    rw [full, Set.inter_eq_left.mpr]
    exact fun _ h => h.1

end ImmersionAssembly.RobertsonSeymour.Tangle.Location
