import MarkedMinorGraphMinorTangle
import RSRestrictedHeart

namespace ImmersionAssembly.RobertsonSeymour

open SimpleGraph GraphMinor GraphMinor.GM04 GraphMinor.GM18

variable {A B W : Type*}

/-- In a free patchwork, every subgraph of the skeleton has the same
connected components on its vertices as some realization. For each host
edge, take the grouping induced by global reachability in the subgraph. -/
theorem exists_realization_of_free_skeleton (P : Patchwork W A B)
    (free : ∀ e ∈ P.G.edgeSet, (P.Δ e).IsFree) (K : SimpleGraph A)
    (supported : K ≤ P.G.toHypergraph.skeleton) :
    ∃ R : (⊤ : SimpleGraph A).Subgraph, P.IsRealization R ∧
      ∀ x ∈ P.G.vertexSet, ∀ y ∈ P.G.vertexSet, ConnectedIn R x y ↔ K.Reachable x y := by
  let groups (e : B) : (⊤ : SimpleGraph A).Subgraph :=
    { verts := P.G.ends e
      Adj := fun x y => x ≠ y ∧ x ∈ P.G.ends e ∧ y ∈ P.G.ends e ∧ K.Reachable x y
      adj_sub := fun h => h.1
      edge_vert := fun h => h.2.1
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩ }
  let R := realizationOf P.G.toHypergraph groups
  have vertices_eq : R.verts = P.G.vertexSet := by
    change (emptySubgraph P.G.vertexSet ⊔ ⨆ e ∈ P.G.edgeSet, groups e).verts = _
    rw [Subgraph.verts_sup, emptySubgraph_verts, Set.union_eq_left]
    simp only [Subgraph.verts_iSup, Set.iUnion_subset_iff]
    intro e he v hv
    exact P.G.vertex_mem_of_inc hv
  have steps_to_R {x y : A} (xy : K.Adj x y) : R.Adj x y := by
    obtain ⟨ne, e, hx, hy⟩ := supported xy
    exact realizationOf_adj.mpr ⟨e, P.G.edge_mem_of_inc hx, ne, hx, hy, xy.reachable⟩
  have steps_to_K {x y : A} (xy : R.Adj x y) : K.Reachable x y := by
    obtain ⟨e, _, _, _, _, reached⟩ := realizationOf_adj.mp xy
    exact reached
  refine ⟨R, ⟨groups, ?_, rfl⟩, fun x hx y hy => ?_⟩
  · intro e he
    apply free e he (groups e)
    · rw [P.Δ_verts e he, isGrouping_iff]
      exact ⟨Set.Subset.rfl, fun a b c ne ab bc =>
        ⟨ne, ab.2.1, bc.2.2.1, ab.2.2.2.trans bc.2.2.2⟩⟩
    · exact (P.Δ_verts e he).symm
  · let rx : R.verts := ⟨x, vertices_eq.symm ▸ hx⟩
    let ry : R.verts := ⟨y, vertices_eq.symm ▸ hy⟩
    constructor
    · rintro ⟨D, ⟨z, rfl⟩, hzx, hzy⟩
      obtain ⟨_, zx⟩ := hzx
      obtain ⟨_, zy⟩ := hzy
      have path : R.coe.Reachable rx ry := zx.symm.trans zy
      rw [R.coe.reachable_iff_reflTransGen] at path
      apply (K.reachable_iff_reflTransGen _ _).mpr
      exact Relation.ReflTransGen.lift' Subtype.val
        (fun _ _ h => (K.reachable_iff_reflTransGen _ _).mp (steps_to_K h)) _ _ path
    · intro reach
      have extend {v : A} (path : Relation.ReflTransGen K.Adj x v) (hv : v ∈ R.verts) :
          Relation.ReflTransGen R.coe.Adj rx ⟨v, hv⟩ := by
        induction path with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ step ih =>
            have adj := steps_to_R step
            exact (ih (R.edge_vert adj)).tail adj
      have works := extend ((K.reachable_iff_reflTransGen _ _).mp reach) ry.property
      exact ⟨component R rx, ⟨rx, rfl⟩, self_mem_componentVerts R rx,
        ⟨ry.property, (R.coe.reachable_iff_reflTransGen rx ry).mpr works⟩⟩

private theorem reachable_map_iff {V V' : Type*} (K : SimpleGraph V) (mapV : V ↪ V')
    (x y : V) :
    (K.map mapV).Reachable (mapV x) (mapV y) ↔ K.Reachable x y := by
  rw [reachable_iff_reflTransGen, reachable_iff_reflTransGen]
  constructor
  · intro path
    have liftBack {z : V'} (path : Relation.ReflTransGen (K.map mapV).Adj (mapV x) z) :
        ∃ v, mapV v = z ∧ Relation.ReflTransGen K.Adj x v := by
      induction path with
      | refl => exact ⟨x, rfl, .refl⟩
      | tail _ step ih =>
          obtain ⟨v, eqV, old⟩ := ih
          obtain ⟨a, b, step', eqA, eqB⟩ := (SimpleGraph.map_adj mapV K _ _).mp step
          exact ⟨b, eqB, old.tail (mapV.injective (eqA.trans eqV.symm) ▸ step')⟩
    obtain ⟨v, eq, old⟩ := liftBack path
    exact mapV.injective eq ▸ old
  · exact Relation.ReflTransGen.lift mapV (fun _ _ h => SimpleGraph.map_adj_apply.mpr h) _ _

namespace Tangle.Location

variable {Q : Type*} {rank : ℕ} {G : MarkedHypergraph Q rank} {theta : ℕ} {T : Tangle G theta}
variable {J : Finset (Fin G.edges)} {X : Finset (Fin G.vertices)} {h : ℕ}
variable (vertices : Fin G.vertices ↪ A) (edges : Fin G.edges ↪ B) (L : T.Location J X h)

/-- In the actual upstream patch attached at a native location, every
grouping that fixes the common interface as isolated vertices is feasible.
This transports the native boundary-path realization to GM XVIII groupings. -/
theorem feasible_grouping_of_boundary_paths (s : L.members) (paths : L.HasBoundaryPaths)
    (P : Patchwork W A B) (aligned : P.G = L.rootedPiece vertices edges s)
    (free : ∀ e ∈ P.G.edgeSet, (P.Δ e).IsFree)
    (group : (⊤ : SimpleGraph A).Subgraph)
    (complete : IsGrouping P.G.rootSet group) (ends : group.verts = P.G.rootSet)
    (isolated : ∀ v ∈ X, ∀ w, ¬ group.Adj (vertices v) w) :
    group ∈ feasibleGroupings P := by
  let boundaryGraph : SimpleGraph ↥s.val.boundary :=
    { Adj := fun u v => group.Adj (vertices u.val) (vertices v.val)
      symm := ⟨fun _ _ step => group.adj_symm step⟩
      loopless := ⟨fun _ step => step.ne rfl⟩ }
  obtain ⟨K, support, _, reach⟩ := L.realize_patch_grouping paths s boundaryGraph
    (fun u hu v => isolated u.val hu (vertices v.val))
  have supported : K.map vertices ≤ P.G.toHypergraph.skeleton := by
    intro x y step
    obtain ⟨u, v, uv, rfl, rfl⟩ := (SimpleGraph.map_adj vertices K _ _).mp step
    obtain ⟨⟨ne, e, eLeft, bothU, bothV⟩, _, _⟩ := support uv
    rw [aligned]
    have eu : (L.rootedPiece vertices edges s).Inc (edges e) (vertices u) :=
      ⟨⟨e, u, rfl, rfl, bothU⟩, ⟨e, eLeft, rfl⟩, ⟨u, s.val.leftClosed e eLeft u bothU, rfl⟩⟩
    have ev : (L.rootedPiece vertices edges s).Inc (edges e) (vertices v) :=
      ⟨⟨e, v, rfl, rfl, bothV⟩, ⟨e, eLeft, rfl⟩, ⟨v, s.val.leftClosed e eLeft v bothV, rfl⟩⟩
    exact ⟨vertices.injective.ne ne, edges e, eu, ev⟩
  obtain ⟨R, realized, connected⟩ := exists_realization_of_free_skeleton P free (K.map vertices) supported
  refine ⟨complete, ends, R, realized, ?_⟩
  intro x hx y hy diff
  have roots : P.G.rootSet = vertices '' (s.val.boundary : Set _) := by
    rw [aligned, L.rootedPiece_rootSet]
  have hxV : x ∈ P.G.vertexSet := P.G.roots_subset _ hx
  have hyV : y ∈ P.G.vertexSet := P.G.roots_subset _ hy
  rw [roots] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  rw [connected _ hxV _ hyV, reachable_map_iff, ← show (⟨u, hu⟩ : ↥s.val.boundary).val = u from rfl,
    ← show (⟨v, hv⟩ : ↥s.val.boundary).val = v from rfl, reach]
  have transitive := (isGrouping_iff.mp complete).2
  constructor
  · intro reached
    have dichotomy {a b : ↥s.val.boundary}
        (walk : Relation.ReflTransGen boundaryGraph.Adj a b) :
        vertices a.val = vertices b.val ∨ group.Adj (vertices a.val) (vertices b.val) := by
      induction walk with
      | refl => exact Or.inl rfl
      | @tail middle final _ step ih =>
          rcases ih with equal | old
          · exact Or.inr (equal.symm ▸ step)
          · by_cases eq : vertices a.val = vertices final.val
            · exact Or.inl eq
            · exact Or.inr (transitive _ _ _ eq old step)
    exact (dichotomy ((boundaryGraph.reachable_iff_reflTransGen _ _).mp reached)).resolve_left diff
  · exact fun step => (show boundaryGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩ from step).reachable

/-- The retained vertices of the actual upstream rooted location are
exactly the images of the native core vertices. -/
theorem exported_core_vertices :
    (rootedLocationCore (G.exportHypergraph vertices edges).toRooted
      (L.exportRootedLocation vertices edges)).vertexSet = vertices '' L.coreVertices := by
  unfold rootedLocationCore
  rw [L.rootedLocationToLocation_eq]
  ext x
  change (x ∈ Set.range vertices ∧ ∀ p ∈ Separation.exportSeparation vertices edges '' L.members,
    x ∈ p.2.vertexSet) ↔ _
  constructor
  · rintro ⟨⟨v, rfl⟩, stays⟩
    refine ⟨v, fun s hs => ?_, rfl⟩
    have present : vertices v ∈ vertices '' (s.rightVertices : Set _) :=
      stays (s.exportSeparation vertices edges) ⟨s, hs, rfl⟩
    obtain ⟨u, hu, eq⟩ := present
    exact vertices.injective eq ▸ hu
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Set.mem_range_self _, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨v, hv s hs, rfl⟩

/-- The retained edges of the actual upstream rooted location are exactly
the images of the native core edges. -/
theorem exported_core_edges :
    (rootedLocationCore (G.exportHypergraph vertices edges).toRooted
      (L.exportRootedLocation vertices edges)).edgeSet = edges '' L.coreEdges := by
  unfold rootedLocationCore
  rw [L.rootedLocationToLocation_eq]
  ext x
  change (x ∈ Set.range edges ∧ ∀ p ∈ Separation.exportSeparation vertices edges '' L.members,
    x ∈ p.2.edgeSet) ↔ _
  constructor
  · rintro ⟨⟨e, rfl⟩, stays⟩
    refine ⟨e, fun s hs => ?_, rfl⟩
    have present : edges e ∈ edges '' (s.rightEdges : Set _) :=
      stays (s.exportSeparation vertices edges) ⟨s, hs, rfl⟩
    obtain ⟨f, hf, eq⟩ := present
    exact Separation.mem_rightEdges.mp (edges.injective eq ▸ hf)
  · rintro ⟨e, he, rfl⟩
    refine ⟨Set.mem_range_self _, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨e, Separation.mem_rightEdges.mpr (he s hs), rfl⟩

theorem rootedPiece_injective : Function.Injective (L.rootedPiece vertices edges) := by
  intro s t same
  apply Subtype.ext
  apply Separation.exportSeparation_injective vertices edges
  apply Prod.ext
  · exact congrArg RootedHypergraph.toHypergraph same
  · rw [← L.complementHypergraph_eq_right vertices edges s,
      ← L.complementHypergraph_eq_right vertices edges t, same]

end Tangle.Location

end ImmersionAssembly.RobertsonSeymour
