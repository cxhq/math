import MarkedMinorGraphMinor

namespace ImmersionAssembly.MarkedHypergraph

open GraphMinor GraphMinor.GM04

variable {R A B : Type*} {rank : ℕ} {G H : MarkedHypergraph R rank}

/-- A rootless upstream patchwork and an enumeration of its full ordered
geometry. Its patch function is free to encode restrictions. -/
structure PatchworkPresentation (G : MarkedHypergraph R rank) (P : Patchwork R A B)
    (vertices : Fin G.vertices ↪ A) (edges : Fin G.edges ↪ B) : Prop where
  geometry : P.G = (G.exportHypergraph vertices edges).toRooted
  ordered : P.dom = Set.range edges
  march : ∀ e, P.μ (edges e) = (G.ends e).map vertices
  labels : ∀ e, P.φ (edges e) = G.label e

def exportGrouping (H : MarkedHypergraph R rank)
    (vertices : Fin H.vertices ↪ A) (e : Fin H.edges) (group : H.Grouping e) :
    (⊤ : SimpleGraph A).Subgraph where
  verts := vertices '' {x | x ∈ H.ends e}
  Adj x y := x ≠ y ∧ ∃ a b : {x : Fin H.vertices // x ∈ H.ends e},
    vertices a.val = x ∧ vertices b.val = y ∧ group.r a b
  adj_sub h := h.1
  edge_vert := by rintro x y ⟨_, a, _, he, _, _⟩; exact ⟨a.val, a.property, he⟩
  symm := ⟨by
    rintro x y ⟨ne, a, b, ha, hb, h⟩
    exact ⟨ne.symm, b, a, hb, ha, group.symm h⟩⟩

theorem exportGrouping_adj (vertices : Fin H.vertices ↪ A) {e : Fin H.edges}
    (group : H.Grouping e) (x y : Fin H.vertices) :
    (H.exportGrouping vertices e group).Adj (vertices x) (vertices y) ↔
      x ≠ y ∧ ∃ (hx : x ∈ H.ends e) (hy : y ∈ H.ends e), group.r ⟨x, hx⟩ ⟨y, hy⟩ := by
  constructor
  · rintro ⟨ne, a, b, ha, hb, h⟩
    have ax : a.val = x := vertices.injective ha
    have by' : b.val = y := vertices.injective hb
    exact ⟨fun eq => ne (congrArg vertices eq), ax ▸ a.property, by' ▸ b.property, ax ▸ by' ▸ h⟩
  · rintro ⟨ne, hx, hy, h⟩
    exact ⟨vertices.injective.ne ne, ⟨x, hx⟩, ⟨y, hy⟩, rfl, rfl, h⟩

private theorem presentation_vertices {P : Patchwork R A B} {vg : Fin G.vertices ↪ A} {eg : Fin G.edges ↪ B}
    (p : PatchworkPresentation G P vg eg) : P.G.vertexSet = Set.range vg := by
  rw [p.geometry]
  rfl

private theorem presentation_edges {P : Patchwork R A B} {vg : Fin G.vertices ↪ A} {eg : Fin G.edges ↪ B}
    (p : PatchworkPresentation G P vg eg) : P.G.edgeSet = Set.range eg := by
  rw [p.geometry]
  rfl

/-- Transfer a native component realization to an actual upstream
simulation when its chosen unused groupings are feasible and selected
edges preserve their patches under the march correspondence. -/
theorem FreeSimulation.toUpstream [Preorder R] {P P' : Patchwork R A B}
    {vg : Fin G.vertices ↪ A} {eg : Fin G.edges ↪ B} {vh : Fin H.vertices ↪ A} {eh : Fin H.edges ↪ B}
    (presG : PatchworkPresentation G P vg eg) (presH : PatchworkPresentation H P' vh eh)
    (sim : FreeSimulation G H)
    (patches : ∀ e : Fin G.edges,
      Set.MapsTo (marchMapSubgraph (P.μ (eg e)) (P'.μ (eh (sim.edge e))))
        (P.Δ (eg e)).groupings (P'.Δ (eh (sim.edge e))).groupings)
    (feasible : ∀ e : Fin H.edges, e ∉ Set.range sim.edge →
      H.exportGrouping vh e (sim.grouping e) ∈ P'.Δ (eh e)) : Simulated P P' := by
  classical
  let ηv (x : A) : Set A := if h : x ∈ Set.range vg then vh '' sim.cluster h.choose else ∅
  let ηe (e : B) : B := if h : e ∈ Set.range eg then eh (sim.edge h.choose) else e
  have ηv_eq (x : Fin G.vertices) : ηv (vg x) = vh '' sim.cluster x := by
    have h : vg x ∈ Set.range vg := Set.mem_range_self x
    exact (dite_eq_left h).trans (congrArg (fun u => vh '' sim.cluster u) (vg.injective h.choose_spec))
  have ηe_eq (e : Fin G.edges) : ηe (eg e) = eh (sim.edge e) := by
    have h : eg e ∈ Set.range eg := Set.mem_range_self e
    exact (dite_eq_left h).trans (congrArg (eh ∘ sim.edge) (eg.injective h.choose_spec))
  have gv := presentation_vertices presG
  have hv := presentation_vertices presH
  have ge := presentation_edges presG
  have he := presentation_edges presH
  refine ⟨ηv, ηe, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [gv]
      rintro _ ⟨x, rfl⟩
      rw [ηv_eq]
      exact (sim.nonempty x).image _
    · rw [gv, hv]
      rintro _ ⟨x, rfl⟩
      rw [ηv_eq]
      exact Set.image_subset_range _ _
    · rw [ge, he]
      rintro _ ⟨e, rfl⟩
      rw [ηe_eq]
      exact Set.mem_range_self _
    · rw [gv]
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ne
      rw [ηv_eq, ηv_eq]
      apply Set.disjoint_left.mpr
      rintro a ⟨b, hb, rfl⟩ ⟨c, hc, eq⟩
      exact Set.disjoint_left.mp (sim.disjoint (fun h => ne (congrArg vg h))) hb (vh.injective eq ▸ hc)
    · rw [ge]
      rintro _ ⟨e, rfl⟩ _ ⟨f, rfl⟩ eq
      rw [ηe_eq, ηe_eq] at eq
      exact congrArg eg (sim.edge.injective (eh.injective eq))
    · rw [ge, presG.ordered, presH.ordered]
      rintro _ ⟨e, rfl⟩
      rw [ηe_eq]
      exact ⟨fun _ => Set.mem_range_self _, fun _ => Set.mem_range_self _⟩
    · rw [ge, presG.ordered]
      exact fun _ present absent => (absent present).elim
    · rw [presG.ordered]
      rintro _ ⟨e, rfl⟩
      rw [ηe_eq, presG.march, presH.march, List.length_map, List.length_map]
      exact sim.arity e
    · rw [presG.ordered]
      rintro _ ⟨e, rfl⟩ i hi hj
      have a : (P.μ (eg e))[i] = vg ((G.ends e)[i]'(by simpa [presG.march] using hi)) := by
        simp only [presG.march, List.getElem_map]
      have b : (P'.μ (ηe (eg e)))[i] = vh ((H.ends (sim.edge e))[i]'(by simpa [ηe_eq, presH.march] using hj)) := by
        simp only [ηe_eq, presH.march, List.getElem_map]
      rw [a, b, ηv_eq]
      exact ⟨_, sim.march e i _ _, rfl⟩
    · rw [presG.geometry, presH.geometry]
      rfl
    · rw [presG.geometry]
      intro i hi
      simp [Hypergraph.toRooted] at hi
    · rw [presG.ordered]
      rintro _ ⟨e, rfl⟩
      rw [ηe_eq]
      exact patches e
    · rw [ge]
      rintro _ ⟨e, rfl⟩
      rw [ηe_eq, presG.labels, presH.labels]
      exact sim.labels e
  have used : ηe '' P.G.edgeSet = Set.range (eh ∘ sim.edge) := by
    rw [ge]
    ext e
    constructor
    · rintro ⟨_, ⟨f, rfl⟩, same⟩
      exact ⟨f, (ηe_eq f).symm.trans same⟩
    · rintro ⟨f, rfl⟩
      exact ⟨eg f, Set.mem_range_self f, ηe_eq f⟩
  let F := (P'.deleteEdges (ηe '' P.G.edgeSet)).G.toHypergraph
  have Fv : F.vertexSet = Set.range vh := hv
  have Fe : F.edgeSet = Set.range eh \ Set.range (eh ∘ sim.edge) := by
    change P'.G.edgeSet \ (ηe '' P.G.edgeSet) = _
    rw [he, used]
  let δ (e : B) : (⊤ : SimpleGraph A).Subgraph :=
    if h : e ∈ Set.range eh then H.exportGrouping vh h.choose (sim.grouping h.choose) else ⊥
  have δ_eq (e : Fin H.edges) : δ (eh e) = H.exportGrouping vh e (sim.grouping e) := by
    have h : eh e ∈ Set.range eh := Set.mem_range_self e
    exact (dite_eq_left h).trans (congrArg (fun f => H.exportGrouping vh f (sim.grouping f))
      (eh.injective h.choose_spec))
  have real : ∀ e ∈ F.edgeSet, δ e ∈ P'.Δ e := by
    rw [Fe]
    rintro _ ⟨⟨e, rfl⟩, unused⟩
    rw [δ_eq]
    exact feasible e (fun ⟨f, eq⟩ => unused ⟨f, congrArg eh eq⟩)
  let K := realizationOf F δ
  refine ⟨K, ⟨δ, real, rfl⟩, ?_⟩
  have Kverts : K.verts = Set.range vh := by
    apply Set.Subset.antisymm
    · change (emptySubgraph F.vertexSet ⊔ ⨆ e ∈ F.edgeSet, δ e).verts ⊆ _
      rw [SimpleGraph.Subgraph.verts_sup]
      apply Set.union_subset (by rw [emptySubgraph_verts, Fv])
      simp only [SimpleGraph.Subgraph.verts_iSup, Set.iUnion_subset_iff]
      intro e ef
      obtain ⟨⟨f, rfl⟩, _⟩ := Fe ▸ ef
      rw [δ_eq]
      exact Set.image_subset_range _ _
    · intro x hx
      have present : x ∈ (emptySubgraph F.vertexSet).verts := by simpa [Fv] using hx
      exact (le_sup_left : emptySubgraph F.vertexSet ≤ K).1 present
  let iso : Fin H.vertices ≃ K.verts := Equiv.ofBijective
    (fun x => ⟨vh x, Kverts.symm ▸ Set.mem_range_self x⟩)
    ⟨fun _ _ h => vh.injective (congrArg Subtype.val h), by
      intro x
      have present : x.val ∈ Set.range vh := by rw [← Kverts]; exact x.property
      obtain ⟨a, ha⟩ := present
      exact ⟨a, Subtype.ext ha⟩⟩
  have step (x y : Fin H.vertices) : K.coe.Adj (iso x) (iso y) ↔
      H.realizationAdj (Set.range sim.edge) sim.grouping x y := by
    change K.Adj (vh x) (vh y) ↔ _
    rw [realizationOf_adj, Fe]
    constructor
    · rintro ⟨_, ⟨⟨e, rfl⟩, unused⟩, adj⟩
      rw [δ_eq, exportGrouping_adj] at adj
      exact ⟨adj.1, e, (fun ⟨f, eq⟩ => unused ⟨f, congrArg eh eq⟩), adj.2⟩
    · rintro ⟨ne, e, unused, adj⟩
      refine ⟨eh e, ⟨Set.mem_range_self e, ?_⟩, ?_⟩
      · rintro ⟨f, eq⟩
        exact unused ⟨f, eh.injective eq⟩
      · rw [δ_eq, exportGrouping_adj]
        exact ⟨ne, adj⟩
  rw [gv]
  rintro _ ⟨u, rfl⟩
  obtain ⟨x, hx⟩ := sim.nonempty u
  refine ⟨GM04.component K (iso x), ⟨iso x, rfl⟩, ?_⟩
  rw [ηv_eq, component_verts]
  ext a
  constructor
  · rintro ⟨ha, reach⟩
    obtain ⟨y, hy⟩ := iso.surjective (⟨a, ha⟩ : K.verts)
    rw [← hy] at reach
    refine ⟨y, (sim.component u x hx y).mpr ?_, congrArg Subtype.val hy⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at reach
    have path := Relation.ReflTransGen.lift' iso.symm (fun b c adj => by
      apply Relation.ReflTransGen.single ((step (iso.symm b) (iso.symm c)).mp ?_)
      simpa only [Equiv.apply_symm_apply] using adj) _ _ reach
    simpa only [Function.onFun, Equiv.symm_apply_apply] using path
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(iso y).property, (K.coe.reachable_iff_reflTransGen _ _).mpr ?_⟩
    exact Relation.ReflTransGen.lift' iso (fun b c adj => Relation.ReflTransGen.single ((step b c).mpr adj)) _ _
      ((sim.component u x hx y).mp hy)

end ImmersionAssembly.MarkedHypergraph
