import MarkedMinorSimulation
import GraphMinor.GM04.Patchwork.Defs

namespace ImmersionAssembly.MarkedHypergraph

open GraphMinor GraphMinor.GM04

variable {Q A B : Type*} {rank : ℕ}

def exportHypergraph (G : MarkedHypergraph Q rank) (vertices : Fin G.vertices ↪ A)
    (edges : Fin G.edges ↪ B) : Hypergraph A B where
  vertexSet := Set.range vertices
  edgeSet := Set.range edges
  Inc e x := ∃ a v, edges a = e ∧ vertices v = x ∧ v ∈ G.ends a
  vertex_mem_of_inc := by rintro _ _ ⟨_, v, _, hv, _⟩; exact ⟨v, hv⟩
  edge_mem_of_inc := by rintro _ _ ⟨a, _, ha, _, _⟩; exact ⟨a, ha⟩
  vertexSet_finite := Set.finite_range _
  edgeSet_finite := Set.finite_range _

/-- Export an ordered hypergraph as a free, rootless, all-marked patchwork,
using embeddings to choose common upstream vertex and edge carriers. -/
noncomputable def exportPatchwork [Inhabited Q] (G : MarkedHypergraph Q rank)
    (vertices : Fin G.vertices ↪ A) (edges : Fin G.edges ↪ B) : Patchwork Q A B := by
  classical
  let graph := G.exportHypergraph vertices edges
  refine {
    G := graph.toRooted
    dom := Set.range edges
    μ := fun e => if h : e ∈ Set.range edges then (G.ends h.choose).map vertices else []
    Δ := fun e => freePatch (graph.ends e)
    φ := fun e => if h : e ∈ Set.range edges then G.label h.choose else default
    dom_subset := Set.Subset.rfl
    μ_nodup := ?_
    μ_set := ?_
    Δ_verts := fun _ _ => rfl
    Δ_free := fun e _ _ => freePatch_isFree (graph.ends e) }
  · intro e he
    rw [dite_eq_left he]
    exact (G.distinct _).map vertices.injective
  · intro e he
    rw [dite_eq_left he]
    ext x
    exact ⟨fun h => by
      obtain ⟨v, hv, eq⟩ := List.mem_map.mp h
      exact ⟨he.choose, v, he.choose_spec, eq, hv⟩,
      fun ⟨a, v, ha, hv, h⟩ =>
        List.mem_map.mpr ⟨v, (edges.injective (ha.trans he.choose_spec.symm)) ▸ h, hv⟩⟩

/-- The march of an exported hyperedge is its original port list with
the vertices renamed by the ambient embedding. -/
theorem exported_march [Inhabited Q] (G : MarkedHypergraph Q rank)
    (vertices : Fin G.vertices ↪ A) (edges : Fin G.edges ↪ B) (e : Fin G.edges) :
    (G.exportPatchwork vertices edges).μ (edges e) = (G.ends e).map vertices := by
  classical
  let he : edges e ∈ Set.range edges := Set.mem_range_self _
  change (if h : edges e ∈ Set.range edges then (G.ends h.choose).map vertices else []) = _
  rw [dite_eq_left he, edges.injective he.choose_spec]

/-- Exporting a hyperedge preserves its label at the new edge identity. -/
theorem exported_label [Inhabited Q] (G : MarkedHypergraph Q rank)
    (vertices : Fin G.vertices ↪ A) (edges : Fin G.edges ↪ B) (e : Fin G.edges) :
    (G.exportPatchwork vertices edges).φ (edges e) = G.label e := by
  classical
  let he : edges e ∈ Set.range edges := Set.mem_range_self _
  change (if h : edges e ∈ Set.range edges then G.label h.choose else default) = _
  rw [dite_eq_left he, edges.injective he.choose_spec]

theorem exportPatchwork_free [Inhabited Q] (G : MarkedHypergraph Q rank)
    (vertices : Fin G.vertices ↪ A) (edges : Fin G.edges ↪ B) (e : B) :
    ((G.exportPatchwork vertices edges).Δ e).IsFree :=
  freePatch_isFree _

theorem exportPatchwork_rootless [Inhabited Q] (G : MarkedHypergraph Q rank)
    (vertices : Fin G.vertices ↪ A) (edges : Fin G.edges ↪ B) :
    (G.exportPatchwork vertices edges).G.roots = [] := rfl

theorem exportPatchwork_all_marked [Inhabited Q] (G : MarkedHypergraph Q rank)
    (vertices : Fin G.vertices ↪ A) (edges : Fin G.edges ↪ B) :
    (G.exportPatchwork vertices edges).dom = (G.exportPatchwork vertices edges).G.edgeSet := rfl

theorem exportPatchwork_rank [Inhabited Q] (G : MarkedHypergraph Q rank)
    (vertices : Fin G.vertices ↪ A) (edges : Fin G.edges ↪ B)
    (e : B) (he : e ∈ (G.exportPatchwork vertices edges).dom) :
    ((G.exportPatchwork vertices edges).μ e).length ≤ rank := by
  obtain ⟨index, rfl⟩ : e ∈ Set.range edges := he
  rw [exported_march, List.length_map]
  exact G.bounded _

variable {C D : Type*} [Inhabited Q] [Preorder Q] {G H : MarkedHypergraph Q rank}
variable (verticesG : Fin G.vertices ↪ A) (edgesG : Fin G.edges ↪ B)
variable (verticesH : Fin H.vertices ↪ C) (edgesH : Fin H.edges ↪ D)

/-- Transport a simulation using the actual upstream source definitions. -/
theorem collapse_of_exported_simulation
    (compares : Simulated (G.exportPatchwork verticesG edgesG) (H.exportPatchwork verticesH edgesH)) :
    Nonempty (Collapse G H) := by
  classical
  let P := G.exportPatchwork verticesG edgesG
  let P' := H.exportPatchwork verticesH edgesH
  obtain ⟨imageVertex, imageEdge, expansion, R, realized, components⟩ := compares
  have forward (e : Fin G.edges) : imageEdge (edgesG e) ∈ Set.range edgesH :=
    expansion.edge_mem _ (Set.mem_range_self _)
  let edge (e : Fin G.edges) : Fin H.edges := (forward e).choose
  have edgeEq (e : Fin G.edges) : edgesH (edge e) = imageEdge (edgesG e) :=
    (forward e).choose_spec
  let cluster (v : Fin G.vertices) : Set (Fin H.vertices) :=
    {x | verticesH x ∈ imageVertex (verticesG v)}
  refine ⟨{
    edge := ⟨edge, ?_⟩
    cluster := cluster
    nonempty := ?_
    disjoint := ?_
    connected := ?_
    labels := ?_
    positions := ?_ }⟩
  · intro e f same
    apply edgesG.injective
    exact expansion.edge_injOn (Set.mem_range_self _) (Set.mem_range_self _)
      ((edgeEq e).symm.trans ((congrArg edgesH same).trans (edgeEq f)))
  · intro v
    obtain ⟨w, hw⟩ := expansion.vertex_nonempty _ (Set.mem_range_self _ : verticesG v ∈ _)
    obtain ⟨x, eq⟩ : w ∈ Set.range verticesH :=
      expansion.vertex_subset _ (Set.mem_range_self _ : verticesG v ∈ _) hw
    refine ⟨x, ?_⟩
    change verticesH x ∈ imageVertex (verticesG v)
    rwa [eq]
  · intro v w different
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (expansion.vertex_disjoint _ (Set.mem_range_self _)
      _ (Set.mem_range_self _) (verticesG.injective.ne different)) hx hy
  · intro v x y
    obtain ⟨comp, ⟨start, rfl⟩, compEq⟩ := components (verticesG v) (Set.mem_range_self _)
    change componentVerts R start = imageVertex (verticesG v) at compEq
    have xComp : verticesH x.val ∈ componentVerts R start := by rw [compEq]; exact x.property
    have yComp : verticesH y.val ∈ componentVerts R start := by rw [compEq]; exact y.property
    obtain ⟨hx, fromStartX⟩ := xComp
    obtain ⟨hy, fromStartY⟩ := yComp
    let nodeX : R.verts := ⟨verticesH x.val, hx⟩
    let nodeY : R.verts := ⟨verticesH y.val, hy⟩
    have path : R.coe.Reachable nodeX nodeY := fromStartX.symm.trans fromStartY
    have liftNode (z : R.verts) (pathTo : R.coe.Reachable start z) :
        ∃ w : cluster v, verticesH w.val = z.val := by
      have inImage : z.val ∈ imageVertex (verticesG v) :=
        compEq ▸ (show z.val ∈ componentVerts R start from ⟨z.property, pathTo⟩)
      obtain ⟨w, eq⟩ : z.val ∈ Set.range verticesH :=
        expansion.vertex_subset _ (Set.mem_range_self _ : verticesG v ∈ _) inImage
      exact ⟨⟨w, show verticesH w ∈ imageVertex (verticesG v) from eq.symm ▸ inImage⟩, eq⟩
    have liftStep {p q : R.verts} (adj : R.coe.Adj p q)
        {a b : cluster v} (eqP : verticesH a.val = p.val) (eqQ : verticesH b.val = q.val) :
        H.Adjacent a.val b.val := by
      obtain ⟨δ, choices, rEq⟩ := realized
      have step : R.Adj (verticesH a.val) (verticesH b.val) :=
        eqP.symm ▸ eqQ.symm ▸ (show R.Adj p.val q.val from adj)
      rw [rEq, realizationOf_adj] at step
      obtain ⟨e, he, step'⟩ := step
      have verticesEq : (δ e).verts = P'.G.ends e :=
        ((choices e he).2.trans (P'.Δ_verts e he.1))
      have incA : verticesH a.val ∈ P'.G.ends e := verticesEq ▸ (δ e).edge_vert step'
      have incB : verticesH b.val ∈ P'.G.ends e := verticesEq ▸ (δ e).edge_vert step'.symm
      change P'.G.Inc e (verticesH a.val) at incA
      change P'.G.Inc e (verticesH b.val) at incB
      obtain ⟨e₁, a', he₁, ha', incA⟩ := incA
      obtain ⟨e₂, b', he₂, hb', incB⟩ := incB
      have sameEdge := edgesH.injective (he₁.trans he₂.symm)
      exact ⟨e₁, verticesH.injective ha' ▸ incA,
        sameEdge.symm ▸ (verticesH.injective hb' ▸ incB)⟩
    have liftWalk {z : R.verts} (path : Relation.ReflTransGen R.coe.Adj nodeX z)
        (b : cluster v) (eq : verticesH b.val = z.val) :
        Relation.ReflTransGen (fun a b : cluster v => H.Adjacent a.val b.val) x b := by
      induction path generalizing b with
      | refl =>
          have same : b = x := Subtype.ext (verticesH.injective eq)
          rw [same]
      | @tail p q initial adjacent ih =>
          have pathTo := fromStartX.trans ((R.coe.reachable_iff_reflTransGen _ _).mpr initial)
          obtain ⟨a, ha⟩ := liftNode p pathTo
          exact (ih a ha).tail (liftStep adjacent ha eq)
    exact liftWalk ((R.coe.reachable_iff_reflTransGen _ _).mp path) y rfl
  · intro e
    have compare := expansion.φ_le (edgesG e) (Set.mem_range_self _)
    change P.φ (edgesG e) ≤ P'.φ (imageEdge (edgesG e)) at compare
    rwa [← edgeEq, exported_label, exported_label] at compare
  · intro e
    have len := expansion.μ_length (edgesG e) (Set.mem_range_self _)
    change (P.μ (edgesG e)).length = (P'.μ (imageEdge (edgesG e))).length at len
    rw [← edgeEq, exported_march, exported_march, List.length_map, List.length_map] at len
    apply List.forall₂_of_length_eq_of_get len
    intro i hi hj
    have hs : P.μ (edgesG e) = (G.ends e).map verticesG := exported_march _ _ _ _
    have ht : P'.μ (imageEdge (edgesG e)) = (H.ends (edge e)).map verticesH := by
      rw [← edgeEq, exported_march]
    have left : i < (P.μ (edgesG e)).length := by simpa [hs] using hi
    have right : i < (P'.μ (imageEdge (edgesG e))).length := by simpa [ht] using hj
    have port := expansion.μ_mem (edgesG e) (Set.mem_range_self _) i left right
    change (P'.μ (imageEdge (edgesG e)))[i] ∈ imageVertex (P.μ (edgesG e))[i] at port
    simp only [hs, ht, List.getElem_map] at port
    exact port

end ImmersionAssembly.MarkedHypergraph
