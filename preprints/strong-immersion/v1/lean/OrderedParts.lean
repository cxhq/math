import DecoratedGraphs
import GraphParts
import IncidenceOrders

namespace ImmersionAssembly.Multigraph

variable {V E W F I Q : Type*} [DecidableEq I] [Preorder Q]
variable {G : Multigraph V E} {H : Multigraph W F}

/-- Assemble ordered comparisons of edge-disjoint parts with compatible
boundary maps. At each marked vertex the global positions of the parts
and the restriction of the order to each part determine the full order. -/
noncomputable def glueOrderedParts
    (source : I → G.Part) (host : I → H.Part)
    (part : E → I) (hostPart : F → I)
    (edge_cover : ∀ e, e ∈ (source (part e)).edges)
    (vertex_cover : ∀ v, ∃ i, v ∈ (source i).vertices)
    (host_cover : ∀ e, e ∈ (host (hostPart e)).edges)
    (host_identify : ∀ i e, e ∈ (host i).edges → hostPart e = i)
    {a : G.Decoration Q} {b : H.Decoration Q}
    {aPart : ∀ i, (source i).graph.Decoration Q}
    {bPart : ∀ i, (host i).graph.Decoration Q}
    (localComparison : ∀ i, OrderedImmersion (aPart i) (bPart i))
    (φ : V → W)
    (agree : ∀ i (v : (source i).vertices), ((localComparison i).vertex v).val = φ v.val)
    (image_local : ∀ i v, φ v ∈ (host i).vertices → v ∈ (source i).vertices)
    (edge_separate : Pairwise (fun i j => Disjoint (host i).edges (host j).edges))
    (labels : ∀ v, a.label v ≤ b.label (φ v))
    (source_order : ∀ i (v : (source i).vertices),
      ((aPart i).order v).map (List.map Subtype.val) =
        (a.order v.val).map (List.filter (fun e => part e == i)))
    (host_order : ∀ i (v : (source i).vertices),
      ((bPart i).order ((localComparison i).vertex v)).map (List.map Subtype.val) =
        (b.order (φ v.val)).map (List.filter (fun e => hostPart e == i)))
    (positions : ∀ v xs ys, a.order v = some xs → b.order (φ v) = some ys →
      xs.map part = ys.map hostPart) : OrderedImmersion a b := by
  let localMap (i : I) := (localComparison i).toImmersion
  let joined := glueParts source host part edge_cover vertex_cover localMap φ agree image_local edge_separate
  have endpoint (e : E) (x : V) (hx : G.Incident e x) :
      joined.endEdge e x =
        ((localComparison (part e)).endEdge ⟨e, edge_cover e⟩
          ⟨x, (source (part e)).incident_vertex (edge_cover e) hx⟩).val :=
    glueParts_endEdge source host part edge_cover vertex_cover localMap φ agree image_local edge_separate e x hx
  have endpoint_local (i : I) (v : (source i).vertices) (e : (source i).edges)
      (hx : G.Incident e.val v.val) (assigned : part e.val = i) :
      joined.endEdge e.val v.val = ((localComparison i).endEdge e v).val := by
    obtain ⟨e, he⟩ := e
    dsimp only at hx assigned ⊢
    subst i
    exact endpoint e v.val hx
  have owner (e : E) (x : V) (hx : G.Incident e x) : hostPart (joined.endEdge e x) = part e := by
    rw [endpoint e x hx]
    exact host_identify _ _ (((localComparison _).endEdge _ _).property)
  refine ⟨joined, labels, fun v => ?_⟩
  obtain ⟨i, hv⟩ := vertex_cover v
  let vIn : (source i).vertices := ⟨v, hv⟩
  have sourceMark := congrArg Option.isSome (source_order i vIn)
  have hostMark := congrArg Option.isSome (host_order i vIn)
  have marks := congrArg Option.isSome ((localComparison i).orders vIn)
  simp only [Option.isSome_map] at sourceMark hostMark marks
  have sameMark : (a.order v).isSome = (b.order (φ v)).isSome :=
    sourceMark.symm.trans (marks.trans hostMark)
  change (a.order v).map _ = b.order (φ v)
  cases hvOrder : a.order v with
  | none =>
    cases hφOrder : b.order (φ v) with
    | none => rfl
    | some ys => simp [hvOrder, hφOrder] at sameMark
  | some xs =>
    cases hφOrder : b.order (φ v) with
    | none => simp [hvOrder, hφOrder] at sameMark
    | some ys =>
      simp only [Option.map_some, Option.some.injEq]
      let endEdge (e : E) := joined.endEdge e v
      have atV (e : E) (he : e ∈ xs) : G.Incident e v := ((a.valid v xs hvOrder).2 e).mp he
      have atImage (e : F) (he : e ∈ ys) : H.Incident e (φ v) :=
        ((b.valid (φ v) ys hφOrder).2 e).mp he
      have shape : xs.map part = ys.map hostPart := positions _ _ _ hvOrder hφOrder
      have sameShape : (xs.map endEdge).map hostPart = ys.map hostPart := by
        rw [← shape, List.map_map]
        exact List.map_congr_left (fun e he => owner e v (atV e he))
      apply order_eq_of_part_positions hostPart sameShape
      intro i
      have selected :
          (xs.map endEdge).filter (fun e => hostPart e == i) =
            (xs.filter (fun e => part e == i)).map endEdge := by
        rw [List.filter_map]
        apply congrArg (List.map endEdge)
        apply List.filter_congr
        intro e he
        simp only [Function.comp_apply, endEdge, owner e v (atV e he)]
      rw [selected]
      by_cases sourceContains : v ∈ (source i).vertices
      · let localV : (source i).vertices := ⟨v, sourceContains⟩
        have so := source_order i localV
        have ho := host_order i localV
        change ((aPart i).order localV).map _ =
          (a.order v).map (List.filter (fun e => part e == i)) at so
        change ((bPart i).order ((localComparison i).vertex localV)).map _ =
          (b.order (φ v)).map (List.filter (fun e => hostPart e == i)) at ho
        rw [hvOrder] at so
        rw [hφOrder] at ho
        cases lo : (aPart i).order localV with
        | none => simp [lo] at so
        | some localEdges =>
          have projection : localEdges.map Subtype.val = xs.filter (fun e => part e == i) := by
            simpa only [lo, Option.map_some, Option.some.injEq] using so
          have localOrder := (localComparison i).orders localV
          rw [lo] at localOrder
          have after := congrArg (Option.map (List.map Subtype.val)) localOrder
          rw [ho] at after
          simp only [Option.map_some, Option.some.injEq] at after
          rw [← projection, List.map_map, ← after, List.map_map]
          apply List.map_congr_left
          intro e he
          have projected : e.val ∈ xs.filter (fun e => part e == i) := by
            rw [← projection]
            exact List.mem_map_of_mem he
          obtain ⟨mem, eq⟩ := List.mem_filter.mp projected
          exact endpoint_local i localV e (atV e.val mem) (beq_iff_eq.mp eq)
      · have lhs : xs.filter (fun e => part e == i) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro e he equal
          have assigned : part e = i := beq_iff_eq.mp equal
          exact sourceContains (assigned ▸ (source (part e)).incident_vertex (edge_cover e) (atV e he))
        have rhs : ys.filter (fun e => hostPart e == i) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro e he equal
          have assigned : hostPart e = i := beq_iff_eq.mp equal
          exact sourceContains (image_local i v
            (assigned ▸ (host (hostPart e)).incident_vertex (host_cover e) (atImage e he)))
        simp only [lhs, rhs, List.map_nil]

end ImmersionAssembly.Multigraph
