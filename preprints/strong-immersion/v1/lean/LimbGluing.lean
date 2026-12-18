import LimbConsolidation

namespace ImmersionAssembly.Multigraph

variable {V E W F I J Q R : Type*} [Fintype E] [Fintype F] [Preorder Q] [Preorder R]
    {G : Multigraph V E} {H : Multigraph W F} {k : ℕ}

theorem BoundaryOrder.reindex_comparison {S T : Set V} {S' T' : Set W}
    (eq : S = T) (eq' : S' = T') (order : G.BoundaryOrder S k) (order' : H.BoundaryOrder S' k)
    (d : G.Decoration Q) (d' : H.Decoration Q) (q q' : Q)
    (cmp : ∃ f : OrderedImmersion (order.decoration d q) (order'.decoration d' q'),
      f.vertex none = none) :
    ∃ f : OrderedImmersion ((order.reindex eq).decoration d q)
        ((order'.reindex eq').decoration d' q'), f.vertex none = none := by
  subst T T'
  exact cmp

namespace CutFamily

private noncomputable def matchedFiber
    (A : G.CutFamily I k) (B : H.CutFamily J k)
    (d : G.Decoration Q) (d' : H.Decoration Q)
    (label : A.Vertex → R) (label' : B.Vertex → R)
    (cmp : OrderedImmersion (A.decoration d label) (B.decoration d' label'))
    (i : I) (b : B.Vertex) (hb : b = cmp.vertex (.inr i)) (q : Q)
    (target : (H.planted {w | B.project w = b}).Decoration Q)
    (child : OrderedImmersion ((A.fiberOrder i).decoration d q) target)
    (root : child.vertex none = none)
    (physical : ((B.decoration d' label').order b).map (List.map Subtype.val) =
      (target.order none).map (List.map Subtype.val))
    (targetLabel : ∀ y, target.label (some y) = d'.label y.val)
    (targetOrder : ∀ y, (target.order (some y)).map (List.map Subtype.val) = d'.order y.val) :
    {f : RootedPlantedComparison cmp.toImmersion d d' (.inr i) //
      ∀ x y, child.vertex (some x) = some y →
        ∃ z, f.comparison.vertex (some x) = some z ∧ z.val = y.val} := by
  subst b
  exact ⟨RootedPlantedComparison.ofTransportedOrders cmp child root rfl rfl (A.fiber_order i)
    physical (fun _ => rfl) targetLabel (fun x => (A.fiberOrder i).decoration_order d q x)
    targetOrder, fun _ y hy => ⟨y, hy, rfl⟩⟩

omit [Fintype E] [Fintype F] [Preorder R] in
private theorem glued_vertex
    {A B : Type*} {π : V → A} {ρ : W → B}
    {d : G.Decoration Q} {d' : H.Decoration Q}
    {τ : (G.torso π).Immersion (H.torso ρ)}
    (fibers : ∀ a, RootedPlantedComparison τ d d' a)
    (ground : ∀ b, b ∉ Set.range τ.vertex → H.TorsoGrounding ρ b)
    (hG : G.Loopless) (a : A) (x : {v | π v = a}) (y : {w | ρ w = τ.vertex a})
    (hy : (fibers a).comparison.vertex (some x) = some y) :
    (RootedPlantedComparison.ordered fibers ground hG).vertex x.val = y.val := by
  obtain ⟨x, hx⟩ := x
  subst a
  exact RootedPlantedComparison.ordered_vertex fibers ground hG y hy

/-- Lemma 4.1. The torso may use a different label order, provided its
comparison raises the original labels at retained vertices. The grounding
hypothesis is restricted to target ports outside the match. -/
theorem glue (A : G.CutFamily I k) (B : H.CutFamily J k)
    (hG : G.Loopless) (hH : H.Loopless)
    (d : G.Decoration Q) (d' : H.Decoration Q)
    (label : A.Vertex → R) (label' : B.Vertex → R)
    (cmp : OrderedImmersion (A.decoration d label) (B.decoration d' label'))
    (place : I → J) (retain : A.Outside → B.Outside)
    (ports : ∀ i, cmp.vertex (.inr i) = .inr (place i))
    (outside : ∀ x, cmp.vertex (.inl x) = .inl (retain x))
    (labels : ∀ x, d.label x.val ≤ d'.label (retain x).val)
    (rootLabel : I → Q) (rootLabel' : J → Q)
    (child : ∀ i, OrderedImmersion ((A.fiberOrder i).decoration d (rootLabel i))
      ((B.fiberOrder (place i)).decoration d' (rootLabel' (place i))))
    (root : ∀ i, (child i).vertex none = none)
    (ground : ∀ j, (∀ i, place i ≠ j) → H.TorsoGrounding B.project (.inr j)) :
    ∃ f : OrderedImmersion d d',
      (∀ x : A.Outside, f.vertex x.val = (retain x).val) ∧
      ∀ i (x : {v | A.project v = .inr i}) (y : {w | B.project w = .inr (place i)}),
        (child i).vertex (some x) = some y → f.vertex x.val = y.val := by
  let matched (i : I) := matchedFiber A B d d' label label' cmp i (.inr (place i))
    (ports i).symm (rootLabel i) _ (child i) (root i)
    (congrArg some (B.fiber_order (place i))) (fun _ => rfl)
    (fun y => (B.fiberOrder (place i)).decoration_order d' _ y)
  let fibers : ∀ a, RootedPlantedComparison cmp.toImmersion d d' a :=
    fun a => match a with
    | .inl x => RootedPlantedComparison.ofSingleton cmp hG
        ⟨x.val, A.project_outside.mpr rfl⟩
        ⟨(retain x).val, (B.project_outside.mpr rfl).trans (outside x).symm⟩
        (fun v hv => A.project_outside.mp hv)
        (fun w hw => B.project_outside.mp (hw.trans (outside x)))
        (labels x) (A.outside_order hG d label x) (by
          exact (congrArg (fun b => ((B.decoration d' label').order b).map
            (List.map (fun e : H.TorsoEdge B.project => e.val))) (outside x)).trans
              (B.outside_order hH d' label' (retain x)))
    | .inr i => (matched i).val
  let grounded (b : B.Vertex) (hb : b ∉ Set.range cmp.vertex) : H.TorsoGrounding B.project b :=
    match b with
    | .inl x => TorsoGrounding.singleton x.val (B.project_outside.mpr rfl)
        (fun y hy => B.project_outside.mp hy)
    | .inr j => ground j (fun i hi => hb ⟨.inr i, (ports i).trans (congrArg Sum.inr hi)⟩)
  let f := RootedPlantedComparison.ordered fibers grounded hG
  refine ⟨f, ?_, ?_⟩
  · intro x
    have hx : A.project x.val = .inl x := A.project_outside.mpr rfl
    have hf := ((RootedPlantedComparison.family fibers).toRootTorsoComparison grounded).project x.val
    change B.project (f.vertex x.val) = cmp.vertex (A.project x.val) at hf
    rw [hx, outside] at hf
    exact B.project_outside.mp hf
  · intro i x y hy
    obtain ⟨z, hz, eq⟩ := (matched i).property x y hy
    exact (glued_vertex fibers grounded hG (.inr i) x z hz).trans eq

end CutFamily
end ImmersionAssembly.Multigraph
