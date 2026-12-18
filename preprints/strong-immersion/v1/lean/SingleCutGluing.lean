import LimbGluing

namespace ImmersionAssembly.Multigraph

variable {V E W F Q : Type*} {G : Multigraph V E} {H : Multigraph W F}
    [Fintype E] [Fintype F] [Preorder Q] {S : Set V} {T : Set W} {k : ℕ}

namespace CutFamily

/-- A family with its one port on the specified shore. -/
def singleton (order : G.BoundaryOrder S k) : G.CutFamily Unit k :=
  ⟨fun _ => S, fun i j ne => (ne (Subsingleton.elim i j)).elim, fun _ => order⟩

private def singletonVertex (order : G.BoundaryOrder S k) :
    Option ↥(Sᶜ : Set V) ≃ (singleton order).Vertex where
  toFun := fun x => x.elim (.inr ()) (fun v => .inl ⟨v.val, fun _ => v.property⟩)
  invFun := fun x => x.elim (fun v => some ⟨v.val, v.property ()⟩) (fun _ => none)
  left_inv := by rintro (_ | x) <;> rfl
  right_inv := by rintro (v | ⟨⟩) <;> rfl

private theorem singleton_project (order : G.BoundaryOrder S k) (v : V) :
    singletonVertex order (plantVertex Sᶜ v) = (singleton order).project v := by
  classical
  by_cases hv : v ∈ S
  · rw [(Route.plant_none (S := Sᶜ)).mpr (fun h => h hv)]
    exact ((singleton order).project_port.mpr hv).symm
  · have eq : plantVertex Sᶜ v = some ⟨v, hv⟩ := Route.plant_some.mpr rfl
    rw [eq]
    exact ((singleton order).project_outside.mpr rfl).symm

/-- Consolidating the one shore is planting its complement. -/
noncomputable def singletonRenaming (order : G.BoundaryOrder S k) (hl : G.Loopless) :
    (G.planted Sᶜ).Renaming (singleton order).graph where
  vertex := singletonVertex order
  edge := Equiv.subtypeEquivRight (fun e => by
    change (G.tail e ∉ S ∨ G.head e ∉ S) ↔
      (singleton order).project (G.tail e) ≠ (singleton order).project (G.head e)
    rw [← singleton_project order, ← singleton_project order, (singletonVertex order).injective.ne_iff]
    constructor
    · rintro (ht | hh) eq
      · exact hl e (Route.plant_some.mp (eq.symm.trans ((Route.plant_some (w := ⟨G.tail e, ht⟩)).mpr rfl))).symm
      · exact hl e (Route.plant_some.mp (eq.trans ((Route.plant_some (w := ⟨G.head e, hh⟩)).mpr rfl)))
    · intro ne
      by_contra! h
      exact ne (((Route.plant_none (S := Sᶜ)).mpr (fun h' => h' h.1)).trans
        ((Route.plant_none (S := Sᶜ)).mpr (fun h' => h' h.2)).symm))
  tail e := (singleton_project order (G.tail e.val)).symm
  head e := (singleton_project order (G.head e.val)).symm

private def singletonLabel (order : G.BoundaryOrder S k) (d : G.Decoration Q) (q : Q) :
    (singleton order).Vertex → Q
  | .inl x => d.label x.val
  | .inr _ => q

omit [Preorder Q] in
private theorem decoration_ext {A B : Type*} {K : Multigraph A B} {d d' : K.Decoration Q}
    (label : d.label = d'.label) (order : d.order = d'.order) : d = d' := by
  cases d
  cases d'
  cases label
  cases order
  rfl

omit [Preorder Q] in
private theorem singletonRenaming_decoration (order : G.BoundaryOrder S k) (hl : G.Loopless)
    (d : G.Decoration Q) (q : Q) :
    (singletonRenaming order hl).decoration (order.complement.decoration d q) =
      (singleton order).decoration d (singletonLabel order d q) := by
  let A := singleton order
  let f := singletonRenaming order hl
  let source := order.complement.decoration d q
  let target := A.decoration d (singletonLabel order d q)
  have orders (v : A.Vertex) : (f.decoration source).order v = target.order v := by
    apply Option.map_injective (List.map_injective_iff.mpr
      (Subtype.val_injective : Function.Injective (fun e : G.TorsoEdge A.project => e.val)))
    change ((source.order (f.vertex.symm v)).map (List.map f.edge)).map
      (List.map (fun e : G.TorsoEdge A.project => e.val)) = _
    simp only [Option.map_map, List.map_map, Function.comp_def]
    change (source.order (f.vertex.symm v)).map (List.map Subtype.val) =
      (target.order v).map (List.map Subtype.val)
    cases v with
    | inl v =>
      exact (order.complement.decoration_order d q ⟨v.val, v.property ()⟩).trans
        (A.outside_order hl d _ v).symm
    | inr i =>
      cases i
      change some (order.complement.plantList.map Subtype.val) = some ((A.portList ()).map Subtype.val)
      congr 1
      simp only [BoundaryOrder.plantList, portList, List.map_ofFn]
      rfl
  have lab (v : A.Vertex) : (f.decoration source).label v = target.label v := by
    cases v <;> rfl
  exact decoration_ext (funext lab) (funext orders)

private theorem cast_vertex {A B C D : Type*} {J : Multigraph A B} {K : Multigraph C D}
    {d d' : J.Decoration Q} {e e' : K.Decoration Q}
    (hd : d = d') (he : e = e') (f : OrderedImmersion d e) (x : A) :
    (hd ▸ he ▸ f : OrderedImmersion d' e').vertex x = f.vertex x := by
  subst d' e'
  rfl

/-- Gluing across one cut uses a rooted comparison of each planted side.
The unique host port is matched. -/
theorem glue_single (hg : G.Loopless) (hh : H.Loopless)
    (d : G.Decoration Q) (d' : H.Decoration Q) (q : Q)
    (order : G.BoundaryOrder S k) (order' : H.BoundaryOrder T k)
    (outer : OrderedImmersion (order.complement.decoration d q) (order'.complement.decoration d' q))
    (outerRoot : outer.vertex none = none)
    (inner : OrderedImmersion (order.decoration d q) (order'.decoration d' q))
    (innerRoot : inner.vertex none = none) :
    Nonempty (OrderedImmersion d d') := by
  let A := singleton order
  let B := singleton order'
  let ren := singletonRenaming order hg
  let ren' := singletonRenaming order' hh
  let cmp₀ := ((ren.orderedSymm (G.planted_loopless hg Sᶜ) _).trans outer
    (G.planted_loopless hg Sᶜ)).trans (ren'.ordered (H.planted_loopless hh Tᶜ) _)
      (H.planted_loopless hh Tᶜ)
  let cmp : OrderedImmersion (A.decoration d (singletonLabel order d q))
      (B.decoration d' (singletonLabel order' d' q)) :=
    singletonRenaming_decoration order hg d q ▸ singletonRenaming_decoration order' hh d' q ▸ cmp₀
  have vertex (v : A.Vertex) : cmp.vertex v = ren'.vertex (outer.vertex (ren.vertex.symm v)) := by
    dsimp only [cmp]
    generalize singletonRenaming_decoration order hg d q = h₁
    generalize singletonRenaming_decoration order' hh d' q = h₂
    exact cast_vertex h₁ h₂ cmp₀ v
  have ports (i : Unit) : cmp.vertex (.inr i) = .inr () := by
    rw [vertex]
    change ren'.vertex (outer.vertex none) = _
    rw [outerRoot]
    rfl
  have keep (x : A.Outside) : ∃ y : B.Outside, cmp.vertex (.inl x) = .inl y := by
    cases eq : cmp.vertex (.inl x) with
    | inl y => exact ⟨y, rfl⟩
    | inr i =>
      cases i
      have he := cmp.vertex.injective (eq.trans (ports ()).symm)
      exact (Sum.inl_ne_inr he).elim
  choose retain outside using keep
  have labels (x : A.Outside) : d.label x.val ≤ d'.label (retain x).val := by
    have le := cmp.labels (.inl x)
    change (singletonLabel order d q (.inl x)) ≤ singletonLabel order' d' q (cmp.vertex (.inl x)) at le
    rw [outside] at le
    exact le
  have children (i : Unit) : ∃ child : OrderedImmersion ((A.fiberOrder i).decoration d q)
      ((B.fiberOrder ()).decoration d' q), child.vertex none = none :=
    BoundaryOrder.reindex_comparison (A.fiber_eq i).symm (B.fiber_eq ()).symm
      order order' d d' q q ⟨inner, innerRoot⟩
  choose children roots using children
  obtain ⟨f, _, _⟩ := A.glue B hg hh d d' (singletonLabel order d q) (singletonLabel order' d' q)
    cmp (fun _ => ()) retain ports outside labels (fun _ => q) (fun _ => q) children roots
    (fun i no => (no () (Subsingleton.elim _ _)).elim)
  exact ⟨f⟩

end CutFamily
end ImmersionAssembly.Multigraph
