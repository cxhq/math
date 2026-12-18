import ConsolidationComparison

namespace ImmersionAssembly.Multigraph

variable {V E W F A B : Type*} {G : Multigraph V E} {H : Multigraph W F}
  {π : V → A} {ρ : W → B} {τ : (G.torso π).Immersion (H.torso ρ)}

/-- The comparisons of the planted fibers induced by a torso comparison. -/
structure PlantedComparisonFamily (τ : (G.torso π).Immersion (H.torso ρ)) where
  localComparison : ∀ a : A, (G.planted {v | π v = a}).Immersion (H.planted {w | ρ w = τ.vertex a})
  root : ∀ a, (localComparison a).vertex none = none
  cut : ∀ a (e : G.TorsoEdge π) (he : (G.torso π).Incident e a),
    ((localComparison a).endEdge (torsoCutEdge e he) none).val = (τ.endEdge e a).val

namespace PlantedComparisonFamily

variable (P : PlantedComparisonFamily τ)

private theorem exists_shore_image (a : A) (v : {v | π v = a}) :
    ∃ w : {w | ρ w = τ.vertex a}, (P.localComparison a).vertex (some v) = some w := by
  cases h : (P.localComparison a).vertex (some v) with
  | some w => exact ⟨w, rfl⟩
  | none =>
    have he := (P.localComparison a).vertex.injective (h.trans (P.root a).symm)
    cases he

private noncomputable def shoreEmbedding (a : A) : {v | π v = a} ↪ {w | ρ w = τ.vertex a} where
  toFun v := (P.exists_shore_image a v).choose
  inj' := by
    intro v w h
    apply Option.some.inj
    apply (P.localComparison a).vertex.injective
    exact (P.exists_shore_image a v).choose_spec.trans
      ((congrArg some h).trans (P.exists_shore_image a w).choose_spec.symm)

private theorem shoreEmbedding_spec (a : A) (v : {v | π v = a}) :
    (P.localComparison a).vertex (some v) = some (P.shoreEmbedding a v) :=
  (P.exists_shore_image a v).choose_spec

private noncomputable def image (v : V) : W := (P.shoreEmbedding (π v) ⟨v, rfl⟩).val

private theorem image_project (v : V) : ρ (P.image v) = τ.vertex (π v) :=
  (P.shoreEmbedding (π v) ⟨v, rfl⟩).property

private theorem image_eq (v : V) (a : A) (hv : π v = a) :
    P.image v = (P.shoreEmbedding a ⟨v, hv⟩).val := by
  subst a
  rfl

/-- The union of the planted vertex maps is injective because their images
lie in distinct fibers of the injective torso vertex map. -/
noncomputable def vertex : V ↪ W where
  toFun := P.image
  inj' := by
    intro u v he
    have hp : π u = π v := τ.vertex.injective ((P.image_project u).symm.trans
      ((congrArg ρ he).trans (P.image_project v)))
    have hm : P.shoreEmbedding (π u) ⟨u, rfl⟩ = P.shoreEmbedding (π u) ⟨v, hp.symm⟩ :=
      Subtype.ext (he.trans (P.image_eq v (π u) hp.symm))
    exact congrArg Subtype.val ((P.shoreEmbedding (π u)).injective hm)

/-- Construct the comparison data from the actual local embeddings. -/
noncomputable def toRootTorsoComparison (ground : ∀ b : B, b ∉ Set.range τ.vertex → H.TorsoGrounding ρ b) :
    RootTorsoComparison τ P.vertex where
  project := P.image_project
  matched a :=
    { comparison := P.localComparison a
      root := P.root a
      vertex_agrees := by
        rintro ⟨v, hv⟩
        refine ⟨(P.image_project v).trans (congrArg τ.vertex hv), ?_⟩
        refine (P.shoreEmbedding_spec a ⟨v, hv⟩).trans (congrArg some (Subtype.ext ?_))
        exact (P.image_eq v a hv).symm
      cut_agrees := P.cut a }
  unmatched := ground

end PlantedComparisonFamily

/-- Read the same position in two lists of the physical edge aliases. -/
private theorem same_position {X Y α β : Type*} (px : X → α) (py : Y → α) (py_inj : Function.Injective py)
    (fx : X → β) (fy : Y → β) {xs : List X} {ys : List Y}
    (original : xs.map px = ys.map py) (image : xs.map fx = ys.map fy)
    {x : X} {y : Y} (mem : x ∈ xs) (same : px x = py y) : fx x = fy y := by
  induction xs generalizing ys with
  | nil => cases mem
  | cons x' xs ih =>
    cases ys with
    | nil => simp at original
    | cons y' ys =>
      obtain ⟨h0, hn⟩ : px x' = py y' ∧ xs.map px = ys.map py := by simpa using original
      obtain ⟨h1, hrest⟩ : fx x' = fy y' ∧ xs.map fx = ys.map fy := by simpa using image
      rcases List.mem_cons.mp mem with rfl | hm
      · obtain rfl : y' = y := py_inj (h0.symm.trans same)
        exact h1
      · exact ih hn hrest hm

/-- A transported cut order enforces equality of the two physical terminal
edges, one from the torso comparison and one from the planted comparison. -/
theorem orderedCut_agrees {R S : Type*} [Preorder R] [Preorder S]
    {dt : (G.torso π).Decoration R} {dt' : (H.torso ρ).Decoration R}
    (torsoCmp : OrderedImmersion dt dt') (a : A)
    {dp : (G.planted {v | π v = a}).Decoration S}
    {dp' : (H.planted {w | ρ w = torsoCmp.vertex a}).Decoration S}
    (plantedCmp : OrderedImmersion dp dp')
    (xs : List (G.TorsoEdge π)) (ys : List (G.PlantEdge {v | π v = a}))
    (hxs : dt.order a = some xs) (hys : dp.order none = some ys)
    (original : xs.map Subtype.val = ys.map Subtype.val)
    (target : (dt'.order (torsoCmp.vertex a)).map (List.map Subtype.val) =
      (dp'.order (plantedCmp.vertex none)).map (List.map Subtype.val))
    (e : G.TorsoEdge π) (he : (G.torso π).Incident e a) :
    (torsoCmp.toImmersion.endEdge e a).val = (plantedCmp.toImmersion.endEdge (torsoCutEdge e he) none).val := by
  let tx := fun t => (torsoCmp.toImmersion.endEdge t a).val
  let ty := fun t => (plantedCmp.toImmersion.endEdge t none).val
  have htarget := target
  rw [← torsoCmp.orders, ← plantedCmp.orders, hxs, hys] at htarget
  have image : xs.map tx = ys.map ty := by
    change some ((xs.map (fun t => torsoCmp.toImmersion.endEdge t a)).map Subtype.val) =
      some ((ys.map (fun t => plantedCmp.toImmersion.endEdge t none)).map Subtype.val) at htarget
    have left : (xs.map (fun t => torsoCmp.toImmersion.endEdge t a)).map Subtype.val = xs.map tx := List.map_map
    have right : (ys.map (fun t => plantedCmp.toImmersion.endEdge t none)).map Subtype.val = ys.map ty := List.map_map
    exact left.symm.trans ((Option.some.inj htarget).trans right)
  exact same_position Subtype.val Subtype.val Subtype.val_injective tx ty original image
    ((dt.valid _ _ hxs).2 e |>.mpr he) rfl


/-- The selected planted comparisons agree on all transported cuts whose
source and target incidence orders are identified with the torso orders. -/
noncomputable def PlantedComparisonFamily.ofTransportedOrders {R Q : Type*} [Preorder R] [Preorder Q]
    {dt : (G.torso π).Decoration R} {dt' : (H.torso ρ).Decoration R}
    (torsoCmp : OrderedImmersion dt dt')
    (source : ∀ a : A, (G.planted {v | π v = a}).Decoration Q)
    (target : ∀ a : A, (H.planted {w | ρ w = torsoCmp.vertex a}).Decoration Q)
    (comp : ∀ a, OrderedImmersion (source a) (target a))
    (root : ∀ a, (comp a).vertex none = none)
    (orders : ∀ a : A, ∃ (xs : List (G.TorsoEdge π)) (ys : List (G.PlantEdge {v | π v = a})),
      dt.order a = some xs ∧ (source a).order none = some ys ∧ xs.map Subtype.val = ys.map Subtype.val)
    (agree : ∀ a, (dt'.order (torsoCmp.vertex a)).map (List.map Subtype.val) =
      ((target a).order ((comp a).vertex none)).map (List.map Subtype.val)) :
    PlantedComparisonFamily torsoCmp.toImmersion where
  localComparison a := (comp a).toImmersion
  root := root
  cut a e he := by
    obtain ⟨xs, ys, hxs, hys, horiginal⟩ := orders a
    exact (orderedCut_agrees torsoCmp a (comp a) xs ys hxs hys horiginal (agree a) e he).symm

end ImmersionAssembly.Multigraph
