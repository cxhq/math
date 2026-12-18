import CutDecorations
import ConsolidationFamily
import ConsolidationSingleton

namespace ImmersionAssembly.Multigraph

variable {V E W F A B Q : Type*} [Preorder Q] {G : Multigraph V E} {H : Multigraph W F}
  {π : V → A} {ρ : W → B} {τ : (G.torso π).Immersion (H.torso ρ)}
  {d : G.Decoration Q} {d' : H.Decoration Q}

/-- A matched fiber comparison supplies its terminal edges and preserves
the physical labels and orders on the vertices retained in each shore. -/
structure RootedPlantedComparison (τ : (G.torso π).Immersion (H.torso ρ))
    (d : G.Decoration Q) (d' : H.Decoration Q) (a : A) where
  source : (G.planted {v | π v = a}).Decoration Q
  target : (H.planted {w | ρ w = τ.vertex a}).Decoration Q
  comparison : OrderedImmersion source target
  root : comparison.vertex none = none
  cut : ∀ (e : G.TorsoEdge π) (he : (G.torso π).Incident e a),
    (comparison.toImmersion.endEdge (torsoCutEdge e he) none).val = (τ.endEdge e a).val
  sourceLabel : ∀ x : {v | π v = a}, source.label (some x) = d.label x.val
  targetLabel : ∀ y : {w | ρ w = τ.vertex a}, target.label (some y) = d'.label y.val
  sourceOrder : ∀ x : {v | π v = a},
    (source.order (some x)).map (List.map Subtype.val) = d.order x.val
  targetOrder : ∀ y : {w | ρ w = τ.vertex a},
    (target.order (some y)).map (List.map Subtype.val) = d'.order y.val

namespace RootedPlantedComparison

variable {a : A}

/-- Child comparisons already matched by their labels agree on the physical
cut edges when the planted-root orders are the transported torso orders. -/
noncomputable def ofTransportedOrders {R : Type*} [Preorder R]
    {dt : (G.torso π).Decoration R} {dt' : (H.torso ρ).Decoration R}
    (cmp : OrderedImmersion dt dt')
    {source : (G.planted {v | π v = a}).Decoration Q}
    {target : (H.planted {w | ρ w = cmp.vertex a}).Decoration Q}
    (child : OrderedImmersion source target) (root : child.vertex none = none)
    {xs : List (G.TorsoEdge π)} {ys : List (G.PlantEdge {v | π v = a})}
    (torsoOrder : dt.order a = some xs) (rootOrder : source.order none = some ys)
    (physical : xs.map Subtype.val = ys.map Subtype.val)
    (targetPhysical : (dt'.order (cmp.vertex a)).map (List.map Subtype.val) =
      (target.order none).map (List.map Subtype.val))
    (sourceLabel : ∀ x : {v | π v = a}, source.label (some x) = d.label x.val)
    (targetLabel : ∀ y : {w | ρ w = cmp.vertex a}, target.label (some y) = d'.label y.val)
    (sourceOrder : ∀ x : {v | π v = a}, (source.order (some x)).map (List.map Subtype.val) = d.order x.val)
    (targetOrder : ∀ y : {w | ρ w = cmp.vertex a}, (target.order (some y)).map (List.map Subtype.val) = d'.order y.val) :
    RootedPlantedComparison cmp.toImmersion d d' a :=
  ⟨source, target, child, root, (fun e he =>
    (orderedCut_agrees cmp a child xs ys torsoOrder rootOrder physical (root.symm ▸ targetPhysical) e he).symm),
    sourceLabel, targetLabel, sourceOrder, targetOrder⟩

private theorem map_eq_of_physical_eq {X Y S T : Type*} (px : X → S) (py : Y → S)
    (fx : X → T) (fy : Y → T) {xs : List X} {ys : List Y} (physical : xs.map px = ys.map py)
    (agree : ∀ x ∈ xs, ∀ y ∈ ys, px x = py y → fx x = fy y) : xs.map fx = ys.map fy := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at physical
    | cons y ys =>
      obtain ⟨head, tail⟩ := List.cons.inj physical
      exact congrArg₂ List.cons (agree x (List.mem_cons_self ..) y (List.mem_cons_self ..) head)
        (ih tail (fun u hu v hv => agree u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)))

/-- At singleton bag fibers the marked order comes from the torso vertex.
Each planted edge follows exactly the corresponding terminal edge. -/
noncomputable def ofSingleton {R : Type*} [Preorder R]
    {dt : (G.torso π).Decoration R} {dt' : (H.torso ρ).Decoration R}
    (cmp : OrderedImmersion dt dt') (hG : G.Loopless)
    (x : {v | π v = a}) (y : {w | ρ w = cmp.vertex a})
    (sourceSingle : ∀ v, π v = a → v = x.val) (targetSingle : ∀ w, ρ w = cmp.vertex a → w = y.val)
    (label : d.label x.val ≤ d'.label y.val)
    (sourcePhysical : (dt.order a).map (List.map Subtype.val) = d.order x.val)
    (targetPhysical : (dt'.order (cmp.vertex a)).map (List.map Subtype.val) = d'.order y.val) :
    RootedPlantedComparison cmp.toImmersion d d' a := by
  let localCmp := RootedFiberComparison.singletonComparison x y hG sourceSingle targetSingle
  let sourceLabel (z : Option {v | π v = a}) := z.elim (d.label x.val) (fun v => d.label v.val)
  let targetLabel (z : Option {w | ρ w = cmp.vertex a}) := z.elim (d'.label y.val) (fun w => d'.label w.val)
  let source := d.planted {v | π v = a} sourceLabel
  let target := d'.planted {w | ρ w = cmp.vertex a} targetLabel
  let sourceOrder (z : {v | π v = a}) := d.planted_order_physical _ sourceLabel z
  let targetOrder (z : {w | ρ w = cmp.vertex a}) := d'.planted_order_physical _ targetLabel z
  let ordered : OrderedImmersion source target :=
    { toImmersion := localCmp.comparison
      labels := by
        rintro (_ | z)
        · rw [localCmp.root]
          exact label
        · rw [localCmp.shore z]
          change d.label z.val ≤ d'.label y.val
          rwa [sourceSingle z.val z.property]
      orders := by
        rintro (_ | z)
        · rw [localCmp.root]
          rfl
        · have eq : z = x := Subtype.ext (sourceSingle z.val z.property)
          subst z
          rw [localCmp.shore x]
          let hostEdge : H.PlantEdge {w | ρ w = cmp.vertex a} → F := Subtype.val
          let torsoEdge : H.TorsoEdge ρ → F := Subtype.val
          let fx := fun e => (localCmp.comparison.endEdge e (some x)).val
          let fy := fun e => (cmp.toImmersion.endEdge e a).val
          have physicalOrder : (source.order (some x)).map (List.map Subtype.val) = (dt.order a).map (List.map Subtype.val) :=
            (sourceOrder x).trans sourcePhysical.symm
          have whole : (source.order (some x)).map (List.map fx) =
              (dt.order a).map (List.map fy) := by
            cases hl : source.order (some x) with
            | none =>
              cases hr : dt.order a with
              | none => rfl
              | some ys =>
                have impossible : (none : Option (List E)) = some (ys.map Subtype.val) :=
                  (congrArg (Option.map (List.map Subtype.val)) hl).symm.trans
                    (physicalOrder.trans (congrArg (Option.map (List.map Subtype.val)) hr))
                cases impossible
            | some xs =>
              cases hr : dt.order a with
              | none =>
                have impossible : (some (xs.map Subtype.val) : Option (List E)) = none :=
                  (congrArg (Option.map (List.map Subtype.val)) hl).symm.trans
                    (physicalOrder.trans (congrArg (Option.map (List.map Subtype.val)) hr))
                cases impossible
              | some ys =>
                rw [Option.map_some, Option.map_some]
                apply congrArg some
                have same : some (xs.map Subtype.val) = some (ys.map Subtype.val) :=
                  (congrArg (Option.map (List.map Subtype.val)) hl).symm.trans
                    (physicalOrder.trans (congrArg (Option.map (List.map Subtype.val)) hr))
                apply map_eq_of_physical_eq Subtype.val Subtype.val fx fy (Option.some.inj same)
                intro e _ t ht he
                have hit := ((dt.valid _ _ hr).2 t).mp ht
                obtain rfl : e = torsoCutEdge t hit := Subtype.ext he
                exact localCmp.terminal t hit (some x)
          have hostEdge_inj : Function.Injective hostEdge := Subtype.val_injective
          apply (Option.map_injective (List.map_injective_iff.mpr hostEdge_inj))
          change ((source.order (some x)).map (List.map (fun e => localCmp.comparison.endEdge e (some x)))).map
            (List.map hostEdge) = (target.order (some y)).map (List.map hostEdge)
          simp only [Option.map_map, List.map_map, Function.comp_def]
          change (source.order (some x)).map (List.map fx) = _
          rw [whole]
          have host := congrArg (Option.map (List.map torsoEdge)) (cmp.orders a)
          simp only [Option.map_map, List.map_map, Function.comp_def] at host
          exact host.trans (targetPhysical.trans (targetOrder y).symm) }
  exact ⟨source, target, ordered, localCmp.root, fun e he => localCmp.terminal e he none,
    fun _ => rfl, fun _ => rfl, sourceOrder, targetOrder⟩

@[simp] theorem ofSingleton_vertex {R : Type*} [Preorder R]
    {dt : (G.torso π).Decoration R} {dt' : (H.torso ρ).Decoration R}
    (cmp : OrderedImmersion dt dt') (hG : G.Loopless)
    (x : {v | π v = a}) (y : {w | ρ w = cmp.vertex a})
    (sourceSingle : ∀ v, π v = a → v = x.val) (targetSingle : ∀ w, ρ w = cmp.vertex a → w = y.val)
    (label : d.label x.val ≤ d'.label y.val)
    (sourcePhysical : (dt.order a).map (List.map Subtype.val) = d.order x.val)
    (targetPhysical : (dt'.order (cmp.vertex a)).map (List.map Subtype.val) = d'.order y.val)
    (z : {v | π v = a}) :
    (ofSingleton cmp hG x y sourceSingle targetSingle label sourcePhysical targetPhysical).comparison.vertex
      (some z) = some y :=
  (RootedFiberComparison.singletonComparison x y hG sourceSingle targetSingle).shore z

variable (fibers : ∀ a, RootedPlantedComparison τ d d' a)

/-- Assemble the local vertex maps and agree on every physical cut edge. -/
def family : PlantedComparisonFamily τ where
  localComparison a := (fibers a).comparison.toImmersion
  root a := (fibers a).root
  cut a := (fibers a).cut

variable (ground : ∀ b, b ∉ Set.range τ.vertex → H.TorsoGrounding ρ b)

theorem shore_image (v : V) :
    (fibers (π v)).comparison.vertex (some ⟨v, rfl⟩) = some
      ⟨(family fibers).vertex v, ((family fibers).toRootTorsoComparison ground).project v⟩ :=
  (((family fibers).toRootTorsoComparison ground).matched (π v)).vertex_agrees ⟨v, rfl⟩ |>.choose_spec

/-- Expand an ordered torso comparison using the matched fibers and
grounding paths for the unmatched ones. -/
noncomputable def ordered (hG : G.Loopless) : OrderedImmersion d d' :=
  ((family fibers).toRootTorsoComparison ground).orderedImmersion hG d d'
    (fun a => (fibers a).source) (fun a => (fibers a).target) (fun a => (fibers a).comparison)
    (fun _ => rfl) (fun v => (fibers (π v)).sourceLabel ⟨v, rfl⟩)
    (fun v => by rw [shore_image fibers ground v]; exact (fibers (π v)).targetLabel _)
    (fun v => (fibers (π v)).sourceOrder ⟨v, rfl⟩)
    (fun v => by rw [shore_image fibers ground v]; exact (fibers (π v)).targetOrder _)

/-- If a matched local comparison sends a vertex to the chosen host root,
the expansion sends that same vertex to the host root. -/
theorem ordered_vertex (hG : G.Loopless) {v : V} (w : {z | ρ z = τ.vertex (π v)})
    (maps : (fibers (π v)).comparison.vertex (some ⟨v, rfl⟩) = some w) :
    (ordered fibers ground hG).vertex v = w.val := by
  have eq := shore_image fibers ground v
  rw [maps] at eq
  exact (congrArg Subtype.val (Option.some.inj eq)).symm

end RootedPlantedComparison
end ImmersionAssembly.Multigraph
