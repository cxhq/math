import ConsolidationCuts
import ConsolidationComparison

namespace ImmersionAssembly.Multigraph

variable {V E W F A B : Type*} {G : Multigraph V E} {H : Multigraph W F}
  {π : V → A} {ρ : W → B} {τ : (G.torso π).Immersion (H.torso ρ)} {vertex : V ↪ W}

namespace RootedFiberComparison

private theorem cut_joins_singleton {a : A} (x : {z | π z = a})
    (singleton : ∀ z, π z = a → z = x.val) (e : G.TorsoEdge π) (he : (G.torso π).Incident e a) :
    (G.planted {z | π z = a}).Joins (torsoCutEdge e he) (some x) none := by
  rcases he with ht | hh
  · have hnot : π (G.head e.val) ≠ a := fun hj => e.property (ht.trans hj.symm)
    exact Or.inl ⟨Route.plant_some.mpr (singleton _ ht), Route.plant_none.mpr hnot⟩
  · have hnot : π (G.tail e.val) ≠ a := fun ht => e.property (ht.trans hh.symm)
    exact Or.inr ⟨Route.plant_none.mpr hnot, Route.plant_some.mpr (singleton _ hh)⟩

/-- The local comparison of two singleton fibers is determined by the
terminal edges of the torso routes. -/
structure SingletonComparison (τ : (G.torso π).Immersion (H.torso ρ)) {a : A}
    (y : {z | ρ z = τ.vertex a}) where
  comparison : (G.planted {z | π z = a}).Immersion (H.planted {z | ρ z = τ.vertex a})
  root : comparison.vertex none = none
  shore : ∀ z, comparison.vertex (some z) = some y
  terminal : ∀ (e : G.TorsoEdge π) (he : (G.torso π).Incident e a) v,
    (comparison.endEdge (torsoCutEdge e he) v).val = (τ.endEdge e a).val

noncomputable def singletonComparison {a : A} (x : {z | π z = a})
    (y : {z | ρ z = τ.vertex a}) (hG : G.Loopless)
    (source_single : ∀ z, π z = a → z = x.val)
    (target_single : ∀ z, ρ z = τ.vertex a → z = y.val) : SingletonComparison τ y := by
  classical
  let source : Set V := {z | π z = a}
  let target : Set W := {z | ρ z = τ.vertex a}
  let vertexPart : source ↪ target :=
    ⟨fun _ => y, fun z w _ => Subtype.ext ((source_single _ z.property).trans (source_single _ w.property).symm)⟩
  let localVertex := vertexPart.optionMap
  let torso (e : G.PlantEdge source) : G.TorsoEdge π := ⟨e.val, by
    intro eq
    obtain hs | hs := e.property
    · exact hG e.val ((source_single _ hs).trans (source_single _ (eq.symm.trans hs)).symm)
    · exact hG e.val ((source_single _ (eq.trans hs)).trans (source_single _ hs).symm)⟩
  let incident (e : G.PlantEdge source) : (G.torso π).Incident (torso e) a := e.property
  let t (e : G.PlantEdge source) := τ.endEdge (torso e) a
  let ht (e : G.PlantEdge source) : (H.torso ρ).Incident (t e) (τ.vertex a) := (τ.endEdge_spec (incident e)).2
  let selected (e : G.PlantEdge source) : H.PlantEdge target := torsoCutEdge (t e) (ht e)
  let joins (e : G.PlantEdge source) : (H.planted target).Joins (selected e)
      (localVertex ((G.planted source).tail e)) (localVertex ((G.planted source).head e)) := by
    have g : (G.planted source).Joins e (some x) none := cut_joins_singleton x source_single (torso e) (incident e)
    have h := cut_joins_singleton (vertexPart x) target_single (t e) (ht e)
    rcases g with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rw [hl, hr]
      exact h
    · rw [hl, hr]
      exact h.symm
  let cmp : (G.planted source).Immersion (H.planted target) :=
    { vertex := localVertex
      route := fun e => Route.single (joins e) (localVertex.injective.ne (G.planted_loopless hG source e))
      disjoint := by
        intro e f hef
        apply Set.disjoint_singleton.mpr
        intro h
        have hs : (selected e).val = (selected f).val := congrArg Subtype.val h
        have ht : t e = t f := Subtype.ext hs
        have hn : torso e ≠ torso f := by
          intro hj
          have he : (torso e).val = (torso f).val := congrArg Subtype.val hj
          exact hef (Subtype.ext he)
        have hte : t e ∈ (τ.route (torso e)).edges := (τ.endEdge_spec (incident e)).1
        have htf : t f ∈ (τ.route (torso f)).edges := (τ.endEdge_spec (incident f)).1
        exact Set.disjoint_left.mp (τ.disjoint hn) hte (ht ▸ htf) }
  refine ⟨cmp, rfl, fun _ => rfl, ?_⟩
  intro e he v
  have select : (selected (torsoCutEdge e he)).val = (τ.endEdge e a).val := rfl
  unfold Immersion.endEdge
  split <;> exact select

/-- A root-bag vertex is a singleton fiber, so its local vertex map agrees
with the global map as soon as the global map preserves the projection. -/
noncomputable def ofSingletonFibers {a : A} (x : {z | π z = a})
    (project : ∀ v, ρ (vertex v) = τ.vertex (π v)) (hG : G.Loopless)
    (source_single : ∀ z, π z = a → z = x.val)
    (target_single : ∀ z, ρ z = τ.vertex a → z = vertex x.val) : RootedFiberComparison τ vertex a := by
  let y : {z | ρ z = τ.vertex a} := ⟨vertex x.val, (project x.val).trans (congrArg τ.vertex x.property)⟩
  let localComparison := singletonComparison x y hG source_single target_single
  refine ⟨localComparison.comparison, localComparison.root, ?_, fun e he => localComparison.terminal e he none⟩
  intro z
  refine ⟨(project z.val).trans (congrArg τ.vertex z.property), (localComparison.shore z).trans ?_⟩
  exact congrArg some (Subtype.ext (congrArg vertex (source_single _ z.property).symm))

end RootedFiberComparison

namespace TorsoGrounding

/-- A singleton fiber is grounded at its unique vertex with empty arms. -/
def singleton {b : B} (z : W) (hz : ρ z = b) (unique : ∀ y, ρ y = b → y = z) : H.TorsoGrounding ρ b where
  center := z
  center_mem := hz
  edges _ _ := ∅
  inside _ _ := Set.empty_subset _
  reaches _ _ y hy _ := by
    rw [unique y hy]
    exact Reaches.refl
  disjoint _ _ _ _ _ := Set.empty_disjoint _

end TorsoGrounding
end ImmersionAssembly.Multigraph
