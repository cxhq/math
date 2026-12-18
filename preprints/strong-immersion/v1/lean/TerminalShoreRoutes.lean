import CutStubRestoration
import ConsolidationExpansion

namespace ImmersionAssembly.Multigraph.CutTerminalComparison

variable {V E W F Q T : Type*} [Preorder Q] {G : Multigraph V E} {H : Multigraph W F}
  {S : Set V} {U : Set W} {a : (G.planted S).Decoration Q} {b : (H.planted U).Decoration Q}
  {ta : G.PlantEdge S → T} {tb : H.PlantEdge U → T}
  (c : CutTerminalComparison a b none none ta tb)

theorem half_cut_injective {e f : G.PlantEdge S} (he : (G.planted S).Incident e none)
    (hf : (G.planted S).Incident f none)
    (eq : (c.comparison.endEdge e none).val = (c.comparison.endEdge f none).val) : e = f := by
  by_contra ne
  exact Set.disjoint_left.mp (c.comparison.disjoint ne)
    (c.comparison.toImmersion.endEdge_spec he).1
    (Subtype.ext eq ▸ (c.comparison.toImmersion.endEdge_spec hf).1)

/-- The two physical ends of the crossing edge selected at the cut stub. -/
theorem terminal_joins {e : G.PlantEdge S} (he : (G.planted S).Incident e none) :
    ∃ (near far : W), near ∈ U ∧ far ∉ U ∧ H.Joins (c.comparison.endEdge e none).val near far := by
  let g := c.comparison.endEdge e none
  have rootInc : (H.planted U).Incident g none := c.root ▸ (c.comparison.toImmersion.endEdge_spec he).2
  have crossing := Route.incident_none.mp rootInc
  rcases g.property with h | h
  · exact ⟨H.tail g.val, H.head g.val, h, crossing.resolve_left (not_not.mpr h), Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨H.head g.val, H.tail g.val, h, crossing.resolve_right (not_not.mpr h), Or.inr ⟨rfl, rfl⟩⟩

/-- A route towards the consolidated root uses exactly its terminal cut
edge. All other edges have both ends in the retained shore. -/
theorem cut_route_support {e : G.PlantEdge S} {g : H.PlantEdge U}
    (used : g ∈ (c.comparison.route e).edges) :
    (H.tail g.val ∈ U ∧ H.head g.val ∈ U) ∨ g = c.comparison.endEdge e none := by
  classical
  by_cases incident : (H.planted U).Incident g none
  · exact Or.inr (c.comparison.toImmersion.contact_eq_endEdge
      (fun f eq => (c.comparison.route f).distinct (congrArg c.comparison.vertex eq))
      used (c.root.symm ▸ incident))
  · exact Or.inl (by
      rw [Route.incident_none] at incident
      push Not at incident
      exact incident)

/-- Read the last cut stub of a half route as the far end of its physical
edge. The rest of the route stays in the retained shore. -/
noncomputable def liftCutRoute {B : Set W} {x : S} {y : U} {e : G.PlantEdge S}
    (atRoot : (G.planted S).Incident e none) (atX : (G.planted S).Incident e (some x))
    (image : c.comparison.vertex (some x) = some y) {near far : W}
    (nearIn : near ∈ U) (farOut : far ∉ U)
    (crossing : H.Joins (c.comparison.endEdge e none).val near far)
    (farAvoid : far ∉ B) (includeBranch : ∀ v : U, v.val ∈ B → some v ∈ Set.range c.comparison.vertex) :
    H.Route B y.val far := by
  let f := c.comparison.toImmersion
  let walk := f.route e
  let start := f.endEdge e (some x)
  let last := f.endEdge e none
  let reached : Set F := Subtype.val '' walk.edges
  have usedStart := f.endEdge_spec atX
  have usedLast := f.endEdge_spec atRoot
  let project : Option U → W := fun z => z.elim far Subtype.val
  have mapEnds {g : H.PlantEdge U} (used : g ∈ walk.edges) :
      project ((H.planted U).tail g) = H.tail g.val ∧
      project ((H.planted U).head g) = H.head g.val := by
    have endAt (v : W) (hv : H.Incident g.val v) : project (plantVertex U v) = v := by
      classical
      by_cases inside : v ∈ U
      · rw [show plantVertex U v = some ⟨v, inside⟩ from Route.plant_some.mpr rfl]
        rfl
      · rw [Route.plant_none.mpr inside]
        rcases c.cut_route_support used with both | cut
        · exact (inside (hv.elim (fun h => h ▸ both.1) (fun h => h ▸ both.2))).elim
        · have hv' : H.Incident last.val v := congrArg Subtype.val cut ▸ hv
          have eql : v = far := (crossing.incident_iff.mp hv').resolve_left (fun h => inside (h.symm ▸ nearIn))
          exact eql.symm
    exact ⟨endAt _ (Or.inl rfl), endAt _ (Or.inr rfl)⟩
  have connects : (H.planted U).Reaches walk.edges (some y) none := by
    have orient : (G.planted S).Joins e (some x) none := by
      rcases atX with ht | hh <;> rcases atRoot with hr | hr
      · exact (Option.some_ne_none _ (ht.symm.trans hr)).elim
      · exact Or.inl ⟨ht, hr⟩
      · exact Or.inr ⟨hr, hh⟩
      · exact (Option.some_ne_none _ (hh.symm.trans hr)).elim
    rcases orient with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · exact (congrArg f.vertex ht |>.trans image) ▸ (congrArg f.vertex hh |>.trans c.root) ▸ walk.reaches
    · exact (congrArg f.vertex hh |>.trans image) ▸ (congrArg f.vertex ht |>.trans c.root) ▸ walk.reaches.symm
  refine ⟨fun h => farOut (h ▸ y.property), reached, start.val, last.val,
    Set.mem_image_of_mem _ usedStart.1, Set.mem_image_of_mem _ usedLast.1, ?_, crossing.right, ?_, ?_⟩
  · have incident : (H.planted U).Incident start (some y) := image ▸ usedStart.2
    exact Route.incident_some.mp incident
  · apply connects.substitute project
    intro g hg
    exact Reaches.single (Set.mem_image_of_mem _ hg) (Or.inl ⟨(mapEnds hg).1.symm, (mapEnds hg).2.symm⟩)
  · rintro _ v ⟨g, hg, rfl⟩ branch incident
    have inside : v ∈ U := by
      rcases c.cut_route_support hg with both | cut
      · exact incident.elim (fun h => h ▸ both.1) (fun h => h ▸ both.2)
      · rcases crossing.incident_iff.mp (congrArg Subtype.val cut ▸ incident) with h | h
        · exact h.symm ▸ nearIn
        · exact (farAvoid (h ▸ branch)).elim
    let z : U := ⟨v, inside⟩
    have branch' := includeBranch z branch
    have atBranch : (H.planted U).Incident g (some z) := Route.incident_some.mpr incident
    -- The only retained branch vertex that this route may meet is y.
    have isY : z = y := by
      rcases walk.contacts hg branch' atBranch with h | h
      all_goals
        rcases atX with he | he <;> rcases atRoot with hr | hr
        all_goals first
          | exact (Option.some_ne_none _ (he.symm.trans hr)).elim
          | exact Option.some.inj (h.1.trans ((congrArg f.vertex he).trans image))
          | exact (Option.some_ne_none _ (h.1.trans ((congrArg f.vertex hr).trans c.root))).elim
    have hx : ∃ v, f.vertex v = some z := branch'
    obtain ⟨v, hv⟩ := hx
    have eq : v = some x :=
      f.vertex.injective (hv.trans ((congrArg some isY).trans image.symm))
    have edge : g = start := by
      have h := f.contact_eq_endEdge
        (fun f eq => (c.comparison.route f).distinct (congrArg c.comparison.vertex eq))
        (x := v) hg (hv.symm ▸ atBranch)
      exact h.trans (congrArg (f.endEdge e) eq)
    exact Or.inl ⟨congrArg Subtype.val isY, congrArg Subtype.val edge⟩

end ImmersionAssembly.Multigraph.CutTerminalComparison
