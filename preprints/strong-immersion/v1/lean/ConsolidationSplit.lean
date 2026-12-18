import ConsolidationLinkage

namespace ImmersionAssembly.Multigraph

variable {V E : Type*} {G : Multigraph V E} {S : Set V} {r : V}

namespace Route

variable {hr : r ∉ S}

/-- A route in the opposite planted shore, extended across its cut edge.
It meets the retained shore only where it ends. -/
def acrossCut (p : (G.planted Sᶜ).Route {none, some ⟨r, hr⟩} (some ⟨r, hr⟩) none)
    (x : S) (y : ↥(Sᶜ : Set V)) (hj : G.Joins p.last.val y.val x.val) :
    G.Route (Set.range (plantEmbedding hr)) r x.val where
  distinct h := hr (h.symm ▸ x.property)
  edges := insert p.last.val p.trimmedEdges
  first := p.first.val
  last := p.last.val
  first_mem := by
    by_cases h : p.first = p.last
    · exact Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val h))
    · exact Set.mem_insert_of_mem _ ⟨p.first, ⟨p.first_mem, h⟩, rfl⟩
  last_mem := Set.mem_insert _ _
  first_inc := incident_some.mp p.first_inc
  last_inc := hj.right
  reaches := ((p.trimmed_reaches (Set.mem_insert _ _) y hj.left).mono (by
    intro _ he
    exact Set.mem_insert_of_mem _ he)).trans (Reaches.single (Set.mem_insert _ _) hj)
  contacts := by
    intro f z hf hz hi
    rw [plantEmbedding_range] at hz
    rcases Set.mem_insert_iff.mp hz with heq | hz
    · subst z
      obtain ⟨e, he, rfl⟩ := p.mem_trimmed_or_cut hf
      rcases p.contacts he (Set.mem_insert_of_mem _ rfl)
        ((incident_some (w := ⟨r, hr⟩)).mpr hi) with h | h
      · exact Or.inl ⟨rfl, congrArg Subtype.val h.2⟩
      · cases h.1
    · rcases Set.mem_insert_iff.mp hf with rfl | hf
      · have hx : z = x.val := (hj.incident_iff.mp hi).resolve_left (fun h => y.property (h ▸ hz))
        exact Or.inr ⟨hx, rfl⟩
      · have houtside := p.trimmed_inside (Set.mem_insert _ _) hf
        exact False.elim (hi.elim (fun h => houtside.1 (h.symm ▸ hz)) (fun h => houtside.2 (h.symm ▸ hz)))

end Route

variable [Fintype E]

@[simp] theorem cut_compl (S : Set V) : G.cut ∅ Sᶜ = G.cut ∅ S := by
  ext e
  simp only [mem_cut, Set.mem_compl_iff]
  tauto

private theorem cut_on_crossing (e : G.PlantEdge S) (he : ¬ (G.tail e.val ∈ S ∧ G.head e.val ∈ S)) :
    e.val ∈ G.cut ∅ S := by
  have h := e.property
  exact G.mem_cut.mpr ⟨Set.notMem_empty _, Set.notMem_empty _, by tauto⟩

namespace CutGrounding

variable (hr : r ∉ S)
  (paths : (G.cut ∅ S : Finset E) → (G.planted Sᶜ).Route {none, some ⟨r, hr⟩} (some ⟨r, hr⟩) none)
  (cut : ∀ e, (paths e).last.val = e.val)

private noncomputable def routeOfOpposite (e : G.PlantEdge S) (he : ¬ (G.tail e.val ∈ S ∧ G.head e.val ∈ S)) :
    G.Route (Set.range (plantEmbedding hr))
      (plantEmbedding hr ((G.planted S).tail e)) (plantEmbedding hr ((G.planted S).head e)) := by
  classical
  let c : (G.cut ∅ S : Finset E) := ⟨e.val, cut_on_crossing e he⟩
  let p := paths c
  by_cases ht : G.tail e.val ∈ S
  · have hh : G.head e.val ∉ S := fun h => he ⟨ht, h⟩
    let x : S := ⟨G.tail e.val, ht⟩
    let y : ↥(Sᶜ : Set V) := ⟨G.head e.val, hh⟩
    have hj : G.Joins p.last.val y.val x.val := by rw [cut c]; exact Or.inr ⟨rfl, rfl⟩
    exact (p.acrossCut x y hj).reverse.copy
      (plantEmbedding_apply_of_mem hr ht).symm (plantEmbedding_apply_of_notMem hr hh).symm
  · have hh : G.head e.val ∈ S := e.property.resolve_left ht
    let x : S := ⟨G.head e.val, hh⟩
    let y : ↥(Sᶜ : Set V) := ⟨G.tail e.val, ht⟩
    have hj : G.Joins p.last.val y.val x.val := by rw [cut c]; exact Or.inl ⟨rfl, rfl⟩
    exact (p.acrossCut x y hj).copy
      (plantEmbedding_apply_of_notMem hr ht).symm (plantEmbedding_apply_of_mem hr hh).symm

private theorem routeOfOpposite_subset (e : G.PlantEdge S) (he : ¬ (G.tail e.val ∈ S ∧ G.head e.val ∈ S)) :
    (routeOfOpposite hr paths cut e he).edges ⊆ Subtype.val '' (paths ⟨e.val, cut_on_crossing e he⟩).edges := by
  classical
  have hsupport : insert (paths ⟨e.val, cut_on_crossing e he⟩).last.val
      (paths ⟨e.val, cut_on_crossing e he⟩).trimmedEdges ⊆
      Subtype.val '' (paths ⟨e.val, cut_on_crossing e he⟩).edges := fun _ h =>
    (paths ⟨e.val, cut_on_crossing e he⟩).mem_trimmed_or_cut h
  by_cases ht : G.tail e.val ∈ S
  · simpa only [routeOfOpposite, dif_pos ht, Route.copy_edges, Route.reverse, Route.acrossCut] using hsupport
  · simpa only [routeOfOpposite, dif_neg ht, Route.copy_edges, Route.acrossCut] using hsupport

/-- Menger routes in the opposite shore give the grounding of a retained
shore in the original graph. -/
noncomputable def ofOppositeRoutes (disjoint : Pairwise (fun e f => Disjoint (paths e).edges (paths f).edges)) :
    G.CutGrounding hr where
  route := routeOfOpposite hr paths cut
  disjoint := by
    intro e f he hf hne
    rw [Set.disjoint_left]
    intro a ha hb
    obtain ⟨x, hx, rfl⟩ := routeOfOpposite_subset hr paths cut e he ha
    obtain ⟨y, hy, heq⟩ := routeOfOpposite_subset hr paths cut f hf hb
    obtain rfl : y = x := Subtype.ext heq
    have hcut : (⟨e.val, cut_on_crossing e he⟩ : (G.cut ∅ S : Finset E)) ≠ ⟨f.val, cut_on_crossing f hf⟩ :=
      by
        intro h
        have heq : e.val = f.val := congrArg (fun z : (G.cut ∅ S : Finset E) => z.val) h
        exact hne (Subtype.ext heq)
    exact Set.disjoint_left.mp (disjoint hcut) hx hy

/-- The terminal edge at a retained vertex is the original physical edge.
At the planted root it is the first edge of the opposite-shore path. -/
theorem ofOppositeRoutes_endEdges
    (disjoint : Pairwise (fun e f => Disjoint (paths e).edges (paths f).edges))
    (loopless : G.Loopless) (e : G.PlantEdge S) :
    (∀ x : S, (G.planted S).Incident e (some x) →
      ((ofOppositeRoutes hr paths cut disjoint).immersion loopless).endEdge e (some x) = e.val) ∧
    ∀ he : (G.planted S).Incident e none,
      ((ofOppositeRoutes hr paths cut disjoint).immersion loopless).endEdge e none =
        (paths ⟨e.val, cut_on_crossing e (by have := Route.incident_none.mp he; tauto)⟩).first.val := by
  classical
  let f := (ofOppositeRoutes hr paths cut disjoint).immersion loopless
  have crossed (hi : ¬ (G.tail e.val ∈ S ∧ G.head e.val ∈ S)) :
      (f.route e).edges =
        insert (paths ⟨e.val, cut_on_crossing e hi⟩).last.val
          (paths ⟨e.val, cut_on_crossing e hi⟩).trimmedEdges := by
    dsimp only [f, CutGrounding.immersion]
    rw [dif_neg hi]
    change (routeOfOpposite hr paths cut e hi).edges = _
    by_cases ht : G.tail e.val ∈ S
    · simp only [routeOfOpposite, dif_pos ht, Route.copy_edges, Route.reverse, Route.acrossCut]
    · simp only [routeOfOpposite, dif_neg ht, Route.copy_edges, Route.acrossCut]
  constructor
  · intro x hx
    apply (f.contact_eq_endEdge (G.planted_loopless loopless S) (x := some x) ?_
      (Route.incident_some.mp hx)).symm
    by_cases hi : G.tail e.val ∈ S ∧ G.head e.val ∈ S
    · dsimp only [f, CutGrounding.immersion]
      rw [dif_pos hi, Route.copy_edges]
      rfl
    · rw [crossed hi]
      exact Set.mem_insert_iff.mpr (Or.inl (cut ⟨e.val, cut_on_crossing e hi⟩).symm)
  · intro he
    have hi : ¬ (G.tail e.val ∈ S ∧ G.head e.val ∈ S) := by
      have := Route.incident_none.mp he
      tauto
    let p := paths ⟨e.val, cut_on_crossing e hi⟩
    apply (f.contact_eq_endEdge (G.planted_loopless loopless S) (x := none) ?_
      (Route.incident_some.mp p.first_inc)).symm
    rw [crossed hi]
    change p.first.val ∈ insert p.last.val p.trimmedEdges
    by_cases eq : p.first = p.last
    · exact Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val eq))
    · exact Set.mem_insert_of_mem _ ⟨p.first, ⟨p.first_mem, eq⟩, rfl⟩

end CutGrounding

/-- A minimum cut has a grounding at the specified vertex on the other
shore. -/
theorem exists_cutGrounding_of_minimum_cut [Finite V] (hr : r ∉ S) {u : V} (hu : u ∈ S)
    (minimum : ∀ T : Set V, r ∈ T → u ∉ T → (G.cut ∅ S).card ≤ (G.cut ∅ T).card) :
    Nonempty (G.CutGrounding hr) := by
  classical
  let center : ↥(Sᶜ : Set V) := ⟨r, hr⟩
  letI : Fintype ↥(Sᶜ : Set V) := Fintype.ofFinite _
  letI : Fintype (G.PlantEdge Sᶜ) := by
    change Fintype {e // G.tail e ∈ Sᶜ ∨ G.head e ∈ Sᶜ}
    exact Fintype.ofFinite _
  have hv : u ∉ Sᶜ := fun h => h hu
  have hmin (T : Set V) (ht : center.val ∈ T) (hs : u ∉ T) : (G.cut ∅ Sᶜ).card ≤ (G.cut ∅ T).card := by
    rw [cut_compl]
    exact minimum T ht hs
  obtain ⟨paths, hcut, disjoint⟩ := planted_cut_routes (G := G) (S := Sᶜ) center (G.planted_cut_bound center hv hmin)
  let rename : (G.cut ∅ S : Finset E) → (G.cut ∅ Sᶜ : Finset E) := fun e => ⟨e.val, by simpa only [cut_compl] using e.property⟩
  have injective : Function.Injective rename := fun _ _ h =>
    Subtype.ext (show _ from congrArg (fun x : (G.cut ∅ Sᶜ : Finset E) => x.val) h)
  exact ⟨CutGrounding.ofOppositeRoutes hr (fun e => paths (rename e)) (fun e => hcut (rename e))
    (fun _ _ h => disjoint (injective.ne h))⟩

/-- The retained side of a minimum cut strongly immerses in the original
graph. An opposite shore vertex of the cut becomes the image of its root. -/
theorem planted_immerses_of_minimum_cut [Finite V] (hG : G.Loopless) (hr : r ∉ S) {u : V} (hu : u ∈ S)
    (minimum : ∀ T : Set V, r ∈ T → u ∉ T → (G.cut ∅ S).card ≤ (G.cut ∅ T).card) :
    (G.planted S).StrongImmersion G :=
  (G.exists_cutGrounding_of_minimum_cut hr hu minimum).map (fun ground => ground.immersion hG)

omit [Fintype E] in
@[simp] theorem CutGrounding.immersion_vertex {hr : r ∉ S} (ground : G.CutGrounding hr)
    (loopless : G.Loopless) : (ground.immersion loopless).vertex = plantEmbedding hr := rfl

end ImmersionAssembly.Multigraph
