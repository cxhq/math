import ConsolidationExpansion
import Packing
import Renaming

namespace ImmersionAssembly.Multigraph

variable {V E A : Type*} {G : Multigraph V E} [Fintype E]

namespace Renaming

variable {W F : Type*} {H : Multigraph W F} [Fintype F] (f : G.Renaming H)

private theorem cut_mem_iff (S : Set W) (e : E) :
    f.edge e ∈ H.cut ∅ S ↔ e ∈ G.cut ∅ (f.vertex ⁻¹' S) := by
  simp only [mem_cut, Set.notMem_empty, f.tail, f.head, Set.mem_preimage]

private def cutEquiv (S : Set W) : (G.cut ∅ (f.vertex ⁻¹' S) : Finset E) ≃ (H.cut ∅ S : Finset F) where
  toFun e := ⟨f.edge e.val, (f.cut_mem_iff S e.val).mpr e.property⟩
  invFun e := ⟨f.edge.symm e.val, by
    apply (f.cut_mem_iff S _).mp
    simpa only [Equiv.apply_symm_apply] using e.property⟩
  left_inv e := Subtype.ext (f.edge.symm_apply_apply e.val)
  right_inv e := Subtype.ext (f.edge.apply_symm_apply e.val)

theorem cut_card (S : Set W) :
    (H.cut ∅ S).card = (G.cut ∅ (f.vertex ⁻¹' S)).card := by
  simpa only [Fintype.card_coe] using (Fintype.card_congr (f.cutEquiv S)).symm

end Renaming

/-- Pulling a torso cut back along the consolidation map preserves each
physical edge of the cut. -/
noncomputable def torso_cut_equiv (π : V → A) [Fintype (G.TorsoEdge π)] (S : Set A) :
    ((G.torso π).cut ∅ S : Finset (G.TorsoEdge π)) ≃ (G.cut ∅ (π ⁻¹' S) : Finset E) where
  toFun e := ⟨e.val.val, by
    have h := (G.torso π).mem_cut.mp e.property
    exact G.mem_cut.mpr ⟨Set.notMem_empty _, Set.notMem_empty _, h.2.2⟩⟩
  invFun e := by
    have h := (G.mem_cut.mp e.property).2.2
    have hcross : π (G.tail e) ≠ π (G.head e) := fun he => h (by simp only [Set.mem_preimage, he])
    exact ⟨⟨e.val, hcross⟩, (G.torso π).mem_cut.mpr ⟨Set.notMem_empty _, Set.notMem_empty _, h⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem torso_cut_card (π : V → A) [Fintype (G.TorsoEdge π)] (S : Set A) :
    ((G.torso π).cut ∅ S).card = (G.cut ∅ (π ⁻¹' S)).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (G.torso_cut_equiv π S)

/-- Two fibers containing vertices that cannot be separated by a cut smaller
than `k` have the same cut bound in the torso. -/
theorem torso_cut_bound (π : V → A) [Fintype (G.TorsoEdge π)] {u v : V} {k : ℕ}
    (linked : ∀ S : Set V, u ∈ S → v ∉ S → k ≤ (G.cut ∅ S).card)
    (S : Set A) (hu : π u ∈ S) (hv : π v ∉ S) : k ≤ ((G.torso π).cut ∅ S).card := by
  rw [G.torso_cut_card π S]
  exact linked (π ⁻¹' S) hu hv

/-- A minimum cut separating two vertices of a connected graph has a
connected shore on the side of the first vertex. -/
theorem reaches_in_minimum_shore {u v : V} {S : Set V}
    (hu : u ∈ S) (hv : v ∉ S) (connected : ∀ x y, G.Reaches Set.univ x y)
    (minimal : ∀ T : Set V, u ∈ T → v ∉ T → (G.cut ∅ S).card ≤ (G.cut ∅ T).card) :
    ∀ x ∈ S, G.Reaches {e | G.tail e ∈ S ∧ G.head e ∈ S} u x := by
  classical
  let inside : Set E := {e | G.tail e ∈ S ∧ G.head e ∈ S}
  let C : Set V := {x | G.Reaches inside u x}
  have sub : C ⊆ S := by
    intro x h
    change G.Reaches inside u x at h
    induction h with
    | refl => exact hu
    | tail _ step _ =>
      obtain ⟨e, he, hj⟩ := step
      rcases hj with ⟨_, hh⟩ | ⟨ht, _⟩
      · exact hh ▸ he.2
      · exact ht ▸ he.1
  have close (e : E) (he : e ∈ inside) : G.tail e ∈ C ↔ G.head e ∈ C := by
    have reach : G.Reaches inside (G.tail e) (G.head e) := Reaches.single he (Or.inl ⟨rfl, rfl⟩)
    exact ⟨fun h => h.trans reach, fun h => h.trans reach.symm⟩
  have cutSub : G.cut ∅ C ⊆ G.cut ∅ S := by
    intro e he
    have hc := (G.mem_cut.mp he).2.2
    rw [G.mem_cut]
    refine ⟨Set.notMem_empty _, Set.notMem_empty _, ?_⟩
    intro hs
    by_cases h : G.tail e ∈ S
    · exact hc (close e ⟨h, hs.mp h⟩)
    · exact hc ⟨fun hn => (h (sub hn)).elim, fun hn => (h (hs.mpr (sub hn))).elim⟩
  intro x hx
  change x ∈ C
  by_contra h
  have hD : x ∈ S \ C := ⟨hx, h⟩
  obtain ⟨e, _, he⟩ := (connected x v).hits_cut hD (fun h => hv h.1)
  have expose := (G.mem_cut.mp he).2.2
  simp only [Set.mem_sdiff] at expose
  have ht : G.tail e ∈ C → G.tail e ∈ S := fun hmem => sub hmem
  have hh : G.head e ∈ C → G.head e ∈ S := fun hmem => sub hmem
  have hclose : G.tail e ∈ S → G.head e ∈ S → (G.tail e ∈ C ↔ G.head e ∈ C) :=
    fun hg hj => close e ⟨hg, hj⟩
  have crosses : ¬ (G.tail e ∈ S ↔ G.head e ∈ S) := by
    by_cases ha : G.tail e ∈ S <;> by_cases hb : G.head e ∈ S <;> tauto
  have uncut : G.tail e ∈ C ↔ G.head e ∈ C := by tauto
  have heS : e ∈ G.cut ∅ S := G.mem_cut.mpr ⟨Set.notMem_empty _, Set.notMem_empty _, crosses⟩
  have heC : e ∉ G.cut ∅ C := fun hmem => (G.mem_cut.mp hmem).2.2 uncut
  have strict : G.cut ∅ C ⊂ G.cut ∅ S :=
    Finset.ssubset_iff_subset_ne.mpr ⟨cutSub, fun heq => heC (heq.symm ▸ heS)⟩
  exact (not_le_of_gt (Finset.card_lt_card strict)) (minimal C Reaches.refl (fun h => hv (sub h)))


/-- Consolidating the complement of a shore keeps every edge of any cut
pulled back from the planted graph. -/
noncomputable def planted_cut_equiv (S : Set V) [Fintype (G.PlantEdge S)] (T : Set (Option S)) :
    ((G.planted S).cut ∅ T : Finset (G.PlantEdge S)) ≃ (G.cut ∅ (plantVertex S ⁻¹' T) : Finset E) where
  toFun e := ⟨e.val.val, by
    have h := (G.planted S).mem_cut.mp e.property
    exact G.mem_cut.mpr ⟨Set.notMem_empty _, Set.notMem_empty _, h.2.2⟩⟩
  invFun e := by
    classical
    have h := (G.mem_cut.mp e.property).2.2
    have hretained : G.tail e ∈ S ∨ G.head e ∈ S := by
      by_contra! hstay
      exact h (by simp only [Set.mem_preimage, Route.plant_none.mpr hstay.1, Route.plant_none.mpr hstay.2])
    exact ⟨⟨e.val, hretained⟩, (G.planted S).mem_cut.mpr ⟨Set.notMem_empty _, Set.notMem_empty _, h⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem planted_cut_card (S : Set V) [Fintype (G.PlantEdge S)] (T : Set (Option S)) :
    ((G.planted S).cut ∅ T).card = (G.cut ∅ (plantVertex S ⁻¹' T)).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (G.planted_cut_equiv S T)

/-- A lower bound for cuts separating a shore vertex from an exterior
vertex persists after replacing the exterior by the planted root. -/
theorem planted_cut_bound {S : Set V} [Fintype (G.PlantEdge S)] (center : S) {outside : V} (ho : outside ∉ S)
    {k : ℕ} (linked : ∀ T : Set V, center.val ∈ T → outside ∉ T → k ≤ (G.cut ∅ T).card)
    (T : Set (Option S)) (hcs : some center ∈ T) (hroot : none ∉ T) : k ≤ ((G.planted S).cut ∅ T).card := by
  rw [G.planted_cut_card S T]
  apply linked (plantVertex S ⁻¹' T)
  · change plantVertex S center.val ∈ T
    simpa only [Route.plant_some.mpr rfl] using hcs
  · change plantVertex S outside ∉ T
    simpa only [Route.plant_none.mpr ho] using hroot


omit [Fintype E] in
/-- Consolidation preserves reachability at the images of both ends. -/
theorem Reaches.planted {S : Set V} {T : Set E} {u v : V} (h : G.Reaches T u v) :
    (G.planted S).Reaches Set.univ (plantVertex S u) (plantVertex S v) := by
  classical
  apply h.substitute (plantVertex S)
  intro e _
  by_cases he : G.tail e ∈ S ∨ G.head e ∈ S
  · exact Reaches.single (Set.mem_univ (⟨e, he⟩ : G.PlantEdge S)) (Or.inl ⟨rfl, rfl⟩)
  · have hh := not_or.mp he
    rw [Route.plant_none.mpr hh.1, Route.plant_none.mpr hh.2]
    exact Reaches.refl

omit [Fintype E] in
/-- The planted graph of a proper shore of a connected graph is connected. -/
theorem planted_connected {S : Set V} {r : V} (hr : r ∉ S)
    (connected : ∀ u v, G.Reaches Set.univ u v) (x y : Option S) :
    (G.planted S).Reaches Set.univ x y := by
  have lifts (z : Option S) : plantVertex S (plantEmbedding hr z) = z := by
    cases z with
    | none => exact Route.plant_none.mpr hr
    | some z => exact Route.plant_some.mpr rfl
  simpa only [lifts] using (connected (plantEmbedding hr x) (plantEmbedding hr y)).planted (S := S)

omit [Fintype E] in
/-- A planted graph stays loopless because a retained shore vertex is never
identified with any other vertex. -/
theorem planted_loopless (hG : G.Loopless) (S : Set V) : (G.planted S).Loopless := by
  intro e he
  rcases e.property with ht | hh
  · have htail : (G.planted S).tail e = some ⟨G.tail e.val, ht⟩ := Route.plant_some.mpr rfl
    exact hG e.val (Route.plant_some.mp (he.symm.trans htail)).symm
  · have hhead : (G.planted S).head e = some ⟨G.head e.val, hh⟩ := Route.plant_some.mpr rfl
    exact hG e.val (Route.plant_some.mp (he.trans hhead))

omit [Fintype E] in
/-- Planted consolidation preserves the degree at every retained vertex. -/
theorem planted_shore_degree (S : Set V) (x : S) :
    Nat.card {e : G.PlantEdge S // (G.planted S).Incident e (some x)} =
      Nat.card {e : E // G.Incident e x.val} := by
  let eqv : {e : G.PlantEdge S // (G.planted S).Incident e (some x)} ≃ {e : E // G.Incident e x.val} :=
    { toFun := fun e => ⟨e.val.val, Route.incident_some.mp e.property⟩
      invFun := fun e => by
        let he : G.tail e.val ∈ S ∨ G.head e.val ∈ S := e.property.elim
          (fun h => Or.inl (h.symm ▸ x.property)) (fun h => Or.inr (h.symm ▸ x.property))
        exact ⟨⟨e.val, he⟩, Route.incident_some.mpr e.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr eqv

/-- Its only new vertex has degree equal to the order of the cut. -/
theorem planted_root_degree (S : Set V) :
    Nat.card {e : G.PlantEdge S // (G.planted S).Incident e none} = (G.cut ∅ S).card := by
  classical
  let q : {e : G.PlantEdge S // (G.planted S).Incident e none} ≃ (G.cut ∅ S : Finset E) :=
    { toFun := fun e => ⟨e.val.val, by
        have hs := e.val.property
        have hr := Route.incident_none.mp e.property
        exact G.mem_cut.mpr ⟨Set.notMem_empty _, Set.notMem_empty _, by tauto⟩⟩
      invFun := fun e => by
        have hc := (G.mem_cut.mp e.property).2.2
        have hs : G.tail e.val ∈ S ∨ G.head e.val ∈ S := by tauto
        have hr : G.tail e.val ∉ S ∨ G.head e.val ∉ S := by tauto
        exact ⟨⟨e.val, hs⟩, Route.incident_none.mpr hr⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr q).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))


/-- Consolidating a shore before forming a torso is equivalent to
consolidating the corresponding larger fibers of the original graph.
The renaming leaves every surviving physical edge identity in place. -/
noncomputable def planted_torso_renaming (G : Multigraph V E) (S : Set V) (π : Option S → A) :
    ((G.planted S).torso π).Renaming (G.torso (π ∘ plantVertex S)) where
  vertex := Equiv.refl A
  edge :=
    { toFun := fun e => ⟨e.val.val, e.property⟩
      invFun := fun e => by
        classical
        have hs : G.tail e.val ∈ S ∨ G.head e.val ∈ S := by
          by_contra! h
          exact e.property (by
            change π (plantVertex S (G.tail e.val)) = π (plantVertex S (G.head e.val))
            rw [Route.plant_none.mpr h.1, Route.plant_none.mpr h.2])
        exact ⟨⟨e.val, hs⟩, e.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  tail _ := rfl
  head _ := rfl

omit [Fintype E] in
/-- A side of a planted tree edge that avoids the planted root has the
same shore after the contracted complement is put back. -/
theorem plant_side_pullback (S : Set V) (T : Set (Option S)) (hr : none ∉ T) :
    plantVertex S ⁻¹' T = {x | ∃ hx : x ∈ S, some ⟨x, hx⟩ ∈ T} := by
  classical
  ext x
  by_cases hx : x ∈ S
  · have hπ : plantVertex S x = some ⟨x, hx⟩ := Route.plant_some.mpr rfl
    simp only [Set.mem_preimage, Set.mem_setOf_eq, hπ]
    exact ⟨fun h => ⟨hx, h⟩, fun h => h.choose_spec⟩
  · simp only [Set.mem_preimage, Set.mem_setOf_eq, Route.plant_none.mpr hx]
    exact ⟨fun h => (hr h).elim, fun h => (hx h.choose).elim⟩

end ImmersionAssembly.Multigraph
