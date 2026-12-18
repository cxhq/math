import CliqueFan
import DvorakWollanSeparators
import MultistarLightRays
import MultistarLowCuts
import MultistarReduction
import MultistarReroute
import ConsolidationSplit

namespace ImmersionAssembly.Multigraph

variable {V E : Type*} {G : Multigraph V E}

private def edgeRestriction (G : Multigraph V E) (keep : Finset E) : Multigraph V (↑keep) :=
  ⟨fun e => G.ends e.val⟩

private def edgeRestrictionInclusion (G : Multigraph V E) (keep : Finset E) (hl : G.Loopless) :
    (edgeRestriction G keep).Immersion G where
  vertex := Function.Embedding.refl V
  route e := Route.single (e := e.val) (Or.inl ⟨rfl, rfl⟩) (hl e.val)
  disjoint := fun _ _ h => Set.disjoint_singleton.mpr (fun eq => h (Subtype.ext eq))

private noncomputable def edgeRestrictionCut [Fintype E] [DecidableEq E] (G : Multigraph V E)
    (keep : Finset E) (S : Set V) :
    ↑((edgeRestriction G keep).cut ∅ S) ≃ ↑(G.cut ∅ S ∩ keep) where
  toFun e := ⟨e.val.val, Finset.mem_inter.mpr ⟨G.mem_cut.mpr ((edgeRestriction G keep).mem_cut.mp e.property),
    e.val.property⟩⟩
  invFun e :=
    let m := Finset.mem_inter.mp e.property
    ⟨⟨e.val, m.2⟩, (edgeRestriction G keep).mem_cut.mpr (G.mem_cut.mp m.1)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def Route.edgeRestriction {use : Finset E} {B : Set V} {x y : V} (p : G.Route B x y)
    (sub : p.edges ⊆ (↑use : Set E)) : (edgeRestriction G use).Route B x y where
  distinct := p.distinct
  edges := {e | e.val ∈ p.edges}
  first := ⟨p.first, sub p.first_mem⟩
  last := ⟨p.last, sub p.last_mem⟩
  first_mem := p.first_mem
  last_mem := p.last_mem
  first_inc := p.first_inc
  last_inc := p.last_inc
  reaches := p.reaches.substitute id fun e he =>
    Reaches.single (e := (⟨e, sub he⟩ : ↑use)) he (Or.inl ⟨rfl, rfl⟩)
  contacts := fun {_ _} used branch inc =>
    (p.contacts used branch inc).imp (fun h => ⟨h.1, Subtype.ext h.2⟩) (fun h => ⟨h.1, Subtype.ext h.2⟩)

private theorem Reaches.planted_on_edges {S : Set V} {T : Set E} {u v : V} (h : G.Reaches T u v) :
    (G.planted S).Reaches {e | e.val ∈ T} (plantVertex S u) (plantVertex S v) := by
  classical
  apply h.substitute (plantVertex S)
  intro e used
  by_cases retained : G.tail e ∈ S ∨ G.head e ∈ S
  · exact Reaches.single (e := (⟨e, retained⟩ : G.PlantEdge S)) used (Or.inl ⟨rfl, rfl⟩)
  · have deleted := not_or.mp retained
    rw [Route.plant_none.mpr deleted.1, Route.plant_none.mpr deleted.2]
    exact Reaches.refl

namespace TerminalFan

open Finset

variable [Fintype E] {c : V} {q size k : ℕ} {site : Fin q ↪ V}

/-- Choose a smallest physical edge set that keeps the fan and the required
terminal linkage. Every retained edge outside the fan is on a tight terminal
cut in the retained graph. -/
theorem exists_minimal_support [DecidableEq E] (F : G.TerminalFan c site size k)
    (linked : ∀ (j : Fin q) (S : Set V), c ∈ S → site j ∉ S → k ≤ (G.cut ∅ S).card) :
    ∃ support : Finset E,
      (∀ i, (F.routes i).edges ⊆ (↑support : Set E)) ∧
      (∀ (j : Fin q) (S : Set V), c ∈ S → site j ∉ S → k ≤ (G.cut ∅ S ∩ support).card) ∧
      ∀ e ∈ support, (∀ i, e ∉ (F.routes i).edges) →
        ∃ (j : Fin q) (S : Set V), c ∈ S ∧ site j ∉ S ∧ e ∈ G.cut ∅ S ∧ (G.cut ∅ S ∩ support).card = k := by
  classical
  let valid (support : Finset E) :=
    (∀ i, (F.routes i).edges ⊆ (↑support : Set E)) ∧
      ∀ (j : Fin q) (S : Set V), c ∈ S → site j ∉ S → k ≤ (G.cut ∅ S ∩ support).card
  let choices := (univ : Finset (Finset E)).filter valid
  have every : univ ∈ choices := mem_filter.mpr ⟨mem_univ _, fun _ _ _ => mem_univ _, by simpa using linked⟩
  obtain ⟨support, candidate, minimal⟩ := exists_min_image choices card ⟨univ, every⟩
  obtain ⟨keeps, enough⟩ := (mem_filter.mp candidate).2
  refine ⟨support, keeps, enough, ?_⟩
  intro e he unused
  by_contra noTightCut
  have viable : support.erase e ∈ choices := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_, ?_⟩
    · intro i f used
      exact mem_erase.mpr ⟨fun h => unused i (h ▸ used), keeps i used⟩
    · intro j S hc ht
      have afterErase : G.cut ∅ S ∩ support.erase e = (G.cut ∅ S ∩ support).erase e := by
        ext f
        simp only [mem_inter, mem_erase]
        tauto
      rw [afterErase]
      by_cases crossing : e ∈ G.cut ∅ S
      · rw [card_erase_of_mem (mem_inter.mpr ⟨crossing, he⟩)]
        have greater : k < (G.cut ∅ S ∩ support).card :=
          lt_of_le_of_ne (enough j S hc ht) (fun h => noTightCut ⟨j, S, hc, ht, crossing, h.symm⟩)
        omega
      · have excluded : e ∉ G.cut ∅ S ∩ support := fun h => crossing (mem_inter.mp h).1
        rw [erase_eq_of_notMem excluded]
        exact enough j S hc ht
  have small := minimal _ viable
  rw [card_erase_of_mem he] at small
  have positive := card_pos.mpr ⟨e, he⟩
  omega

/-- Contract a shore complement across a cut of size at most the terminal
capacity. Truncating each arm at its first projected terminal preserves
the number of arms. -/
theorem exists_planted [Finite V] (F : G.TerminalFan c site size k) {S : Set V}
    (hc : c ∈ S) (outside : c ∉ Set.range site) (cutBound : (G.cut ∅ S).card ≤ k) :
    ∃ (r : ℕ) (term : Fin r ↪ Option S), Set.range term = plantVertex S '' Set.range site ∧
      Nonempty ((G.planted S).TerminalFan (plantVertex S c) term size k) := by
  classical
  let H := G.planted S
  let center := plantVertex S c
  let B := plantVertex S '' Set.range site
  have injective_on {x y : V} (hx : x ∈ S) (eq : plantVertex S x = plantVertex S y) : x = y := by
    have retained : plantVertex S x = some ⟨x, hx⟩ := Route.plant_some.mpr rfl
    rw [retained] at eq
    exact (Route.plant_some.mp eq.symm).symm
  have centerOutside : center ∉ B := by
    rintro ⟨_, ⟨j, rfl⟩, eq⟩
    exact outside ⟨j, (injective_on hc eq.symm).symm⟩
  letI : Fintype B := Fintype.ofFinite B
  let r := Fintype.card B
  let enumerate : Fin r ≃ B := (Fintype.equivFin B).symm
  let term : Fin r ↪ Option S := enumerate.toEmbedding.trans (Function.Embedding.subtype (· ∈ B))
  have range_term : Set.range term = B := by
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      exact (enumerate j).property
    · intro hz
      obtain ⟨j, eq⟩ := enumerate.surjective ⟨z, hz⟩
      exact ⟨j, congrArg Subtype.val eq⟩
  have first_contact (i : Fin size) : ∃ z ∈ B, H.Reaches
      ({e | e.val ∈ (F.routes i).edges} ∩ H.remaining (B \ {z}) ∅) center z :=
    H.reaches_first_contact centerOutside ⟨site (F.endpoint i), ⟨_, rfl⟩, rfl⟩
      (F.routes i).reaches.planted_on_edges
  choose target inB reaches using first_contact
  have distinct (i : Fin size) : center ≠ target i := fun eq => centerOutside (eq ▸ inB i)
  choose route stays using fun i => (reaches i).exists_route (distinct i)
  let endpoint (i : Fin size) := enumerate.symm ⟨target i, inB i⟩
  have endpoint_eq (i : Fin size) : target i = term (endpoint i) :=
    (congrArg Subtype.val (enumerate.apply_symm_apply ⟨target i, inB i⟩)).symm
  have contacts (i : Fin size) {e : G.PlantEdge S} {v : Option S} (used : e ∈ (route i).edges)
      (branch : v ∈ insert center (Set.range term)) (incident : H.Incident e v) :
      (v = center ∧ e = (route i).first) ∨ (v = target i ∧ e = (route i).last) := by
    apply (route i).contacts used _ incident
    rcases branch with rfl | hv
    · exact Set.mem_insert _ _
    · have hB := range_term ▸ hv
      by_cases last : v = target i
      · exact Set.mem_insert_of_mem _ last
      · exact ((stays i used).2.2 v ⟨hB, last⟩ incident).elim
  let newRoute (i : Fin size) : H.Route (insert center (Set.range term)) center (target i) :=
    { route i with contacts := fun _ _ => contacts i }
  refine ⟨r, term, range_term, ⟨⟨endpoint, fun i => (newRoute i).copy rfl (endpoint_eq i), ?_, ?_⟩⟩⟩
  · intro i j ij
    simp only [Route.copy_edges]
    exact Set.disjoint_left.mpr fun e hi hj => Set.disjoint_left.mp (F.disjoint ij)
      (stays i hi).1 (stays j hj).1
  · intro j
    have same (i : Fin size) (hi : endpoint i = j) : target i = term j := (endpoint_eq i).trans (congrArg term hi)
    by_cases root : term j = none
    · let source := univ.filter (fun i => endpoint i = j)
      let cutEdge (i : ↑source) : ↑(G.cut ∅ S) := ⟨(route i.val).last.val, by
        have assigned := (mem_filter.mp i.property).2
        have hnone := same i.val assigned |>.trans root
        have incident : (G.planted S).Incident (route i.val).last none := by
          simpa only [← hnone] using (route i.val).last_inc
        have crossing := Route.incident_none.mp incident
        have retained := (route i.val).last.property
        exact G.mem_cut.mpr ⟨Set.notMem_empty _, Set.notMem_empty _, by tauto⟩⟩
      have injective : Function.Injective cutEdge := by
        intro i l eq
        by_contra different
        have unequal : i.val ≠ l.val := fun h => different (Subtype.ext h)
        have hl := (stays l.val (route l.val).last_mem).1
        exact Set.disjoint_left.mp (F.disjoint unequal) (stays i.val (route i.val).last_mem).1
          ((congrArg Subtype.val eq).symm ▸ hl)
      have size_le := Fintype.card_le_of_injective cutEdge injective
      exact (by simpa only [Fintype.card_coe] using size_le : source.card ≤ (G.cut ∅ S).card).trans cutBound
    · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp root
      obtain ⟨_, ⟨a, rfl⟩, hx⟩ := show term j ∈ B from (enumerate j).property
      have phase : plantVertex S (site a) = some z := hx.trans hz
      have value : site a = z.val := Route.plant_some.mp phase
      apply (Finset.card_le_card ?_).trans (F.capacity_le a)
      intro i hi
      have targetEq : target i = some z := (same i (mem_filter.mp hi).2).trans hz
      have hit : H.Incident (route i).last (some z) := targetEq ▸ (route i).last_inc
      have contact := (F.routes i).contacts (stays i (route i).last_mem).1
        (Set.mem_insert_of_mem _ (show z.val ∈ Set.range site from ⟨a, value⟩)) (Route.incident_some.mp hit)
      have eq : F.endpoint i = a := by
        rcases contact with first | last
        · exact (outside ⟨a, value.trans first.1⟩).elim
        · exact site.injective (last.1.symm.trans value.symm)
      exact mem_filter.mpr ⟨mem_univ _, eq⟩

/-- Contracting away a tight terminal cut retains the fan and the cut
connectivity and yields a graph that strongly immerses in the original. -/
theorem exists_planted_of_tight_cut [Finite V] (F : G.TerminalFan c site size k) {S : Set V}
    [Fintype (G.PlantEdge S)]
    (loopless : G.Loopless) (hc : c ∈ S) (outside : c ∉ Set.range site)
    (terminalOutside : ∃ j, site j ∉ S) (tight : (G.cut ∅ S).card = k)
    (linked : ∀ (j : Fin q) (T : Set V), c ∈ T → site j ∉ T → k ≤ (G.cut ∅ T).card) :
    ∃ (r : ℕ) (term : Fin r ↪ Option S), Set.range term = plantVertex S '' Set.range site ∧
      (∀ (j : Fin r) (T : Set (Option S)), plantVertex S c ∈ T → term j ∉ T → k ≤ ((G.planted S).cut ∅ T).card) ∧
      Nonempty ((G.planted S).TerminalFan (plantVertex S c) term size k) ∧
      ∃ M : (G.planted S).Immersion G, M.vertex (plantVertex S c) = c ∧
        M.vertex '' Set.range term ⊆ Set.range site := by
  obtain ⟨j, hj⟩ := terminalOutside
  have minCut (T : Set V) (ht : site j ∈ T) (off : c ∉ T) : (G.cut ∅ S).card ≤ (G.cut ∅ T).card := by
    rw [tight, ← G.cut_compl T]
    exact linked j Tᶜ off (not_not_intro ht)
  obtain ⟨ground⟩ := G.exists_cutGrounding_of_minimum_cut hj hc minCut
  obtain ⟨r, term, same, fan⟩ := F.exists_planted hc outside tight.le
  refine ⟨r, term, same, ?_, fan, ground.immersion loopless, ?_, ?_⟩
  · intro i T cent missing
    have existsTerminal : term i ∈ plantVertex S '' Set.range site := same ▸ ⟨i, rfl⟩
    obtain ⟨_, ⟨a, rfl⟩, ea⟩ := existsTerminal
    rw [G.planted_cut_card S T]
    exact linked a _ cent (fun h => missing (ea ▸ h))
  · rw [CutGrounding.immersion_vertex, plantEmbedding_apply_of_mem hj hc]
  · rw [CutGrounding.immersion_vertex, same]
    rintro _ ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, rfl⟩
    by_cases ha : site a ∈ S
    · rw [plantEmbedding_apply_of_mem hj ha]
      exact ⟨a, rfl⟩
    · rw [plantEmbedding_apply_of_notMem hj ha]
      exact ⟨j, rfl⟩

omit [Fintype E] in
/-- A uniform fan in the contracted graph lifts to the original center and
to the corresponding original terminals. -/
theorem lift_uniform_of_tight_cut {S : Set V} {r : ℕ} {term : Fin r ↪ Option S}
    {t : ℕ} (chosen : Fin t ↪ Fin r)
    (M : (G.planted S).Immersion G) (center : M.vertex (plantVertex S c) = c)
    (rays : M.vertex '' Set.range term ⊆ Set.range site)
    (fan : (G.planted S).UniformTerminalFan (plantVertex S c) (chosen.trans term) k) :
    ∃ ray : Fin t ↪ Fin q, Nonempty (G.UniformTerminalFan c (ray.trans site) k) := by
  classical
  have hit (i : Fin t) : ∃ j, site j = M.vertex (term (chosen i)) :=
    rays ⟨term (chosen i), ⟨chosen i, rfl⟩, rfl⟩
  choose pick eq using hit
  let ray : Fin t ↪ Fin q := ⟨pick, fun a b h => chosen.injective (term.injective (M.vertex.injective
    ((eq a).symm.trans ((congrArg site h).trans (eq b)))))⟩
  let relative := M.relativeOn Set.univ
  have sameSite : (chosen.trans term).trans relative.vertex = ray.trans site := by
    ext i
    exact (eq i).symm
  refine ⟨ray, ?_⟩
  rw [← center, ← sameSite]
  exact ⟨relative.liftUniformTerminalFan fan (Set.subset_univ _)⟩

end TerminalFan
end ImmersionAssembly.Multigraph

namespace ImmersionAssembly.Multigraph.TerminalFan

universe u v

variable {V : Type u} {E : Type v} [Finite V] [Fintype E] {G : Multigraph V E}
  {c : V} {q size k : ℕ} {site : Fin q ↪ V}

/-- Structural consequences of minimality under strong reductions which
preserve the center, the terminal subset and a lower bound on fan magnitude. -/
theorem tight_cut_properties_of_minimal {magnitude : ℕ}
    (fan : G.TerminalFan c site magnitude k) (enough : size ≤ magnitude)
    (hloop : G.Loopless) (hk : 3 ≤ k) (xOutside : c ∉ Set.range site)
    (hlinked : ∀ (j : Fin q) (S : Set V), c ∈ S → site j ∉ S → k ≤ (G.cut ∅ S).card)
    (minimal : ∀ {W : Type u} {D : Type v} [Finite W] [Fintype D]
      (H : Multigraph W D) (x : W) {r : ℕ} (term : Fin r ↪ W),
      H.Loopless → x ∉ Set.range term →
      (∀ (j : Fin r) (S : Set W), x ∈ S → term j ∉ S → k ≤ (H.cut ∅ S).card) →
      (∃ n ≥ size, Nonempty (H.TerminalFan x term n k)) →
      ∀ I : H.Immersion G, I.vertex x = c → I.vertex '' Set.range term ⊆ Set.range site →
        Nat.card V + Fintype.card E ≤ Nat.card W + Fintype.card D) :
    (∀ (S : Set V), c ∈ S → (∃ z, z ∉ S) → 3 ≤ (G.cut ∅ S).card) ∧
    (∀ (j : Fin q) (S : Set V), c ∈ S → site j ∉ S → (G.cut ∅ S).card = k → Sᶜ = {site j}) ∧
    (∀ (r : ℕ) (select : Fin r ↪ Fin q) n, size ≤ n →
      ∀ F : G.TerminalFan c (select.trans site) n k, ∀ e, (∀ i, e ∉ (F.routes i).edges) →
      ∃ i : Fin n, G.Incident e (site (select (F.endpoint i))) ∧
        Nat.card {f // G.Incident f (site (select (F.endpoint i)))} = k) := by
  classical
  let W := V
  let D := E
  let H := G
  let x := c
  let r := q
  let term := site
  let F := fan
  have threeConnected (S : Set W) (center : x ∈ S) (proper : ∃ z, z ∉ S) :
      3 ≤ (H.cut ∅ S).card := by
    by_contra! small
    obtain ⟨low⟩ := H.exists_lowCutReduction hloop hk hlinked ⟨S, center, proper, small⟩
    letI : Fintype W := Fintype.ofFinite W
    letI : Fintype low.retained := Fintype.ofFinite _
    letI : Fintype low.Edge := low.edgeFintype
    have smaller : Nat.card low.retained < Nat.card W := by
      simpa only [Nat.card_eq_fintype_card] using low.vertex_card_lt
    have lower := minimal low.graph low.center low.site low.loopless (low.center_outside xOutside)
      low.linked_cut ⟨magnitude, enough, ⟨low.projectFan F⟩⟩ low.immersion (low.inclusion low.center) (by
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨j, (low.inclusion (low.site j)).symm⟩)
    have fewerEdges := low.edge_card_le
    change Nat.card low.retained < Nat.card V at smaller
    change Fintype.card low.Edge ≤ Fintype.card E at fewerEdges
    omega
  have isolates (j : Fin r) (S : Set W) (xIn : x ∈ S) (away : term j ∉ S)
      (tight : (H.cut ∅ S).card = k) : Sᶜ = {term j} := by
    apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr away)
    intro z hz
    change z = term j
    by_contra different
    letI : Fintype W := Fintype.ofFinite W
    letI : Fintype S := Fintype.ofFinite S
    letI : Fintype (↑(Sᶜ : Set W)) := Fintype.ofFinite _
    letI : Fintype (H.PlantEdge S) := by
      change Fintype {e : D // H.tail e ∈ S ∨ H.head e ∈ S}
      exact Fintype.ofFinite _
    have two : 2 ≤ Fintype.card (↑(Sᶜ : Set W)) := by
      let a : (↑(Sᶜ : Set W)) := ⟨z, hz⟩
      let b : (↑(Sᶜ : Set W)) := ⟨term j, away⟩
      exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨a, b, fun h => different (congrArg Subtype.val h)⟩⟩
    have card : Fintype.card S + Fintype.card (↑(Sᶜ : Set W)) = Fintype.card W := by
      rw [← Fintype.card_sum]
      exact Fintype.card_congr (Equiv.Set.sumCompl S)
    have smaller : Nat.card (Option S) < Nat.card W := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]
      omega
    have noExtraEdges := Fintype.card_le_of_injective (fun e : H.PlantEdge S => e.val) Subtype.val_injective
    obtain ⟨s, reducedTerms, _, reducedLinked, reducedFan, M, reducedCenter, reducedRays⟩ :=
      F.exists_planted_of_tight_cut hloop xIn xOutside ⟨j, away⟩ tight hlinked
    have reducedOutside : plantVertex S x ∉ Set.range reducedTerms := by
      intro hit
      exact xOutside (reducedCenter ▸ reducedRays ⟨_, hit, rfl⟩)
    have lower := minimal (H.planted S) (plantVertex S x) reducedTerms
      (H.planted_loopless hloop S) reducedOutside reducedLinked ⟨magnitude, enough, reducedFan⟩
      M reducedCenter reducedRays
    change Nat.card (Option S) < Nat.card V at smaller
    change Fintype.card (H.PlantEdge S) ≤ Fintype.card E at noExtraEdges
    omega
  refine ⟨threeConnected, isolates, ?_⟩
  intro r' select n large alternative e unused
  obtain ⟨a, ray, active, usedRay, originalIndex, originalEdges⟩ := alternative.exists_active_restriction
  obtain ⟨keep, carries, linkedKeep, tightIfUnused⟩ :=
    active.exists_minimal_support (fun j => hlinked (select (ray j)))
  let restricted := edgeRestriction H keep
  have count : Fintype.card (↑keep) = keep.card := Fintype.card_coe _
  have hrestricted : restricted.Loopless := fun e => hloop e.val
  let newFan : restricted.TerminalFan x (ray.trans (select.trans term)) n k := by
    refine ⟨active.endpoint, fun i => (active.routes i).edgeRestriction (carries i),
      ?_, active.capacity_le⟩
    intro i j ij
    exact Set.disjoint_left.mpr fun f hi hj =>
      Set.disjoint_left.mp (active.disjoint ij) (show f.val ∈ _ from hi) hj
  let inclusion := edgeRestrictionInclusion H keep hloop
  have preservesCut (j : Fin a) (S : Set W) (center : x ∈ S)
      (endpoint : (ray.trans (select.trans term)) j ∉ S) : k ≤ (restricted.cut ∅ S).card := by
    have cut := Fintype.card_congr (edgeRestrictionCut H keep S)
    simp only [Fintype.card_coe] at cut
    change k ≤ (restricted.cut ∅ S).card
    rw [cut]
    exact linkedKeep j S center endpoint
  have lower := minimal restricted x (ray.trans (select.trans term)) hrestricted (by
      rintro ⟨j, hj⟩
      exact xOutside ⟨select (ray j), hj⟩)
    preservesCut ⟨n, large, ⟨newFan⟩⟩ inclusion rfl (by
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨select (ray j), rfl⟩)
  have full : keep = Finset.univ := by
    have atMost := Finset.card_le_univ keep
    exact Finset.eq_univ_of_card keep (by omega)
  obtain ⟨j, S, center, endpoint, crossing, tight⟩ := tightIfUnused e (by simp [full])
    (fun i => (originalEdges i).symm ▸ unused i)
  obtain ⟨i, hi⟩ := usedRay j
  have original : ray j = alternative.endpoint i := (congrArg ray hi).symm.trans (originalIndex i)
  rw [full, Finset.inter_univ] at tight
  have singleton := isolates (select (ray j)) S center endpoint tight
  let endVertex := term (select (ray j))
  have cut : H.cut ∅ {endVertex} = H.cut ∅ S := by rw [← singleton, H.cut_compl]
  have incident (f : D) : f ∈ H.cut ∅ ({endVertex} : Set W) ↔ H.Incident f endVertex := by
    have distinct := hloop f
    rw [H.mem_cut]
    constructor
    · rintro ⟨_, _, cross⟩
      by_cases ht : H.tail f = endVertex
      · exact Or.inl ht
      · right
        by_contra hh
        exact cross ⟨fun h => (ht h).elim, fun h => (hh h).elim⟩
    · intro one
      refine ⟨Set.notMem_empty _, Set.notMem_empty _, fun eq => ?_⟩
      rcases one with ht | hh
      · exact distinct (ht.trans (eq.mp ht).symm)
      · exact distinct ((eq.mpr hh).trans hh.symm)
  let edges : ↑(H.cut ∅ ({endVertex} : Set W)) ≃ {f // H.Incident f endVertex} :=
    Equiv.subtypeEquivRight incident
  have degree : Nat.card {f // H.Incident f endVertex} = k := calc
    _ = Nat.card ↑(H.cut ∅ ({endVertex} : Set W)) := (Nat.card_congr edges).symm
    _ = (H.cut ∅ ({endVertex} : Set W)).card := Nat.card_eq_fintype_card.trans (Fintype.card_coe _)
    _ = k := by rw [cut, tight]
  refine ⟨i, ?_⟩
  rw [← original]
  exact ⟨(incident e).mp (cut.symm ▸ crossing), degree⟩

/-- Choose a three-edge-connected strong reduction in which every tight
center-to-terminal cut isolates the separated terminal and every unused edge
touches a degree-k terminal. The fan retains at least its original magnitude. -/
theorem exists_tight_cut_reduced (fan : G.TerminalFan c site size k) (loopless : G.Loopless)
    (hk : 3 ≤ k) (outside : c ∉ Set.range site)
    (linked : ∀ (j : Fin q) (S : Set V), c ∈ S → site j ∉ S → k ≤ (G.cut ∅ S).card) :
    ∃ (W : Type u) (D : Type v) (_ : Finite W) (_ : Fintype D) (H : Multigraph W D)
      (x : W) (q' : ℕ) (term : Fin q' ↪ W), H.Loopless ∧ x ∉ Set.range term ∧
      (∀ (j : Fin q') (S : Set W), x ∈ S → term j ∉ S → k ≤ (H.cut ∅ S).card) ∧
      (∀ (S : Set W), x ∈ S → (∃ z, z ∉ S) → 3 ≤ (H.cut ∅ S).card) ∧
      (∀ (j : Fin q') (S : Set W), x ∈ S → term j ∉ S → (H.cut ∅ S).card = k → Sᶜ = {term j}) ∧
      (∃ magnitude ≥ size, Nonempty (H.TerminalFan x term magnitude k)) ∧
      (∀ (r' : ℕ) (select : Fin r' ↪ Fin q') magnitude, size ≤ magnitude →
        ∀ F : H.TerminalFan x (select.trans term) magnitude k, ∀ e, (∀ i, e ∉ (F.routes i).edges) →
        ∃ i : Fin magnitude, H.Incident e (term (select (F.endpoint i))) ∧
          Nat.card {f // H.Incident f (term (select (F.endpoint i)))} = k) ∧
      ∃ I : H.Immersion G, I.vertex x = c ∧ I.vertex '' Set.range term ⊆ Set.range site := by
  classical
  let valid (n : ℕ) :=
    ∃ (W : Type u) (D : Type v) (_ : Finite W) (_ : Fintype D) (H : Multigraph W D)
      (x : W) (q' : ℕ) (term : Fin q' ↪ W), Nat.card W + Fintype.card D = n ∧ H.Loopless ∧ x ∉ Set.range term ∧
      (∀ (j : Fin q') (S : Set W), x ∈ S → term j ∉ S → k ≤ (H.cut ∅ S).card) ∧
      (∃ magnitude ≥ size, Nonempty (H.TerminalFan x term magnitude k)) ∧
      ∃ I : H.Immersion G, I.vertex x = c ∧ I.vertex '' Set.range term ⊆ Set.range site
  have existsValid : ∃ n, valid n := by
    refine ⟨Nat.card V + Fintype.card E, V, E, ‹Finite V›, ‹Fintype E›, G, c, q, site, rfl,
      loopless, outside, linked, ⟨size, le_rfl, ⟨fan⟩⟩, Immersion.refl G loopless, rfl, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  obtain ⟨W, D, finite, fintype, H, x, r, term, order, hloop, xOutside, hlinked, ⟨magnitude, enough, ⟨F⟩⟩, I, hx, hrays⟩ :=
    Nat.find_spec existsValid
  have smaller {U : Type u} {B : Type v} [Finite U] [Fintype B]
      (K : Multigraph U B) (y : U) {s : ℕ} (ends : Fin s ↪ U)
      (kloop : K.Loopless) (off : y ∉ Set.range ends)
      (klinked : ∀ (j : Fin s) (S : Set U), y ∈ S → ends j ∉ S → k ≤ (K.cut ∅ S).card)
      (witness : ∃ n ≥ size, Nonempty (K.TerminalFan y ends n k))
      (J : K.Immersion H) (hy : J.vertex y = x) (images : J.vertex '' Set.range ends ⊆ Set.range term) :
      Nat.card W + Fintype.card D ≤ Nat.card U + Fintype.card B := by
    rw [order]
    apply Nat.find_min' existsValid
    refine ⟨U, B, inferInstance, inferInstance, K, y, s, ends, rfl, kloop, off, klinked, witness,
      J.trans I hloop, ?_, ?_⟩
    · change I.vertex (J.vertex y) = c
      rw [hy, hx]
    · rintro _ ⟨z, hz, rfl⟩
      exact hrays ⟨J.vertex z, images ⟨z, hz, rfl⟩, rfl⟩
  obtain ⟨three, tight, support⟩ := F.tight_cut_properties_of_minimal enough hloop hk xOutside hlinked smaller
  exact ⟨W, D, finite, fintype, H, x, r, term, hloop, xOutside, hlinked, three, tight,
    ⟨magnitude, enough, ⟨F⟩⟩, support, I, hx, hrays⟩

/-- Restrict to light rays, then reduce again before maximizing the arm
count and minimizing total length. Every retained terminal is active and
has graph degree exactly the capacity. -/
theorem exists_saturated_light_reduction (fan : G.TerminalFan c site size k) (loopless : G.Loopless)
    (hk : 3 ≤ k) (outside : c ∉ Set.range site)
    (linked : ∀ (j : Fin q) (S : Set V), c ∈ S → site j ∉ S → k ≤ (G.cut ∅ S).card) :
    ∃ (W : Type u) (D : Type v) (_ : Finite W) (_ : Fintype D) (H : Multigraph W D)
      (x : W) (r : ℕ) (term : Fin r ↪ W) (magnitude : ℕ) (F : H.WalkTerminalFan x term magnitude k),
      H.Loopless ∧ x ∉ Set.range term ∧ size ≤ (k * (k + 1)) * magnitude ∧
      (∀ j, Nat.card {e // H.Incident e (term j)} = k) ∧
      (∀ (j : Fin r) (S : Set W), x ∈ S → term j ∉ S → k ≤ (H.cut ∅ S).card) ∧
      Function.Surjective (fun i => (F.arm i).1) ∧
      (∀ other : H.WalkTerminalFan x term magnitude k, F.length ≤ other.length) ∧
      (∀ e, (∀ i, e ∉ (F.arm i).2.edges) → ¬ H.Incident e x) ∧
      (∀ e, (∀ i, e ∉ (F.arm i).2.edges) → ∃ j, H.Incident e (term j)) ∧
      ∃ I : H.Immersion G, I.vertex x = c ∧ I.vertex '' Set.range term ⊆ Set.range site := by
  obtain ⟨W, D, _, _, H, x, r, terminal, hloop, xOutside, hlinked, _, _,
    ⟨magnitude, enough, ⟨F⟩⟩, support, I, centerImage, terminalImages⟩ :=
    fan.exists_tight_cut_reduced loopless hk outside linked
  have degreeLower (j : Fin r) : k ≤ Nat.card {e // H.Incident e (terminal j)} :=
    H.incident_card_ge_of_linkage (fun eq => xOutside ⟨j, eq.symm⟩) (hlinked j)
  have unusedLight (e : D) (unused : ∀ i, e ∉ (F.routes i).edges) :
      ∃ j ∈ Finset.univ.image F.endpoint,
        Nat.card {f // H.Incident f (terminal j)} = k ∧ H.Incident e (terminal j) := by
    obtain ⟨i, atRay, degree⟩ := support r (Function.Embedding.refl _) magnitude enough F e unused
    exact ⟨F.endpoint i, Finset.mem_image_of_mem _ (Finset.mem_univ _), degree, atRay⟩
  obtain ⟨p, rays, light, degrees, ⟨restricted⟩⟩ := F.light_ray_restriction (by omega) xOutside
    (fun j _ => degreeLower j) unusedLight
  have xOff : x ∉ Set.range (rays.trans terminal) := fun ⟨j, hj⟩ => xOutside ⟨rays j, hj⟩
  obtain ⟨U, B, _, _, K, y, s, ends, kloop, yOutside, klinked, _, _,
    ⟨m, lower, ⟨F'⟩⟩, ksupport, J, center', rays'⟩ :=
    restricted.exists_tight_cut_reduced hloop hk xOff (fun j => hlinked (rays j))
  have degrees' (j : Fin s) : Nat.card {e // K.Incident e (ends j)} = k := by
    have lowerDegree := K.incident_card_ge_of_linkage (fun eq => yOutside ⟨j, eq.symm⟩) (klinked j)
    obtain ⟨i, eq⟩ := rays' ⟨ends j, ⟨j, rfl⟩, rfl⟩
    have atMost := J.incident_card_le (ends j)
    have deg := degrees i
    change terminal (rays i) = J.vertex (ends j) at eq
    rw [← eq, deg] at atMost
    exact le_antisymm atMost lowerDegree
  obtain ⟨n, nlower, l, ray, best, active, smallest, saturated⟩ :=
    WalkTerminalFan.exists_shortest_saturated F' yOutside (by
      intro a pick ksize sufficient other e unused
      obtain ⟨i, incident, degree⟩ := ksupport a pick ksize (lower.trans sufficient) other e unused
      exact ⟨other.endpoint i, incident, degree.le⟩)
  have degreeCount : size ≤ (k * (k + 1)) * n :=
    enough.trans (light.trans (Nat.mul_le_mul_left _ (lower.trans nlower)))
  have chosenOutside : y ∉ Set.range (ray.trans ends) := fun ⟨j, hj⟩ => yOutside ⟨ray j, hj⟩
  refine ⟨U, B, inferInstance, inferInstance, K, y, l, ray.trans ends, n, best, kloop, chosenOutside,
    degreeCount, fun j => degrees' (ray j), fun j => klinked (ray j), active, smallest, saturated,
    ?_, J.trans I hloop, ?_, ?_⟩
  · intro e unused
    obtain ⟨i, incident, _⟩ := ksupport l ray n (lower.trans nlower) (best.toTerminalFan chosenOutside) e unused
    exact ⟨(best.arm i).1, incident⟩
  · change I.vertex (J.vertex y) = c
    rw [center', centerImage]
  · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    obtain ⟨a, ha⟩ := rays' ⟨ends (ray j), ⟨ray j, rfl⟩, rfl⟩
    exact terminalImages ⟨terminal (rays a), ⟨rays a, rfl⟩, congrArg I.vertex ha⟩

end ImmersionAssembly.Multigraph.TerminalFan
