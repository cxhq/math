import MultistarPacking

namespace ImmersionAssembly.Multigraph

open Finset

variable {V E : Type*} {G : Multigraph V E} {c : V} {q size k : ℕ} {site : Fin q ↪ V}

/-- A vertex that cannot be separated from a distinct vertex by a cut of
size less than `k` has at least `k` incident physical edges. -/
theorem incident_card_ge_of_linkage [Fintype E] {u v : V} (different : u ≠ v)
    (linkage : ∀ S : Set V, u ∈ S → v ∉ S → k ≤ (G.cut ∅ S).card) :
    k ≤ Nat.card {e : E // G.Incident e v} := by
  classical
  let S : Set V := {v}ᶜ
  have size := linkage S different (by simp [S])
  let names : (G.cut ∅ S : Finset E) ↪ {e : E // G.Incident e v} :=
    ⟨fun e => ⟨e.val, by
      have h := (G.mem_cut.mp e.property).2.2
      simp only [S, Set.mem_compl_iff, Set.mem_singleton_iff] at h
      unfold Incident
      tauto⟩, fun _ _ h => Subtype.ext (congrArg (fun e : {e : E // G.Incident e v} => e.val) h)⟩
  exact size.trans (by simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
    Nat.card_le_card_of_injective names names.injective)

namespace TerminalFan

private theorem contacts_terminal (F : G.TerminalFan c site size k) (outside : c ∉ Set.range site)
    {i : Fin size} {j : Fin q} {e : E} (uses : e ∈ (F.routes i).edges) (touches : G.Incident e (site j)) :
    F.endpoint i = j ∧ (F.routes i).last = e := by
  have branch : site j ∈ insert c (Set.range site) := Set.mem_insert_of_mem _ (Set.mem_range_self _)
  rcases (F.routes i).contacts uses branch touches with ⟨eq, _⟩ | ⟨eq, last⟩
  · exact (outside ⟨j, eq⟩).elim
  · exact ⟨(site.injective eq).symm, last.symm⟩

private theorem exists_unused_edge [Fintype E] (F : G.TerminalFan c site size k)
    (outside : c ∉ Set.range site) {j : Fin q}
    (heavy : k < Nat.card {e : E // G.Incident e (site j)}) :
    ∃ e, G.Incident e (site j) ∧ ∀ i, e ∉ (F.routes i).edges := by
  classical
  by_contra! h
  let fiber := {i : Fin size // F.endpoint i = j}
  have existsRoute (e : {e : E // G.Incident e (site j)}) :
      ∃ i : fiber, (F.routes i.val).last = e.val := by
    obtain ⟨i, hi⟩ := h e.val e.property
    obtain ⟨endpoint, last⟩ := F.contacts_terminal outside hi e.property
    exact ⟨⟨i, endpoint⟩, last⟩
  let pick (e : {e : E // G.Incident e (site j)}) := (existsRoute e).choose
  have inj : Function.Injective pick := by
    intro e f eq
    apply Subtype.ext
    exact (existsRoute e).choose_spec.symm.trans
      ((congrArg (fun i : fiber => (F.routes i.val).last) eq).trans (existsRoute f).choose_spec)
  have bound : Nat.card fiber ≤ k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact F.capacity_le j
  exact (not_lt_of_ge ((Nat.card_le_card_of_injective pick inj).trans bound)) heavy

private theorem incident_pair_unique {e : E} {u v w : V} (uv : u ≠ v) (wv : w ≠ v)
    (hu : G.Incident e u) (hv : G.Incident e v) (hw : G.Incident e w) : u = w := by
  rcases hv with first | last
  · have eq₁ := hu.resolve_left (fun h => uv (h.symm.trans first))
    have eq₂ := hw.resolve_left (fun h => wv (h.symm.trans first))
    exact eq₁.symm.trans eq₂
  · have eq₁ := hu.resolve_right (fun h => uv (h.symm.trans last))
    have eq₂ := hw.resolve_right (fun h => wv (h.symm.trans last))
    exact eq₁.symm.trans eq₂

private def oneArmPerSelectedRay (F : G.TerminalFan c site size k) {r : ℕ} (h : 1 ≤ k)
    (ray : Fin r ↪ Fin q) (chosen : Fin r ↪ Fin size)
    (endpoint : ∀ i, F.endpoint (chosen i) = ray i) : G.TerminalFan c (ray.trans site) r k where
  endpoint := id
  routes := fun i => by
    let p := (F.routes (chosen i)).copy rfl (congrArg site (endpoint i))
    have branches : insert c (Set.range (ray.trans site)) ⊆ insert c (Set.range site) := by
      apply Set.insert_subset_insert
      rintro _ ⟨j, rfl⟩
      exact ⟨ray j, rfl⟩
    exact { p with contacts := fun {_ _} he hx hi => p.contacts he (branches hx) hi }
  disjoint := fun _ _ neq => by
    simpa only [Route.copy_edges] using F.disjoint (chosen.injective.ne neq)
  capacity_le := by
    classical
    intro j
    have singleton : Finset.univ.filter (fun i : Fin r => id i = j) = {j} := by ext i; simp
    rw [singleton, Finset.card_singleton]
    exact h

/-- Restrict a well-behaved fan to its used rays of host degree `k`.
Unused edges at higher-degree rays charge distinct incidences at these
degree-`k` rays, giving the magnitude estimate in Lemma 9. -/
theorem light_ray_restriction [Fintype E] (F : G.TerminalFan c site size k)
    (positive : 1 ≤ k) (outside : c ∉ Set.range site)
    (degreeLower : ∀ j ∈ Finset.univ.image F.endpoint, k ≤ Nat.card {e : E // G.Incident e (site j)})
    (unusedContact : ∀ e : E, (∀ i, e ∉ (F.routes i).edges) →
      ∃ j ∈ Finset.univ.image F.endpoint,
        Nat.card {f : E // G.Incident f (site j)} = k ∧ G.Incident e (site j)) :
    ∃ (r : ℕ) (ray : Fin r ↪ Fin q), size ≤ (k * (k + 1)) * r ∧
      (∀ j, Nat.card {e : E // G.Incident e (site (ray j))} = k) ∧
      Nonempty (G.TerminalFan c (ray.trans site) r k) := by
  classical
  let used := Finset.univ.image F.endpoint
  let degree (j : Fin q) := Nat.card {e : E // G.Incident e (site j)}
  let light := used.filter (fun j => degree j = k)
  let heavy := used \ light
  have heavyDegree (j : ↑heavy) : k < degree j.val := by
    obtain ⟨member, notLight⟩ := Finset.mem_sdiff.mp j.property
    refine lt_of_le_of_ne (degreeLower _ member) ?_
    exact fun eq => notLight (Finset.mem_filter.mpr ⟨member, eq.symm⟩)
  have unexpected (j : ↑heavy) := F.exists_unused_edge outside (heavyDegree j)
  choose edge touch unused using unexpected
  choose target targetUsed targetDegree targetTouch using fun j : ↑heavy => unusedContact (edge j) (unused j)
  let charged : (↑heavy : Type) → Σ j : (↑light : Type), {e : E // G.Incident e (site j.val)} :=
    fun j => ⟨⟨target j, Finset.mem_filter.mpr ⟨targetUsed j, targetDegree j⟩⟩, ⟨edge j, targetTouch j⟩⟩
  have injective : Function.Injective charged := by
    intro a b equal
    have eqTarget : target a = target b := congrArg (fun z => z.1.val) equal
    have eqEdge : edge a = edge b := congrArg (fun z => z.2.val) equal
    have neq (j : ↑heavy) : site j.val ≠ site (target j) := by
      intro eq
      have h := site.injective eq
      exact (ne_of_gt (heavyDegree j)) (h.symm ▸ targetDegree j)
    apply Subtype.ext
    apply site.injective
    exact incident_pair_unique (neq a) (eqTarget.symm ▸ neq b) (touch a) (targetTouch a)
      (eqEdge.symm ▸ touch b)
  have heavyBound : heavy.card ≤ light.card * k := by
    have h := Nat.card_le_card_of_injective charged injective
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_eq_fintype_card, Fintype.card_sigma] at h
    have summand (j : ↑light) : Fintype.card {e : E // G.Incident e (site j.val)} = k := by
      rw [← Nat.card_eq_fintype_card]
      exact (Finset.mem_filter.mp j.property).2
    simpa [summand] using h
  have card : heavy.card + light.card = used.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have estimate : used.card ≤ light.card * (k + 1) := by
    rw [Nat.mul_succ]
    omega
  let ordering := (Fintype.equivFinOfCardEq (Fintype.card_coe light)).symm
  let ray := ordering.toEmbedding.trans (Function.Embedding.subtype (· ∈ light))
  have selected (i : Fin light.card) : ∃ f, F.endpoint f = ray i := by
    have h := (Finset.mem_filter.mp (ordering i).property).1
    obtain ⟨f, _, eq⟩ := Finset.mem_image.mp h
    exact ⟨f, eq⟩
  choose selectedRoute endpoint using selected
  let chosen : Fin light.card ↪ Fin size := ⟨selectedRoute,
    fun i j eq => ray.injective ((endpoint i).symm.trans ((congrArg F.endpoint eq).trans (endpoint j)))⟩
  refine ⟨light.card, ray, ?_, fun j => (Finset.mem_filter.mp (ordering j).property).2,
    ⟨F.oneArmPerSelectedRay positive ray chosen endpoint⟩⟩
  calc
    size ≤ used.card * k := F.magnitude_le_cutoff
    _ ≤ (light.card * (k + 1)) * k := Nat.mul_le_mul_right k estimate
    _ = (k * (k + 1)) * light.card := by ac_rfl

end TerminalFan
end ImmersionAssembly.Multigraph
