import ConsolidationSplit
import MultistarReduction

namespace ImmersionAssembly.Multigraph

variable {U F : Type*} {P : Multigraph (Option U) F}

private def someEmbedding (U : Type*) : U ↪ Option U :=
  ⟨some, fun _ _ h => Option.some.inj h⟩

private def Route.throughNone {a b : U} {e f : F}
    (first : P.Joins e (some a) none) (last : P.Joins f none (some b))
    (different : a ≠ b) : P.Route (Set.range (someEmbedding U)) (some a) (some b) where
  distinct := fun h => different (Option.some.inj h)
  edges := {e, f}
  first := e
  last := f
  first_mem := Set.mem_insert _ _
  last_mem := Set.mem_insert_of_mem _ rfl
  first_inc := first.left
  last_inc := last.right
  reaches := (Reaches.single (Set.mem_insert _ _) first).trans
    (Reaches.single (Set.mem_insert_of_mem _ rfl) last)
  contacts := by
    rintro g _ hg ⟨x, rfl⟩ hi
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact Or.inl ⟨(first.incident_iff.mp hi).resolve_right (Option.some_ne_none _), rfl⟩
    · obtain rfl := Set.mem_singleton_iff.mp hg
      exact Or.inr ⟨(last.incident_iff.mp hi).resolve_left (Option.some_ne_none _), rfl⟩

private theorem joins_none_of_incident {e : F} (hl : P.Loopless) (he : P.Incident e none) :
    ∃ a : U, P.Joins e (some a) none := by
  rcases he with ht | hh
  · cases h : P.head e with
    | none => exact (hl e (ht.trans h.symm)).elim
    | some a => exact ⟨a, Or.inr ⟨ht, h⟩⟩
  · cases h : P.tail e with
    | none => exact (hl e (h.trans hh.symm)).elim
    | some a => exact ⟨a, Or.inl ⟨h, hh⟩⟩

private theorem merge_root_discards {a : U} {e : F} (he : P.Joins e (some a) none) :
    (P.tail e).getD a = (P.head e).getD a := by
  rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;> simp [ht, hh]

private def suppressRootRoute (a : U) (f : F)
    (base : P.Joins f (some a) none) (e : F) (x y : Option U)
    (ht : P.tail e = x) (hh : P.head e = y) (hne : x.getD a ≠ y.getD a) :
    P.Route (Set.range (someEmbedding U)) (some (x.getD a)) (some (y.getD a)) := by
  cases x <;> cases y
  · exact (hne rfl).elim
  · exact Route.throughNone base (Or.inl ⟨ht, hh⟩) hne
  · exact Route.throughNone (Or.inl ⟨ht, hh⟩) base.symm hne
  · exact Route.single (Or.inl ⟨ht, hh⟩) (fun h => hne (Option.some.inj h))

private theorem suppressRootRoute_support {a : U} {f : F}
    (base : P.Joins f (some a) none) (e : F) (x y : Option U)
    (ht : P.tail e = x) (hh : P.head e = y) (hne : x.getD a ≠ y.getD a)
    {g : F} (hg : g ∈ (suppressRootRoute a f base e x y ht hh hne).edges) :
    g = e ∨ (g = f ∧ P.Incident e none) := by
  cases x <;> cases y
  · exact (hne rfl).elim
  · simpa [suppressRootRoute, Route.throughNone, Incident, ht, or_comm] using hg
  · simpa [suppressRootRoute, Route.throughNone, Incident, hh] using hg
  · exact Or.inl (by simpa [suppressRootRoute, Route.single] using hg)

private theorem incident_eq_if_two [Fintype F] {f e g : F}
    (degree : Nat.card {i // P.Incident i none} ≤ 2)
    (hf : P.Incident f none) (he : P.Incident e none) (hg : P.Incident g none)
    (hfe : f ≠ e) (hfg : f ≠ g) : e = g := by
  classical
  by_contra heg
  let C : Finset {i // P.Incident i none} := {⟨f, hf⟩, ⟨e, he⟩, ⟨g, hg⟩}
  have hcard : C.card = 3 := by
    simp [C, hfe, hfg, heg]
  letI : Fintype {i // P.Incident i none} := Fintype.ofFinite _
  have bound := Finset.card_le_univ C
  rw [← Nat.card_eq_fintype_card, hcard] at bound
  omega

private noncomputable def suppressRootImmersionWithEdge [Fintype F] (a : U) (f : F)
    (base : P.Joins f (some a) none) (degree : Nat.card {i // P.Incident i none} ≤ 2) :
    (P.torso (fun o => o.getD a)).Immersion P where
  vertex := someEmbedding U
  route e := suppressRootRoute a f base e.val _ _ rfl rfl e.property
  disjoint := by
    intro e g different
    rw [Set.disjoint_left]
    intro i hi hj
    have hfe : f ≠ e.val := fun h => e.property (h ▸ merge_root_discards base)
    have hfg : f ≠ g.val := fun h => g.property (h ▸ merge_root_discards base)
    rcases suppressRootRoute_support base e.val _ _ rfl rfl e.property hi with h | ⟨h, he⟩ <;>
      rcases suppressRootRoute_support base g.val _ _ rfl rfl g.property hj with h' | ⟨h', hg⟩
    · exact different (Subtype.ext (h.symm.trans h'))
    · exact hfe (h'.symm.trans h)
    · exact hfg (h.symm.trans h')
    · exact different (Subtype.ext (incident_eq_if_two degree base.right he hg hfe hfg))

private def suppressIsolatedRoute (a : U) (isolated : ∀ f, ¬ P.Incident f none)
    (e : F) (x y : Option U) (ht : P.tail e = x) (hh : P.head e = y)
    (hne : x.getD a ≠ y.getD a) :
    P.Route (Set.range (someEmbedding U)) (some (x.getD a)) (some (y.getD a)) := by
  cases x
  · exact (isolated _ (Or.inl ht)).elim
  cases y
  · exact (isolated _ (Or.inr hh)).elim
  exact Route.single (Or.inl ⟨ht, hh⟩) (fun h => hne (Option.some.inj h))

private theorem suppressIsolatedRoute_edges (a : U) (isolated : ∀ f, ¬ P.Incident f none)
    (e : F) (x y : Option U) (ht : P.tail e = x) (hh : P.head e = y)
    (hne : x.getD a ≠ y.getD a) : (suppressIsolatedRoute a isolated e x y ht hh hne).edges = {e} := by
  cases x
  · exact (isolated _ (Or.inl ht)).elim
  cases y
  · exact (isolated _ (Or.inr hh)).elim
  rfl

/-- A vertex of degree at most two can be removed by merging it into the
retained endpoint of one of its incident edges. The remaining torso edges
lift disjointly and avoid every other retained vertex. -/
theorem exists_suppressRoot [Fintype F] [Nonempty U] (hl : P.Loopless)
    (degree : Nat.card {i // P.Incident i none} ≤ 2) :
    ∃ a : U, ∃ I : (P.torso (fun o => o.getD a)).Immersion P,
      I.vertex = someEmbedding U ∧
      ((∃ f, P.Joins f (some a) none) ∨ ∀ f, ¬ P.Incident f none) := by
  classical
  by_cases incident : ∃ f, P.Incident f none
  · obtain ⟨f, hf⟩ := incident
    obtain ⟨a, ha⟩ := joins_none_of_incident hl hf
    exact ⟨a, suppressRootImmersionWithEdge a f ha degree, rfl, Or.inl ⟨f, ha⟩⟩
  · let a : U := Classical.choice inferInstance
    have isolated (f : F) : ¬ P.Incident f none := fun h => incident ⟨f, h⟩
    let I : (P.torso (fun o => o.getD a)).Immersion P :=
      { vertex := someEmbedding U
        route := fun e => suppressIsolatedRoute a isolated e.val _ _ rfl rfl e.property
        disjoint := ?_ }
    refine ⟨a, I, rfl, Or.inr isolated⟩
    intro e g different
    change Disjoint (suppressIsolatedRoute a isolated e.val _ _ rfl rfl e.property).edges
      (suppressIsolatedRoute a isolated g.val _ _ rfl rfl g.property).edges
    rw [suppressIsolatedRoute_edges, suppressIsolatedRoute_edges, Set.disjoint_singleton]
    exact fun h => different (Subtype.ext h)

private def suppressedEdges (a : U) (support : Set F) : Set (P.TorsoEdge (fun o => o.getD a)) :=
  {e | e.val ∈ support ∧ (P.Incident e.val none → ∃ f ∈ support, P.Joins f (some a) none)}

private theorem getD_eq_of_ne_none (a b : U) {o : Option U} (h : o ≠ none) :
    o.getD a = o.getD b := by
  cases o
  · exact (h rfl).elim
  · rfl

private theorem suppressed_reaches [Fintype F] (hl : P.Loopless) (a : U)
    (degree : Nat.card {i // P.Incident i none} ≤ 2)
    (anchor : (∃ f, P.Joins f (some a) none) ∨ ∀ f, ¬ P.Incident f none)
    {support : Set F} {u v : U} (reach : P.Reaches support (some u) (some v)) :
    (P.torso (fun o => o.getD a)).Reaches (suppressedEdges a support) u v := by
  classical
  by_cases usedAnchor : ∃ f ∈ support, P.Joins f (some a) none
  · apply reach.substitute (fun o => o.getD a)
    intro e used
    by_cases same : (P.tail e).getD a = (P.head e).getD a
    · rw [same]
      exact Reaches.refl
    · exact Reaches.single (e := ⟨e, same⟩) ⟨used, fun _ => usedAnchor⟩ (Or.inl ⟨rfl, rfl⟩)
  · have mergeAway (b : U) (noCut : ∀ e ∈ support, P.Incident e none →
        (P.tail e).getD b = (P.head e).getD b) :
        (P.torso (fun o => o.getD a)).Reaches (suppressedEdges a support) u v := by
      apply reach.substitute (fun o => o.getD b)
      intro e used
      by_cases boundary : P.Incident e none
      · rw [noCut e used boundary]
        exact Reaches.refl
      · have tail : (P.tail e).getD b = (P.tail e).getD a :=
          getD_eq_of_ne_none b a (fun h => boundary (Or.inl h))
        have head : (P.head e).getD b = (P.head e).getD a :=
          getD_eq_of_ne_none b a (fun h => boundary (Or.inr h))
        rw [tail, head]
        by_cases same : (P.tail e).getD a = (P.head e).getD a
        · rw [same]
          exact Reaches.refl
        · exact Reaches.single (e := ⟨e, same⟩) ⟨used, fun h => (boundary h).elim⟩
            (Or.inl ⟨rfl, rfl⟩)
    by_cases noActive : ∃ e ∈ support, P.Incident e none
    · obtain ⟨e, he, hie⟩ := noActive
      obtain ⟨b, hb⟩ := joins_none_of_incident hl hie
      obtain ⟨f, hf⟩ := anchor.resolve_right (fun h => h e hie)
      have notUsed : f ∉ support := fun h => usedAnchor ⟨f, h, hf⟩
      apply mergeAway b
      intro g hg hig
      have eq := incident_eq_if_two degree hf.right hig hie
        (fun h => notUsed (h.symm ▸ hg)) (fun h => notUsed (h.symm ▸ he))
      exact eq ▸ merge_root_discards hb
    · exact mergeAway a (fun e he hi => (noActive ⟨e, he, hi⟩).elim)

private theorem suppressed_contact (a : U) {support : Set F} {x : U}
    {e : P.TorsoEdge (fun o => o.getD a)} (used : e ∈ suppressedEdges a support)
    (inc : (P.torso (fun o => o.getD a)).Incident e x) :
    ∃ f ∈ support, P.Incident f (some x) := by
  have atOption {o : Option U} (eq : o.getD a = x) : o = some x ∨ (o = none ∧ x = a) := by
    cases o <;> simp_all
  have next (incident : P.Incident e.val (some x) ∨ (P.Incident e.val none ∧ x = a)) :
      ∃ f ∈ support, P.Incident f (some x) := by
    rcases incident with h | ⟨h, rfl⟩
    · exact ⟨e.val, used.1, h⟩
    · obtain ⟨f, hf, joins⟩ := used.2 h
      exact ⟨f, hf, joins.left⟩
  rcases inc with ht | hh
  · rcases atOption ht with h | ⟨h, eq⟩
    · exact next (Or.inl (Or.inl h))
    · exact next (Or.inr ⟨Or.inl h, eq⟩)
  · rcases atOption hh with h | ⟨h, eq⟩
    · exact next (Or.inl (Or.inr h))
    · exact next (Or.inr ⟨Or.inr h, eq⟩)

private theorem suppress_route [Fintype F] (hl : P.Loopless) (a : U)
    (degree : Nat.card {i // P.Incident i none} ≤ 2)
    (anchor : (∃ f, P.Joins f (some a) none) ∨ ∀ f, ¬ P.Incident f none)
    {B : Set U} {u v : U} (r : P.Route (some '' B) (some u) (some v)) :
    ∃ p : (P.torso (fun o => o.getD a)).Route B u v, ∀ e ∈ p.edges, e.val ∈ r.edges := by
  have reach := suppressed_reaches hl a degree anchor r.reaches
  obtain ⟨p, hp⟩ := reach.exists_route (fun h => r.distinct (congrArg some h))
  refine ⟨{p with contacts := ?_}, fun _ he => (hp he).1⟩
  intro e x he hx hi
  obtain ⟨f, hf, hfinc⟩ := suppressed_contact a (hp he) hi
  have h := r.contacts hf ⟨x, hx, rfl⟩ hfinc
  have endMem : x ∈ ({u, v} : Set U) := by
    rcases h with ⟨eq, _⟩ | ⟨eq, _⟩
    · exact Set.mem_insert_iff.mpr (Or.inl (Option.some.inj eq))
    · exact Set.mem_insert_iff.mpr (Or.inr (Option.some.inj eq))
  exact p.contacts he endMem hi

variable {V E : Type*} {G : Multigraph V E}

private theorem plant_route {S : Set V} {B : Set S} {u v : S}
    (r : G.Route (Subtype.val '' B) u.val v.val) :
    ∃ p : (G.planted S).Route (some '' B) (some u) (some v), ∀ e ∈ p.edges, e.val ∈ r.edges := by
  have reach : (G.planted S).Reaches {e | e.val ∈ r.edges} (plantVertex S u.val)
      (plantVertex S v.val) := by
    apply r.reaches.substitute (plantVertex S)
    intro e used
    by_cases retained : G.tail e ∈ S ∨ G.head e ∈ S
    · exact Reaches.single (e := ⟨e, retained⟩) used (Or.inl ⟨rfl, rfl⟩)
    · have h := not_or.mp retained
      rw [Route.plant_none.mpr h.1, Route.plant_none.mpr h.2]
      exact Reaches.refl
  have hu : plantVertex S u.val = some u := Route.plant_some.mpr rfl
  have hv : plantVertex S v.val = some v := Route.plant_some.mpr rfl
  rw [hu, hv] at reach
  obtain ⟨p, hp⟩ := reach.exists_route (fun h => r.distinct (congrArg Subtype.val (Option.some.inj h)))
  refine ⟨{p with contacts := ?_}, hp⟩
  intro e x he hx hi
  obtain ⟨x, hx, rfl⟩ := hx
  have h := r.contacts (hp he) ⟨x, hx, rfl⟩ (Route.incident_some.mp hi)
  have endMem : some x ∈ ({some u, some v} : Set (Option S)) := by
    rcases h with ⟨eq, _⟩ | ⟨eq, _⟩
    · exact Set.mem_insert_iff.mpr (Or.inl (congrArg some (Subtype.ext eq)))
    · exact Set.mem_insert_iff.mpr (Or.inr (congrArg some (Subtype.ext eq)))
  exact p.contacts he endMem hi

/-- The cut reductions retain the original branch vertices and preserve the
cut bound between terminals on the retained shore. -/
structure LowCutReduction (G : Multigraph V E) (c : V) {q : ℕ} (site : Fin q ↪ V)
    (k : ℕ) where
  retained : Set V
  center_mem : c ∈ retained
  terminal_mem : ∀ i, site i ∈ retained
  outside : ∃ v, v ∉ retained
  anchor : retained
  immersion : ((G.planted retained).torso (fun o => o.getD anchor)).Immersion G
  inclusion : ∀ x, immersion.vertex x = x.val
  project : ∀ {B : Set retained} {u v : retained} (r : G.Route (Subtype.val '' B) u.val v.val),
    ∃ p : ((G.planted retained).torso (fun o => o.getD anchor)).Route B u v,
      ∀ e ∈ p.edges, e.val.val ∈ r.edges
  linked : ∀ i (T : Set retained), (⟨c, center_mem⟩ : retained) ∈ T →
    (⟨site i, terminal_mem i⟩ : retained) ∉ T →
    k ≤ Nat.card {e : (G.planted retained).TorsoEdge (fun o => o.getD anchor) //
      ¬ (((G.planted retained).tail e.val).getD anchor ∈ T ↔
        ((G.planted retained).head e.val).getD anchor ∈ T)}

section

variable [Finite V] [Fintype E] {c : V} {q k : ℕ} {site : Fin q ↪ V}

omit [Finite V] in
private theorem cut_card_eq_nat_card (T : Set V) :
    (G.cut ∅ T).card = Nat.card {e : E // ¬ (G.tail e ∈ T ↔ G.head e ∈ T)} := by
  let eqv : (G.cut ∅ T : Finset E) ≃ {e : E // ¬ (G.tail e ∈ T ↔ G.head e ∈ T)} :=
    { toFun := fun e => ⟨e.val, (G.mem_cut.mp e.property).2.2⟩
      invFun := fun e => ⟨e.val, G.mem_cut.mpr ⟨Set.notMem_empty _, Set.notMem_empty _, e.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- A cut of order at most two can be eliminated from a linked multistar
instance while keeping all terminals and the center. -/
theorem exists_lowCutReduction (loopless : G.Loopless) (hk : 3 ≤ k)
    (linked : ∀ i (S : Set V), c ∈ S → site i ∉ S → k ≤ (G.cut ∅ S).card)
    (small : ∃ S : Set V, c ∈ S ∧ (∃ x, x ∉ S) ∧ (G.cut ∅ S).card < 3) :
    Nonempty (G.LowCutReduction c site k) := by
  classical
  obtain ⟨S₀, hc₀, ⟨r, hr₀⟩, hsize₀⟩ := small
  let qualifies (n : ℕ) := ∃ S : Set V, c ∈ S ∧ r ∉ S ∧ (G.cut ∅ S).card = n
  have witness : ∃ n, qualifies n := ⟨_, S₀, hc₀, hr₀, rfl⟩
  obtain ⟨S, hc, hr, hcard⟩ := Nat.find_spec witness
  have min (T : Set V) (ht : c ∈ T) (htr : r ∉ T) :
      (G.cut ∅ S).card ≤ (G.cut ∅ T).card :=
    hcard.trans_le (Nat.find_min' witness ⟨T, ht, htr, rfl⟩)
  have hsize : (G.cut ∅ S).card < 3 := (min S₀ hc₀ hr₀).trans_lt hsize₀
  have hsite (i : Fin q) : site i ∈ S := by
    by_contra h
    exact (not_le_of_gt (hsize.trans_le hk)) (linked i S hc h)
  have hmin (T : Set V) (ht : r ∈ T) (htc : c ∉ T) :
      (G.cut ∅ S).card ≤ (G.cut ∅ T).card := by
    rw [← G.cut_compl T]
    exact min Tᶜ htc (fun h => h ht)
  letI : Nonempty S := ⟨⟨c, hc⟩⟩
  letI : Fintype (G.PlantEdge S) := by
    change Fintype {e // G.tail e ∈ S ∨ G.head e ∈ S}
    exact Fintype.ofFinite _
  obtain ⟨a, I, hI, rootAnchor⟩ := (G.planted S).exists_suppressRoot (G.planted_loopless loopless S)
    (by rw [G.planted_root_degree S]; omega)
  obtain ⟨grounding⟩ := G.exists_cutGrounding_of_minimum_cut hr hc hmin
  let π : Option S → S := fun o => o.getD a
  letI : Fintype ((G.planted S).TorsoEdge π) := by
    change Fintype {e : G.PlantEdge S // π ((G.planted S).tail e) ≠ π ((G.planted S).head e)}
    exact Fintype.ofFinite _
  refine ⟨{ retained := S
            center_mem := hc
            terminal_mem := hsite
            outside := ⟨r, hr⟩
            anchor := a
            immersion := I.trans (grounding.immersion loopless) (G.planted_loopless loopless S)
            inclusion := ?_
            project := ?_
            linked := ?_ }⟩
  · intro x
    change (grounding.immersion loopless).vertex (I.vertex x) = x.val
    rw [hI, CutGrounding.immersion_vertex]
    rfl
  · intro B u v route
    have deg : Nat.card {i // (G.planted S).Incident i none} ≤ 2 := by
      rw [G.planted_root_degree S]
      omega
    obtain ⟨p, hp⟩ := plant_route route
    obtain ⟨b, hb⟩ := suppress_route (G.planted_loopless loopless S) a deg rootAnchor p
    exact ⟨b, fun e he => hp e.val (hb e he)⟩
  · intro i T ht hi
    calc
      k ≤ (G.cut ∅ (plantVertex S ⁻¹' (π ⁻¹' T))).card := by
        apply linked i
        · have eq : plantVertex S c = some ⟨c, hc⟩ := Route.plant_some.mpr rfl
          simpa only [Set.mem_preimage, eq, π, Option.getD_some] using ht
        · have eq : plantVertex S (site i) = some ⟨site i, hsite i⟩ := Route.plant_some.mpr rfl
          simpa only [Set.mem_preimage, eq, π, Option.getD_some] using hi
      _ = ((G.planted S).cut ∅ (π ⁻¹' T)).card := (G.planted_cut_card S _).symm
      _ = ((G.planted S).torso π |>.cut ∅ T).card := ((G.planted S).torso_cut_card π T).symm
      _ = _ := cut_card_eq_nat_card T

end

namespace LowCutReduction

variable {c : V} {q k : ℕ} {term : Fin q ↪ V}
variable (L : G.LowCutReduction c term k)

abbrev Edge := (G.planted L.retained).TorsoEdge (fun o => o.getD L.anchor)

noncomputable abbrev graph : Multigraph L.retained L.Edge :=
  (G.planted L.retained).torso (fun o => o.getD L.anchor)

abbrev center : L.retained := ⟨c, L.center_mem⟩

def site : Fin q ↪ L.retained where
  toFun i := ⟨term i, L.terminal_mem i⟩
  inj' := by
    intro i j h
    apply term.injective
    exact congrArg Subtype.val h

@[implicit_reducible] noncomputable def edgeFintype [Finite E] : Fintype L.Edge := by
  haveI : Finite (G.PlantEdge L.retained) := by
    change Finite {e // G.tail e ∈ L.retained ∨ G.head e ∈ L.retained}
    infer_instance
  change Fintype {e : G.PlantEdge L.retained //
    ((G.planted L.retained).tail e).getD L.anchor ≠ ((G.planted L.retained).head e).getD L.anchor}
  exact Fintype.ofFinite _

theorem loopless : L.graph.Loopless := (G.planted L.retained).torso_loopless _

theorem center_outside (outside : c ∉ Set.range term) : L.center ∉ Set.range L.site := by
  rintro ⟨i, hi⟩
  exact outside ⟨i, congrArg Subtype.val hi⟩

theorem linked_cut [Fintype L.Edge] (i : Fin q) (T : Set L.retained)
    (hc : L.center ∈ T) (hi : L.site i ∉ T) : k ≤ (L.graph.cut ∅ T).card := by
  rw [cut_card_eq_nat_card]
  exact L.linked i T hc hi

theorem vertex_card_lt [Fintype V] [Fintype L.retained] : Fintype.card L.retained < Fintype.card V := by
  refine Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective ?_
  obtain ⟨v, hv⟩ := L.outside
  exact fun h => (h v).elim (fun x hx => hv (hx ▸ x.property))

theorem edge_card_le [Fintype E] [Fintype L.Edge] : Fintype.card L.Edge ≤ Fintype.card E := by
  refine Fintype.card_le_of_injective (fun e : L.Edge => e.val.val) ?_
  intro x y he
  exact Subtype.ext (Subtype.ext he)

/-- Project every arm using distinct retained edge identities, which preserves
its original terminal and the capacity bound. -/
noncomputable def projectFan {size cap : ℕ} (F : G.TerminalFan c term size cap) :
    L.graph.TerminalFan L.center L.site size cap := by
  classical
  let B := insert L.center (Set.range L.site)
  have image : Subtype.val '' B = insert c (Set.range term) := by
    rw [Set.image_insert_eq, ← Set.range_comp]
    rfl
  let original (i : Fin size) : G.Route (Subtype.val '' B) L.center.val (L.site (F.endpoint i)).val :=
    { F.routes i with contacts := fun {_ _} he hv hi => (F.routes i).contacts he (image ▸ hv) hi }
  choose route stays using fun i => L.project (original i)
  refine ⟨F.endpoint, route, ?_, F.capacity_le⟩
  intro i j different
  exact Set.disjoint_left.mpr fun e hi hj => Set.disjoint_left.mp (F.disjoint different) (stays i e hi) (stays j e hj)

/-- Lift a uniform fan on selected terminals through a low-cut reduction. -/
theorem liftUniform {t cap : ℕ} (chosen : Fin t ↪ Fin q)
    (fan : L.graph.UniformTerminalFan L.center (chosen.trans L.site) cap) :
    Nonempty (G.UniformTerminalFan c (chosen.trans term) cap) := by
  let M := L.immersion
  let relative := M.relativeOn Set.univ
  have sameSite : (chosen.trans L.site).trans relative.vertex = chosen.trans term := by
    ext i
    exact L.inclusion (L.site (chosen i))
  have eq : relative.vertex L.center = c := L.inclusion L.center
  rw [← eq, ← sameSite]
  exact ⟨relative.liftUniformTerminalFan fan (Set.subset_univ _)⟩

end LowCutReduction

end ImmersionAssembly.Multigraph
