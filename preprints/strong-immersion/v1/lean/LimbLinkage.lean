import LimbConsolidation

namespace ImmersionAssembly.Multigraph

variable {V E Q : Type*} {G : Multigraph V E} [Fintype E] {S : Set V} {r : V}

/-- One segment in a shore for each cut edge, with the original cut edge
adjoined at its planted root. -/
structure ShoreLinkage (G : Multigraph V E) [Fintype E] (S : Set V) (x : S) where
  route : (G.cut ∅ S : Finset E) → (G.planted S).Route {none, some x} (some x) none
  last : ∀ e, (route e).last.val = e.val
  disjoint : Pairwise (fun e f => Disjoint (route e).edges (route f).edges)

namespace ShoreLinkage

def reindex {S T : Set V} (eq : S = T) (x : S) (paths : G.ShoreLinkage S x) :
    G.ShoreLinkage T ⟨x.val, eq ▸ x.property⟩ := by
  subst T
  exact paths

private noncomputable def listEquiv (es : List E) (valid : es.Nodup) :
    Fin es.length ≃ {f : E // f ∈ es} :=
  Equiv.ofBijective (fun i => ⟨es.get i, List.get_mem _ _⟩)
    ⟨fun i j eq => (List.nodup_iff_injective_get.mp valid) (congrArg Subtype.val eq), by
      intro e
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp e.property
      exact ⟨i, Subtype.ext hi⟩⟩

theorem exists_of_minimum [Finite V] (x : S) (hr : r ∉ S)
    (minimum : ∀ T : Set V, x.val ∈ T → r ∉ T → (G.cut ∅ S).card ≤ (G.cut ∅ T).card) :
    Nonempty (G.ShoreLinkage S x) := by
  classical
  letI : Fintype S := Fintype.ofFinite S
  letI : Fintype (G.PlantEdge S) := G.plantEdgeFintype S
  obtain ⟨p, last, disjoint⟩ := planted_cut_routes x (G.planted_cut_bound x hr minimum)
  exact ⟨⟨p, last, disjoint⟩⟩

/-- Trim the selected segment at the boundary. The support and disjointness
are inherited from the routes in the planted shore. -/
def grounding {A : Type*} {π : V → A} {b : A} {x : {v | π v = b}}
    (paths : G.ShoreLinkage {v | π v = b} x) : G.TorsoGrounding π b := by
  let cut (e : G.TorsoEdge π) (he : (G.torso π).Incident e b) :
      (G.cut ∅ {v | π v = b} : Finset E) :=
    ⟨e.val, mem_boundary.mpr (by
      change ¬ (π (G.tail e.val) = b ↔ π (G.head e.val) = b)
      intro h
      exact e.property (he.elim (fun ht => ht.trans (h.mp ht).symm)
        (fun hh => (h.mpr hh).trans hh.symm)))⟩
  exact TorsoGrounding.ofPlantedRoutes x (fun e he => paths.route (cut e he))
    (fun e he => paths.last (cut e he))
    (fun e f he hf hn => paths.disjoint (fun h => hn (Subtype.ext (congrArg (fun a : (G.cut ∅ {v | π v = b} : Finset E) => a.val) h))))

private def oppositeEdge (e : (G.cut ∅ S : Finset E)) : (G.cut ∅ Sᶜ : Finset E) :=
  ⟨e.val, by rw [cut_compl]; exact e.property⟩

private theorem oppositeEdge_injective :
    Function.Injective (oppositeEdge (G := G) (S := S)) :=
  fun _ _ h => Subtype.ext (congrArg (fun e : (G.cut ∅ Sᶜ : Finset E) => e.val) h)

/-- The segment on the opposite shore followed by the crossing edge
gives the comparison that fixes the retained vertices. -/
noncomputable def oppositeGrounding (hr : r ∉ S) (paths : G.ShoreLinkage Sᶜ ⟨r, hr⟩) :
    G.CutGrounding hr :=
  CutGrounding.ofOppositeRoutes hr (fun e => paths.route (oppositeEdge e))
    (fun e => paths.last (oppositeEdge e))
    (fun _ _ h => paths.disjoint (oppositeEdge_injective.ne h))

private noncomputable def firstEquiv (hr : r ∉ S) (paths : G.ShoreLinkage Sᶜ ⟨r, hr⟩)
    (es : List E) (valid : es.Nodup ∧ ∀ e, e ∈ es ↔ G.Incident e r)
    (size : (G.cut ∅ S).card = es.length) : (G.cut ∅ S : Finset E) ≃ {f : E // f ∈ es} := by
  classical
  let first (e : (G.cut ∅ S : Finset E)) : {f : E // f ∈ es} :=
    let p := paths.route (oppositeEdge e)
    ⟨p.first.val, (valid.2 _).mpr (Route.incident_some.mp p.first_inc)⟩
  have injective : Function.Injective first := by
    intro e f eq
    by_contra hn
    let pe := paths.route (oppositeEdge e)
    let pf := paths.route (oppositeEdge f)
    have same : pe.first = pf.first :=
      Subtype.ext (congrArg (fun e : {f : E // f ∈ es} => e.val) eq)
    exact Set.disjoint_left.mp (paths.disjoint (oppositeEdge_injective.ne hn)) pe.first_mem (same ▸ pf.first_mem)
  have cards : Fintype.card (G.cut ∅ S : Finset E) = Fintype.card {f : E // f ∈ es} := by
    rw [Fintype.card_coe, size]
    exact (Fintype.card_fin _).symm.trans (Fintype.card_congr (listEquiv es valid.1))
  exact Equiv.ofBijective first ((Fintype.bijective_iff_injective_and_card _).mpr ⟨injective, cards⟩)

/-- The boundary order is transported from the original marked root by
the first edges of its linkage. -/
noncomputable def orderFromRoot (hr : r ∉ S) (paths : G.ShoreLinkage Sᶜ ⟨r, hr⟩)
    (es : List E) (valid : es.Nodup ∧ ∀ e, e ∈ es ↔ G.Incident e r)
    (size : (G.cut ∅ S).card = es.length) : G.BoundaryOrder S es.length :=
  (listEquiv es valid.1).trans (firstEquiv hr paths es valid size).symm

theorem orderFromRoot_first (hr : r ∉ S) (paths : G.ShoreLinkage Sᶜ ⟨r, hr⟩)
    (es : List E) (valid : es.Nodup ∧ ∀ e, e ∈ es ↔ G.Incident e r)
    (size : (G.cut ∅ S).card = es.length) (i : Fin es.length) :
    (paths.route (oppositeEdge (paths.orderFromRoot hr es valid size i))).first.val = es.get i := by
  exact congrArg Subtype.val ((firstEquiv hr paths es valid size).apply_symm_apply (listEquiv es valid.1 i))

/-- Join the two shore segments at their common physical boundary edge.
The resulting paths use the full cut, one edge per path, and retain the
first edge of the segment that starts at the old root. -/
theorem joined_routes (hr : r ∉ S) (g : S) (inside : G.ShoreLinkage S g)
    (outside : G.ShoreLinkage Sᶜ ⟨r, hr⟩) :
    ∃ path : (G.cut ∅ S : Finset E) → G.Route {r, g.val} r g.val,
      Pairwise (fun e f => Disjoint (path e).edges (path f).edges) ∧
      (∀ e, e.val ∈ (path e).edges ∧
        ∀ a ∈ (path e).edges, a ∈ G.cut ∅ S → a = e.val) ∧
      ∀ e, (path e).first = (outside.route (oppositeEdge e)).first.val := by
  classical
  let L (e : (G.cut ∅ S : Finset E)) := Subtype.val '' (inside.route e).edges
  let R (e : (G.cut ∅ S : Finset E)) := Subtype.val '' (outside.route (oppositeEdge e)).edges
  let support (e : (G.cut ∅ S : Finset E)) := L e ∪ R e
  have locate {U : Set V} {z : U} (links : G.ShoreLinkage U z)
      (e : (G.cut ∅ U : Finset E)) {a : E} (ha : a ∈ Subtype.val '' (links.route e).edges) :
      a = e.val ∨ (G.tail a ∈ U ∧ G.head a ∈ U) := by
    obtain ⟨f, hf, rfl⟩ := ha
    by_cases h : f = (links.route e).last
    · exact Or.inl ((congrArg Subtype.val h).trans (links.last e))
    · exact Or.inr ((links.route e).trimmed_inside (Set.mem_insert _ _) ⟨f, ⟨hf, h⟩, rfl⟩)
  have lastR (e : (G.cut ∅ S : Finset E)) : e.val ∈ R e :=
    ⟨_, (outside.route (oppositeEdge e)).last_mem, outside.last (oppositeEdge e)⟩
  have unique (e : (G.cut ∅ S : Finset E)) {a : E} (ha : a ∈ support e) (hc : a ∈ G.cut ∅ S) :
      a = e.val := by
    have cross := mem_boundary.mp hc
    rcases ha with hl | hright
    · exact (locate inside e hl).resolve_right (fun hs => cross (iff_of_true hs.1 hs.2))
    · exact (locate outside (oppositeEdge e) hright).resolve_right
        (fun hs => cross (iff_of_false hs.1 hs.2))
  have disjoint : Pairwise (fun e f => Disjoint (support e) (support f)) := by
    intro e f ne
    apply Set.disjoint_left.mpr
    intro a he hf
    rcases he with he | he <;> rcases hf with hf | hf
    · obtain ⟨x, hx, rfl⟩ := he
      obtain ⟨y, hy, eq⟩ := hf
      obtain rfl : y = x := Subtype.ext eq
      exact Set.disjoint_left.mp (inside.disjoint ne) hx hy
    · rcases locate inside e he with heq | hL
      · exact ne (Subtype.ext (heq.symm.trans (unique f (Or.inr hf) (heq.symm ▸ e.property))))
      · rcases locate outside (oppositeEdge f) hf with hfq | hR
        · exact ne (Subtype.ext ((unique e (Or.inl he) (hfq.symm ▸ f.property)).symm.trans hfq))
        · exact hR.1 hL.1
    · rcases locate inside f hf with hfq | hL
      · exact ne (Subtype.ext ((unique e (Or.inr he) (hfq.symm ▸ f.property)).symm.trans hfq))
      · rcases locate outside (oppositeEdge e) he with heq | hR
        · exact ne (Subtype.ext (heq.symm.trans (unique f (Or.inl hf) (heq.symm ▸ e.property))))
        · exact hR.1 hL.1
    · obtain ⟨x, hx, rfl⟩ := he
      obtain ⟨y, hy, eq⟩ := hf
      obtain rfl : y = x := Subtype.ext eq
      exact Set.disjoint_left.mp (outside.disjoint (oppositeEdge_injective.ne ne)) hx hy
  have reaches (e : (G.cut ∅ S : Finset E)) : G.Reaches (support e) r g.val := by
    have across : ∃ (x : ↥(Sᶜ : Set V)) (y : S), G.Joins e.val x.val y.val := by
      have cross := mem_boundary.mp e.property
      by_cases ht : G.tail e.val ∈ S
      · exact ⟨⟨G.head e.val, fun hh => cross (iff_of_true ht hh)⟩,
          ⟨G.tail e.val, ht⟩, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨⟨G.tail e.val, ht⟩,
          ⟨G.head e.val, by by_contra hh; exact cross (iff_of_false ht hh)⟩, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨x, y, join⟩ := across
    let p := outside.route (oppositeEdge e)
    let q := inside.route e
    have pre := p.trimmed_reaches (Set.mem_insert _ _) x ((outside.last (oppositeEdge e)).symm ▸ join.left)
    have post := q.trimmed_reaches (Set.mem_insert _ _) y ((inside.last e).symm ▸ join.right)
    have front : G.Reaches (support e) r x.val :=
      pre.mono (fun _ ha => Or.inr (p.mem_trimmed_or_cut (Set.mem_insert_of_mem _ ha)))
    have crossing : G.Reaches (support e) x.val y.val := Reaches.single (Or.inr (lastR e)) join
    have back : G.Reaches (support e) g.val y.val :=
      post.mono (fun _ ha => Or.inl (q.mem_trimmed_or_cut (Set.mem_insert_of_mem _ ha)))
    exact front.trans (crossing.trans back.symm)
  obtain ⟨p, hp⟩ := Classical.axiomOfChoice (fun e =>
    (reaches e).exists_route (fun eq => hr (eq.symm ▸ g.property)))
  refine ⟨p, fun e f ne => (disjoint ne).mono (hp e) (hp f), ?_, ?_⟩
  · intro e
    obtain ⟨a, ha, hc⟩ := (p e).reaches.hits_cut (S := Sᶜ) hr (fun h => h g.property)
    rw [cut_compl] at hc
    exact ⟨unique e (hp e ha) hc ▸ ha, fun a ha hc => unique e (hp e ha) hc⟩
  · intro e
    let f := (p e).first
    have hi := (p e).first_inc
    have hf : f ∈ R e := by
      rcases hp e (p e).first_mem with hL | hR
      · rcases locate inside e hL with eq | both
        · exact Eq.mpr (congrArg (fun z => z ∈ R e) eq) (lastR e)
        · exact (hr (hi.elim (fun h => h ▸ both.1) (fun h => h ▸ both.2))).elim
      · exact hR
    obtain ⟨a, ha, eq⟩ := hf
    have terminal := (outside.route (oppositeEdge e)).at_first
      (Set.mem_insert_of_mem _ rfl) ha (Route.incident_some.mpr (eq.symm ▸ hi))
    exact eq.symm.trans (congrArg Subtype.val terminal)

variable [Preorder Q]

/-- The ordered inclusion of a limb after transport of the root order. -/
noncomputable def compareToParent (hG : G.Loopless) (hr : r ∉ S)
    (paths : G.ShoreLinkage Sᶜ ⟨r, hr⟩) (d : G.Decoration Q)
    (es : List E) (atRoot : d.order r = some es) (size : (G.cut ∅ S).card = es.length) :
    OrderedImmersion ((paths.orderFromRoot hr es (d.valid r es atRoot) size).decoration d (d.label r)) d := by
  classical
  let order := paths.orderFromRoot hr es (d.valid r es atRoot) size
  let source := order.decoration d (d.label r)
  let f := (paths.oppositeGrounding hr).immersion hG
  refine ⟨f, fun x => x.casesOn le_rfl (fun _ => le_rfl), ?_⟩
  have ends := CutGrounding.ofOppositeRoutes_endEdges hr
    (fun e => paths.route (oppositeEdge e))
    (fun e => paths.last (oppositeEdge e))
    (fun _ _ h => paths.disjoint (oppositeEdge_injective.ne h)) hG
  rintro (_ | x)
  · change some (order.plantList.map (fun e => f.endEdge e none)) = d.order r
    rw [atRoot, Option.some.injEq, BoundaryOrder.plantList, List.map_ofFn]
    refine Eq.trans ?_ (List.ofFn_get es)
    apply congrArg List.ofFn
    funext i
    have he := (BoundaryOrder.plantAlias G S (order i)).property
    exact ((ends _).2 he).trans (paths.orderFromRoot_first hr es (d.valid r es atRoot) size i)
  · change (source.order (some x)).map _ = d.order x.val
    rw [← order.decoration_order d (d.label r) x]
    cases hs : source.order (some x) with
    | none => rfl
    | some xs =>
      apply congrArg some
      apply List.map_congr_left
      intro e he
      exact (ends e).1 x ((source.valid _ _ hs).2 _ |>.mp he)

end ShoreLinkage
end ImmersionAssembly.Multigraph
