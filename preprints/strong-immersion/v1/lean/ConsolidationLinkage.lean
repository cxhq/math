import ConsolidationFamily
import ConsolidationCuts
import Routes
import IntegralFlowMenger

namespace ImmersionAssembly.Multigraph

variable {V E A : Type*} {G : Multigraph V E}

namespace Reaches

private theorem path_reaches {S : Set E} {u v : V} (p : (G.supportGraph S).Walk u v)
    (edgeOf : (G.supportGraph S).Dart → E)
    (joins : ∀ d, G.Joins (edgeOf d) d.fst d.snd) :
    G.Reaches (edgeOf '' {d | d ∈ p.darts}) u v := by
  induction p with
  | nil => exact Reaches.refl
  | @cons u w v h p ih =>
    have hs : edgeOf ⟨⟨u, w⟩, h⟩ ∈ edgeOf '' {d | d ∈ (p.cons h).darts} :=
      Set.mem_image_of_mem _ (by simp)
    exact (Reaches.single hs (joins _)).trans (ih.mono (by
      rintro _ ⟨d, hd, rfl⟩
      exact Set.mem_image_of_mem _ (by exact List.mem_cons.mpr (Or.inr hd))))

/-- Prune a reachable edge set to a strong route with the two ends as its
branch vertices. All of its physical edges stay in the supplied set. -/
theorem exists_route {S : Set E} {u v : V} (h : G.Reaches S u v) (hne : u ≠ v) :
    ∃ r : G.Route {u, v} u v, r.edges ⊆ S := by
  classical
  obtain ⟨w⟩ := h.reachable
  let p := w.bypass
  have hp : p.IsPath := w.bypass_isPath
  have hnil : ¬ p.Nil := fun hp => hne hp.eq
  choose edgeOf mem joins using (fun d : (G.supportGraph S).Dart => d.adj.2)
  let used : Set E := edgeOf '' {d | d ∈ p.darts}
  have first {d : (G.supportGraph S).Dart} (hd : d ∈ p.darts) (hi : G.Incident (edgeOf d) u) :
      d = p.firstDart hnil := by
    obtain ⟨i, hiD, rfl⟩ := List.getElem_of_mem hd
    have hiP : i < p.length := by simpa using hiD
    have hv := (joins _).incident_iff.mp hi
    rw [p.darts_getElem_eq_getVert i hiD] at hv
    change u = p.getVert i ∨ u = p.getVert (i + 1) at hv
    rcases hv with hf | hs
    · have hzero := (hp.getVert_eq_start_iff (Nat.le_of_lt hiP)).mp hf.symm
      subst i
      exact (p.firstDart_eq hnil hiD).symm
    · have hzero := (hp.getVert_eq_start_iff (Nat.succ_le_of_lt hiP)).mp hs.symm
      omega
  have last {d : (G.supportGraph S).Dart} (hd : d ∈ p.darts) (hi : G.Incident (edgeOf d) v) :
      d = p.lastDart hnil := by
    obtain ⟨i, hiD, rfl⟩ := List.getElem_of_mem hd
    have hiP : i < p.length := by simpa using hiD
    have hv := (joins _).incident_iff.mp hi
    rw [p.darts_getElem_eq_getVert i hiD] at hv
    change v = p.getVert i ∨ v = p.getVert (i + 1) at hv
    rcases hv with hf | hs
    · have he := (hp.getVert_eq_end_iff (Nat.le_of_lt hiP)).mp hf.symm
      omega
    · have he := (hp.getVert_eq_end_iff (Nat.succ_le_of_lt hiP)).mp hs.symm
      have he' : i = p.darts.length - 1 := by rw [p.length_darts]; omega
      subst i
      exact (p.lastDart_eq hnil (by omega)).symm
  refine ⟨{
    distinct := hne
    edges := used
    first := edgeOf (p.firstDart hnil)
    last := edgeOf (p.lastDart hnil)
    first_mem := Set.mem_image_of_mem _ (p.firstDart_mem_darts hnil)
    last_mem := Set.mem_image_of_mem _ (p.lastDart_mem_darts hnil)
    first_inc := (joins _).left
    last_inc := (joins _).right
    reaches := path_reaches p edgeOf joins
    contacts := ?_
  }, ?_⟩
  · rintro e z ⟨d, hd, rfl⟩ hz hi
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact Or.inl ⟨rfl, congrArg edgeOf (first hd hi)⟩
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact Or.inr ⟨rfl, congrArg edgeOf (last hd hi)⟩
  · rintro _ ⟨d, _, rfl⟩
    exact mem d

end Reaches

/-- Cut connectivity gives a packing by strong routes between its two ends. -/
theorem route_menger [Fintype V] [Fintype E] {u v : V} (hne : u ≠ v) {k : ℕ}
    (lower : ∀ S : Set V, u ∈ S → v ∉ S → k ≤ (G.cut ∅ S).card) :
    ∃ route : Fin k → G.Route {u, v} u v, Pairwise (fun i j => Disjoint (route i).edges (route j).edges) := by
  obtain ⟨edges, reaches, disjoint⟩ := G.edge_menger hne lower
  choose route sub using fun i => (reaches i).exists_route hne
  exact ⟨route, fun _ _ h => (disjoint h).mono (sub _) (sub _)⟩


variable [Fintype E]

/-- The cut grows one route per physical cut edge. Each route is oriented
from the shore center to the planted root, where its last edge is specified. -/
theorem planted_cut_routes {S : Set V} [Fintype S] [Fintype (G.PlantEdge S)] (center : S)
    (lower : ∀ T : Set (Option S), some center ∈ T → none ∉ T →
      (G.cut ∅ S).card ≤ ((G.planted S).cut ∅ T).card) :
    ∃ route : (G.cut ∅ S : Finset E) → (G.planted S).Route {none, some center} (some center) none,
      (∀ e, (route e).last.val = e.val) ∧ Pairwise (fun e f => Disjoint (route e).edges (route f).edges) := by
  have swap : ({some center, none} : Set (Option S)) = {none, some center} := by
    ext j
    simp [or_comm]
  obtain ⟨r, hp⟩ : ∃ route : Fin ((G.cut ∅ S).card) → (G.planted S).Route {none, some center} (some center) none,
      Pairwise (fun i j => Disjoint (route i).edges (route j).edges) := by
    rw [← swap]
    exact route_menger (Option.some_ne_none center) lower
  let pick (i : Fin ((G.cut ∅ S).card)) : (G.cut ∅ S : Finset E) := ⟨(r i).last.val, by
    have hroot := Route.incident_none.mp (r i).last_inc
    have hshore := (r i).last.property
    exact G.mem_cut.mpr ⟨Set.notMem_empty _, Set.notMem_empty _, by tauto⟩⟩
  have inj : Function.Injective pick := by
    intro i j he
    by_contra hn
    have heq : (pick i).val = (pick j).val := congrArg Subtype.val he
    have eq : (r i).last = (r j).last := Subtype.ext heq
    exact Set.disjoint_left.mp (hp hn) (r i).last_mem (eq ▸ (r j).last_mem)
  have sizes : Fintype.card (Fin ((G.cut ∅ S).card)) = Fintype.card (G.cut ∅ S : Finset E) := by simp
  let ep := Equiv.ofBijective pick ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, sizes⟩)
  refine ⟨fun e => r (ep.symm e), ?_, ?_⟩
  · intro e
    exact congrArg Subtype.val (ep.apply_symm_apply e)
  · intro e f hef
    exact hp (ep.symm.injective.ne hef)

/-- A torso inherits the required linkage from the original graph. -/
theorem linked_torso [Fintype A] (π : V → A) [Fintype (G.TorsoEdge π)] {u v : V} {k : ℕ}
    (hne : π u ≠ π v) (linked : ∀ S : Set V, u ∈ S → v ∉ S → k ≤ (G.cut ∅ S).card) :
    ∃ route : Fin k → (G.torso π).Route {π u, π v} (π u) (π v),
      Pairwise (fun i j => Disjoint (route i).edges (route j).edges) :=
  route_menger hne (G.torso_cut_bound π linked)

/-- A minimum cut separating a shore vertex and an exterior vertex supplies
all paths for grounding the corresponding child. -/
theorem grounded_child [Finite V] (π : V → A) (b : A) (center : {v | π v = b}) {outside : V} (ho : π outside ≠ b)
    (linked : ∀ S : Set V, center.val ∈ S → outside ∉ S →
      (G.cut ∅ {v | π v = b}).card ≤ (G.cut ∅ S).card) : Nonempty (G.TorsoGrounding π b) := by
  classical
  let S : Set V := {v | π v = b}
  letI : Fintype S := Fintype.ofFinite S
  letI : Fintype (G.PlantEdge S) := by
    change Fintype {e // G.tail e ∈ S ∨ G.head e ∈ S}
    exact Fintype.ofFinite _
  obtain ⟨routes, hcut, disjoint⟩ := planted_cut_routes center (G.planted_cut_bound center ho linked)
  let edge (t : G.TorsoEdge π) (ht : (G.torso π).Incident t b) : (G.cut ∅ S : Finset E) :=
    ⟨t.val, G.mem_cut.mpr ⟨Set.notMem_empty _, Set.notMem_empty _, by
      intro he
      rcases ht with h | h
      · exact t.property (h.trans (he.mp h).symm)
      · exact t.property ((he.mpr h).trans h.symm)⟩⟩
  exact ⟨TorsoGrounding.ofPlantedRoutes center (fun t ht => routes (edge t ht))
    (fun t ht => hcut (edge t ht)) (fun t s ht hs hne =>
      disjoint (fun h =>
        have he : (edge t ht).val = (edge s hs).val := congrArg Subtype.val h
        hne (Subtype.ext he)))⟩

end ImmersionAssembly.Multigraph
