import CliqueFan
import LoopRoutes
import MultistarDegreeTrim
import MultistarReduction
import MultistarReroute
import ConsolidationSplit

namespace ImmersionAssembly.Multigraph

variable {V E : Type*} {G : Multigraph V E} {S : Set V} {c : V}

private theorem Reaches.crossing_prefix [Fintype E] {A : Set E} {v : V}
    (p : G.Reaches A c v) (off : c ∉ S) (hit : v ∈ S) :
    ∃ (e : E) (x y : V), e ∈ A ∧ x ∉ S ∧ y ∈ S ∧ G.Joins e x y ∧
      G.Reaches {f | f ∈ A ∧ G.tail f ∉ S ∧ G.head f ∉ S} c x := by
  have truncate : ∀ v, G.Reaches A c v →
      (v ∉ S ∧ G.Reaches {f | f ∈ A ∧ G.tail f ∉ S ∧ G.head f ∉ S} c v) ∨
      ∃ (e : E) (x y : V), e ∈ A ∧ x ∉ S ∧ y ∈ S ∧ G.Joins e x y ∧
        G.Reaches {f | f ∈ A ∧ G.tail f ∉ S ∧ G.head f ∉ S} c x := by
    intro v walk
    induction walk with
    | refl => exact Or.inl ⟨off, Reaches.refl⟩
    | @tail x y prior step ih =>
      obtain ⟨e, he, hj⟩ := step
      rcases ih with ⟨hx, reaches⟩ | found
      · by_cases hy : y ∈ S
        · exact Or.inr ⟨e, x, y, he, hx, hy, hj, reaches⟩
        · have outside : G.tail e ∉ S ∧ G.head e ∉ S := by
            rcases hj with h | h <;> simp [h.1, h.2, hx, hy]
          exact Or.inl ⟨hy, reaches.trans (Reaches.single ⟨he, outside⟩ hj)⟩
      · exact Or.inr found
  exact (truncate v p).resolve_left (fun h => h.1 hit)

private theorem Reaches.exists_grounding_route [Fintype E] {A : Set E} {v : V}
    (p : G.Reaches A c v) (off : c ∉ S) (hit : v ∈ S) :
    ∃ e ∈ G.cut ∅ S, e ∈ A ∧ ∃ y : S, G.Incident e y.val ∧
      ∃ q : G.Route (Set.range (plantEmbedding off)) c y.val, q.edges ⊆ A := by
  obtain ⟨e, x, y, original, hx, hy, joins, before⟩ := p.crossing_prefix off hit
  have crosses : e ∈ G.cut ∅ S := by
    rcases joins with h | h <;> simp [h.1, h.2, hx, hy]
  let allowed : Set E := insert e {f | f ∈ A ∧ G.tail f ∉ S ∧ G.head f ∉ S}
  have reached : G.Reaches allowed c y :=
    (before.mono (fun _ hf => Set.mem_insert_of_mem _ hf)).trans
      (Reaches.single (Set.mem_insert _ _) joins)
  have different : c ≠ y := fun h => off (h.symm ▸ hy)
  obtain ⟨walk, _, noRepeat, inside⟩ := EdgeWalk.exists_path reached
  let trail : G.TrailRoute (Set.range (plantEmbedding off)) c y := by
    refine ⟨walk, fun h => different (walk.ends_eq_of_no_edges h), noRepeat, ?_⟩
    intro f z used inBranch incident
    rw [plantEmbedding_range] at inBranch
    rcases Set.mem_insert_iff.mp inBranch with rfl | hz
    · exact Or.inl rfl
    have allowedEdge := inside f used
    rcases Set.mem_insert_iff.mp allowedEdge with rfl | outside
    · exact Or.inr ((joins.incident_iff.mp incident).resolve_left (fun h => hx (h ▸ hz)))
    · rcases incident with h | h
      · exact (outside.2.1 (h.symm ▸ hz)).elim
      · exact (outside.2.2 (h.symm ▸ hz)).elim
  refine ⟨e, crosses, original, ⟨y, hy⟩, joins.right, trail.toRoute different, ?_⟩
  intro f used
  have allowedEdge := inside f (trail.toRoute_subset different f used)
  rcases Set.mem_insert_iff.mp allowedEdge with rfl | outside
  · exact original
  · exact outside.1

namespace TerminalFan

variable {q size k : ℕ} {site : Fin q ↪ V} (fan : G.TerminalFan c site size k)

/-- Ground the core of a fan when each retained-shore cut edge lies on
one fan arm and each arm enters that shore just once. -/
noncomputable def coreGrounding [Fintype E]
    (off : c ∉ S) (sites : Set.range site ⊆ S)
    (covered : ∀ e ∈ G.cut ∅ S, ∃ i, e ∈ (fan.routes i).edges)
    (single : ∀ i e f, e ∈ (fan.routes i).edges → e ∈ G.cut ∅ S →
      f ∈ (fan.routes i).edges → f ∈ G.cut ∅ S → e = f) : G.CutGrounding off := by
  classical
  let external (e : G.PlantEdge S) := ¬ (G.tail e.val ∈ S ∧ G.head e.val ∈ S)
  have in_cut (e : G.PlantEdge S) (he : external e) : e.val ∈ G.cut ∅ S :=
    G.mem_cut.mpr ⟨Set.notMem_empty _, Set.notMem_empty _, by
      have h := e.property
      dsimp [external] at he
      tauto⟩
  let owner (e : G.PlantEdge S) (he : external e) := (covered e.val (in_cut e he)).choose
  have belongs (e : G.PlantEdge S) (he : external e) : e.val ∈ (fan.routes (owner e he)).edges :=
    (covered e.val (in_cut e he)).choose_spec
  have grounded (e : G.PlantEdge S) (he : external e) :
      ∃ p : G.Route (Set.range (plantEmbedding off))
        (plantEmbedding off ((G.planted S).tail e)) (plantEmbedding off ((G.planted S).head e)),
        p.edges ⊆ (fan.routes (owner e he)).edges := by
    let a := fan.routes (owner e he)
    obtain ⟨f, fcut, fused, y, incident, p, sub⟩ :=
      a.reaches.exists_grounding_route off (sites ⟨fan.endpoint (owner e he), rfl⟩)
    have same := single (owner e he) f e.val fused fcut (belongs e he) (in_cut e he)
    rw [same] at incident
    rcases e.property with ht | hh
    · have hh : G.head e.val ∉ S := fun h => he ⟨ht, h⟩
      have ends := incident.resolve_right (fun h => hh (h.symm ▸ y.property))
      exact ⟨p.reverse.copy
        (ends.symm.trans (plantEmbedding_apply_of_mem off ht).symm)
        (plantEmbedding_apply_of_notMem off hh).symm, by simpa [Route.reverse] using sub⟩
    · have ht : G.tail e.val ∉ S := fun h => he ⟨h, hh⟩
      have ends := incident.resolve_left (fun h => ht (h.symm ▸ y.property))
      exact ⟨p.copy (plantEmbedding_apply_of_notMem off ht).symm
        (ends.symm.trans (plantEmbedding_apply_of_mem off hh).symm), by simpa using sub⟩
  refine ⟨fun e he => (grounded e he).choose, ?_⟩
  intro e f he hf distinct
  apply Disjoint.mono (grounded e he).choose_spec (grounded f hf).choose_spec
  apply fan.disjoint
  intro same
  have useF := belongs f hf
  rw [← same] at useF
  exact distinct (Subtype.ext
    (single (owner e he) e.val f.val (belongs e he) (in_cut e he) useF (in_cut f hf)))

end TerminalFan

namespace EdgeWalk

private theorem plant_joins {u v : V} (e : G.PlantEdge S) (h : G.Joins e.val u v) :
    (G.planted S).Joins e (plantVertex S u) (plantVertex S v) :=
  h.imp (fun h => ⟨congrArg (plantVertex S) h.1, congrArg (plantVertex S) h.2⟩)
    (fun h => ⟨congrArg (plantVertex S) h.1, congrArg (plantVertex S) h.2⟩)

private theorem retained_of_joins {u v : V} {e : E} (h : G.Joins e u v) (hv : v ∈ S) :
    G.tail e ∈ S ∨ G.head e ∈ S := by
  rcases h with ends | ends
  · exact Or.inr (ends.2.symm ▸ hv)
  · exact Or.inl (ends.1.symm ▸ hv)

private theorem projected_arm {u v : V} (p : G.EdgeWalk u v) (off : u ∉ S) (target : v ∈ S)
    {branches : Set V} (simple : p.vertices.Nodup)
    (avoids : ∀ x ∈ p.vertices, x ∈ branches → x = v)
    (short : ∀ {x : V}, x ∈ S → ∀ (front : G.EdgeWalk u x) (suffix : G.EdgeWalk x v),
      front.append suffix = p → suffix.edges.length ≤ 1) :
    ∃ a : (G.planted S).ShortArm none, a.terminal = plantVertex S v ∧
      (∀ z, a.middle = some z → ∃ x : S, z = some x ∧ x.val ∉ branches) ∧
      ∀ e : G.PlantEdge S, e ∈ a.edges ↔ e.val ∈ p.edges := by
  classical
  induction p with
  | nil _ => exact (off target).elim
  | @cons u w v e joins tail ih =>
    have tail_simple := (List.nodup_cons.mp simple).2
    have tail_avoids (x : V) (onTail : x ∈ tail.vertices) (branch : x ∈ branches) : x = v :=
      avoids x (List.mem_cons_of_mem _ onTail) branch
    have tail_short {x : V} (hx : x ∈ S) (front : G.EdgeWalk w x) (suffix : G.EdgeWalk x v)
        (eq : front.append suffix = tail) : suffix.edges.length ≤ 1 :=
      short hx (.cons e joins front) suffix (by rw [EdgeWalk.append, eq])
    by_cases inside : w ∈ S
    · let first : G.PlantEdge S := ⟨e, retained_of_joins joins inside⟩
      have firstJoins : (G.planted S).Joins first none (plantVertex S w) := by
        simpa only [Route.plant_none.mpr off] using plant_joins first joins
      have bound := tail_short inside (.nil _) tail rfl
      cases tail with
      | nil _ =>
        refine ⟨.direct _ first firstJoins, rfl, by simp [ShortArm.middle], fun f => ?_⟩
        simp only [ShortArm.edges, Finset.mem_singleton, edges_cons, edges_nil, List.mem_singleton]
        exact Subtype.ext_iff
      | @cons _ z v f second rest =>
        have empty : rest.edges = [] := by
          simp only [edges_cons, List.length_cons] at bound
          exact List.length_eq_zero_iff.mp (by omega)
        obtain rfl := rest.ends_eq_of_no_edges empty
        let last : G.PlantEdge S := ⟨f, retained_of_joins second target⟩
        refine ⟨.through _ _ first last firstJoins (plant_joins last second),
          rfl, ?_, fun a => ?_⟩
        · intro z hz
          have eq : plantVertex S w = z := Option.some.inj hz
          refine ⟨⟨w, inside⟩, eq.symm.trans (Route.plant_some.mpr rfl), fun branch => ?_⟩
          have same := tail_avoids w (EdgeWalk.cons f second rest).start_mem_vertices branch
          exact (List.nodup_cons.mp tail_simple).1 (same.symm ▸ rest.end_mem_vertices)
        · simp only [ShortArm.edges, Finset.mem_insert, Finset.mem_singleton, edges_cons,
            empty, List.mem_cons, List.not_mem_nil, or_false]
          exact or_congr Subtype.ext_iff Subtype.ext_iff
    · obtain ⟨arm, endpoint, middle, exactEdges⟩ := ih inside target tail_simple tail_avoids tail_short
      have notRetained (a : G.PlantEdge S) : a.val ≠ e := by
        rintro h
        have hits := a.property
        rw [h] at hits
        rcases joins with h | h <;> simp [h.1, h.2, off, inside] at hits
      exact ⟨arm, endpoint, middle, fun a => by
        rw [exactEdges a, edges_cons, List.mem_cons]
        exact ⟨Or.inr, fun h => h.resolve_left (notRetained a)⟩⟩

private theorem end_mem_tail_of_nonempty {u v : V} (p : G.EdgeWalk u v)
    (nonempty : p.edges ≠ []) : v ∈ p.vertices.tail := by
  cases p with
  | nil _ => exact (nonempty rfl).elim
  | cons _ _ tail => exact tail.end_mem_vertices

private theorem no_cut_of_short [Fintype E] {u v : V} (p : G.EdgeWalk u v)
    (source : u ∈ S) (target : v ∈ S) (short : p.edges.length ≤ 1) :
    ∀ e ∈ p.edges, e ∉ G.cut ∅ S := by
  cases p with
  | nil _ => simp
  | @cons u w _ a joins tail =>
    have empty : tail.edges = [] := by
      simp only [edges_cons, List.length_cons] at short
      exact List.length_eq_zero_iff.mp (by omega)
    obtain rfl := tail.ends_eq_of_no_edges empty
    intro e used cut
    have same : e = a := by simpa [empty] using used
    subst e
    rcases joins with h | h <;> simp [h.1, h.2, source, target] at cut

/-- Once a walk hits the shore, every suffix that starts there is wholly
internal if it has at most one edge and the walk ends there. -/
private theorem cut_unique_of_short_suffix [Fintype E] {u v : V} (p : G.EdgeWalk u v) (target : v ∈ S)
    (short : ∀ {x : V}, x ∈ S → ∀ (front : G.EdgeWalk u x) (suffix : G.EdgeWalk x v),
      front.append suffix = p → suffix.edges.length ≤ 1) :
    ∀ e f, e ∈ p.edges → e ∈ G.cut ∅ S → f ∈ p.edges → f ∈ G.cut ∅ S → e = f := by
  induction p with
  | nil _ => simp
  | @cons u w y a joins tail ih =>
    have tail_short {x : V} (hx : x ∈ S) (front : G.EdgeWalk w x) (suffix : G.EdgeWalk x y)
        (eq : front.append suffix = tail) : suffix.edges.length ≤ 1 :=
      short hx (.cons a joins front) suffix (by rw [EdgeWalk.append, eq])
    by_cases start : u ∈ S
    · have impossible := (EdgeWalk.cons a joins tail).no_cut_of_short start target
        (short start (.nil _) (.cons a joins tail) rfl)
      exact fun _ _ he hc _ _ => (impossible _ he hc).elim
    have tail_avoids (cut : a ∈ G.cut ∅ S) : ∀ e ∈ tail.edges, e ∉ G.cut ∅ S := by
      have enter : w ∈ S := by
        by_contra off
        rcases joins with h | h <;> simp [h.1, h.2, start, off] at cut
      exact tail.no_cut_of_short enter target (tail_short enter (.nil _) tail rfl)
    intro e f he ec hf fc
    simp only [edges_cons, List.mem_cons] at he hf
    rcases he with rfl | he <;> rcases hf with rfl | hf
    · rfl
    · exact (tail_avoids ec _ hf fc).elim
    · exact (tail_avoids fc _ he ec).elim
    · exact ih target tail_short e f he ec hf fc

end EdgeWalk

namespace WalkTerminalFan

variable {q size k : ℕ} {site : Fin q ↪ V} (fan : G.WalkTerminalFan c site size k)

/-- Retain the terminals and all noncenter endpoints of unused edges. -/
def coreShore : Set V :=
  Set.range site ∪ {v | v ≠ c ∧ ∃ e, (∀ i, e ∉ (fan.arm i).2.edges) ∧ G.Incident e v}

/-- The retained sites keep the original terminal indexing. -/
def coreSites : Fin q ↪ Option fan.coreShore :=
  ⟨fun i => some ⟨site i, Or.inl (Set.mem_range_self _)⟩,
    fun _ _ h => site.injective (congrArg Subtype.val (Option.some.inj h))⟩

theorem center_off_coreShore (outside : c ∉ Set.range site) : c ∉ fan.coreShore :=
  fun h => h.elim outside (fun h => h.1 rfl)

private theorem short_core_suffix [Fintype E] (outside : c ∉ Set.range site)
    (minimum : ∀ other : G.WalkTerminalFan c site size k, fan.length ≤ other.length)
    (support : ∀ e, (∀ i, e ∉ (fan.arm i).2.edges) →
      ∃ j, G.Incident e (site j) ∧ Nat.card {f : E // G.Incident f (site j)} ≤ k)
    {i : Fin size} {x : V} (inside : x ∈ fan.coreShore)
    (front : G.EdgeWalk c x) (suffix : G.EdgeWalk x (site (fan.arm i).1))
    (split : front.append suffix = (fan.arm i).2) : suffix.edges.length ≤ 1 := by
  by_cases terminal : x ∈ Set.range site
  · obtain ⟨j, rfl⟩ := terminal
    have present : site j ∈ (fan.arm i).2.vertices := by
      rw [← split, EdgeWalk.vertices_append]
      exact List.mem_append_left _ front.end_mem_vertices
    have eq : site j = site (fan.arm i).1 := congrArg site (fan.contacts i j present)
    by_cases empty : suffix.edges = []
    · simp [empty]
    have nodup := fan.simple i
    rw [← split, EdgeWalk.vertices_append, List.nodup_append] at nodup
    exact (nodup.2.2 _ front.end_mem_vertices _ (suffix.end_mem_tail_of_nonempty empty) eq).elim
  obtain ⟨off, e, unused, incidence⟩ := inside.resolve_left terminal
  have internal : x ∉ insert c (Set.range site) := fun h => (Set.mem_insert_iff.mp h).elim off terminal
  obtain ⟨j, contact, degree⟩ := support e unused
  have different : x ≠ site j := fun h => terminal ⟨j, h.symm⟩
  have joins : G.Joins e x (site j) := by
    rcases incidence with hx | hx
    · exact Or.inl ⟨hx, contact.resolve_left (fun h => different (hx.symm.trans h))⟩
    · exact Or.inr ⟨contact.resolve_right (fun h => different (hx.symm.trans h)), hx⟩
  exact (fan.suffix_length_of_minimum outside minimum internal front suffix split joins degree unused).le

/-- The retained shore of a shortest fan has a grounding. The assumptions
are the unused-edge support condition and saturation of center incidences. -/
noncomputable def peeledGrounding [Fintype E] (outside : c ∉ Set.range site)
    (minimum : ∀ other : G.WalkTerminalFan c site size k, fan.length ≤ other.length)
    (support : ∀ e, (∀ i, e ∉ (fan.arm i).2.edges) →
      ∃ j, G.Incident e (site j) ∧ Nat.card {f : E // G.Incident f (site j)} ≤ k)
    (saturated : ∀ e, (∀ i, e ∉ (fan.arm i).2.edges) → ¬ G.Incident e c) :
    G.CutGrounding (fan.center_off_coreShore outside) := by
  apply (fan.toTerminalFan outside).coreGrounding (fan.center_off_coreShore outside) Set.subset_union_left
  · intro e he
    simp only [toTerminalFan_edges, Set.mem_setOf_eq]
    by_contra! unused
    have noCenter := saturated e unused
    have tailIn : G.tail e ∈ fan.coreShore :=
      Or.inr ⟨fun h => noCenter (Or.inl h), e, unused, Or.inl rfl⟩
    have headIn : G.head e ∈ fan.coreShore :=
      Or.inr ⟨fun h => noCenter (Or.inr h), e, unused, Or.inr rfl⟩
    exact (G.mem_cut.mp he).2.2 ⟨fun _ => headIn, fun _ => tailIn⟩
  · intro i
    simp only [toTerminalFan_edges, Set.mem_setOf_eq]
    exact (fan.arm i).2.cut_unique_of_short_suffix (Or.inl (Set.mem_range_self _))
      (fun hx => fan.short_core_suffix outside minimum support hx)

private theorem projected_family [Fintype E] (outside : c ∉ Set.range site)
    (minimum : ∀ other : G.WalkTerminalFan c site size k, fan.length ≤ other.length)
    (support : ∀ e, (∀ i, e ∉ (fan.arm i).2.edges) →
      ∃ j, G.Incident e (site j) ∧ Nat.card {f : E // G.Incident f (site j)} ≤ k) :
    ∃ arm : Fin size → (G.planted fan.coreShore).ShortArm none,
      (∀ i, (arm i).terminal = fan.coreSites (fan.arm i).1) ∧
      (∀ i v, (arm i).middle = some v → v ∉ insert none (Set.range fan.coreSites)) ∧
      ∀ i (e : G.PlantEdge fan.coreShore), e ∈ (arm i).edges ↔ e.val ∈ (fan.arm i).2.edges := by
  have projected (i : Fin size) := (fan.arm i).2.projected_arm (fan.center_off_coreShore outside)
    (Or.inl (Set.mem_range_self _)) (branches := Set.range site) (fan.simple i)
    (by
      rintro _ used ⟨j, rfl⟩
      exact congrArg site (fan.contacts i j used))
    (fun hx => fan.short_core_suffix outside minimum support hx)
  choose arm terminal middle membership using projected
  refine ⟨arm, fun i => (terminal i).trans (Route.plant_some.mpr rfl), ?_, membership⟩
  intro i v hv branch
  obtain ⟨x, rfl, off⟩ := middle i v hv
  rcases Set.mem_insert_iff.mp branch with eq | ⟨j, eq⟩
  · cases eq
  · exact off ⟨j, congrArg Subtype.val (Option.some.inj eq)⟩

/-- In the planted core, every arm projects to at most two edges, and each
unused edge touches a retained terminal that appears on an arm. -/
noncomputable def peeledCover [Fintype E] (outside : c ∉ Set.range site)
    (minimum : ∀ other : G.WalkTerminalFan c site size k, fan.length ≤ other.length)
    (support : ∀ e, (∀ i, e ∉ (fan.arm i).2.edges) →
      ∃ j, G.Incident e (site j) ∧ Nat.card {f : E // G.Incident f (site j)} ≤ k)
    (active : Function.Surjective fun i => (fan.arm i).1) :
    (G.planted fan.coreShore).ShortArmCover none := by
  classical
  let family := fan.projected_family outside minimum support
  let arm := family.choose
  have terminal := family.choose_spec.1
  have membership := family.choose_spec.2.2
  refine ⟨size, arm, ?_, ?_⟩
  · intro i j different
    exact Set.disjoint_left.mpr fun e hi hj =>
      Set.disjoint_left.mp (fan.disjoint different) ((membership i e).mp hi) ((membership j e).mp hj)
  · intro e
    by_cases used : ∃ i, e.val ∈ (fan.arm i).2.edges
    · obtain ⟨i, hi⟩ := used
      have onArm : e ∈ (arm i).edges := (membership i e).mpr hi
      cases h : arm i with
      | direct v f joins =>
        rw [h] at onArm
        have eq := Finset.mem_singleton.mp onArm
        exact Or.inl (eq.symm ▸ joins.left)
      | through u v a b first second =>
        rw [h] at onArm
        rcases Finset.mem_insert.mp onArm with eq | he
        · exact Or.inl (eq.symm ▸ first.left)
        · have eq := Finset.mem_singleton.mp he
          exact Or.inr ⟨i, v, by simp [h, ShortArm.vertices], eq.symm ▸ second.right⟩
    · obtain ⟨j, endInc, _⟩ := support e.val (fun i hi => used ⟨i, hi⟩)
      obtain ⟨i, rfl⟩ := active j
      have touch : (G.planted fan.coreShore).Incident e (fan.coreSites (fan.arm i).1) :=
        Route.incident_some.mpr endInc
      exact Or.inr ⟨i, _, terminal i ▸ (arm i).terminal_mem, touch⟩

/-- In the core, degree at a retained site is unchanged, and the unused
edge incidence bound transfers from the original fan. -/
noncomputable def peeledShortArmCover [Fintype E] {b : ℕ} (outside : c ∉ Set.range site)
    (minimum : ∀ other : G.WalkTerminalFan c site size k, fan.length ≤ other.length)
    (support : ∀ e, (∀ i, e ∉ (fan.arm i).2.edges) →
      ∃ j, G.Incident e (site j) ∧ Nat.card {f : E // G.Incident f (site j)} ≤ k)
    (active : Function.Surjective fun i => (fan.arm i).1)
    (unusedBound : ∀ v, v ≠ c → v ∉ Set.range site →
      Nat.card {e : E // G.Incident e v ∧ ∀ i, e ∉ (fan.arm i).2.edges} ≤ b)
    (siteBound : ∀ j, Nat.card {e : E // G.Incident e (site j)} ≤ k) :
    (G.planted fan.coreShore).PeeledShortArmCover none fan.coreSites b k := by
  classical
  let family := fan.projected_family outside minimum support
  let arm := family.choose
  have terminal := family.choose_spec.1
  have middle := family.choose_spec.2.1
  have membership := family.choose_spec.2.2
  refine ⟨size, arm, ?_, fun i => ⟨(fan.arm i).1, (terminal i).symm⟩, ?_, middle, ?_, ?_, ?_⟩
  · intro i j different
    exact Set.disjoint_left.mpr fun e hi hj =>
      Set.disjoint_left.mp (fan.disjoint different) ((membership i e).mp hi) ((membership j e).mp hj)
  · intro j
    obtain ⟨i, rfl⟩ := active j
    exact ⟨i, terminal i⟩
  · intro e unused
    obtain ⟨j, contact, _⟩ := support e.val (fun i h => unused i ((membership i e).mpr h))
    exact ⟨j, Route.incident_some.mpr contact⟩
  · intro v offRoot offSites
    cases v with
    | none => exact (offRoot rfl).elim
    | some v =>
      have off : v.val ≠ c := by
        intro same
        exact fan.center_off_coreShore outside
          (Eq.mp (congrArg (fun x : V => x ∈ fan.coreShore) same) v.property)
      have range : v.val ∉ Set.range site := by
        rintro ⟨j, eq⟩
        exact offSites ⟨j, congrArg some (Subtype.ext eq)⟩
      let lift (e : {e : G.PlantEdge fan.coreShore //
          (G.planted fan.coreShore).Incident e (some v) ∧ ∀ i, e ∉ (arm i).edges}) :
          {e : E // G.Incident e v.val ∧ ∀ i, e ∉ (fan.arm i).2.edges} :=
        ⟨e.val.val, Route.incident_some.mp e.property.1,
          fun i h => e.property.2 i ((membership i e.val).mpr h)⟩
      have inj : Function.Injective lift := by
        intro e f h
        have same := congrArg
          (@Subtype.val E (fun e => G.Incident e v.val ∧ ∀ i, e ∉ (fan.arm i).2.edges)) h
        exact Subtype.ext (Subtype.ext same)
      exact (Nat.card_le_card_of_injective lift inj).trans (unusedBound v.val off range)
  · intro j
    exact (G.planted_shore_degree fan.coreShore ⟨site j, Or.inl (Set.mem_range_self _)⟩).le.trans
      (siteBound j)

private theorem coreSites_outside : none ∉ Set.range fan.coreSites := by
  rintro ⟨i, hi⟩
  simp [coreSites] at hi

private theorem linked_core [Fintype E] [Fintype (G.PlantEdge fan.coreShore)]
    (outside : c ∉ Set.range site)
    (linked : ∀ i T, c ∈ T → site i ∉ T → k ≤ (G.cut ∅ T).card)
    (i : Fin q) (T : Set (Option fan.coreShore)) (root : none ∈ T) (terminal : fan.coreSites i ∉ T) :
    k ≤ ((G.planted fan.coreShore).cut ∅ T).card := by
  rw [G.planted_cut_card fan.coreShore T]
  apply linked i
  · change plantVertex fan.coreShore c ∈ T
    rwa [Route.plant_none.mpr (fan.center_off_coreShore outside)]
  · change plantVertex fan.coreShore (site i) ∉ T
    rw [show plantVertex fan.coreShore (site i) = fan.coreSites i from Route.plant_some.mpr rfl]
    exact terminal

private theorem lift_core_fan [Fintype E] {n : ℕ} (hl : G.Loopless) (outside : c ∉ Set.range site)
    (ground : G.CutGrounding (fan.center_off_coreShore outside))
    (ray : Fin n ↪ Fin q)
    (picked : (G.planted fan.coreShore).UniformTerminalFan none (ray.trans fan.coreSites) k) :
    Nonempty (G.UniformTerminalFan c (ray.trans site) k) := by
  let back := (ground.immersion hl).relativeOn Set.univ
  have sitesBack : (ray.trans fan.coreSites).trans back.vertex = ray.trans site := by
    ext i
    rfl
  have expanded := back.liftUniformTerminalFan picked (Set.subset_univ _)
  change G.UniformTerminalFan c ((ray.trans fan.coreSites).trans back.vertex) k at expanded
  rw [sitesBack] at expanded
  exact ⟨expanded⟩

/-- Uniform fan extraction through a grounded peeled core. Only the degrees
on the retained shore enter the size estimate. -/
theorem uniformTerminalFan_of_bounded_core [Fintype V] [Fintype E] {n d : ℕ}
    (hl : G.Loopless) (outside : c ∉ Set.range site)
    (minimum : ∀ other : G.WalkTerminalFan c site size k, fan.length ≤ other.length)
    (support : ∀ e, (∀ i, e ∉ (fan.arm i).2.edges) →
      ∃ j, G.Incident e (site j) ∧ Nat.card {f : E // G.Incident f (site j)} ≤ k)
    (active : Function.Surjective fun i => (fan.arm i).1)
    (saturated : ∀ e, (∀ i, e ∉ (fan.arm i).2.edges) → ¬ G.Incident e c)
    (degree : ∀ v ∈ fan.coreShore, Nat.card {e : E // G.Incident e v} ≤ d)
    (linked : ∀ i T, c ∈ T → site i ∉ T → k ≤ (G.cut ∅ T).card)
    (enough : n * (d + 1) ^ (2 * (8 * k + 6)) ≤ q) :
    ∃ ray : Fin n ↪ Fin q, Nonempty (G.UniformTerminalFan c (ray.trans site) k) := by
  classical
  let S := fan.coreShore
  letI : Fintype S := Fintype.ofFinite S
  letI : Fintype (G.PlantEdge S) := by
    change Fintype {e : E // G.tail e ∈ S ∨ G.head e ∈ S}
    exact Fintype.ofFinite _
  have bounds : ∀ v, v ≠ (none : Option S) →
      Nat.card {e : G.PlantEdge S // (G.planted S).Incident e v} ≤ d := by
    intro v off
    cases v with
    | none => exact (off rfl).elim
    | some v => exact (G.planted_shore_degree S v).le.trans (degree v.val v.property)
  obtain ⟨ray, ⟨picked⟩⟩ := (fan.peeledCover outside minimum support active).uniformTerminalFan
    fan.coreSites (G.planted_loopless hl S) fan.coreSites_outside bounds
    (fan.linked_core outside linked) enough
  exact ⟨ray, fan.lift_core_fan hl outside (fan.peeledGrounding outside minimum support saturated)
    ray picked⟩

/-- Extract a uniform fan from a shortest saturated fan with bounded unused
incidences outside the terminals. Splitting trims the degrees inside the core. -/
theorem uniformTerminalFan_of_bounded_unused [Fintype V] [Fintype E] {n b : ℕ}
    (hl : G.Loopless) (outside : c ∉ Set.range site)
    (minimum : ∀ other : G.WalkTerminalFan c site size k, fan.length ≤ other.length)
    (support : ∀ e, (∀ i, e ∉ (fan.arm i).2.edges) →
      ∃ j, G.Incident e (site j) ∧ Nat.card {f : E // G.Incident f (site j)} ≤ k)
    (active : Function.Surjective fun i => (fan.arm i).1)
    (saturated : ∀ e, (∀ i, e ∉ (fan.arm i).2.edges) → ¬ G.Incident e c)
    (unusedBound : ∀ v, v ≠ c → v ∉ Set.range site →
      Nat.card {e : E // G.Incident e v ∧ ∀ i, e ∉ (fan.arm i).2.edges} ≤ b)
    (siteBound : ∀ j, Nat.card {e : E // G.Incident e (site j)} ≤ k)
    (linked : ∀ i T, c ∈ T → site i ∉ T → k ≤ (G.cut ∅ T).card)
    (enough : n * (2 * k + b + 1) ^ (2 * (8 * k + 6)) ≤ q) :
    ∃ ray : Fin n ↪ Fin q, Nonempty (G.UniformTerminalFan c (ray.trans site) k) := by
  classical
  let S := fan.coreShore
  letI : Fintype S := Fintype.ofFinite S
  letI : Fintype (G.PlantEdge S) := by
    change Fintype {e : E // G.tail e ∈ S ∨ G.head e ∈ S}
    exact Fintype.ofFinite _
  let cover := fan.peeledShortArmCover outside minimum support active unusedBound siteBound
  obtain ⟨ray, ⟨picked⟩⟩ := cover.extractUniform (G.planted_loopless hl S) fan.coreSites_outside
    (fan.linked_core outside linked) enough
  exact ⟨ray, fan.lift_core_fan hl outside (fan.peeledGrounding outside minimum support saturated)
    ray picked⟩

end WalkTerminalFan
end ImmersionAssembly.Multigraph
