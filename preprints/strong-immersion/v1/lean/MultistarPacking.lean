import CliqueFan
import LoopRoutes
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace ImmersionAssembly

open Finset

/-- Greedy selection for a finite set with uniformly bounded conflict
neighborhoods. Each selected item rules out at most `bound` candidates. -/
private theorem selectSeparated {V : Type*} [DecidableEq V] (near : V → Finset V)
    (self : ∀ v, v ∈ near v) {bound : ℕ} (hbound : 0 < bound)
    (small : ∀ v, (near v).card ≤ bound) (symmetric : ∀ {u v}, u ∈ near v → v ∈ near u)
    (n : ℕ) (rays : Finset V) (size : n * bound ≤ rays.card) :
    ∃ selected : Finset V, selected ⊆ rays ∧ selected.card = n ∧
      ∀ ⦃u v⦄, u ∈ selected → v ∈ selected → u ≠ v → v ∉ near u := by
  induction n generalizing rays with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ n ih =>
    have nonempty : rays.Nonempty := card_pos.mp ((Nat.mul_pos (Nat.succ_pos n) hbound).trans_le size)
    obtain ⟨v, hv⟩ := nonempty
    have rest : n * bound ≤ (rays \ near v).card := by
      have total := card_le_card_sdiff_add_card (s := rays) (t := near v)
      rw [Nat.succ_mul] at size
      have h := small v
      omega
    obtain ⟨selected, inside, count, separated⟩ := ih _ rest
    have absent : v ∉ selected := fun h => (mem_sdiff.mp (inside h)).2 (self v)
    refine ⟨insert v selected, insert_subset hv (inside.trans sdiff_subset), ?_, ?_⟩
    · rw [card_insert_of_notMem absent, count]
    · intro u w hu hw hne
      rcases mem_insert.mp hu with h | hu
      · rcases mem_insert.mp hw with h' | hw
        · exact (hne (h.trans h'.symm)).elim
        · rw [h]
          exact (mem_sdiff.mp (inside hw)).2
      · rcases mem_insert.mp hw with h' | hw
        · rw [h']
          exact fun h => (mem_sdiff.mp (inside hu)).2 (symmetric h)
        · exact separated hu hw hne

namespace Multigraph

variable {V E : Type*} (G : Multigraph V E) (c : V)

/-- The simple support after deleting all incidences of the center. -/
private abbrev awayGraph := G.supportGraph {e | ¬ G.Incident e c}

private noncomputable def closedBall [Fintype V] (r : ℕ) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w => (awayGraph G c).edist v w ≤ r

@[simp] private theorem mem_closedBall [Fintype V] {r : ℕ} {u v : V} :
    v ∈ closedBall G c r u ↔ (awayGraph G c).edist u v ≤ r := by
  classical
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

private theorem distinct_other_end {u v w : V} {e : E}
    (huv : G.Joins e u v) (huw : G.Joins e u w) : v = w := by
  rcases huv with h | h <;> rcases huw with h' | h'
  · exact h.2.symm.trans h'.2
  · exact h.2.symm.trans (h'.2.trans (h.1.symm.trans h'.1))
  · exact h.1.symm.trans (h'.1.trans (h.2.symm.trans h'.2))
  · exact h.1.symm.trans h'.1

private theorem closedBallOne [Fintype V] [Fintype E] {d : ℕ}
    (bounded : ∀ v, v ≠ c → Nat.card {e : E // G.Incident e v} ≤ d) (v : V) :
    (closedBall G c 1 v).card ≤ d + 1 := by
  classical
  let neighbors := (closedBall G c 1 v).erase v
  have insert_neighbors : insert v neighbors = closedBall G c 1 v :=
    Finset.insert_erase ((mem_closedBall G c).mpr (by simp))
  have adj (x : neighbors) : (awayGraph G c).Adj v x.val := by
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp x.property
    exact SimpleGraph.edist_le_one_iff_adj_or_eq.mp ((mem_closedBall G c).mp mem)
      |>.resolve_right ne.symm
  have hcard : neighbors.card ≤ d := by
    by_cases h : v = c
    · have empty : neighbors = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨_, e, off, join⟩ := adj ⟨x, hx⟩
        exact off (h ▸ join.left)
      simp [empty]
    · let edge (x : neighbors) : {e : E // G.Incident e v} :=
        ⟨(adj x).2.choose, (adj x).2.choose_spec.2.left⟩
      have injective : Function.Injective edge := by
        intro x y he
        apply Subtype.ext
        have same : (adj x).2.choose = (adj y).2.choose := congrArg Subtype.val he
        apply distinct_other_end G (adj x).2.choose_spec.2
        rw [same]
        exact (adj y).2.choose_spec.2
      exact (by simpa using Nat.card_le_card_of_injective edge injective :
        neighbors.card ≤ Nat.card {e : E // G.Incident e v}).trans (bounded v h)
  rw [← insert_neighbors, Finset.card_insert_of_notMem (Finset.notMem_erase _ _)]
  exact Nat.add_le_add_right hcard 1

private theorem closedBall_card [Fintype V] [Fintype E] {d : ℕ}
    (bounded : ∀ v, v ≠ c → Nat.card {e : E // G.Incident e v} ≤ d)
    (r : ℕ) (v : V) : (closedBall G c r v).card ≤ (d + 1) ^ r := by
  classical
  induction r generalizing v with
  | zero =>
    have same : closedBall G c 0 v = {v} := by
      ext w
      simpa only [mem_closedBall, Nat.cast_zero, nonpos_iff_eq_zero, Finset.mem_singleton] using
        (SimpleGraph.edist_eq_zero_iff (G := awayGraph G c) (u := v) (v := w)).trans eq_comm
    simp [same]
  | succ r ih =>
    let first := closedBall G c 1 v
    have covers : closedBall G c (r + 1) v ⊆ first.biUnion (closedBall G c r) := by
      intro w hw
      have hdist := (mem_closedBall G c).mp hw
      obtain ⟨walk, length⟩ :=
        SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.coe_ne_top _) hdist)
      have short : walk.length ≤ r + 1 := by
        exact Nat.cast_le.mp (length.trans_le hdist)
      cases walk with
      | nil =>
        exact mem_biUnion.mpr ⟨v, (mem_closedBall G c).mpr (by simp), (mem_closedBall G c).mpr (by simp)⟩
      | cons adj tail =>
        exact mem_biUnion.mpr ⟨_, (mem_closedBall G c).mpr (by rw [SimpleGraph.edist_eq_one_iff_adj.mpr adj]; simp),
          (mem_closedBall G c).mpr (tail.edist_le.trans (Nat.cast_le.mpr (by simpa using short)))⟩
    calc
      (closedBall G c (r + 1) v).card ≤ (first.biUnion (closedBall G c r)).card := card_le_card covers
      _ ≤ ∑ u ∈ first, (closedBall G c r u).card := card_biUnion_le
      _ ≤ ∑ _ ∈ first, (d + 1) ^ r := sum_le_sum fun u _ => ih u
      _ = first.card * (d + 1) ^ r := by simp
      _ ≤ (d + 1) * (d + 1) ^ r := Nat.mul_le_mul_right _ (closedBallOne G c bounded v)
      _ = (d + 1) ^ (r + 1) := by rw [pow_succ, Nat.mul_comm]

/-- An individually short disjoint family to a given terminal. Its edges
stay within a bounded distance of that terminal after deleting the center. -/
structure ShortTerminalPaths (u : V) (k length : ℕ) where
  walk : Fin k → G.EdgeWalk c u
  vertices_nodup : ∀ i, (walk i).vertices.Nodup
  edges_nodup : ∀ i, (walk i).edges.Nodup
  short : ∀ i, (walk i).edges.length ≤ length
  disjoint : Pairwise (fun i j => Disjoint {e | e ∈ (walk i).edges} {e | e ∈ (walk j).edges})

private theorem EdgeWalk.edist_at_vertex {u w : V} (p : G.EdgeWalk u w)
    (nodup : p.vertices.Nodup) (avoid : c ∉ p.vertices) {v : V} (hv : v ∈ p.vertices) :
    (awayGraph G c).edist u v ≤ p.edges.length := by
  induction p with
  | nil =>
    have eq := List.mem_singleton.mp hv
    rw [eq]
    simp
  | @cons u w _ e joins tail ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · simp
    · have this : c ∉ u :: tail.vertices := avoid
      obtain ⟨uc, tailAvoid⟩ : c ≠ u ∧ c ∉ tail.vertices := by simpa only [List.mem_cons, not_or] using this
      have wc : w ≠ c := fun eq => tailAvoid (eq ▸ tail.start_mem_vertices)
      have ne : u ≠ w := fun eq => (List.nodup_cons.mp nodup).1 (eq.symm ▸ tail.start_mem_vertices)
      have off : ¬ G.Incident e c := fun h => (joins.incident_iff.mp h).elim
        uc (fun h => wc h.symm)
      have step : (awayGraph G c).Adj u w := ⟨ne, e, off, joins⟩
      have bound := ih (List.nodup_cons.mp nodup).2 tailAvoid hv
      calc
        (awayGraph G c).edist u v ≤ (awayGraph G c).edist u w + (awayGraph G c).edist w v :=
          SimpleGraph.edist_triangle
        _ ≤ 1 + (tail.edges.length : ℕ∞) :=
          add_le_add (by rw [SimpleGraph.edist_eq_one_iff_adj.mpr step]) bound
        _ = _ := by simp [Nat.cast_add, add_comm]

private theorem ShortTerminalPaths.edist_of_vertex {u v : V} {k length : ℕ}
    (P : G.ShortTerminalPaths c u k length) {i : Fin k}
    (hv : v ∈ (P.walk i).vertices) (outside : v ≠ c) :
    (awayGraph G c).edist u v ≤ length := by
  have hn := P.vertices_nodup i
  have le := P.short i
  generalize he : P.walk i = walk at *
  cases walk with
  | nil => exact (outside (List.mem_singleton.mp hv)).elim
  | cons e h tail =>
    have tailNodup := (List.nodup_cons.mp hn).2
    have avoid := (List.nodup_cons.mp hn).1
    have member := (List.mem_cons.mp hv).resolve_left outside
    have p := EdgeWalk.edist_at_vertex G c tail.reverse
      (by simpa [EdgeWalk.vertices_reverse] using tailNodup)
      (by simpa [EdgeWalk.vertices_reverse] using avoid)
      (by simpa [EdgeWalk.vertices_reverse] using member)
    exact p.trans (Nat.cast_le.mpr (by
      rw [EdgeWalk.edges_reverse, List.length_reverse]
      simp only [EdgeWalk.edges_cons, List.length_cons] at le
      omega))

/-- The final packing argument in Dvořák–Klimošová, Theorem 2. Once every
terminal admits a short local family, sufficiently many terminals in a
bounded-degree graph give one simultaneous uniform fan. -/
theorem uniformTerminalFan_of_shortPaths [Fintype V] [Fintype E] {q k d length n : ℕ}
    (site : Fin q ↪ V) (hl : G.Loopless) (outside : c ∉ Set.range site)
    (bounded : ∀ v, v ≠ c → Nat.card {e : E // G.Incident e v} ≤ d)
    (localPaths : ∀ i, G.ShortTerminalPaths c (site i) k length)
    (size : n * (d + 1) ^ (2 * length) ≤ q) :
    ∃ ray : Fin n ↪ Fin q, Nonempty (G.UniformTerminalFan c (ray.trans site) k) := by
  classical
  let near (i : Fin q) := Finset.univ.filter fun j => site j ∈ closedBall G c (2 * length) (site i)
  have self (i : Fin q) : i ∈ near i := by
    change i ∈ Finset.univ.filter _
    simp
  have bound (i : Fin q) : (near i).card ≤ (d + 1) ^ (2 * length) := by
    rw [← Finset.card_map site]
    exact (card_le_card (fun _ hx => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
      exact (Finset.mem_filter.mp hj).2)).trans (closedBall_card G c bounded _ _)
  have sym {i j : Fin q} (h : i ∈ near j) : j ∈ near i := by
    simpa [near, mem_closedBall, SimpleGraph.edist_comm] using h
  obtain ⟨selected, _, card, separate⟩ := selectSeparated near self (by positivity) bound
    (fun h => sym h) n Finset.univ (by simpa using size)
  let ray := (selected.orderEmbOfFin card).toEmbedding
  have apart {i j : Fin n} (different : i ≠ j) :
      ¬ (awayGraph G c).edist (site (ray i)) (site (ray j)) ≤ 2 * length := by
    intro close
    have excluded : ray j ∉ near (ray i) := separate (selected.orderIsoOfFin card i).property
      (selected.orderIsoOfFin card j).property (ray.injective.ne different)
    exact excluded (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_closedBall G c).mpr close⟩)
  have noMeeting {i j : Fin n} (different : i ≠ j) {v : V}
      (left : (awayGraph G c).edist (site (ray i)) v ≤ length)
      (right : (awayGraph G c).edist (site (ray j)) v ≤ length) : False := by
    apply apart different
    calc
      _ ≤ (awayGraph G c).edist (site (ray i)) v + (awayGraph G c).edist v (site (ray j)) :=
        SimpleGraph.edist_triangle
      _ ≤ (length : ℕ∞) + length := add_le_add left (by rwa [SimpleGraph.edist_comm])
      _ = _ := by simp [two_mul]
  let trail (i : Fin n × Fin k) : G.TrailRoute (insert c (Set.range (ray.trans site)))
      c (site (ray i.1)) := by
    let p := (localPaths (ray i.1)).walk i.2
    have neq : c ≠ site (ray i.1) := fun h => outside ⟨ray i.1, h.symm⟩
    refine ⟨p, fun h => neq (p.ends_eq_of_no_edges h), (localPaths (ray i.1)).edges_nodup _, ?_⟩
    intro e v used branch incident
    rcases Set.mem_insert_iff.mp branch with eq | ⟨j, eq⟩
    · exact Or.inl eq
    · have off : site (ray j) ≠ c := fun h => outside ⟨ray j, h⟩
      have here : site (ray j) ∈ p.vertices := eq.symm ▸ p.vertex_mem_of_incident used incident
      by_cases same : i.1 = j
      · exact Or.inr (eq.symm.trans (congrArg (fun x => site (ray x)) same.symm))
      · exact (noMeeting same ((localPaths (ray i.1)).edist_of_vertex G c here off)
          (by simp)).elim
  let routes (i : Fin n × Fin k) : G.Route (insert c (Set.range (ray.trans site)))
      c (site (ray i.1)) := (trail i).toRoute (fun h => outside ⟨ray i.1, h.symm⟩)
  refine ⟨ray, ⟨⟨routes, ?_⟩⟩⟩
  intro i j different
  rw [Set.disjoint_left]
  intro e ei ej
  have pi := (trail i).toRoute_subset _ e ei
  have pj := (trail j).toRoute_subset _ e ej
  change e ∈ ((localPaths (ray i.1)).walk i.2).edges at pi
  change e ∈ ((localPaths (ray j.1)).walk j.2).edges at pj
  by_cases same : i.1 = j.1
  · have ne : i.2 ≠ j.2 := fun h => different (Prod.ext same h)
    rw [← same] at pj
    exact Set.disjoint_left.mp ((localPaths (ray i.1)).disjoint ne) pi pj
  · obtain ⟨v, off, incident⟩ : ∃ v, v ≠ c ∧ G.Incident e v := by
      by_cases tail : G.tail e = c
      · exact ⟨G.head e, fun h => hl e (tail.trans h.symm), Or.inr rfl⟩
      · exact ⟨G.tail e, tail, Or.inl rfl⟩
    exact noMeeting same ((localPaths (ray i.1)).edist_of_vertex G c
      (((localPaths (ray i.1)).walk i.2).vertex_mem_of_incident pi incident) off)
      ((localPaths (ray j.1)).edist_of_vertex G c
        (((localPaths (ray j.1)).walk j.2).vertex_mem_of_incident pj incident) off)

theorem TerminalFan.magnitude_le_cutoff {q magnitude k : ℕ} {site : Fin q ↪ V}
    (F : G.TerminalFan c site magnitude k) :
    magnitude ≤ (Finset.univ.image F.endpoint).card * k := by
  classical
  calc
    magnitude = ∑ j ∈ Finset.univ.image F.endpoint,
        (Finset.univ.filter (fun i => F.endpoint i = j)).card := by
      rw [← Finset.card_eq_sum_card_image (f := F.endpoint), Finset.card_univ, Fintype.card_fin]
    _ ≤ ∑ _ ∈ Finset.univ.image F.endpoint, k := Finset.sum_le_sum fun j _ => F.capacity_le j
    _ = _ := by simp

end Multigraph
end ImmersionAssembly
