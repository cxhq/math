import MultistarReduction
import MultistarShortPaths

namespace ImmersionAssembly.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} {G : Multigraph V E} {c : V} {q size k : ℕ} {site : Fin q ↪ V}

private theorem EdgeWalk.incident_of_vertex {u v x : V} (p : G.EdgeWalk u v)
    (hx : x ∈ p.vertices) (other : x ≠ u) : ∃ e ∈ p.edges, G.Incident e x := by
  induction p with
  | nil _ => exact (other (List.mem_singleton.mp hx)).elim
  | @cons u w _ e joins rest ih =>
    have later := (List.mem_cons.mp hx).resolve_left other
    by_cases same : x = w
    · exact ⟨e, List.mem_cons_self, same.symm ▸ joins.right⟩
    · obtain ⟨f, hf, inc⟩ := ih later same
      exact ⟨f, List.mem_cons_of_mem _ hf, inc⟩

private theorem EdgeWalk.joins_of_length_eq_one {u v : V} (p : G.EdgeWalk u v)
    (len : p.edges.length = 1) : ∃ e ∈ p.edges, G.Joins e u v := by
  cases p with
  | nil _ => simp at len
  | @cons _ w _ e joins rest =>
    have empty : rest.edges = [] := by simpa using len
    obtain rfl := rest.ends_eq_of_no_edges empty
    exact ⟨e, List.mem_cons_self, joins⟩

/-- A capped fan represented by simple walks, for comparing lengths when
rerouting one arm. -/
structure WalkTerminalFan (G : Multigraph V E) (c : V) {q : ℕ} (site : Fin q ↪ V)
    (size k : ℕ) where
  arm : Fin size → Σ j : Fin q, G.EdgeWalk c (site j)
  simple : ∀ i, (arm i).2.vertices.Nodup
  trail : ∀ i, (arm i).2.edges.Nodup
  contacts : ∀ i j, site j ∈ (arm i).2.vertices → j = (arm i).1
  disjoint : Pairwise (fun i j => Disjoint {e | e ∈ (arm i).2.edges} {e | e ∈ (arm j).2.edges})
  capacity : ∀ j, (Finset.univ.filter (fun i => (arm i).1 = j)).card ≤ k

namespace WalkTerminalFan

noncomputable def ofTerminalFan (fan : G.TerminalFan c site size k)
    (outside : c ∉ Set.range site) : G.WalkTerminalFan c site size k := by
  choose path simple trail inside using fun i => EdgeWalk.exists_path (fan.routes i).reaches
  refine ⟨fun i => ⟨fan.endpoint i, path i⟩, simple, trail, ?_, ?_, fan.capacity_le⟩
  · intro i j hx
    obtain ⟨e, used, inc⟩ := (path i).incident_of_vertex hx (fun h => outside ⟨j, h⟩)
    rcases (fan.routes i).contacts (inside i e used)
      (Set.mem_insert_of_mem _ (Set.mem_range_self _)) inc with h | h
    · exact (outside ⟨j, h.1⟩).elim
    · exact site.injective h.1
  · intro i j different
    exact (fan.disjoint different).mono (inside i) (inside j)

variable (fan : G.WalkTerminalFan c site size k)

private def route (outside : c ∉ Set.range site) (i : Fin size) :
    G.Route (insert c (Set.range site)) c (site (fan.arm i).1) := by
  let walk := (fan.arm i).2
  have different : c ≠ site (fan.arm i).1 := fun h => outside ⟨(fan.arm i).1, h.symm⟩
  have nonempty : walk.edges ≠ [] := fun h => different (walk.ends_eq_of_no_edges h)
  have rev_nonempty : walk.reverse.edges ≠ [] := by simpa using nonempty
  have rev_simple : walk.reverse.vertices.Nodup := by
    simpa [EdgeWalk.vertices_reverse, walk] using fan.simple i
  refine ⟨different, {e | e ∈ walk.edges}, walk.first nonempty, walk.reverse.first rev_nonempty,
    walk.first_mem _, by simpa using walk.reverse.first_mem rev_nonempty,
    walk.first_incident _, walk.reverse.first_incident _, walk.reaches (fun _ h => h), ?_⟩
  intro e x used branch inc
  rcases Set.mem_insert_iff.mp branch with rfl | ⟨j, rfl⟩
  · exact Or.inl ⟨rfl, walk.eq_first_of_incident nonempty (fan.simple i) used inc⟩
  · have eq := fan.contacts i j (walk.vertex_mem_of_incident used inc)
    subst j
    exact Or.inr ⟨rfl, walk.reverse.eq_first_of_incident rev_nonempty rev_simple
      (by change e ∈ walk.edges at used; simpa using used) inc⟩

def toTerminalFan (outside : c ∉ Set.range site) :
    G.TerminalFan c site size k where
  endpoint i := (fan.arm i).1
  routes := fan.route outside
  disjoint := fan.disjoint
  capacity_le := fan.capacity

@[simp] theorem toTerminalFan_edges (outside : c ∉ Set.range site) (i : Fin size) :
    ((fan.toTerminalFan outside).routes i).edges = {e | e ∈ (fan.arm i).2.edges} := rfl

theorem unused_toTerminalFan (outside : c ∉ Set.range site) {i : Fin size} {e : E}
    (unused : e ∉ (fan.arm i).2.edges) :
    e ∉ ((fan.toTerminalFan outside).routes i).edges := unused

/-- The total length of a walk representation, counting each physical
edge once in its unique arm. -/
def length : ℕ := ∑ i, (fan.arm i).2.edges.length

theorem exists_minimum (fan : G.TerminalFan c site size k) (outside : c ∉ Set.range site) :
    ∃ best : G.WalkTerminalFan c site size k,
      ∀ candidate : G.WalkTerminalFan c site size k, best.length ≤ candidate.length := by
  let initial := ofTerminalFan fan outside
  have possible : ∃ n, ∃ p : G.WalkTerminalFan c site size k, p.length = n := ⟨_, initial, rfl⟩
  obtain ⟨best, least⟩ := Nat.find_spec possible
  exact ⟨best, fun p => least.symm ▸ Nat.find_min' possible ⟨p, rfl⟩⟩

/-- An unused incident edge at a terminal of degree at most the cap leaves
room for one more arm at that terminal. -/
theorem spareCapacity [Fintype E] {j : Fin q} {e : E}
    (outside : c ∉ Set.range site) (incident : G.Incident e (site j))
    (degree : Nat.card {f : E // G.Incident f (site j)} ≤ k)
    (unused : ∀ i, e ∉ (fan.arm i).2.edges) :
    (Finset.univ.filter fun i => (fan.arm i).1 = j).card < k := by
  classical
  let fiber := Finset.univ.filter fun i => (fan.arm i).1 = j
  let other := {f : E // G.Incident f (site j)}
  let last (i : fiber) : other := by
    let p := (fan.arm i.val).2.reverse
    have noEmpty : p.edges ≠ [] :=
      fun h => outside ⟨(fan.arm i.val).1, p.ends_eq_of_no_edges h⟩
    exact ⟨p.first noEmpty, congrArg site (Finset.mem_filter.mp i.property).2 ▸ p.first_incident noEmpty⟩
  have used (i : fiber) : (last i).val ∈ (fan.arm i.val).2.edges := by
    simpa [last] using EdgeWalk.first_mem (fan.arm i.val).2.reverse _
  have inj : Function.Injective last := by
    intro i l eq
    by_contra ne
    have shares := used l
    rw [← congrArg Subtype.val eq] at shares
    exact Set.disjoint_left.mp (fan.disjoint (fun h => ne (Subtype.ext h))) (used i) shares
  have missed : ¬ Function.Surjective last := by
    intro all
    obtain ⟨i, hi⟩ := all ⟨e, incident⟩
    have shares := used i
    rw [congrArg Subtype.val hi] at shares
    exact unused i shares
  have strict := Fintype.card_lt_of_injective_not_surjective last inj missed
  exact (by simpa only [Fintype.card_coe, Nat.card_eq_fintype_card] using strict :
    fiber.card < Nat.card other).trans_le degree

/-- Add an unused center-to-terminal edge while preserving the fan capacity. -/
def addDirect {j : Fin q} {e : E} (outside : c ∉ Set.range site)
    (joins : G.Joins e c (site j)) (unused : ∀ i, e ∉ (fan.arm i).2.edges)
    (spare : (Finset.univ.filter fun i => (fan.arm i).1 = j).card < k) :
    G.WalkTerminalFan c site (size + 1) k := by
  let first : Σ j : Fin q, G.EdgeWalk c (site j) := ⟨j, .cons e joins (.nil _)⟩
  let arms := Fin.cases (motive := fun _ => Σ j : Fin q, G.EdgeWalk c (site j)) first fan.arm
  have zero : arms 0 = first := Fin.cases_zero
  have succ (i : Fin size) : arms i.succ = fan.arm i := Fin.cases_succ i
  have one (f : E) : f ∈ first.2.edges ↔ f = e := by
    change f ∈ [e] ↔ f = e
    exact List.mem_singleton
  refine ⟨arms, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · have ne : c ≠ site j := fun h => outside ⟨j, h.symm⟩
      rw [zero]
      change [c, site j].Nodup
      simp [ne]
    · rw [succ]
      exact fan.simple a
  · intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · rw [zero]
      exact List.nodup_singleton e
    · rw [succ]
      exact fan.trail a
  · intro i a
    refine Fin.cases ?_ (fun b => ?_) i
    · rw [zero]
      change site a ∈ [c, site j] → a = j
      intro member
      exact site.injective (List.mem_singleton.mp ((List.mem_cons.mp member).resolve_left
        (fun he => outside ⟨a, he⟩)))
    · rw [succ]
      exact fan.contacts b a
  · intro i l different
    revert different
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases (fun notEq => (notEq rfl).elim) (fun b _ => ?_) l
      rw [zero, succ]
      exact Set.disjoint_left.mpr fun f hf hf' => unused b (((one f).mp hf) ▸ hf')
    · refine Fin.cases (fun _ => ?_) (fun b ne => ?_) l
      · rw [succ, zero]
        exact Set.disjoint_left.mpr fun f hf hf' => unused a (((one f).mp hf') ▸ hf)
      · rw [succ, succ]
        exact fan.disjoint (fun h => ne (congrArg Fin.succ h))
  · intro a
    rw [Fin.card_filter_univ_succ]
    simp only [zero, succ, first]
    split_ifs with h
    · subst a
      exact spare
    · exact fan.capacity a

private theorem size_le_edges [Fintype E] (F : G.WalkTerminalFan c site size k)
    (outside : c ∉ Set.range site) : size ≤ Fintype.card E := by
  let first (i : Fin size) := ((F.toTerminalFan outside).routes i).first
  have inj : Function.Injective first := by
    intro i j h
    by_contra ne
    have used : first j ∈ ((F.toTerminalFan outside).routes j).edges :=
      ((F.toTerminalFan outside).routes j).first_mem
    rw [← h] at used
    exact Set.disjoint_left.mp ((F.toTerminalFan outside).disjoint ne)
      ((F.toTerminalFan outside).routes i).first_mem used
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective first inj

private theorem restrictToActive (outside : c ∉ Set.range site) :
    ∃ (r : ℕ) (ray : Fin r ↪ Fin q) (active : G.WalkTerminalFan c (ray.trans site) size k),
      Function.Surjective (fun i => (active.arm i).1) ∧ active.length = fan.length := by
  obtain ⟨r, ray, F, full, origin, _⟩ := (fan.toTerminalFan outside).exists_active_restriction
  let arm (i : Fin size) : Σ j : Fin r, G.EdgeWalk c ((ray.trans site) j) :=
    ⟨F.endpoint i, (fan.arm i).2.copy rfl (congrArg site (origin i).symm)⟩
  have edges (i : Fin size) : (arm i).2.edges = (fan.arm i).2.edges := by
    change ((fan.arm i).2.copy rfl (congrArg site (origin i).symm)).edges = (fan.arm i).2.edges
    exact EdgeWalk.edges_copy _ _ _
  have vertices (i : Fin size) : (arm i).2.vertices = (fan.arm i).2.vertices := by
    change ((fan.arm i).2.copy rfl (congrArg site (origin i).symm)).vertices = (fan.arm i).2.vertices
    exact EdgeWalk.vertices_copy _ _ _
  let active : G.WalkTerminalFan c (ray.trans site) size k := by
    refine ⟨arm, fun i => vertices i ▸ fan.simple i, fun i => edges i ▸ fan.trail i, ?_, ?_, F.capacity_le⟩
    · intro i j visit
      apply ray.injective
      exact (fan.contacts i (ray j) (vertices i ▸ visit)).trans (origin i).symm
    · intro i j distinct
      rw [edges, edges]
      exact fan.disjoint distinct
  refine ⟨r, ray, active, full, ?_⟩
  simp only [length, active, edges]

/-- Among fans above a magnitude threshold, maximize the magnitude before
minimizing length, allowing any subset of the designated terminals. When
unused edges meet active terminals of degree at most the cap, the shortened
fan saturates the edges at the center. -/
theorem exists_shortest_saturated [Fintype E] (initial : G.TerminalFan c site size k)
    (outside : c ∉ Set.range site)
    (support : ∀ (r : ℕ) (ray : Fin r ↪ Fin q) n, size ≤ n →
      ∀ other : G.TerminalFan c (ray.trans site) n k, ∀ e,
      (∀ i, e ∉ (other.routes i).edges) →
        ∃ j, G.Incident e (site (ray j)) ∧ Nat.card {f : E // G.Incident f (site (ray j))} ≤ k) :
    ∃ n ≥ size, ∃ (r : ℕ) (ray : Fin r ↪ Fin q) (best : G.WalkTerminalFan c (ray.trans site) n k),
      Function.Surjective (fun i => (best.arm i).1) ∧
      (∀ other : G.WalkTerminalFan c (ray.trans site) n k, best.length ≤ other.length) ∧
      ∀ e, (∀ i, e ∉ (best.arm i).2.edges) → ¬ G.Incident e c := by
  classical
  let feasible (n : ℕ) := size ≤ n ∧ ∃ (r : ℕ) (ray : Fin r ↪ Fin q),
    Nonempty (G.WalkTerminalFan c (ray.trans site) n k)
  have first : feasible size := ⟨le_rfl, q, Function.Embedding.refl _, ⟨ofTerminalFan initial outside⟩⟩
  let n := Nat.findGreatest feasible (Fintype.card E)
  have ⟨bound, r₁, ray₁, ⟨candidate⟩⟩ : feasible n :=
    Nat.findGreatest_spec ((ofTerminalFan initial outside).size_le_edges outside) first
  have possible : ∃ length, ∃ (r : ℕ) (ray : Fin r ↪ Fin q)
      (p : G.WalkTerminalFan c (ray.trans site) n k), p.length = length :=
    ⟨_, r₁, ray₁, candidate, rfl⟩
  obtain ⟨r₂, ray₂, shortest, least⟩ := Nat.find_spec possible
  have selectedOutside {r : ℕ} (ray : Fin r ↪ Fin q) : c ∉ Set.range (ray.trans site) := by
    rintro ⟨j, hit⟩
    exact outside ⟨ray j, hit⟩
  obtain ⟨r₃, active, best, used, same⟩ := shortest.restrictToActive (selectedOutside ray₂)
  let ray := active.trans ray₂
  refine ⟨n, bound, r₃, ray, best, used, ?_, ?_⟩
  · intro other
    exact same.trans_le (least.trans_le (Nat.find_min' possible ⟨r₃, ray, other, rfl⟩))
  intro e unused atCenter
  have off := selectedOutside ray
  obtain ⟨j, atRay, degree⟩ := support r₃ ray n bound (best.toTerminalFan off) e
    (fun i => best.unused_toTerminalFan off (unused i))
  have ne : c ≠ site (ray j) := fun h => outside ⟨ray j, h.symm⟩
  have joins : G.Joins e c (site (ray j)) := by
    rcases atCenter with ht | hh
    · exact Or.inl ⟨ht, atRay.resolve_left (fun h => ne (ht.symm.trans h))⟩
    · exact Or.inr ⟨atRay.resolve_right (fun h => ne (hh.symm.trans h)), hh⟩
  let next := best.addDirect off joins unused (best.spareCapacity off atRay degree unused)
  have step : feasible (n + 1) := ⟨bound.trans (Nat.le_succ n), r₃, ray, ⟨next⟩⟩
  have impossible := Nat.le_findGreatest (next.size_le_edges off) step
  change n + 1 ≤ n at impossible
  omega

/-- A local replacement at an internal vertex, using an unused edge into a
terminal of host degree at most the cap. The replaced suffix can be any
nonempty suffix of the old arm. -/
theorem reroute [Fintype E] (outside : c ∉ Set.range site)
    {i : Fin size} {j : Fin q} {x : V} {e : E} (privateVertex : x ∉ insert c (Set.range site))
    (front : G.EdgeWalk c x) (suffix : G.EdgeWalk x (site (fan.arm i).1))
    (split : front.append suffix = (fan.arm i).2) (joins : G.Joins e x (site j))
    (degree : Nat.card {f : E // G.Incident f (site j)} ≤ k)
    (unused : ∀ l, e ∉ (fan.arm l).2.edges) :
    ∃ other : G.WalkTerminalFan c site size k,
      other.length + suffix.edges.length = fan.length + 1 ∧
      ∀ f ∈ suffix.edges, ∀ l, f ∉ (other.arm l).2.edges := by
  classical
  let fresh := front.append (.cons e joins (.nil _))
  let replacement := Function.update fan.arm i (⟨j, fresh⟩ : Σ j, G.EdgeWalk c (site j))
  have at_i : replacement i = ⟨j, fresh⟩ := Function.update_self _ _ _
  have at_other (l : Fin size) (ne : l ≠ i) : replacement l = fan.arm l :=
    Function.update_of_ne ne _ _
  have prefix_edges : front.edges ⊆ (fan.arm i).2.edges := by
    rw [← split, EdgeWalk.edges_append]
    exact List.subset_append_left _ _
  have wholeSimple := fan.simple i
  rw [← split, EdgeWalk.vertices_append, List.nodup_append] at wholeSimple
  have target_after : site (fan.arm i).1 ∈ suffix.vertices.tail := by
    have target := suffix.end_mem_vertices
    rw [show suffix.vertices = x :: suffix.vertices.tail by cases suffix <;> rfl] at target
    exact (List.mem_cons.mp target).resolve_left (fun h => privateVertex
      (Set.mem_insert_of_mem _ ⟨(fan.arm i).1, h⟩))
  have prefix_avoids (l : Fin q) : site l ∉ front.vertices := by
    intro onPrefix
    have onCurrent : site l ∈ (fan.arm i).2.vertices := by
      rw [← split, EdgeWalk.vertices_append]
      exact List.mem_append_left _ onPrefix
    obtain rfl : l = (fan.arm i).1 := fan.contacts i l onCurrent
    exact wholeSimple.2.2 _ onPrefix _ target_after rfl
  have freshEdges : fresh.edges = front.edges ++ [e] := by simp [fresh]
  have freshVertices : fresh.vertices = front.vertices ++ [site j] := by
    simp [fresh, EdgeWalk.vertices_append, EdgeWalk.vertices]
  have freshSimple : fresh.vertices.Nodup := by
    rw [freshVertices, List.nodup_append]
    refine ⟨wholeSimple.1, by simp, ?_⟩
    intro u hu v hv eq
    obtain rfl := List.mem_singleton.mp hv
    exact prefix_avoids j (eq ▸ hu)
  have freshTrail : fresh.edges.Nodup := by
    rw [freshEdges, List.nodup_append]
    have noRepeat := fan.trail i
    rw [← split, EdgeWalk.edges_append, List.nodup_append] at noRepeat
    refine ⟨noRepeat.1, by simp, ?_⟩
    intro f hf g hg eq
    obtain rfl := List.mem_singleton.mp hg
    exact unused i (prefix_edges (eq ▸ hf))
  have freshContacts (l : Fin q) (onPath : site l ∈ fresh.vertices) : l = j := by
    rw [freshVertices] at onPath
    exact site.injective (List.mem_singleton.mp ((List.mem_append.mp onPath).resolve_left (prefix_avoids l)))
  have freshDisjoint (l : Fin size) (ne : i ≠ l) :
      Disjoint {f | f ∈ fresh.edges} {f | f ∈ (fan.arm l).2.edges} := by
    rw [Set.disjoint_left]
    intro f here there
    change f ∈ fresh.edges at here
    rw [freshEdges] at here
    rcases List.mem_append.mp here with h | h
    · exact Set.disjoint_left.mp (fan.disjoint ne) (prefix_edges h) there
    · exact unused l (List.mem_singleton.mp h ▸ there)
  have newCapacity (l : Fin q) : (Finset.univ.filter fun r => (replacement r).1 = l).card ≤ k := by
    let old := Finset.univ.filter fun r => (fan.arm r).1 = l
    by_cases same : j = l
    · subst l
      have subset : (Finset.univ.filter fun r => (replacement r).1 = j) ⊆ insert i old := by
        intro r hr
        by_cases eq : r = i
        · exact Finset.mem_insert.mpr (Or.inl eq)
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa only [at_other r eq] using (Finset.mem_filter.mp hr).2⟩)
      calc
        _ ≤ (insert i old).card := Finset.card_le_card subset
        _ ≤ old.card + 1 := Finset.card_insert_le _ _
        _ ≤ k := Nat.succ_le_of_lt (fan.spareCapacity outside joins.right degree unused)
    · refine (Finset.card_le_card (t := old) ?_).trans (fan.capacity l)
      intro r hr
      have assigned := (Finset.mem_filter.mp hr).2
      have ne : r ≠ i := fun h => same (by simpa only [h, at_i] using assigned)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [at_other r ne] using assigned⟩
  let other : G.WalkTerminalFan c site size k :=
    { arm := replacement
      simple := fun l => by
        by_cases h : l = i
        · subst l
          rw [at_i]
          exact freshSimple
        · rw [at_other l h]
          exact fan.simple l
      trail := fun l => by
        by_cases h : l = i
        · subst l
          rw [at_i]
          exact freshTrail
        · rw [at_other l h]
          exact fan.trail l
      contacts := fun l j h => by
        by_cases same : l = i
        · subst l
          rw [at_i] at h ⊢
          exact freshContacts j h
        · rw [at_other l same] at h ⊢
          exact fan.contacts l j h
      disjoint := by
        intro l m different
        change Disjoint {f | f ∈ (replacement l).2.edges} {f | f ∈ (replacement m).2.edges}
        by_cases li : l = i
        · subst l
          rw [at_i, at_other m different.symm]
          exact freshDisjoint m different
        · by_cases mi : m = i
          · subst m
            rw [at_i, at_other l li]
            exact (freshDisjoint l different.symm).symm
          · rw [at_other l li, at_other m mi]
            exact fan.disjoint different
      capacity := newCapacity }
  refine ⟨other, ?_, ?_⟩
  · unfold length
    have mem : i ∈ (Finset.univ : Finset (Fin size)) := Finset.mem_univ _
    rw [← Finset.sum_erase_add _ _ mem, ← Finset.sum_erase_add _ _ mem]
    change (∑ l ∈ Finset.univ.erase i, (replacement l).2.edges.length) +
      (replacement i).2.edges.length + suffix.edges.length = _
    have unchanged : (∑ l ∈ Finset.univ.erase i, (replacement l).2.edges.length) =
        ∑ l ∈ Finset.univ.erase i, (fan.arm l).2.edges.length :=
      Finset.sum_congr rfl fun l hl => by rw [at_other l (Finset.ne_of_mem_erase hl)]
    rw [unchanged, at_i]
    change _ + fresh.edges.length + _ = _
    rw [freshEdges, ← split, EdgeWalk.edges_append, List.length_append, List.length_append]
    simp
    omega
  · intro f inSuffix l used
    change f ∈ (replacement l).2.edges at used
    have inOld : f ∈ (fan.arm i).2.edges := by
      rw [← split, EdgeWalk.edges_append]
      exact List.mem_append_right _ inSuffix
    by_cases same : l = i
    · subst l
      rw [at_i] at used
      change f ∈ fresh.edges at used
      rw [freshEdges] at used
      rcases List.mem_append.mp used with h | h
      · have noRepeat := fan.trail i
        rw [← split, EdgeWalk.edges_append, List.nodup_append] at noRepeat
        exact noRepeat.2.2 _ h _ inSuffix rfl
      · exact unused i (List.mem_singleton.mp h ▸ inOld)
    · rw [at_other l same] at used
      exact Set.disjoint_left.mp (fan.disjoint (Ne.symm same)) inOld used

/-- In a shortest fan, an unused edge to a terminal of degree at most the
cap can touch an internal vertex only immediately before the old terminal. -/
theorem suffix_length_of_minimum [Fintype E] (outside : c ∉ Set.range site)
    (minimum : ∀ other : G.WalkTerminalFan c site size k, fan.length ≤ other.length)
    {i : Fin size} {j : Fin q} {x : V} {e : E} (privateVertex : x ∉ insert c (Set.range site))
    (front : G.EdgeWalk c x) (suffix : G.EdgeWalk x (site (fan.arm i).1))
    (split : front.append suffix = (fan.arm i).2) (joins : G.Joins e x (site j))
    (degree : Nat.card {f : E // G.Incident f (site j)} ≤ k)
    (unused : ∀ l, e ∉ (fan.arm l).2.edges) : suffix.edges.length = 1 := by
  obtain ⟨other, cost, _⟩ := fan.reroute outside privateVertex front suffix split joins degree unused
  have old_le_new := minimum other
  have nonzero : suffix.edges.length ≠ 0 := by
    intro empty
    have same := suffix.ends_eq_of_no_edges (List.length_eq_zero_iff.mp empty)
    exact privateVertex (Set.mem_insert_of_mem _ ⟨(fan.arm i).1, same.symm⟩)
  omega

/-- If the unused-edge support condition holds over all fans in the
host, the old endpoint of this penultimate suffix also has low degree. -/
theorem endpoint_degree_of_minimum [Fintype E] (outside : c ∉ Set.range site)
    (minimum : ∀ other : G.WalkTerminalFan c site size k, fan.length ≤ other.length)
    (degreeSupport : ∀ other : G.TerminalFan c site size k, ∀ e,
      (∀ i, e ∉ (other.routes i).edges) →
        ∃ j, G.Incident e (site j) ∧ Nat.card {f : E // G.Incident f (site j)} ≤ k)
    {i : Fin size} {j : Fin q} {x : V} {e : E} (privateVertex : x ∉ insert c (Set.range site))
    (front : G.EdgeWalk c x) (suffix : G.EdgeWalk x (site (fan.arm i).1))
    (split : front.append suffix = (fan.arm i).2) (joins : G.Joins e x (site j))
    (degree : Nat.card {f : E // G.Incident f (site j)} ≤ k)
    (unused : ∀ l, e ∉ (fan.arm l).2.edges) :
    Nat.card {f : E // G.Incident f (site (fan.arm i).1)} ≤ k := by
  have penultimate := fan.suffix_length_of_minimum outside minimum privateVertex
    front suffix split joins degree unused
  obtain ⟨f, hf, oldEnds⟩ := suffix.joins_of_length_eq_one penultimate
  obtain ⟨other, _, freed⟩ := fan.reroute outside privateVertex front suffix split joins degree unused
  obtain ⟨endpoint, touches, small⟩ := degreeSupport (other.toTerminalFan outside) f
    (fun l => other.unused_toTerminalFan outside (freed f hf l))
  have same := (oldEnds.incident_iff.mp touches).resolve_left (fun h => privateVertex
    (Set.mem_insert_of_mem _ ⟨endpoint, h⟩))
  simpa only [same] using small

end WalkTerminalFan
end ImmersionAssembly.Multigraph
