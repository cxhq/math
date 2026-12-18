import MultistarPacking
import IntegralFlowMenger

namespace ImmersionAssembly.Multigraph

open Finset
open scoped Classical

variable {V E : Type*} {G : Multigraph V E} {c : V}

namespace EdgeWalk

theorem end_mem_vertices {u v : V} (p : G.EdgeWalk u v) : v ∈ p.vertices := by
  have h := p.reverse.start_mem_vertices
  rwa [vertices_reverse, List.mem_reverse] at h

/-- Every occurrence on a walk gives a front and a suffix, still using
the original named edge sequence. -/
theorem split_at_vertex {u v x : V} (p : G.EdgeWalk u v) (hx : x ∈ p.vertices) :
    ∃ front : G.EdgeWalk u x, ∃ suffix : G.EdgeWalk x v, front.append suffix = p := by
  induction p with
  | nil u =>
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨EdgeWalk.nil (G := G) _, EdgeWalk.nil (G := G) _, rfl⟩
  | @cons u w _ e h tail ih =>
    rcases List.mem_cons.mp hx with eq | ht
    · subst x
      exact ⟨.nil u, .cons e h tail, rfl⟩
    · obtain ⟨front, suffix, eq⟩ := ih ht
      exact ⟨.cons e h front, suffix, by rw [EdgeWalk.append, eq]⟩

theorem vertices_length {u v : V} (p : G.EdgeWalk u v) :
    p.vertices.length = p.edges.length + 1 := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

private theorem append_vertex_mem_take {u v w : V} (front : G.EdgeWalk u v) (suffix : G.EdgeWalk v w)
    {n : ℕ} (size : front.edges.length < n) :
    v ∈ (front.append suffix).vertices.take n := by
  rw [vertices_append]
  have fits : front.vertices.length ≤ n := by rw [vertices_length]; omega
  apply List.take_subset_take_left _ fits
  rw [List.take_append_of_le_length (le_refl _), List.take_length]
  exact front.end_mem_vertices

private theorem incident_mem_take_edges {u v w : V} (front : G.EdgeWalk u v) (suffix : G.EdgeWalk v w)
    {n : ℕ} (size : front.edges.length < n) (simple : (front.append suffix).vertices.Nodup)
    {e : E} (used : e ∈ (front.append suffix).edges) (incident : G.Incident e v) :
    e ∈ (front.append suffix).edges.take n := by
  rw [edges_append]
  rw [edges_append] at used
  rw [vertices_append, List.nodup_append] at simple
  have suffix_start : v :: suffix.vertices.tail = suffix.vertices := by cases suffix <;> rfl
  have suffix_simple : suffix.vertices.Nodup := by
    rw [← suffix_start, List.nodup_cons]
    exact ⟨fun h => simple.2.2 _ front.end_mem_vertices _ h rfl, simple.2.1⟩
  rw [List.take_append, List.take_of_length_le size.le]
  rcases List.mem_append.mp used with h | h
  · exact List.mem_append_left _ h
  · apply List.mem_append_right
    have nonempty : suffix.edges ≠ [] := fun hempty => by simp [hempty] at h
    rw [suffix.eq_first_of_incident nonempty suffix_simple h incident]
    cases suffix with
    | nil => exact (nonempty rfl).elim
    | @cons _ _ _ a aj tail =>
      have positive : 0 < n - front.edges.length := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
      simp [hm, first]

private theorem length_le_twice_good {u v : V} (p : G.EdgeWalk u v) (good : V → Bool)
    (cover : ∀ e ∈ p.edges, ∃ x, good x = true ∧ G.Incident e x) :
    p.edges.length + (if good u then 1 else 0) ≤ 2 * (p.vertices.filter good).length := by
  induction p with
  | nil u => by_cases h : good u <;> simp [vertices, h]
  | @cons u w _ e joins tail ih =>
    have rest := ih fun f hf => cover f (List.mem_cons_of_mem _ hf)
    obtain ⟨x, hx, incident⟩ := cover e List.mem_cons_self
    have endpoint : good u = true ∨ good w = true := by
      rcases joins.incident_iff.mp incident with h | h
      · exact Or.inl (h ▸ hx)
      · exact Or.inr (h ▸ hx)
    by_cases hu : good u <;> by_cases hw : good w
    · simp [hu, hw] at rest ⊢
      omega
    · simp [hu, hw] at rest ⊢
      omega
    · simp [hu, hw] at rest ⊢
      omega
    · exact (endpoint.elim hu hw).elim

end EdgeWalk

/-- An edge-disjoint family of paths minimizing total length among families
with the same number of paths and the same two endpoints. -/
private structure MinimumPaths (G : Multigraph V E) (c u : V) (k : ℕ) where
  walk : Fin k → G.EdgeWalk c u
  vertices_nodup : ∀ i, (walk i).vertices.Nodup
  edges_nodup : ∀ i, (walk i).edges.Nodup
  disjoint : Pairwise (fun i j => Disjoint {e | e ∈ (walk i).edges} {e | e ∈ (walk j).edges})
  smallest : ∀ (other : Fin k → G.EdgeWalk c u),
    (∀ i, (other i).vertices.Nodup) → (∀ i, (other i).edges.Nodup) →
    Pairwise (fun i j => Disjoint {e | e ∈ (other i).edges} {e | e ∈ (other j).edges}) →
      (∑ i, (walk i).edges.length) ≤ ∑ i, (other i).edges.length

private theorem exists_minimumPaths [Fintype V] [Fintype E] {u : V} {k : ℕ}
    (different : c ≠ u) (linked : ∀ S : Set V, c ∈ S → u ∉ S → k ≤ (G.cut ∅ S).card) :
    Nonempty (MinimumPaths G c u k) := by
  classical
  let valid (p : Fin k → G.EdgeWalk c u) : Prop :=
    (∀ i, (p i).vertices.Nodup) ∧ (∀ i, (p i).edges.Nodup) ∧
      Pairwise (fun i j => Disjoint {e | e ∈ (p i).edges} {e | e ∈ (p j).edges})
  obtain ⟨edges, reaches, separated⟩ := G.edge_menger different linked
  choose candidate simple noRepeat inside using fun i => EdgeWalk.exists_path (reaches i)
  have candidateValid : valid candidate :=
    ⟨simple, noRepeat, fun i j h => (separated h).mono (inside i) (inside j)⟩
  have existsCost : ∃ n, ∃ p, valid p ∧ (∑ i, (p i).edges.length) = n :=
    ⟨_, candidate, candidateValid, rfl⟩
  obtain ⟨best, ⟨vs, es, disj⟩, cost⟩ := Nat.find_spec existsCost
  exact ⟨⟨best, vs, es, disj, fun p vs' es' disj' =>
    cost.symm ▸ Nat.find_min' existsCost ⟨p, ⟨vs', es', disj'⟩, rfl⟩⟩⟩

namespace MinimumPaths

variable {u : V} {k : ℕ} (P : MinimumPaths G c u k)

/-- An alternative front with no edge used by other paths cannot shorten
the chosen path. The alternative can meet the old suffix. -/
private theorem prefix_minimal {x : V} (i : Fin k) (front : G.EdgeWalk c x)
    (suffix : G.EdgeWalk x u) (same : front.append suffix = P.walk i) (other : G.EdgeWalk c x)
    (unused : ∀ j, j ≠ i → Disjoint {e | e ∈ other.edges} {e | e ∈ (P.walk j).edges}) :
    front.edges.length ≤ other.edges.length := by
  classical
  let path := other.append suffix
  obtain ⟨simple, vn, en, inside⟩ := EdgeWalk.exists_path
    (path.reaches (S := {e | e ∈ path.edges}) fun _ h => h)
  let replacement := Function.update P.walk i simple
  have repl (j : Fin k) (ne : j ≠ i) : replacement j = P.walk j := Function.update_of_ne ne _ _
  have repl_i : replacement i = simple := Function.update_self _ _ _
  have keeps (j : Fin k) (ne : j ≠ i) :
      Disjoint {e | e ∈ simple.edges} {e | e ∈ (P.walk j).edges} := by
    rw [Set.disjoint_left]
    intro e hp hq
    have he := inside e hp
    rw [Set.mem_setOf_eq, EdgeWalk.edges_append, List.mem_append] at he
    rcases he with he | he
    · exact Set.disjoint_left.mp (unused j ne) he hq
    · have kept : e ∈ (P.walk i).edges := by
        rw [← same, EdgeWalk.edges_append]
        exact List.mem_append_right _ he
      exact Set.disjoint_left.mp (P.disjoint ne.symm) kept hq
  have newVertices (j : Fin k) : (replacement j).vertices.Nodup := by
    rcases eq_or_ne j i with rfl | ne
    · rwa [repl_i]
    · rw [repl j ne]
      exact P.vertices_nodup j
  have newEdges (j : Fin k) : (replacement j).edges.Nodup := by
    rcases eq_or_ne j i with rfl | ne
    · rwa [repl_i]
    · rw [repl j ne]
      exact P.edges_nodup j
  have newDisjoint : Pairwise (fun j l =>
      Disjoint {e | e ∈ (replacement j).edges} {e | e ∈ (replacement l).edges}) := by
    intro j l ne
    rcases eq_or_ne j i with rfl | offJ
    · rw [repl_i, repl l ne.symm]
      exact keeps l ne.symm
    · rcases eq_or_ne l i with rfl | offL
      · rw [repl j offJ, repl_i]
        exact (keeps j offJ).symm
      · rw [repl j offJ, repl l offL]
        exact P.disjoint ne
  have total := P.smallest replacement newVertices newEdges newDisjoint
  have sums : (∑ j ∈ (Finset.univ : Finset (Fin k)).erase i, (replacement j).edges.length) =
      ∑ j ∈ (Finset.univ : Finset (Fin k)).erase i, (P.walk j).edges.length := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [repl j (Finset.ne_of_mem_erase hj)]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i), sums, repl_i] at total
  have subset : simple.edges.toFinset ⊆ path.edges.toFinset := by
    intro e he
    exact List.mem_toFinset.mpr (inside e (List.mem_toFinset.mp he))
  have small := (Finset.card_le_card subset).trans (List.toFinset_card_le path.edges)
  rw [List.toFinset_card_of_nodup en] at small
  have extent := congrArg (fun p : G.EdgeWalk c u => p.edges.length) same
  simp only [path, EdgeWalk.edges_append, List.length_append] at small extent
  omega

end MinimumPaths

/-- A named arm of length one or two in a peeled graph. -/
inductive ShortArm (G : Multigraph V E) (c : V) where
  | direct (site : V) (e : E) (joins : G.Joins e c site)
  | through (middle site : V) (e f : E) (first : G.Joins e c middle) (second : G.Joins f middle site)

namespace ShortArm

variable (a : G.ShortArm c)

noncomputable def vertices : Finset V :=
  match a with
  | .direct u _ _ => {u}
  | .through u v _ _ _ _ => {u, v}

noncomputable def edges : Finset E :=
  match a with
  | .direct _ e _ => {e}
  | .through _ _ e f _ _ => {e, f}

theorem vertices_card_le : a.vertices.card ≤ 2 := by
  cases a with
  | direct => simp [vertices]
  | through => exact Finset.card_le_two

theorem exists_walk {v : V} (onArm : v ∈ a.vertices) :
    ∃ p : G.EdgeWalk c v, p.edges.length ≤ 2 ∧ ∀ e ∈ p.edges, e ∈ a.edges := by
  cases a with
  | direct u e join =>
    obtain rfl : v = u := Finset.mem_singleton.mp onArm
    exact ⟨.cons e join (.nil _), by simp, by simp [edges]⟩
  | through u w e f left right =>
    rcases (Finset.mem_insert.mp onArm).imp id Finset.mem_singleton.mp with rfl | rfl
    · exact ⟨.cons e left (.nil _), by simp, by simp [edges]⟩
    · exact ⟨.cons e left (.cons f right (.nil _)), by simp, by simp [edges]⟩

end ShortArm

/-- The short-arm structure of a peeled graph. It suffices that every
non-center edge has an endpoint on one of the arms. -/
structure ShortArmCover (G : Multigraph V E) (c : V) where
  size : ℕ
  arm : Fin size → G.ShortArm c
  disjoint : Pairwise (fun i j => Disjoint ((arm i).edges : Set E) ((arm j).edges : Set E))
  covers : ∀ e, G.Incident e c ∨ ∃ i v, v ∈ (arm i).vertices ∧ G.Incident e v

namespace ShortArmCover

variable (A : G.ShortArmCover c) {u : V} {k : ℕ} (P : MinimumPaths G c u k)

private noncomputable def earlyEdges : Finset E :=
  Finset.univ.biUnion fun i => ((P.walk i).edges.take 2).toFinset

private theorem earlyEdges_card : (earlyEdges P).card ≤ 2 * k := by
  calc
    _ ≤ ∑ i : Fin k, ((P.walk i).edges.take 2).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin k, 2 := Finset.sum_le_sum fun i _ =>
      (List.toFinset_card_le _).trans (by simp)
    _ = _ := by simp [Nat.mul_comm]

private noncomputable def hit : Finset (Fin A.size) :=
  Finset.univ.filter fun i => ∃ j e, e ∈ (A.arm i).edges ∧ e ∈ (P.walk j).edges

private theorem hit_early {i : Fin A.size} (hi : i ∈ A.hit P) :
    ∃ e ∈ (A.arm i).edges, e ∈ earlyEdges P := by
  obtain ⟨j, a, ha, used⟩ := (Finset.mem_filter.mp hi).2
  have early_if_center {e : E} {i' : Fin k} (inc : G.Incident e c) (mem : e ∈ (P.walk i').edges) :
      e ∈ earlyEdges P := by
    apply Finset.mem_biUnion.mpr
    refine ⟨i', Finset.mem_univ _, List.mem_toFinset.mpr ?_⟩
    exact (EdgeWalk.nil (G := G) c).incident_mem_take_edges (P.walk i')
      (Nat.zero_lt_succ 1) (P.vertices_nodup i') mem inc
  generalize eqArm : A.arm i = arm at ha ⊢
  cases arm with
  | direct v e joins =>
    have eq : a = e := Finset.mem_singleton.mp ha
    exact ⟨e, Finset.mem_singleton_self _, early_if_center joins.left (eq ▸ used)⟩
  | through v w e f first second =>
    by_cases found : ∃ j, e ∈ (P.walk j).edges
    · obtain ⟨j', he⟩ := found
      exact ⟨e, Finset.mem_insert_self _ _, early_if_center first.left he⟩
    have aEq : a = f := Finset.mem_singleton.mp ((Finset.mem_insert.mp ha).resolve_left
      (fun h => found ⟨j, h ▸ used⟩))
    subst a
    have v_on_path := (P.walk j).vertex_mem_of_incident used second.left
    obtain ⟨front, suffix, eq⟩ := (P.walk j).split_at_vertex v_on_path
    have minimal := P.prefix_minimal j front suffix eq (.cons e first (.nil v)) (by
      intro i _
      rw [Set.disjoint_left]
      intro g hg huse
      have ge : g = e := List.mem_singleton.mp hg
      exact found ⟨i, ge ▸ huse⟩)
    have hlen : front.edges.length < 2 := by simpa using Nat.lt_succ_of_le minimal
    have near : f ∈ (P.walk j).edges.take 2 := by
      rw [← eq]
      exact front.incident_mem_take_edges suffix hlen (eq.symm ▸ P.vertices_nodup j)
        (eq.symm ▸ used) second.left
    exact ⟨f, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, List.mem_toFinset.mpr near⟩⟩

private theorem hit_card : (A.hit P).card ≤ 2 * k := by
  have select (i : A.hit P) := A.hit_early P i.property
  let e (i : A.hit P) := (select i).choose
  let inject : A.hit P ↪ earlyEdges P :=
    ⟨fun i => ⟨e i, (select i).choose_spec.2⟩, by
      intro i j h
      by_contra ne
      have same : e i = e j := congrArg Subtype.val h
      have hj : e j ∈ (A.arm j.val).edges := (select j).choose_spec.1
      rw [← same] at hj
      exact Set.disjoint_left.mp (A.disjoint (fun h => ne (Subtype.ext h))) (select i).choose_spec.1
        hj⟩
  have bound := Fintype.card_le_of_injective inject inject.injective
  exact (by simpa using bound : (A.hit P).card ≤ (earlyEdges P).card).trans (earlyEdges_card P)

private noncomputable def hitVertices : Finset V :=
  (A.hit P).biUnion fun i => (A.arm i).vertices

private theorem hitVertices_card : (A.hitVertices P).card ≤ 4 * k := by
  calc
    _ ≤ ∑ i ∈ A.hit P, (A.arm i).vertices.card := card_biUnion_le
    _ ≤ ∑ _ ∈ A.hit P, 2 := sum_le_sum fun i _ => (A.arm i).vertices_card_le
    _ = (A.hit P).card * 2 := by simp
    _ ≤ 4 * k := by
      have h := A.hit_card P
      omega

private theorem coveredVertex_early {i : Fin k} {a : Fin A.size} {v : V}
    (onArm : v ∈ (A.arm a).vertices) (notHit : a ∉ A.hit P) (onPath : v ∈ (P.walk i).vertices) :
    v ∈ (P.walk i).vertices.take 3 := by
  obtain ⟨front, suffix, eq⟩ := (P.walk i).split_at_vertex onPath
  obtain ⟨other, length, edges⟩ := (A.arm a).exists_walk onArm
  have minimal := P.prefix_minimal i front suffix eq other (by
    intro j _
    rw [Set.disjoint_left]
    exact fun e he hj => notHit (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨j, e, edges e he, hj⟩⟩))
  rw [← eq]
  exact front.append_vertex_mem_take suffix ((minimal.trans length).trans_lt (by decide))

include A in
private theorem shortest_length (i : Fin k) : (P.walk i).edges.length ≤ 8 * k + 6 := by
  let good := A.hitVertices P ∪ ((P.walk i).vertices.take 3).toFinset
  have goodCard : good.card ≤ 4 * k + 3 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (A.hitVertices_card P) ((List.toFinset_card_le _).trans (by simp)))
  have cover (e : E) (used : e ∈ (P.walk i).edges) : ∃ x ∈ good, G.Incident e x := by
    rcases A.covers e with root | ⟨a, v, onArm, inc⟩
    · refine ⟨c, Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr ?_)), root⟩
      exact (EdgeWalk.nil c).append_vertex_mem_take (P.walk i) (Nat.zero_lt_succ 2)
    · refine ⟨v, ?_, inc⟩
      by_cases hit : a ∈ A.hit P
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨a, hit, onArm⟩))
      · exact Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr
          (A.coveredVertex_early P onArm hit ((P.walk i).vertex_mem_of_incident used inc))))
  let mark (x : V) := decide (x ∈ good)
  have first := (P.walk i).length_le_twice_good mark (by simpa only [mark, decide_eq_true_eq] using cover)
  have nodup := (P.vertices_nodup i).filter mark
  have filterCard : ((P.walk i).vertices.filter mark).length ≤ good.card := by
    rw [← List.toFinset_card_of_nodup nodup]
    exact Finset.card_le_card fun _ h => of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp h)).2
  calc
    (P.walk i).edges.length ≤ _ := (Nat.le_add_right _ _).trans first
    _ ≤ 2 * (4 * k + 3) := Nat.mul_le_mul_left _ (filterCard.trans goodCard)
    _ = _ := by omega

include A in
/-- Short local paths in a peeled cover. Minimizing length alone bounds
each path by a linear function of the number of edge-disjoint paths. -/
theorem shortTerminalPaths [Fintype V] [Fintype E] {u : V} {k : ℕ}
    (different : c ≠ u) (linked : ∀ S : Set V, c ∈ S → u ∉ S → k ≤ (G.cut ∅ S).card) :
    Nonempty (G.ShortTerminalPaths c u k (8 * k + 6)) := by
  obtain ⟨P⟩ := exists_minimumPaths different linked
  exact ⟨⟨P.walk, P.vertices_nodup, P.edges_nodup, A.shortest_length P, P.disjoint⟩⟩

include A in
/-- Uniform fan extraction on the bounded-degree peeled graph in
Dvořák–Klimošová, Theorem 2. -/
theorem uniformTerminalFan [Fintype V] [Fintype E] {q k d n : ℕ}
    (site : Fin q ↪ V) (hl : G.Loopless) (outside : c ∉ Set.range site)
    (bounded : ∀ v, v ≠ c → Nat.card {e : E // G.Incident e v} ≤ d)
    (linked : ∀ i S, c ∈ S → site i ∉ S → k ≤ (G.cut ∅ S).card)
    (size : n * (d + 1) ^ (2 * (8 * k + 6)) ≤ q) :
    ∃ ray : Fin n ↪ Fin q, Nonempty (G.UniformTerminalFan c (ray.trans site) k) :=
  uniformTerminalFan_of_shortPaths G c site hl outside bounded
    (fun i => Classical.choice
      (A.shortTerminalPaths (fun h => outside ⟨i, h.symm⟩) (linked i))) size

end ShortArmCover

end ImmersionAssembly.Multigraph
