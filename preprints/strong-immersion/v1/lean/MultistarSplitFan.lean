import MaderSplit
import MultistarReroute
import MultistarSplitPairs

namespace ImmersionAssembly.Multigraph

open Finset
open scoped Classical

universe u v

variable {V : Type u} {E : Type v} {G : Multigraph V E} {c x : V}
variable {q size k : ℕ} {site : Fin q ↪ V}

namespace EdgeWalk

private theorem split_at_edge {u v : V} (walk : G.EdgeWalk u v) {e : E} (used : e ∈ walk.edges) :
    ∃ (a b : V) (front : G.EdgeWalk u a) (rest : G.EdgeWalk b v) (joins : G.Joins e a b),
      front.append (.cons e joins rest) = walk := by
  induction walk with
  | nil _ => simp at used
  | @cons u w _ f joins rest ih =>
    rcases List.mem_cons.mp used with rfl | other
    · exact ⟨u, w, .nil u, rest, joins, rfl⟩
    · obtain ⟨a, b, front, last, h, eq⟩ := ih other
      exact ⟨a, b, .cons f joins front, last, h, by rw [EdgeWalk.append, eq]⟩

end EdgeWalk

namespace SplitPair

variable (p : G.SplitPair x)

private def Avoids {u v : V} (walk : G.EdgeWalk u v) : Prop :=
  ∀ e ∈ walk.edges, e ≠ p.first ∧ e ≠ p.second

private def retain {u v : V} (walk : G.EdgeWalk u v) (safe : p.Avoids walk) :
    p.graph.EdgeWalk u v :=
  match walk with
  | .nil u => .nil u
  | .cons e joins rest =>
    .cons (.inl ⟨e, safe e List.mem_cons_self⟩) joins
      (retain rest fun f use => safe f (List.mem_cons_of_mem _ use))

private theorem retain_vertices {u v : V} (walk : G.EdgeWalk u v) (safe : p.Avoids walk) :
    (p.retain walk safe).vertices = walk.vertices := by
  induction walk with
  | nil _ => rfl
  | cons _ _ _ ih => simp [retain, ih]

private theorem retain_mem {u v : V} (walk : G.EdgeWalk u v) (safe : p.Avoids walk)
    (e : p.Edges) :
    e ∈ (p.retain walk safe).edges ↔
      match e with
      | .inl old => old.val ∈ walk.edges
      | .inr _ => False := by
  induction walk with
  | nil _ => cases e <;> simp [retain]
  | @cons u w v f joins rest ih =>
    cases e with
    | inl e =>
      simp only [retain, EdgeWalk.edges_cons, List.mem_cons, Sum.inl.injEq, Subtype.ext_iff]
      exact or_congr Iff.rfl (ih _)
    | inr e =>
      simp only [retain, EdgeWalk.edges_cons, List.mem_cons, Sum.inr_ne_inl, false_or]
      exact ih _

private theorem retain_trail {u v : V} (walk : G.EdgeWalk u v) (safe : p.Avoids walk)
    (trail : walk.edges.Nodup) : (p.retain walk safe).edges.Nodup := by
  induction walk with
  | nil _ => simp [retain]
  | @cons u w v e joins rest ih =>
    obtain ⟨fresh, restTrail⟩ := List.nodup_cons.mp trail
    have restSafe : p.Avoids rest := fun f used => safe f (List.mem_cons_of_mem _ used)
    apply List.nodup_cons.mpr
    exact ⟨fun h => fresh ((p.retain_mem rest restSafe (.inl ⟨e, safe e List.mem_cons_self⟩)).mp h),
      ih restSafe restTrail⟩

private structure ArmPath {F : Type*} (H : Multigraph V F) (c : V) (site : Fin q ↪ V) (j : Fin q) where
  walk : H.EdgeWalk c (site j)
  simple : walk.vertices.Nodup
  trail : walk.edges.Nodup
  contact : ∀ l, site l ∈ walk.vertices → l = j

private def oldArm (fan : G.WalkTerminalFan c site size k) (i : Fin size)
    (safe : p.Avoids (fan.arm i).2) : ArmPath p.graph c site (fan.arm i).1 where
  walk := p.retain (fan.arm i).2 safe
  simple := by rw [p.retain_vertices]; exact fan.simple i
  trail := p.retain_trail _ safe (fan.trail i)
  contact := fun l h => fan.contacts i l (by rwa [p.retain_vertices] at h)

private def appendArm {a : V} {j : Fin q} (front : p.graph.EdgeWalk c a)
    (simple : front.vertices.Nodup) (trail : front.edges.Nodup)
    (off : ∀ l, site l ∉ front.vertices) (e : p.Edges)
    (joins : p.graph.Joins e a (site j)) (fresh : e ∉ front.edges) :
    ArmPath p.graph c site j := by
  let walk := front.append (.cons e joins (.nil _))
  have vertices : walk.vertices = front.vertices ++ [site j] := by
    simp [walk, EdgeWalk.vertices_append, EdgeWalk.vertices]
  have edges : walk.edges = front.edges ++ [e] := by simp [walk]
  refine ⟨walk, ?_, ?_, ?_⟩
  · rw [vertices, List.nodup_append]
    exact ⟨simple, by simp, fun u hu v hv eq => off j (eq.trans (List.mem_singleton.mp hv) ▸ hu)⟩
  · rw [edges, List.nodup_append]
    exact ⟨trail, by simp, fun f hf g hg eq => fresh (eq.trans (List.mem_singleton.mp hg) ▸ hf)⟩
  · intro l contact
    rw [vertices, List.mem_append] at contact
    exact site.injective (List.mem_singleton.mp (contact.resolve_left (off l)))

private theorem appendArm_edges {a : V} {j : Fin q} (front : p.graph.EdgeWalk c a)
    (simple : front.vertices.Nodup) (trail : front.edges.Nodup)
    (off : ∀ l, site l ∉ front.vertices) (e : p.Edges)
    (joins : p.graph.Joins e a (site j)) (fresh : e ∉ front.edges) :
    (p.appendArm front simple trail off e joins fresh).walk.edges = front.edges ++ [e] := by
  simp [appendArm]

private theorem oldArm_disjoint (fan : G.WalkTerminalFan c site size k) {i j : Fin size} (ne : i ≠ j)
    (safeI : p.Avoids (fan.arm i).2) (safeJ : p.Avoids (fan.arm j).2) :
    Disjoint {e | e ∈ (p.oldArm fan i safeI).walk.edges} {e | e ∈ (p.oldArm fan j safeJ).walk.edges} := by
  rw [Set.disjoint_left]
  intro e hi hj
  have hi := (p.retain_mem (fan.arm i).2 safeI e).mp hi
  have hj := (p.retain_mem (fan.arm j).2 safeJ e).mp hj
  cases e with
  | inl e => exact Set.disjoint_left.mp (fan.disjoint ne) hi hj
  | inr _ => exact hi

/-- Splitting two unused incidences keeps the entire existing walk fan. -/
def retainWalkFan (fan : G.WalkTerminalFan c site size k)
    (unusedFirst : ∀ i, p.first ∉ (fan.arm i).2.edges)
    (unusedSecond : ∀ i, p.second ∉ (fan.arm i).2.edges) :
    p.graph.WalkTerminalFan c site size k := by
  have safe (i : Fin size) : p.Avoids (fan.arm i).2 :=
    fun _ use => ⟨fun h => unusedFirst i (h ▸ use), fun h => unusedSecond i (h ▸ use)⟩
  let mapped (i : Fin size) := p.oldArm fan i (safe i)
  exact ⟨fun i => ⟨(fan.arm i).1, (mapped i).walk⟩, fun i => (mapped i).simple,
    fun i => (mapped i).trail, fun i => (mapped i).contact,
    fun i j ne => p.oldArm_disjoint fan ne (safe i) (safe j), fan.capacity⟩

private def replaceArm (fan : G.WalkTerminalFan c site size k) (i : Fin size) {j : Fin q}
    (newArm : ArmPath p.graph c site j)
    (safe : ∀ l, l ≠ i → p.Avoids (fan.arm l).2)
    (compatible : ∀ l (ne : l ≠ i), Disjoint {e | e ∈ newArm.walk.edges}
      {e | e ∈ (p.oldArm fan l (safe l ne)).walk.edges})
    (room : (univ.filter fun l => (fan.arm l).1 = j).card < k) :
    p.graph.WalkTerminalFan c site size k := by
  classical
  let newPath (l : Fin size) : Σ j, p.graph.EdgeWalk c (site j) :=
    if h : l = i then ⟨j, newArm.walk⟩ else ⟨(fan.arm l).1, (p.oldArm fan l (safe l h)).walk⟩
  have chosen : newPath i = ⟨j, newArm.walk⟩ := dif_pos rfl
  have retained (l : Fin size) (ne : l ≠ i) :
      newPath l = ⟨(fan.arm l).1, (p.oldArm fan l (safe l ne)).walk⟩ := dif_neg ne
  refine ⟨newPath, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    by_cases h : l = i
    · subst l
      rw [chosen]
      exact newArm.simple
    · rw [retained l h]
      exact (p.oldArm fan l (safe l h)).simple
  · intro l
    by_cases h : l = i
    · subst l
      rw [chosen]
      exact newArm.trail
    · rw [retained l h]
      exact (p.oldArm fan l (safe l h)).trail
  · intro l t
    by_cases h : l = i
    · subst l
      rw [chosen]
      exact newArm.contact t
    · rw [retained l h]
      exact (p.oldArm fan l (safe l h)).contact t
  · intro a b different
    by_cases ai : a = i
    · subst a
      rw [chosen, retained b different.symm]
      exact compatible b different.symm
    · by_cases bi : b = i
      · subst b
        rw [chosen, retained a ai]
        exact (compatible a ai).symm
      · rw [retained a ai, retained b bi]
        exact p.oldArm_disjoint fan different (safe a ai) (safe b bi)
  · intro t
    let before := univ.filter fun l => (fan.arm l).1 = t
    by_cases same : t = j
    · subst t
      have subset : (univ.filter fun l => (newPath l).1 = j) ⊆ insert i before := by
        intro l hl
        by_cases hi : l = i
        · exact Finset.mem_insert.mpr (Or.inl hi)
        · apply Finset.mem_insert_of_mem
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          have old := (Finset.mem_filter.mp hl).2
          rw [retained l hi] at old
          exact old
      exact ((Finset.card_le_card subset).trans (Finset.card_insert_le _ _)).trans (Nat.succ_le_of_lt room)
    · refine (Finset.card_le_card (t := before) ?_).trans (fan.capacity t)
      intro l hl
      have assigned := (Finset.mem_filter.mp hl).2
      have ne : l ≠ i := by
        rintro rfl
        rw [chosen] at assigned
        exact same assigned.symm
      rw [retained l ne] at assigned
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, assigned⟩

private theorem reroute_split_front (fan : G.WalkTerminalFan c site size k) {i : Fin size}
    {a b : V} (front : G.EdgeWalk c a) (rest : G.EdgeWalk b (site (fan.arm i).1))
    (joins : G.Joins p.second a b) (split : front.append (.cons p.second joins rest) = (fan.arm i).2)
    (unusedFirst : ∀ l, p.first ∉ (fan.arm l).2.edges)
    {j : Fin q} (step : p.Edges) (endStep : p.graph.Joins step a (site j))
    (stepUnused : ∀ old : p.RemainingEdges, Sum.inl old = step → ∀ l, old.val ∉ (fan.arm l).2.edges)
    (room : (univ.filter fun l => (fan.arm l).1 = j).card < k) :
    Nonempty (p.graph.WalkTerminalFan c site size k) := by
  have simple := fan.simple i
  rw [← split, EdgeWalk.vertices_append, List.nodup_append] at simple
  have trail := fan.trail i
  rw [← split, EdgeWalk.edges_append, List.nodup_append] at trail
  have frontEdges : front.edges ⊆ (fan.arm i).2.edges := by
    rw [← split, EdgeWalk.edges_append]
    exact List.subset_append_left _ _
  have secondUsed : p.second ∈ (fan.arm i).2.edges := by
    rw [← split, EdgeWalk.edges_append]
    exact List.mem_append_right _ List.mem_cons_self
  have frontOff (l : Fin q) : site l ∉ front.vertices := by
    intro contact
    have whole : site l ∈ (fan.arm i).2.vertices := by
      rw [← split, EdgeWalk.vertices_append]
      exact List.mem_append_left _ contact
    obtain rfl : l = (fan.arm i).1 := fan.contacts i l whole
    exact simple.2.2 _ contact _ rest.end_mem_vertices rfl
  have frontSafe : p.Avoids front := by
    intro e used
    refine ⟨fun h => unusedFirst i (h ▸ frontEdges used), ?_⟩
    intro h
    exact trail.2.2 _ used _ List.mem_cons_self h
  have safe (l : Fin size) (ne : l ≠ i) : p.Avoids (fan.arm l).2 := by
    intro e used
    exact ⟨fun h => unusedFirst l (h ▸ used), fun h =>
      Set.disjoint_left.mp (fan.disjoint ne) (h ▸ used) secondUsed⟩
  let kept := p.retain front frontSafe
  have fresh : step ∉ kept.edges := by
    intro used
    have origin := (p.retain_mem front frontSafe step).mp used
    cases step with
    | inl old => exact stepUnused old rfl i (frontEdges origin)
    | inr _ => exact origin
  have keptSimple : kept.vertices.Nodup := by
    change (p.retain front frontSafe).vertices.Nodup
    rw [p.retain_vertices]
    exact simple.1
  have keptOff (l : Fin q) : site l ∉ kept.vertices := by
    change site l ∉ (p.retain front frontSafe).vertices
    rw [p.retain_vertices]
    exact frontOff l
  let newArm := p.appendArm kept keptSimple (p.retain_trail front frontSafe trail.1) keptOff step endStep fresh
  refine ⟨p.replaceArm fan i newArm safe (fun l ne => Set.disjoint_left.mpr ?_) room⟩
  intro e newUse oldUse
  have old := (p.retain_mem (fan.arm l).2 (safe l ne) e).mp oldUse
  have arrived : e ∈ kept.edges ++ [step] := by
    change e ∈ newArm.walk.edges at newUse
    simpa only [newArm, appendArm_edges] using newUse
  rcases List.mem_append.mp arrived with h | h
  · have front := (p.retain_mem front frontSafe e).mp h
    cases e with
    | inl oldEdge => exact Set.disjoint_left.mp (fan.disjoint ne.symm) (frontEdges front) old
    | inr _ => exact old
  · have eq := List.mem_singleton.mp h
    cases e with
    | inl oldEdge => exact stepUnused oldEdge eq l old
    | inr _ => exact old

/-- Splitting an unused edge into a low-degree terminal with a second
edge preserves the fan magnitude if another unused edge into a low-degree
terminal is available at the split vertex. The original terminal names
remain in scope, even when the changed arm was their last one. -/
theorem preserveWalkFan [Fintype E] (hl : G.Loopless)
    (fan : G.WalkTerminalFan c site size k) (outside : c ∉ Set.range site)
    {j : Fin q} (left : p.left = site j)
    (leftDegree : Nat.card {e : E // G.Incident e (site j)} ≤ k)
    (unusedFirst : ∀ i, p.first ∉ (fan.arm i).2.edges)
    {extra : E} {t : Fin q} (extraDifferent : extra ≠ p.first)
    (extraJoins : G.Joins extra x (site t))
    (extraDegree : Nat.card {e : E // G.Incident e (site t)} ≤ k)
    (extraUnused : ∀ i, extra ∉ (fan.arm i).2.edges) :
    Nonempty (p.graph.WalkTerminalFan c site size k) := by
  classical
  by_cases used : ∃ i, p.second ∈ (fan.arm i).2.edges
  · obtain ⟨i, hi⟩ := used
    obtain ⟨a, b, front, rest, crossed, split⟩ := (fan.arm i).2.split_at_edge hi
    rcases (crossed.incident_iff.mp p.second_joins.left) with aIsCenter | bIsCenter
    · subst a
      have extraNeSecond : extra ≠ p.second := fun eq => extraUnused i (eq.symm ▸ hi)
      let step : p.Edges := .inl ⟨extra, extraDifferent, extraNeSecond⟩
      have stepJoins : p.graph.Joins step x (site t) := extraJoins
      have stepUnused (old : p.RemainingEdges) (eq : Sum.inl old = step) (l : Fin size) :
          old.val ∉ (fan.arm l).2.edges := by
        have same : old.val = extra := congrArg Subtype.val (Sum.inl.inj eq)
        rw [same]
        exact extraUnused l
      exact p.reroute_split_front fan front rest crossed split unusedFirst step stepJoins stepUnused
        (fan.spareCapacity outside extraJoins.right extraDegree extraUnused)
    · subst b
      have different : a ≠ x := by
        intro h
        rcases crossed with e | e
        · exact hl p.second (e.1.trans (h.trans e.2.symm))
        · exact hl p.second (e.1.trans (h.symm.trans e.2.symm))
      have aRight : a = p.right := (p.second_joins.incident_iff.mp crossed.left).resolve_left different
      have frontOff : site j ∉ front.vertices := by
        intro contact
        have whole : site j ∈ (fan.arm i).2.vertices := by
          rw [← split, EdgeWalk.vertices_append]
          exact List.mem_append_left _ contact
        have eq : site j = site (fan.arm i).1 := congrArg site (fan.contacts i j whole)
        have simple := fan.simple i
        rw [← split, EdgeWalk.vertices_append, List.nodup_append] at simple
        exact simple.2.2 _ contact _ rest.end_mem_vertices eq
      have noLoop : p.left ≠ p.right := by
        intro eq
        have same : site j = a := left.symm.trans (eq.trans aRight.symm)
        exact frontOff (same.symm ▸ front.end_mem_vertices)
      let step : p.Edges := .inr ⟨(), noLoop⟩
      have stepJoins : p.graph.Joins step a (site j) := Or.inr ⟨left, aRight.symm⟩
      have stepUnused (old : p.RemainingEdges) (eq : Sum.inl old = step) (l : Fin size) :
          old.val ∉ (fan.arm l).2.edges := by
        change Sum.inl old = (Sum.inr ⟨(), noLoop⟩ : p.Edges) at eq
        cases eq
      have atLeft : G.Incident p.first (site j) :=
        show G.Incident p.first (site j) from left ▸ p.first_joins.right
      exact p.reroute_split_front fan front rest crossed split unusedFirst step stepJoins stepUnused
        (fan.spareCapacity outside atLeft leftDegree unusedFirst)
  · exact ⟨p.retainWalkFan fan unusedFirst (fun i hi => used ⟨i, hi⟩)⟩

end SplitPair

private theorem joins_of_distinct_incidences {e : E} {a b : V} (different : a ≠ b)
    (atA : G.Incident e a) (atB : G.Incident e b) : G.Joins e a b := by
  rcases atA with tail | head
  · exact Or.inl ⟨tail, atB.resolve_left (fun h => different (tail.symm.trans h))⟩
  · exact Or.inr ⟨atB.resolve_right (fun h => different (head.symm.trans h)), head⟩

/-- In the unused-edge support condition, more than three unused copies
at a private vertex provide an admissible split and a spare incidence.
Truncating at the split keeps all the old terminal names and the magnitude. -/
theorem exists_width_reducing_split [Fintype V] [Fintype E] (splitting : OrdinarySplitting.{u, v})
    (hl : G.Loopless) (fan : G.WalkTerminalFan c site size k)
    (outside : c ∉ Set.range site) (privateVertex : x ∉ insert c (Set.range site))
    (linked : G.LinkedOff x 3)
    (support : ∀ e, (∀ i, e ∉ (fan.arm i).2.edges) →
      ∃ j, G.Incident e (site j) ∧ Nat.card {f : E // G.Incident f (site j)} ≤ k)
    (wide : 3 < Nat.card {e : E // G.Incident e x ∧ ∀ i, e ∉ (fan.arm i).2.edges}) :
    ∃ p : G.SplitPair x, p.Admissible ∧ Nonempty (p.graph.WalkTerminalFan c site size k) := by
  let unused := fun e => ∀ i, e ∉ (fan.arm i).2.edges
  obtain ⟨p, admissible, unusedFirst, extra, atX, unusedExtra, extraDifferent, _⟩ :=
    exists_admissible_split_with_spare splitting hl linked unused wide
  obtain ⟨j, firstAtSite, firstDegree⟩ := support p.first unusedFirst
  obtain ⟨t, extraAtSite, extraDegree⟩ := support extra unusedExtra
  have off (i : Fin q) : x ≠ site i := fun same =>
    privateVertex (Set.mem_insert_of_mem _ ⟨i, same.symm⟩)
  have left : p.left = site j :=
    ((p.first_joins.incident_iff.mp firstAtSite).resolve_left (off j).symm).symm
  exact ⟨p, admissible, p.preserveWalkFan hl fan outside left firstDegree unusedFirst extraDifferent
    (joins_of_distinct_incidences (off t) atX extraAtSite) extraDegree unusedExtra⟩

end ImmersionAssembly.Multigraph
