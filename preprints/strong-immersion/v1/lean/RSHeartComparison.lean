import MarkedMinorTies
import MarkedMinorSimulation

namespace ImmersionAssembly.MarkedHypergraph

open RobertsonSeymour

variable {Q : Type*} {rank : ℕ}

/-- Keep the inherited edges and remove the common prefix from every
replacement edge. Distinct label copies keep the two kinds of edges apart. -/
abbrev stripHeartPrefix (G : MarkedHypergraph Q rank) (replacement : Fin G.edges → Bool)
    (k : ℕ) : MarkedHypergraph (CompletionLabel Q Q) rank where
  vertices := G.vertices
  edges := G.edges
  label e := if replacement e then .fresh (G.label e) else .original (G.label e)
  ends e := if replacement e then (G.ends e).drop k else G.ends e
  distinct e := by
    split
    · exact (List.drop_sublist _ _).nodup (G.distinct e)
    · exact G.distinct e
  bounded e := by
    split
    · rw [List.length_drop]
      exact (Nat.sub_le _ _).trans (G.bounded e)
    · exact G.bounded e

theorem stripHeartPrefix_mem {G : MarkedHypergraph Q rank} {replacement : Fin G.edges → Bool}
    {k : ℕ} {e : Fin G.edges} {v : Fin G.vertices} (h : v ∈ (G.stripHeartPrefix replacement k).ends e) :
    v ∈ G.ends e := by
  by_cases he : replacement e = true
  · exact List.mem_of_mem_drop (by simpa [stripHeartPrefix, he] using h)
  · simpa [stripHeartPrefix, he] using h

/-- After removing the common interface, all replacement edges have arity
below `h`. Every edge of arity at least `h` therefore keeps its original
march and belongs to the inherited label copy. -/
theorem stripped_large_edge_inherited (G : MarkedHypergraph Q rank) (replacement : Fin G.edges → Bool)
    {k h : ℕ} (positive : 0 < h) (size : ∀ e, replacement e = true → (G.ends e).length < k + h)
    {e : Fin G.edges} (large : h ≤ ((G.stripHeartPrefix replacement k).ends e).length) :
    replacement e = false ∧ (G.stripHeartPrefix replacement k).ends e = G.ends e ∧
      (G.stripHeartPrefix replacement k).label e = .original (G.label e) := by
  cases tag : replacement e with
  | false => simp [stripHeartPrefix, tag]
  | true =>
    have small := size e tag
    simp only [stripHeartPrefix, tag, if_true, List.length_drop] at large
    exact (by omega : False).elim

variable [Preorder Q] {G H : MarkedHypergraph Q rank} {k : ℕ}
  {replaceG : Fin G.edges → Bool} {replaceH : Fin H.edges → Bool}

/-- The stripped sequence cannot contribute a label dominating `xi` in
the arity-`h` row when the inherited edges already exclude it. -/
theorem stripped_arity_avoids (G : MarkedHypergraph Q rank) (replacement : Fin G.edges → Bool)
    {k h : ℕ} (positive : 0 < h) (xi : Q) (size : ∀ e, replacement e = true → (G.ends e).length < k + h)
    (avoid : ∀ e, replacement e = false → (G.ends e).length = h → ¬ xi ≤ G.label e)
    {e : Fin G.edges} (row : ((G.stripHeartPrefix replacement k).ends e).length = h) :
    ¬ CompletionLabel.original xi ≤ (G.stripHeartPrefix replacement k).label e := by
  obtain ⟨tag, march, label⟩ := G.stripped_large_edge_inherited replacement positive size row.ge
  rw [label]
  exact avoid e tag (march ▸ row)

private theorem compatible_heartLabels (c : Collapse (G.stripHeartPrefix replaceG k) (H.stripHeartPrefix replaceH k))
    (e : Fin G.edges) : replaceG e = replaceH (c.edge e) ∧ G.label e ≤ H.label (c.edge e) := by
  have h := c.labels e
  cases hg : replaceG e <;> cases hh : replaceH (c.edge e) <;>
    simp only [stripHeartPrefix, hg, hh, Bool.false_eq_true, if_false, if_true] at h <;>
    first | exact ⟨rfl, h⟩ | exact False.elim h

private theorem restored_heartPositions
    (c : Collapse (G.stripHeartPrefix replaceG k) (H.stripHeartPrefix replaceH k))
    {u : Fin k → Fin G.vertices} {v : Fin k → Fin H.vertices}
    (prefixG : ∀ e, replaceG e = true → (G.ends e).take k = List.ofFn u)
    (prefixH : ∀ e, replaceH e = true → (H.ends e).take k = List.ofFn v)
    (prescribed : ∀ i, v i ∈ c.cluster (u i)) (e : Fin G.edges) :
    List.Forall₂ (fun a b => b ∈ c.cluster a) (G.ends e) (H.ends (c.edge e)) := by
  have h := c.positions e
  have compatible := (compatible_heartLabels c e).1
  cases hg : replaceG e with
  | false =>
    have hh := compatible.symm.trans hg
    simpa [stripHeartPrefix, hg, hh] using h
  | true =>
    have hh := compatible.symm.trans hg
    have tail : List.Forall₂ (fun a b => b ∈ c.cluster a) ((G.ends e).drop k) ((H.ends (c.edge e)).drop k) :=
      by simpa [stripHeartPrefix, hg, hh] using h
    have prefixes : List.Forall₂ (fun a b => b ∈ c.cluster a) ((G.ends e).take k) ((H.ends (c.edge e)).take k) := by
      rw [prefixG e hg, prefixH (c.edge e) hh]
      apply List.forall₂_of_length_eq_of_get (by simp)
      intro i hi hj
      simpa only [List.get_eq_getElem, List.getElem_ofFn] using prescribed ⟨i, by simpa using hi⟩
    have combine {xs ys : List _} (px : List.Forall₂ (fun a b => b ∈ c.cluster a) xs ys) :
        List.Forall₂ (fun a b => b ∈ c.cluster a) (xs ++ (G.ends e).drop k) (ys ++ (H.ends (c.edge e)).drop k) := by
      induction px with
      | nil => exact tail
      | cons rel _ ih => exact List.Forall₂.cons rel ih
    simpa only [List.take_append_drop] using combine prefixes

private abbrev singletonExtension (e : Fin H.edges) (group : (H.stripHeartPrefix replaceH k).Grouping e) :
    H.Grouping e where
  r x y := x = y ∨ ∃ hx : x.val ∈ (H.stripHeartPrefix replaceH k).ends e,
    ∃ hy : y.val ∈ (H.stripHeartPrefix replaceH k).ends e, group.r ⟨x.val, hx⟩ ⟨y.val, hy⟩
  iseqv := {
    refl := fun x => Or.inl rfl
    symm := by
      rintro x y (eq | ⟨hx, hy, rel⟩)
      · exact Or.inl eq.symm
      · exact Or.inr ⟨hy, hx, group.symm rel⟩
    trans := by
      rintro x y z (rfl | ⟨hx, hy, xy⟩) yz
      · exact yz
      rcases yz with rfl | ⟨_, hz, yz⟩
      · exact Or.inr ⟨hx, hy, xy⟩
      · exact Or.inr ⟨hx, hz, group.trans xy yz⟩ }

omit [Preorder Q] in
private theorem singletonExtension_adj_iff {used : Set (Fin H.edges)}
    (group : ∀ e, (H.stripHeartPrefix replaceH k).Grouping e) (x y : Fin H.vertices) :
    H.realizationAdj used (fun e => singletonExtension e (group e)) x y ↔
      (H.stripHeartPrefix replaceH k).realizationAdj used group x y := by
  constructor
  · rintro ⟨ne, e, he, hx, hy, h⟩
    rcases h with same | ⟨hx, hy, rel⟩
    · exact (ne (congrArg Subtype.val same)).elim
    · exact ⟨ne, e, he, hx, hy, rel⟩
  · rintro ⟨ne, e, he, hx, hy, rel⟩
    exact ⟨ne, e, he, stripHeartPrefix_mem hx, stripHeartPrefix_mem hy, Or.inr ⟨hx, hy, rel⟩⟩

omit [Preorder Q] in
private theorem prefix_not_mem_stripped {v : Fin k → Fin H.vertices}
    (prefixH : ∀ e, replaceH e = true → (H.ends e).take k = List.ofFn v)
    {e : Fin H.edges} (rep : replaceH e = true) (i : Fin k) :
    v i ∉ (H.stripHeartPrefix replaceH k).ends e := by
  intro h
  have pref : v i ∈ (H.ends e).take k := by rw [prefixH e rep]; exact List.mem_ofFn.mpr ⟨i, rfl⟩
  have disjoint := (List.nodup_append.mp (show ((H.ends e).take k ++ (H.ends e).drop k).Nodup from by
    rw [List.take_append_drop]; exact H.distinct e)).2.2
  exact disjoint (v i) pref (v i) (by simpa [stripHeartPrefix, rep] using h) rfl

/-- The all-marked heart-comparison step of Graph Minors XXIII, (8.1).
A comparison after stripping the common prefixes and tying their vertices
lifts to a realizable expansion of the completed hearts. Every replacement
patch keeps the restored interface vertices isolated. -/
theorem compare_hearts_of_stripped_tied {u : Fin k → Fin G.vertices} {v : Fin k → Fin H.vertices}
    (bound : Fin k → 1 ≤ rank)
    (prefixG : ∀ e, replaceG e = true → (G.ends e).take k = List.ofFn u)
    (prefixH : ∀ e, replaceH e = true → (H.ends e).take k = List.ofFn v)
    (compares : Nonempty (Collapse
      ((G.stripHeartPrefix replaceG k).tiePorts u bound) ((H.stripHeartPrefix replaceH k).tiePorts v bound))) :
    ∃ sim : FreeSimulation G H,
      (∀ i, v i ∈ sim.cluster (u i)) ∧ (∀ e, replaceG e = replaceH (sim.edge e)) ∧
      ∀ e, replaceH e = true → ∀ (i : Fin k) (x y : {a : Fin H.vertices // a ∈ H.ends e}),
        x.val = v i → (sim.grouping e).r x y → x = y := by
  obtain ⟨c⟩ := compares
  let stripped := c.dropTies
  let expanded := stripped.toFreeSimulation
  have prescribed : ∀ i, v i ∈ stripped.cluster (u i) := c.tied_ports_mem
  have position := restored_heartPositions stripped prefixG prefixH prescribed
  let sim : FreeSimulation G H := {
    edge := stripped.edge
    cluster := stripped.cluster
    nonempty := stripped.nonempty
    disjoint := stripped.disjoint
    labels := fun e => (compatible_heartLabels stripped e).2
    arity := fun e => (position e).length_eq
    march := fun e _ hi hj => (position e).get hi hj
    grouping := fun e => singletonExtension e (expanded.grouping e)
    component := by
      intro a x hx y
      refine (expanded.component a x hx y).trans ?_
      constructor
      · apply Relation.ReflTransGen.mono
        intro p q rel
        exact (singletonExtension_adj_iff expanded.grouping p q).mpr rel
      · apply Relation.ReflTransGen.mono
        intro p q rel
        exact (singletonExtension_adj_iff expanded.grouping p q).mp rel }
  refine ⟨sim, prescribed, fun e => (compatible_heartLabels stripped e).1, ?_⟩
  intro e rep i x y xEq rel
  rcases rel with eq | ⟨inStripped, _, _⟩
  · exact eq
  · exact (prefix_not_mem_stripped prefixH rep i (xEq ▸ inStripped)).elim

end ImmersionAssembly.MarkedHypergraph

namespace ImmersionAssembly.RobertsonSeymour.Shadow

variable {Q T S : Type*} [Preorder Q]

private theorem markedLex_of_row_drop (n : ℕ) {A B : List (LowerSet Q)}
    (an : n < A.length) (bn : n < B.length)
    (higher : ∀ (i : ℕ) (ia : i < A.length) (ib : i < B.length), i < n → A[i] ≤ B[i])
    (atRow : A[n] < B[n]) : List.Lex (· < ·) A B := by
  induction n generalizing A B with
  | zero =>
    cases A with
    | nil => simp at an
    | cons a A =>
      cases B with
      | nil => simp at bn
      | cons b B => exact .rel atRow
  | succ n ih =>
    cases A with
    | nil => simp at an
    | cons a A =>
      cases B with
      | nil => simp at bn
      | cons b B =>
        have ab : a ≤ b := higher 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        by_cases eq : a = b
        · subst b
          refine .cons (ih (Nat.lt_of_succ_lt_succ an) (Nat.lt_of_succ_lt_succ bn) ?_ atRow)
          intro i ia ib earlier
          exact higher (i + 1) (Nat.succ_lt_succ ia) (Nat.succ_lt_succ ib) (Nat.succ_lt_succ earlier)
        · exact .rel (lt_of_le_of_ne ab eq)

/-- A drop in a marked arity row gives a smaller shadow when all higher
rows are contained in the original rows. Lower arities and marker sets
are unrestricted. -/
theorem less_of_marked_row_drop {a b : Shadow Q T S} (unmarked : a.unmarked ≤ b.unmarked)
    (rows : a.marked.length ≤ b.marked.length) {n : ℕ}
    (an : n < a.marked.length) (bn : n < b.marked.length)
    (higher : ∀ (i : ℕ) (ia : i < a.marked.length) (ib : i < b.marked.length), i < n →
      a.marked[i] ≤ b.marked[i])
    (atRow : a.marked[n] < b.marked[n]) : a.Less b := by
  rcases a with ⟨ua, ma, sa, ta⟩
  rcases b with ⟨ub, mb, sb, tb⟩
  change Prod.Lex (· < ·) (Prod.Lex (List.Shortlex (· < ·)) (Prod.Lex (· < ·) (· < ·)))
    (ua, ma, sa, ta) (ub, mb, sb, tb)
  by_cases sameU : ua = ub
  · subst ub
    by_cases sameM : ma.length = mb.length
    · exact .right _ (.left _ _ (.of_lex sameM (markedLex_of_row_drop n an bn higher atRow)))
    · exact .right _ (.left _ _ (.of_length_lt (lt_of_le_of_ne rows sameM)))
  · exact .left _ _ (lt_of_le_of_ne unmarked sameU)

end ImmersionAssembly.RobertsonSeymour.Shadow


namespace ImmersionAssembly.MarkedHypergraph

open RobertsonSeymour

variable {Q T S : Type*} [Preorder Q] {r : ℕ}

/-- The order containing inherited labels, replacement labels, and interface
markers keeps these three label families separate. -/
abbrev HeartNormalizationLabel (Q : Type*) (k : ℕ) :=
  CompletionLabel (CompletionLabel Q Q) (EqualityTag (Fin k))

/-- Collect the observed ordinary labels of all edges of one arity. -/
def labelsAtArity {R : Type*} (F : ℕ → MarkedHypergraph R r) (eligible : ℕ → R → Prop) (h : ℕ) : Set R :=
  {q | eligible h q ∧ ∃ i e, ((F i).ends e).length = h ∧ (F i).label e = q}

/-- The shadow of an all-marked sequence with arity rows up to a common bound.
Marker labels excluded by `eligible` are recorded separately. -/
noncomputable def allMarkedShadow (F : ℕ → MarkedHypergraph Q r) (eligible : ℕ → Q → Prop)
    (bound : ℕ) (stars : Finset S) (ties : Finset T) : Shadow Q T S where
  unmarked := ⊥
  marked := List.ofFn (fun j : Fin bound => lowerClosure (labelsAtArity F eligible (bound - j.val)))
  stars := stars
  ties := ties

private abbrev embedOldLabel {k : ℕ} (q : Q) : HeartNormalizationLabel Q k :=
  .original (.original q)

/-- When observing the arity rows, ignore the new singleton ties and apply the
original marker convention to inherited edges. -/
def observesNormalizedLabel {k : ℕ} (eligible : ℕ → Q → Prop) (arity : ℕ) : HeartNormalizationLabel Q k → Prop
  | .original (.original q) => eligible arity q
  | .original (.fresh _) => True
  | .fresh _ => False

private abbrev tagged {k : ℕ} (F : MarkedHypergraph Q r) : MarkedHypergraph (HeartNormalizationLabel Q k) r where
  vertices := F.vertices
  edges := F.edges
  label e := embedOldLabel (F.label e)
  ends := F.ends
  distinct := F.distinct
  bounded := F.bounded

/-- The arity-row decrease in Graph Minors XXIII, (8.1), in the all-marked
case. This compares the actual normalized sequence to the original sequence
in a common label order. -/
theorem stripped_hearts_shadow_lt {k h m oldRank : ℕ} (H : ℕ → MarkedHypergraph Q r)
    (F : ℕ → MarkedHypergraph Q oldRank) (replacement : ∀ i, Fin (H i).edges → Bool)
    (ports : ∀ i, Fin k → Fin (H i).vertices) (bounded : Fin k → 1 ≤ r)
    (eligible : ℕ → Q → Prop) (xi : Q) (positive : 0 < h) (leArity : h ≤ m)
    (small : ∀ i e, replacement i e = true → ((H i).ends e).length < k + h)
    (inherited : ∀ i e, replacement i e = false →
      ∃ f : Fin (F i).edges, ((F i).ends f).length = ((H i).ends e).length ∧ (F i).label f = (H i).label e)
    (avoided : ∀ i e, replacement i e = false → ((H i).ends e).length = h → ¬ xi ≤ (H i).label e)
    (hit : ∃ i e, ((F i).ends e).length = h ∧ eligible h ((F i).label e) ∧ xi ≤ (F i).label e)
    (stars oldStars : Finset S) (ties oldTies : Finset T) :
    (allMarkedShadow (fun i => ((H i).stripHeartPrefix (replacement i) k).tiePorts (ports i) bounded)
      (observesNormalizedLabel eligible) m stars ties).Less
        (allMarkedShadow (fun i => tagged (k := k) (F i)) (observesNormalizedLabel eligible) m oldStars oldTies) := by
  let normalized (i : ℕ) := ((H i).stripHeartPrefix (replacement i) k).tiePorts (ports i) bounded
  let old (i : ℕ) := tagged (k := k) (F i)
  let observe := observesNormalizedLabel (k := k) eligible
  have normalEdge {a : ℕ} (range : h ≤ a) {q : HeartNormalizationLabel Q k}
      (hq : q ∈ labelsAtArity normalized observe a) :
      ∃ i e, replacement i e = false ∧ ((H i).ends e).length = a ∧ q = embedOldLabel ((H i).label e) := by
    obtain ⟨considered, i, j, arity, label⟩ := hq
    cases eq : finSumFinEquiv.symm j with
    | inr t =>
      have bad : .fresh ⟨t⟩ = q := by
        simp [normalized, tiePorts, eq] at label
        exact label
      rw [← bad] at considered
      exact False.elim considered
    | inl e =>
      have ar : (((H i).stripHeartPrefix (replacement i) k).ends e).length = a := by
        simpa [normalized, tiePorts, eq] using arity
      obtain ⟨tag, _, _⟩ := (H i).stripped_large_edge_inherited (replacement i) positive (small i)
        (range.trans ar.ge)
      refine ⟨i, e, tag, ?_, ?_⟩
      · simpa [stripHeartPrefix, tag] using ar
      · simpa [normalized, tiePorts, eq, stripHeartPrefix, tag] using label.symm
  have subset (a : ℕ) (range : h ≤ a) : labelsAtArity normalized observe a ⊆ labelsAtArity old observe a := by
    intro q hq
    obtain ⟨i, e, tag, ar, label⟩ := normalEdge range hq
    obtain ⟨f, ar', label'⟩ := inherited i e tag
    exact ⟨hq.1, i, f, ar'.trans ar, (congrArg embedOldLabel label').trans label.symm⟩
  have below : lowerClosure (labelsAtArity normalized observe h) < lowerClosure (labelsAtArity old observe h) := by
    refine lt_of_le_of_ne (lowerClosure_mono (subset h le_rfl)) (fun eq => ?_)
    obtain ⟨i, e, ar, eligibleEdge, above⟩ := hit
    have present : embedOldLabel (k := k) xi ∈ lowerClosure (labelsAtArity old observe h) :=
      mem_lowerClosure.mpr ⟨embedOldLabel ((F i).label e), ⟨eligibleEdge, i, e, ar, rfl⟩, above⟩
    obtain ⟨q, hq, ge⟩ := mem_lowerClosure.mp (eq.symm ▸ present)
    obtain ⟨j, f, tag, ar', label⟩ := normalEdge le_rfl hq
    rw [label] at ge
    exact avoided j f tag ar' ge
  let a := allMarkedShadow normalized observe m stars ties
  let b := allMarkedShadow old observe m oldStars oldTies
  have idx : m - h < m := by omega
  have ai : m - h < a.marked.length := by simpa [a, allMarkedShadow] using idx
  have bi : m - h < b.marked.length := by simpa [b, allMarkedShadow] using idx
  refine Shadow.less_of_marked_row_drop (a := a) (b := b) le_rfl (by simp [a, b, allMarkedShadow]) ai bi ?_ ?_
  · intro j ja jb higher
    change (List.ofFn _)[j] ≤ (List.ofFn _)[j]
    simp only [List.getElem_ofFn]
    exact lowerClosure_mono (subset _ (by omega))
  · change (List.ofFn _)[m - h] < (List.ofFn _)[m - h]
    simp only [List.getElem_ofFn]
    rwa [show m - (m - h) = h by omega]

end ImmersionAssembly.MarkedHypergraph
