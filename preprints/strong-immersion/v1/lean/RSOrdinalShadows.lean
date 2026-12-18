import MarkedMinorEraseEdge
import RSNullEdges
import Mathlib.SetTheory.Ordinal.Rank

namespace ImmersionAssembly.RobertsonSeymour

universe u

/-- The order type of a well-founded ideal lattice below a particular ideal.
The measure will allow sharpness to use different ordinary label orders. -/
noncomputable def idealHeight {Q : Type u} [Preorder Q]
    (wqo : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop)) (I : LowerSet Q) : Ordinal.{u} :=
  ((wellFounded_lowerSets wqo).apply I).rank

theorem idealHeight_lt {Q : Type u} [Preorder Q]
    (wqo : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop)) {I J : LowerSet Q} (lt : I < J) :
    idealHeight wqo I < idealHeight wqo J :=
  Acc.rank_lt_of_rel ((wellFounded_lowerSets wqo).apply J) lt

private theorem accRank_eq_of_initial_embedding {A B : Type u} {r : A → A → Prop} {s : B → B → Prop}
    (wfa : WellFounded r) (wfb : WellFounded s) (f : A → B)
    (reflects : ∀ a b, s (f a) (f b) ↔ r a b)
    (initial : ∀ a b, s b (f a) → ∃ a', f a' = b) (a : A) :
    (wfb.apply (f a)).rank = (wfa.apply a).rank := by
  induction a using wfa.induction with
  | h a ih =>
    rw [Acc.rank_eq, Acc.rank_eq]
    apply le_antisymm
    · apply Ordinal.iSup_le
      intro b
      obtain ⟨v, eq⟩ := initial a b.val b.property
      have before : r v a := (reflects v a).mp (eq.symm ▸ b.property)
      have same : (wfb.apply b.val).rank = (wfa.apply v).rank := eq ▸ ih v before
      change Order.succ (wfb.apply b.val).rank ≤ _
      rw [same]
      exact Ordinal.le_iSup _ (⟨v, before⟩ : {v // r v a})
    · apply Ordinal.iSup_le
      intro b
      have before : s (f b.val) (f a) := (reflects b.val a).2 b.property
      change Order.succ (wfa.apply b.val).rank ≤ _
      rw [← ih b.val b.property]
      exact Ordinal.le_iSup _ (⟨f b.val, before⟩ : {v // s v (f a)})

namespace LowerLabelEmbedding

variable {Q R : Type u} [Preorder Q] [Preorder R] (embed : Q ↪o R)
  (closed : ∀ a b, b ≤ embed a → b ∈ Set.range embed)

/-- An embedded ideal remains a lower set if the label order is extended
without adding labels below any old label. -/
def map (I : LowerSet Q) : LowerSet R where
  carrier := embed '' (I : Set Q)
  lower' := by
    intro a b ba present
    obtain ⟨x, hx, eq⟩ := present
    rw [← eq] at ba
    obtain ⟨y, yEq⟩ := closed x b ba
    rw [← yEq] at ba
    exact ⟨y, I.lower (embed.le_iff_le.mp ba) hx, yEq⟩

theorem map_le_iff {I J : LowerSet Q} : map embed closed I ≤ map embed closed J ↔ I ≤ J := by
  constructor
  · intro h q hq
    obtain ⟨r, hr, eq⟩ := h (show embed q ∈ map embed closed I from ⟨q, hq, rfl⟩)
    exact embed.injective eq ▸ hr
  · rintro h _ ⟨q, hq, rfl⟩
    exact ⟨q, h hq, rfl⟩

theorem map_lt_iff {I J : LowerSet Q} : map embed closed I < map embed closed J ↔ I < J := by
  simp only [lt_iff_le_not_ge, map_le_iff]

private theorem image_initial (I : LowerSet Q) (J : LowerSet R)
    (h : J ≤ map embed closed I) : ∃ K : LowerSet Q, map embed closed K = J := by
  let inverse : LowerSet Q :=
    { carrier := embed ⁻¹' (J : Set R)
      lower' := fun _ _ le mem => J.lower (embed.monotone le) mem }
  refine ⟨inverse, ?_⟩
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hx
    obtain ⟨a, _, rfl⟩ := h hx
    exact ⟨a, hx, rfl⟩

/-- Strict completion and copying labels at lower arities preserve the
heights of all unchanged higher ideals. -/
theorem idealHeight_map (hq : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop))
    (hr : WellQuasiOrdered ((· ≤ ·) : R → R → Prop)) (I : LowerSet Q) :
    idealHeight hr (map embed closed I) = idealHeight hq I :=
  accRank_eq_of_initial_embedding (wellFounded_lowerSets hq) (wellFounded_lowerSets hr)
    (map embed closed) (fun _ _ => map_lt_iff embed closed)
    (fun s t h => image_initial embed closed s t h.le) I

end LowerLabelEmbedding

/-- Ordinal shadow coordinates, independent of the particular label type. -/
abbrev ShadowMeasure := List (Ordinal.{u}) × ℕ

/-- Compare the arity bound, the ordinary ideals from high to low arity,
and then the number of tie markers. -/
def ShadowMeasure.Less : ShadowMeasure.{u} → ShadowMeasure.{u} → Prop :=
  Prod.Lex (List.Shortlex (· < ·)) (· < ·)

theorem ShadowMeasure.wellFounded : WellFounded (ShadowMeasure.Less : ShadowMeasure.{u} → _ → Prop) :=
  (Prod.lex ⟨_, List.Shortlex.wf wellFounded_lt⟩ Nat.lt_wfRel).wf

noncomputable def Shadow.ordinalMeasure {Q : Type u} [Preorder Q]
    (wqo : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop)) (s : Shadow Q ℕ Empty) :
    ShadowMeasure.{u} :=
  (s.marked.map (idealHeight wqo), s.ties.card)

private theorem lex_map {A B : Type*} {r : A → A → Prop} {s : B → B → Prop}
    {a b : List A} (f : A → B) (step : ∀ {x y}, r x y → s (f x) (f y))
    (h : List.Lex r a b) : List.Lex s (a.map f) (b.map f) := by
  induction h with
  | nil => exact .nil
  | rel h => exact .rel (step h)
  | cons _ ih => exact .cons ih

theorem Shadow.ordinalMeasure_less {Q : Type u} [Preorder Q]
    (wqo : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop)) {s t : Shadow Q ℕ Empty}
    (unmarked : s.unmarked = t.unmarked) (decreases : s.Less t) :
    (s.ordinalMeasure wqo).Less (t.ordinalMeasure wqo) := by
  rcases s with ⟨us, ms, ss, ts⟩
  rcases t with ⟨ut, mt, st, tt⟩
  change us = ut at unmarked
  subst ut
  have stars : ss = st := Subsingleton.elim _ _
  subst st
  change Prod.Lex (· < ·) (Prod.Lex (List.Shortlex (· < ·)) (Prod.Lex (· < ·) (· < ·)))
    (us, ms, ss, ts) (us, mt, ss, tt) at decreases
  cases decreases with
  | left _ _ h => exact (lt_irrefl _ h).elim
  | right _ h =>
    cases h with
    | left _ _ h =>
      apply Prod.Lex.left
      rcases List.shortlex_def.mp h with h | ⟨len, lt⟩
      · exact .of_length_lt (by simpa using h)
      · exact .of_lex (by simpa using len) (lex_map _ (idealHeight_lt wqo) lt)
    | right _ h =>
      cases h with
      | left _ _ h => exact (lt_irrefl _ h).elim
      | right _ h => exact .right _ (Finset.card_lt_card h)

private theorem ordinalLex_of_row_drop {A : Type*} [PartialOrder A] (row : ℕ) {a b : List A}
    (an : row < a.length) (bn : row < b.length)
    (higher : ∀ (i : ℕ) (ia : i < a.length) (ib : i < b.length), i < row → a[i] ≤ b[i])
    (atRow : a[row] < b[row]) : List.Lex (· < ·) a b := by
  induction row generalizing a b with
  | zero =>
    cases a with
    | nil => simp at an
    | cons x a =>
      cases b with
      | nil => simp at bn
      | cons y b => exact .rel atRow
  | succ row ih =>
    cases a with
    | nil => simp at an
    | cons x a =>
      cases b with
      | nil => simp at bn
      | cons y b =>
        have xy : x ≤ y := higher 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
        by_cases eq : x = y
        · subst y
          refine .cons (ih (Nat.lt_of_succ_lt_succ an) (Nat.lt_of_succ_lt_succ bn) ?_ atRow)
          intro i ia ib earlier
          exact higher (i + 1) (Nat.succ_lt_succ ia) (Nat.succ_lt_succ ib) (Nat.succ_lt_succ earlier)
        · exact .rel (lt_of_le_of_ne xy eq)

/-- High arity ideals can be compared after adding a disjoint set of labels.
Only the arities up to the first strict decrease are needed. -/
theorem Shadow.ordinalMeasure_less_of_row_drop {Q R : Type u} [Preorder Q] [Preorder R]
    (hq : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop))
    (hr : WellQuasiOrdered ((· ≤ ·) : R → R → Prop)) (embed : Q ↪o R)
    (closed : ∀ a b, b ≤ embed a → b ∈ Set.range embed)
    {s : Shadow R ℕ Empty} {t : Shadow Q ℕ Empty} (length : s.marked.length ≤ t.marked.length)
    {row : ℕ} (sr : row < s.marked.length) (tr : row < t.marked.length)
    (higher : ∀ (i : ℕ) (si : i < s.marked.length) (ti : i < t.marked.length), i < row →
      s.marked[i] ≤ LowerLabelEmbedding.map embed closed t.marked[i])
    (atRow : s.marked[row] < LowerLabelEmbedding.map embed closed t.marked[row]) :
    (s.ordinalMeasure hr).Less (t.ordinalMeasure hq) := by
  apply Prod.Lex.left
  by_cases sameLength : s.marked.length = t.marked.length
  · refine .of_lex (by simpa using sameLength) ?_
    refine ordinalLex_of_row_drop row (by simpa using sr) (by simpa using tr) ?_ ?_
    · intro i si ti earlier
      simp only [List.getElem_map]
      rw [← LowerLabelEmbedding.idealHeight_map embed closed hq hr]
      exact (le_iff_eq_or_lt.mp (higher i (by simpa using si) (by simpa using ti) earlier)).elim
        (fun eq => (congrArg (idealHeight hr) eq).le) (fun lt => (idealHeight_lt hr lt).le)
    · simp only [List.getElem_map]
      rw [← LowerLabelEmbedding.idealHeight_map embed closed hq hr]
      exact idealHeight_lt hr atRow
  · exact .of_length_lt (by simpa using lt_of_le_of_ne length sameLength)

/-- A bad all-marked sequence with finitely many active tie labels. The
ordinary WQO is permitted to vary when minimizing the shadow. -/
structure AllMarkedBadSequence where
  Label : Type u
  [order : Preorder Label]
  wqo : WellQuasiOrdered ((· ≤ ·) : Label → Label → Prop)
  rank : ℕ
  ties : Finset ℕ
  graph : ℕ → MarkedHypergraph (MarkerLabel Label ℕ Empty) rank
  proper : ∀ n, MarkerLabel.Proper ∅ ties (graph n)
  bad : ∀ i j, i < j → ¬ Nonempty (MarkedHypergraph.Collapse (graph i) (graph j))

attribute [instance] AllMarkedBadSequence.order

namespace AllMarkedBadSequence

variable (S : AllMarkedBadSequence.{u})

noncomputable def shadow : Shadow S.Label ℕ Empty :=
  (MarkerLabel.trace ∅ S.ties S.graph).observe ∅ S.ties id

noncomputable def measure : ShadowMeasure.{u} :=
  S.shadow.ordinalMeasure S.wqo

theorem good_below (minimal : ∀ R : AllMarkedBadSequence.{u}, ¬ R.measure.Less S.measure)
    {Q : Type u} [order : Preorder Q] (wqo : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop))
    {r : ℕ} (ties : Finset ℕ) (g : ℕ → MarkedHypergraph (MarkerLabel Q ℕ Empty) r)
    (proper : ∀ n, MarkerLabel.Proper ∅ ties (g n))
    (smaller : (((MarkerLabel.trace ∅ ties g).observe ∅ ties id).ordinalMeasure wqo).Less S.measure) :
    ∃ i j, i < j ∧ Nonempty (MarkedHypergraph.Collapse (g i) (g j)) := by
  by_contra absent
  let R : AllMarkedBadSequence.{u} :=
    { Label := Q, order := order, wqo := wqo, rank := r, ties := ties, graph := g,
      proper := proper, bad := fun i j h c => absent ⟨i, j, h, c⟩ }
  exact minimal R smaller

theorem good_below_same_labels
    (minimal : ∀ R : AllMarkedBadSequence.{u}, ¬ R.measure.Less S.measure)
    (g : ℕ → MarkedHypergraph (MarkerLabel S.Label ℕ Empty) S.rank)
    (proper : ∀ n, MarkerLabel.Proper ∅ S.ties (g n))
    (smaller : ((MarkerLabel.trace ∅ S.ties g).observe ∅ S.ties id).Less S.shadow) :
    ∃ i j, i < j ∧ Nonempty (MarkedHypergraph.Collapse (g i) (g j)) := by
  apply S.good_below minimal S.wqo S.ties g proper
  apply Shadow.ordinalMeasure_less S.wqo _ smaller
  simp [shadow, Shadow.Trace.observe, MarkerLabel.trace]

/-- In a smallest bad sequence the same ties occur in all sufficiently
late graphs, and ties with different labels are based at distinct vertices. -/
theorem eventually_stable_ties (minimal : ∀ R : AllMarkedBadSequence.{u}, ¬ R.measure.Less S.measure) :
    ∃ N, ∀ n ≥ N, (MarkerLabel.trace ∅ S.ties S.graph).tieMarkers n = S.shadow.ties ∧
      ∀ a ∈ S.ties, ∀ b : ℕ, b ∈ S.ties → b ≠ a → ¬ MarkerLabel.Coincident (S.graph n) a (.inl b) := by
  obtain ⟨a, ha⟩ := MarkerLabel.eventually_constant_markers ∅ S.ties S.graph S.proper
    (S.good_below_same_labels minimal) S.bad
  obtain ⟨b, hb⟩ := MarkerLabel.eventually_no_coincident_markers ∅ S.ties S.graph S.proper
    (S.good_below_same_labels minimal) S.bad
  refine ⟨max a b, fun n hn => ⟨(ha n ((le_max_left _ _).trans hn)).2, ?_⟩⟩
  intro x hx y hy diff
  exact hb n ((le_max_right _ _).trans hn) x hx (.inl y) (by simpa using hy) (by simpa using diff)

private theorem shadow_eq_of_inherited
    (minimal : ∀ R : AllMarkedBadSequence.{u}, ¬ R.measure.Less S.measure)
    (idx : ℕ → ℕ) (g : ℕ → MarkedHypergraph (MarkerLabel S.Label ℕ Empty) S.rank)
    (proper : ∀ i, MarkerLabel.Proper ∅ S.ties (g i))
    (bad : ∀ i j, i < j → ¬ Nonempty (MarkedHypergraph.Collapse (g i) (g j)))
    (inherited : ∀ i e, ∃ d : Fin (S.graph (idx i)).edges,
      (g i).label e = (S.graph (idx i)).label d ∧ ((g i).ends e).length = ((S.graph (idx i)).ends d).length) :
    (MarkerLabel.trace ∅ S.ties g).observe ∅ S.ties id = S.shadow := by
  classical
  by_contra diff
  have less := Shadow.Trace.less_of_observations_ne (smaller := MarkerLabel.trace ∅ S.ties g)
    (larger := MarkerLabel.trace ∅ S.ties S.graph) ∅ S.ties idx (fun _ => Set.Subset.rfl)
    (fun _ i _ ⟨e, label, len⟩ => by
      obtain ⟨d, kept, same⟩ := inherited i e
      exact ⟨d, kept.symm.trans label, same.symm.trans len⟩)
    (fun _ => by simp [MarkerLabel.trace])
    (fun i a ha => by
      obtain ⟨allowed, e, label⟩ := Finset.mem_filter.mp ha
      obtain ⟨d, kept, _⟩ := inherited i e
      exact Finset.mem_filter.mpr ⟨allowed, d, kept.symm.trans label⟩) diff
  obtain ⟨i, j, earlier, comparison⟩ := S.good_below_same_labels minimal g proper less
  exact bad i j earlier comparison

private theorem nullLabel_original (i : ℕ) (e : Fin (S.graph i).edges) (empty : (S.graph i).ends e = []) :
    ∃ q, (S.graph i).label e = .original q := by
  cases eq : (S.graph i).label e with
  | original q => exact ⟨q, rfl⟩
  | fresh tag =>
    obtain ⟨t | marker⟩ := tag
    · simpa [empty] using (S.proper i).tieArity e t eq
    · exact marker.elim

/-- Null hyperedges would make the arity-zero ideal removable from a
smallest bad shadow. -/
theorem nonnull_of_minimal (minimal : ∀ R : AllMarkedBadSequence.{u}, ¬ R.measure.Less S.measure) :
    ∀ i e, (S.graph i).ends e ≠ [] := by
  classical
  let label i e h := (S.nullLabel_original i e h).choose
  obtain ⟨idx, restore⟩ := MarkedHypergraph.exists_restoreNullEdges_subsequence_of S.wqo S.graph label
    (fun {i j e d en dn} compared => by
      rw [(S.nullLabel_original i e en).choose_spec, (S.nullLabel_original j d dn).choose_spec]
      exact compared)
  let g (i : ℕ) := (S.graph (idx i)).withoutNullEdges
  have proper (i : ℕ) : MarkerLabel.Proper ∅ S.ties (g i) := by
    let F := S.graph (idx i)
    let edge := F.withoutNullEdges_edge
    let p := S.proper (idx i)
    exact ⟨fun e => p.bounded (edge e), fun e d t he hd => edge.injective (p.tieUnique _ _ t he hd),
      fun e => p.tieArity (edge e), fun e => p.starArity (edge e), fun e d => p.starFirst (edge e) (edge d)⟩
  have bad i j (earlier : i < j) : ¬ Nonempty (MarkedHypergraph.Collapse (g i) (g j)) :=
    fun c => S.bad _ _ (idx.strictMono earlier) (restore i j earlier.le c)
  have equal := S.shadow_eq_of_inherited minimal idx g proper bad
    (fun i e => ⟨(S.graph (idx i)).withoutNullEdges_edge e, rfl, rfl⟩)
  intro i e empty
  obtain ⟨q, original⟩ := S.nullLabel_original i e empty
  let last : Fin (S.rank + 1) := ⟨S.rank, Nat.lt_succ_self _⟩
  have row := congrFun (List.ofFn_injective (congrArg Shadow.marked equal)) last
  have here : q ∈ lowerClosure (⋃ n, (MarkerLabel.trace ∅ S.ties S.graph).markedLabels last n) := by
    exact mem_lowerClosure.mpr ⟨q, Set.mem_iUnion.mpr ⟨i, e, original, by simp [last, empty]⟩, le_rfl⟩
  have impossible : q ∈ lowerClosure (⋃ n, (MarkerLabel.trace ∅ S.ties g).markedLabels last n) :=
    row.symm ▸ here
  obtain ⟨x, h, _⟩ := mem_lowerClosure.mp impossible
  obtain ⟨n, d, _, len⟩ := Set.mem_iUnion.mp h
  change ((g n).ends d).length = S.rank - last.val at len
  simp only [last, Nat.sub_self] at len
  exact (S.graph (idx n)).withoutNullEdges_nonnull d (List.length_eq_zero_iff.mp len)

/-- A subsequence of a smallest bad sequence again has the same shadow. -/
noncomputable def subsequence (idx : ℕ ↪o ℕ) : AllMarkedBadSequence.{u} :=
  { S with
    graph := S.graph ∘ idx
    proper := fun i => S.proper (idx i)
    bad := fun _ _ h => S.bad _ _ (idx.strictMono h) }

theorem subsequence_shadow (minimal : ∀ R : AllMarkedBadSequence.{u}, ¬ R.measure.Less S.measure)
    (idx : ℕ ↪o ℕ) : (S.subsequence idx).shadow = S.shadow :=
  S.shadow_eq_of_inherited minimal idx (S.graph ∘ idx) (S.subsequence idx).proper
    (S.subsequence idx).bad (fun _ e => ⟨e, rfl, rfl⟩)

private theorem collapse_of_edgeless {Q : Type*} [Preorder Q] {r : ℕ} {G H : MarkedHypergraph Q r}
    (empty : G.edges = 0) (enough : G.vertices ≤ H.vertices) : Nonempty (MarkedHypergraph.Collapse G H) := by
  let embed : Fin G.vertices ↪ Fin H.vertices := (Fin.castLEOrderEmb enough).toEmbedding
  let noEdge (e : Fin G.edges) : False := (e.cast empty).elim0
  refine ⟨{ edge := ⟨fun e => (noEdge e).elim, fun e _ _ => (noEdge e).elim⟩
            cluster := fun v => {embed v}
            nonempty := fun v => Set.singleton_nonempty (embed v)
            disjoint := fun _ _ h => Set.disjoint_singleton.mpr (embed.injective.ne h)
            connected := ?_
            labels := fun e => (noEdge e).elim
            positions := fun e => (noEdge e).elim }⟩
  intro v x y
  have equal : x = y := Subtype.ext ((Set.mem_singleton_iff.mp x.property).trans
    (Set.mem_singleton_iff.mp y.property).symm)
  subst y
  exact .refl

theorem eventually_has_edges : ∃ N, ∀ n ≥ N, 0 < (S.graph n).edges := by
  apply Filter.eventually_atTop.mp
  by_contra absent
  have frequent := Filter.not_eventually.mp absent
  obtain ⟨idx, increasing, empty⟩ := Filter.extraction_of_frequently_atTop frequent
  obtain ⟨i, j, earlier, enough⟩ := wellQuasiOrdered_le (fun n => (S.graph (idx n)).vertices)
  exact S.bad _ _ (increasing earlier) (collapse_of_edgeless (Nat.eq_zero_of_not_pos (empty i)) enough)

/-- The least bad shadow can be chosen even among different ordinary WQO
label orders, different rank bounds and different finite marker sets. -/
theorem exists_minimal (available : Nonempty AllMarkedBadSequence.{u}) :
    ∃ S : AllMarkedBadSequence.{u}, ∀ R : AllMarkedBadSequence.{u}, ¬ R.measure.Less S.measure := by
  let relation (T S : AllMarkedBadSequence.{u}) := T.measure.Less S.measure
  have hw : WellFounded relation := InvImage.wf measure ShadowMeasure.wellFounded
  obtain ⟨smallest, _, minimal⟩ := hw.has_min (Set.univ : Set AllMarkedBadSequence.{u}) (by
    obtain ⟨S⟩ := available
    exact ⟨S, Set.mem_univ _⟩)
  exact ⟨smallest, fun R => minimal R (Set.mem_univ _)⟩

theorem nonempty_of_not_collapseWQO (failure : ¬ MarkedHypergraph.CollapseWQO.{u}) :
    Nonempty AllMarkedBadSequence.{u} := by
  by_contra absent
  apply failure
  intro Q order wqo rank f
  by_contra! noComparison
  let g (i : ℕ) : MarkedHypergraph (MarkerLabel Q ℕ Empty) rank :=
    { (f i) with label := fun e => .original ((f i).label e) }
  have proper (i) : MarkerLabel.Proper ∅ ∅ (g i) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [g, MarkerLabel.auxiliary] at *
  have bad i j (earlier : i < j) : ¬ Nonempty (MarkedHypergraph.Collapse (g i) (g j)) := by
    rintro ⟨c⟩
    exact (noComparison i j earlier).false
      ⟨c.edge, c.cluster, c.nonempty, c.disjoint, c.connected, c.labels, c.positions⟩
  let S : AllMarkedBadSequence.{u} :=
    { Label := Q
      order := order
      wqo := wqo
      rank := rank
      ties := ∅
      graph := g
      proper := proper
      bad := bad }
  exact absent ⟨S⟩

/-- Choose a smallest bad sequence past the stabilization of its ties
and with a distinguished edge available in each graph. -/
theorem exists_minimal_with_stable_ties (available : Nonempty AllMarkedBadSequence.{u}) :
    ∃ S : AllMarkedBadSequence.{u}, (∀ R : AllMarkedBadSequence.{u}, ¬ R.measure.Less S.measure) ∧
      (∀ i e, (S.graph i).ends e ≠ []) ∧ (∀ i, 0 < (S.graph i).edges) ∧
      ∀ i, (MarkerLabel.trace ∅ S.ties S.graph).tieMarkers i = S.shadow.ties ∧
        ∀ a ∈ S.ties, ∀ b : ℕ, b ∈ S.ties → b ≠ a → ¬ MarkerLabel.Coincident (S.graph i) a (.inl b) := by
  obtain ⟨S, minimal⟩ := exists_minimal available
  obtain ⟨a, stable⟩ := S.eventually_stable_ties minimal
  obtain ⟨b, hasEdges⟩ := S.eventually_has_edges
  let cutoff := max a b
  let idx : ℕ ↪o ℕ := OrderEmbedding.ofStrictMono (fun n : ℕ => n + cutoff)
    (fun _ _ lt => Nat.add_lt_add_right lt cutoff)
  have unchanged := S.subsequence_shadow minimal idx
  have measureEq : (S.subsequence idx).measure = S.measure := by
    change (S.subsequence idx).shadow.ordinalMeasure S.wqo = S.shadow.ordinalMeasure S.wqo
    rw [unchanged]
  have indexBound (i : ℕ) : cutoff ≤ idx i := by change cutoff ≤ i + cutoff; omega
  refine ⟨S.subsequence idx, fun R => measureEq.symm ▸ minimal R,
    fun i => S.nonnull_of_minimal minimal (idx i), fun i => hasEdges _ ((le_max_right _ _).trans (indexBound i)), ?_⟩
  intro i
  rw [unchanged]
  exact stable _ ((le_max_left _ _).trans (indexBound i))

end AllMarkedBadSequence
end ImmersionAssembly.RobertsonSeymour
