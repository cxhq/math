import RSHeartComparison
import RSOrdinalShadows
import RSRestrictedHeart

namespace ImmersionAssembly.RobertsonSeymour

open Finset

universe u

variable {Q R : Type u} {rank : ℕ}

private def numberedTies (k : ℕ) : ℕ ⊕ Fin k ↪ ℕ where
  toFun
    | .inl n => 2 * n
    | .inr i => 2 * i.val + 1
  inj' := by
    rintro (n | i) (m | j) eq
    · have h : n = m := by change 2 * n = 2 * m at eq; omega
      rw [h]
    · change 2 * n = 2 * j.val + 1 at eq
      omega
    · change 2 * i.val + 1 = 2 * m at eq
      omega
    · have h : i.val = j.val := by change 2 * i.val + 1 = 2 * j.val + 1 at eq; omega
      rw [Fin.ext h]

private def renameTie {P A B : Type*} (names : A ↪ B) :
    MarkerLabel P A Empty → MarkerLabel P B Empty
  | .original p => .original p
  | .fresh ⟨.inl a⟩ => MarkerLabel.auxiliary (.inl (names a))
  | .fresh ⟨.inr empty⟩ => nomatch empty

private def encodeTie {P A B : Type*} [Preorder P] (names : A ↪ B) :
    MarkerLabel P A Empty ↪o MarkerLabel P B Empty where
  toFun := renameTie names
  inj' := by
    intro a b eq
    rcases a with a | ⟨a | a⟩
    · rcases b with b | ⟨b | b⟩
      · exact congrArg CompletionLabel.original (CompletionLabel.original.inj eq)
      · cases eq
      · exact Empty.elim b
    · rcases b with b | ⟨b | b⟩
      · cases eq
      · have h : a = b := names.injective (Sum.inl.inj
          (congrArg EqualityTag.value (CompletionLabel.fresh.inj eq)))
        subst b
        rfl
      · exact Empty.elim b
    · exact Empty.elim a
  map_rel_iff' := by
    intro a b
    rcases a with a | ⟨a | a⟩
    · rcases b with b | ⟨b | b⟩
      · rfl
      · rfl
      · exact Empty.elim b
    · rcases b with b | ⟨b | b⟩
      · rfl
      · change ((Sum.inl (names a) : B ⊕ Empty) = .inl (names b)) ↔ ((Sum.inl a : A ⊕ Empty) = .inl b)
        simp only [Sum.inl.injEq, names.injective.eq_iff]
      · exact Empty.elim b
    · exact Empty.elim a

/-- The normalized heart has disjoint ordinary label copies for inherited
and replacement edges, and uses separate names for the new ties. -/
abbrev InternalOrdinaryLabel (Q R : Type*) := CompletionLabel Q R

private abbrev InternalRawLabel (Q R : Type*) (k : ℕ) := MarkerLabel (InternalOrdinaryLabel Q R) (ℕ ⊕ Fin k) Empty

private def rawLabel {k : ℕ} (base : Option (MarkerLabel Q ℕ Empty)) (completed : R) : InternalRawLabel Q R k :=
  match base with
  | none => .original (.fresh completed)
  | some (.original q) => .original (.original q)
  | some (.fresh ⟨.inl t⟩) => MarkerLabel.auxiliary (.inl (.inl t))
  | some (.fresh ⟨.inr empty⟩) => nomatch empty

private abbrev InternalCanonicalLabel (R : Type*) (k : ℕ) :=
  CompletionLabel (CompletionLabel R R) (EqualityTag (Fin k))

variable [Preorder Q] [Preorder R]

private def toCanonicalLabel {k : ℕ} (old : MarkerLabel Q ℕ Empty →o R) :
    InternalRawLabel Q R k →o InternalCanonicalLabel R k where
  toFun
    | .original (.original q) => .original (.original (old (.original q)))
    | .original (.fresh r) => .original (.fresh r)
    | .fresh ⟨.inl (.inl t)⟩ => .original (.original (old (MarkerLabel.auxiliary (.inl t))))
    | .fresh ⟨.inl (.inr i)⟩ => .fresh ⟨i⟩
    | .fresh ⟨.inr empty⟩ => nomatch empty
  monotone' := by
    intro a b h
    cases a with
    | original q =>
      cases b with
      | fresh _ => exact False.elim h
      | original r =>
        cases q <;> cases r <;> first | exact old.monotone h | exact h
    | fresh m =>
      have eq := MarkerLabel.eq_auxiliary_of_le (m := m.value) h
      have same : b = CompletionLabel.fresh m := eq
      rw [same]

def replacementOf {G : MarkedHypergraph R rank} (base : Fin G.edges → Option (MarkerLabel Q ℕ Empty)) :
    Fin G.edges → Bool := fun e => (base e).isNone

private def rawLabelOf {k : ℕ} (G : MarkedHypergraph R rank)
    (base : Fin G.edges → Option (MarkerLabel Q ℕ Empty)) (e : Fin (G.edges + k)) : InternalRawLabel Q R k :=
  match finSumFinEquiv.symm e with
  | .inl a => rawLabel (base a) (G.label a)
  | .inr i => MarkerLabel.auxiliary (.inl (.inr i))

/-- Strip the common march from every replacement edge, tag the replacement
labels, and attach isolated names to the prescribed interface vertices. -/
abbrev normalizeInternalHeart (G : MarkedHypergraph R rank) (base : Fin G.edges → Option (MarkerLabel Q ℕ Empty))
    {k : ℕ} (ports : Fin k → Fin G.vertices) (bound : Fin k → 1 ≤ rank) :
    MarkedHypergraph (MarkerLabel (InternalOrdinaryLabel Q R) ℕ Empty) rank where
  vertices := G.vertices
  edges := G.edges + k
  label e := encodeTie (numberedTies k) (rawLabelOf G base e)
  ends := ((G.stripHeartPrefix (replacementOf base) k).tiePorts ports bound).ends
  distinct := ((G.stripHeartPrefix (replacementOf base) k).tiePorts ports bound).distinct
  bounded := ((G.stripHeartPrefix (replacementOf base) k).tiePorts ports bound).bounded

private theorem canonicalLabel_eq {k : ℕ} (old : MarkerLabel Q ℕ Empty →o R) {G : MarkedHypergraph R rank}
    {base : Fin G.edges → Option (MarkerLabel Q ℕ Empty)}
    (agrees : ∀ e q, base e = some q → G.label e = old q) (ports : Fin k → Fin G.vertices)
    (bound : Fin k → 1 ≤ rank) (e : Fin (G.edges + k)) :
    (((G.stripHeartPrefix (replacementOf base) k).tiePorts ports bound).label e : InternalCanonicalLabel R k) =
      toCanonicalLabel old (rawLabelOf G base e) := by
  cases ee : finSumFinEquiv.symm e with
  | inr i => simp only [MarkedHypergraph.tiePorts, rawLabelOf, ee]; rfl
  | inl a =>
    simp only [MarkedHypergraph.tiePorts, rawLabelOf, ee, MarkedHypergraph.stripHeartPrefix]
    by_cases eq : base a = none
    · have rep : replacementOf base a = true := by simp [replacementOf, eq]
      rw [if_pos rep, eq]
      rfl
    · obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp eq
      have rep : replacementOf base a ≠ true := by simp [replacementOf, hq]
      rw [if_neg rep, agrees a q hq, hq]
      rcases q with q | ⟨t | empty⟩
      · rfl
      · rfl
      · exact Empty.elim empty

/-- A comparison in the normalized label order is also a comparison in
the canonical tying construction. -/
def canonicalCollapseOfInternal {k : ℕ} (old : MarkerLabel Q ℕ Empty →o R) {G H : MarkedHypergraph R rank}
    {baseG : Fin G.edges → Option (MarkerLabel Q ℕ Empty)} {baseH : Fin H.edges → Option (MarkerLabel Q ℕ Empty)}
    (agreesG : ∀ e q, baseG e = some q → G.label e = old q)
    (agreesH : ∀ e q, baseH e = some q → H.label e = old q)
    {u : Fin k → Fin G.vertices} {v : Fin k → Fin H.vertices} {bound : Fin k → 1 ≤ rank}
    (c : MarkedHypergraph.Collapse (normalizeInternalHeart G baseG u bound) (normalizeInternalHeart H baseH v bound)) :
    MarkedHypergraph.Collapse ((G.stripHeartPrefix (replacementOf baseG) k).tiePorts u bound)
      ((H.stripHeartPrefix (replacementOf baseH) k).tiePorts v bound) where
  edge := c.edge
  cluster := c.cluster
  nonempty := c.nonempty
  disjoint := c.disjoint
  connected := c.connected
  positions := c.positions
  labels e := by
    change ((G.stripHeartPrefix (replacementOf baseG) k).tiePorts u bound).label e ≤
      ((H.stripHeartPrefix (replacementOf baseH) k).tiePorts v bound).label (c.edge e)
    rw [canonicalLabel_eq old agreesG u bound e, canonicalLabel_eq old agreesH v bound (c.edge e)]
    exact (toCanonicalLabel old).monotone ((encodeTie (numberedTies k)).le_iff_le.mp (c.labels e))

/-- Every comparison of the normalized, tied hearts restores a comparison
of their strict completions. Replacement patches may keep the interface
isolated in the restored free realization. -/
theorem compare_internalHearts {k : ℕ} (old : MarkerLabel Q ℕ Empty →o R) {G H : MarkedHypergraph R rank}
    {baseG : Fin G.edges → Option (MarkerLabel Q ℕ Empty)} {baseH : Fin H.edges → Option (MarkerLabel Q ℕ Empty)}
    (agreesG : ∀ e q, baseG e = some q → G.label e = old q)
    (agreesH : ∀ e q, baseH e = some q → H.label e = old q)
    {u : Fin k → Fin G.vertices} {v : Fin k → Fin H.vertices} (bound : Fin k → 1 ≤ rank)
    (prefixG : ∀ e, baseG e = none → (G.ends e).take k = List.ofFn u)
    (prefixH : ∀ e, baseH e = none → (H.ends e).take k = List.ofFn v)
    (compares : Nonempty (MarkedHypergraph.Collapse
      (normalizeInternalHeart G baseG u bound) (normalizeInternalHeart H baseH v bound))) :
    ∃ c : MarkedHypergraph.FreeSimulation G H,
      (∀ i, v i ∈ c.cluster (u i)) ∧ (∀ e, (baseG e).isNone = (baseH (c.edge e)).isNone) ∧
      ∀ e, baseH e = none → ∀ (i : Fin k) (x y : {a : Fin H.vertices // a ∈ H.ends e}),
        x.val = v i → (c.grouping e).r x y → x = y := by
  obtain ⟨c⟩ := compares
  obtain ⟨sim, ports, same, separated⟩ := MarkedHypergraph.compare_hearts_of_stripped_tied bound
    (fun e he => prefixG e (Option.isNone_iff_eq_none.mp he))
    (fun e he => prefixH e (Option.isNone_iff_eq_none.mp he))
    ⟨canonicalCollapseOfInternal old agreesG agreesH c⟩
  exact ⟨sim, ports, same, fun e he => separated e (Option.isNone_iff_eq_none.mpr he)⟩


/-- The data of a completed heart with all edges ordered. The inherited-edge
map is defined exactly on the edges that were present before completion. -/
structure InternalHeartCompletion {oldRank : ℕ} (P : MarkedHypergraph (MarkerLabel Q ℕ Empty) oldRank)
    (old : MarkerLabel Q ℕ Empty →o R) (rank k h : ℕ) where
  graph : MarkedHypergraph R rank
  origin : Fin graph.edges → Option (Fin P.edges)
  origin_unique : ∀ e f a, origin e = some a → origin f = some a → e = f
  agrees : ∀ e a, origin e = some a → graph.label e = old (P.label a)
  arity : ∀ e a, origin e = some a → (graph.ends e).length = (P.ends a).length
  small : ∀ e, origin e = none → (graph.ends e).length < k + h
  ports : Fin k → Fin graph.vertices
  marchPrefix : ∀ e, origin e = none → (graph.ends e).take k = List.ofFn ports

namespace InternalHeartCompletion

variable {oldRank k h : ℕ} {P : MarkedHypergraph (MarkerLabel Q ℕ Empty) oldRank}
  {old : MarkerLabel Q ℕ Empty →o R} (C : InternalHeartCompletion P old rank k h)

abbrev base (e : Fin C.graph.edges) : Option (MarkerLabel Q ℕ Empty) := (C.origin e).map P.label

theorem base_agrees (e : Fin C.graph.edges) (q : MarkerLabel Q ℕ Empty) (he : C.base e = some q) :
    C.graph.label e = old q := by
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp he
  exact C.agrees e a ha

abbrev normal (bound : Fin k → 1 ≤ rank) := normalizeInternalHeart C.graph C.base C.ports bound

/-- A rank bound only certifies the lists already present. The normalized
hearts may use a lower bound than the completed hearts. -/
abbrev boundArity {L : Type*} (G : MarkedHypergraph L rank) {r : ℕ}
    (bound : ∀ e, (G.ends e).length ≤ r) : MarkedHypergraph L r where
  vertices := G.vertices
  edges := G.edges
  label := G.label
  ends := G.ends
  distinct := G.distinct
  bounded := bound

private theorem normalEnds_old (bound : Fin k → 1 ≤ rank) {e : Fin (C.normal bound).edges}
    {a : Fin C.graph.edges} (eq : finSumFinEquiv.symm e = .inl a) :
    (C.normal bound).ends e = (C.graph.stripHeartPrefix (replacementOf C.base) k).ends a := by
  simp [MarkedHypergraph.tiePorts, eq]

private theorem normalEnds_new (bound : Fin k → 1 ≤ rank) {e : Fin (C.normal bound).edges}
    {i : Fin k} (eq : finSumFinEquiv.symm e = .inr i) : (C.normal bound).ends e = [C.ports i] := by
  simp [MarkedHypergraph.tiePorts, eq]

private theorem normalLabel_old (bound : Fin k → 1 ≤ rank) {e : Fin (C.normal bound).edges}
    {a : Fin C.graph.edges} (eq : finSumFinEquiv.symm e = .inl a) :
    (C.normal bound).label e = encodeTie (numberedTies k) (rawLabel (C.base a) (C.graph.label a)) := by
  simp [rawLabelOf, eq]

private theorem normalLabel_new (bound : Fin k → 1 ≤ rank) {e : Fin (C.normal bound).edges}
    {i : Fin k} (eq : finSumFinEquiv.symm e = .inr i) :
    (C.normal bound).label e = MarkerLabel.auxiliary (.inl (numberedTies k (.inr i))) := by
  simp only [rawLabelOf, eq]
  rfl

theorem normal_arity (bound : Fin k → 1 ≤ rank) (positive : 0 < h) (leRank : h ≤ oldRank)
    (e : Fin (C.normal bound).edges) : ((C.normal bound).ends e).length ≤ oldRank := by
  cases ee : finSumFinEquiv.symm e with
  | inr i => rw [C.normalEnds_new bound ee, List.length_singleton]; omega
  | inl a =>
    rw [C.normalEnds_old bound ee]
    cases oo : C.origin a with
    | none =>
      have small := C.small a oo
      simp only [replacementOf, base, oo, Option.map_none,
        Option.isNone_none, if_true, List.length_drop]
      omega
    | some orig =>
      have arity := C.arity a orig oo
      simpa [MarkedHypergraph.stripHeartPrefix, replacementOf, base, oo, arity] using P.bounded orig

/-- The normalized heart at the original rank bound. -/
abbrev normalized (bound : Fin k → 1 ≤ rank) (positive : 0 < h) (leRank : h ≤ oldRank) :=
  boundArity (C.normal bound) (C.normal_arity bound positive leRank)

private theorem normalLabel_tie_cases (bound : Fin k → 1 ≤ rank) {e : Fin (C.normal bound).edges} {t : ℕ}
    (marked : (C.normal bound).label e = MarkerLabel.auxiliary (.inl t)) :
    (∃ (a : Fin C.graph.edges) (original : Fin P.edges) (tag : ℕ),
      finSumFinEquiv.symm e = .inl a ∧ C.origin a = some original ∧
        P.label original = MarkerLabel.auxiliary (.inl tag) ∧ t = numberedTies k (.inl tag)) ∨
    (∃ i : Fin k, finSumFinEquiv.symm e = .inr i ∧ t = numberedTies k (.inr i)) := by
  cases ee : finSumFinEquiv.symm e with
  | inr i =>
    rw [C.normalLabel_new bound ee] at marked
    exact Or.inr ⟨i, rfl, (Sum.inl.inj (congrArg EqualityTag.value (CompletionLabel.fresh.inj marked))).symm⟩
  | inl a =>
    rw [C.normalLabel_old bound ee] at marked
    cases oo : C.origin a with
    | none => simp [base, oo, rawLabel, encodeTie, renameTie, MarkerLabel.auxiliary] at marked
    | some original =>
      cases oq : P.label original with
      | original q => simp [base, oo, oq, rawLabel, encodeTie, renameTie, MarkerLabel.auxiliary] at marked
      | fresh m =>
        rcases m with ⟨tag | empty⟩
        · have eq : MarkerLabel.auxiliary (Q := InternalOrdinaryLabel Q R) (S := Empty) (.inl (numberedTies k (.inl tag))) =
              MarkerLabel.auxiliary (.inl t) := by simpa [base, oo, oq, rawLabel, encodeTie, renameTie, MarkerLabel.auxiliary] using marked
          exact Or.inl ⟨a, original, tag, rfl, oo, oq,
            (Sum.inl.inj (congrArg EqualityTag.value (CompletionLabel.fresh.inj eq))).symm⟩
        · exact Empty.elim empty

/-- The inherited ties use even names, and the new interface ties use odd
names. Every tie remains a uniquely named singleton. -/
def normalizedTiePool (k : ℕ) (Ties : Finset ℕ) : Finset ℕ :=
  (Ties.disjSum (univ : Finset (Fin k))).map (numberedTies k)

theorem normal_proper (bound : Fin k → 1 ≤ rank) {ties : Finset ℕ}
    (proper : MarkerLabel.Proper ∅ ties P) : MarkerLabel.Proper ∅ (normalizedTiePool k ties) (C.normal bound) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e m same
    rcases m with t | empty
    · rcases C.normalLabel_tie_cases bound same with ⟨a, o, j, eo, orig, label, rfl⟩ | ⟨i, ei, rfl⟩
      · exact inl_mem_disjSum.mpr (mem_map.mpr ⟨.inl j, inl_mem_disjSum.mpr
          (inl_mem_disjSum.mp (proper.bounded o _ label)), rfl⟩)
      · exact inl_mem_disjSum.mpr (mem_map.mpr ⟨.inr i, inr_mem_disjSum.mpr (mem_univ _), rfl⟩)
    · exact Empty.elim empty
  · intro e f t el fl
    have et := C.normalLabel_tie_cases bound el
    have ft := C.normalLabel_tie_cases bound fl
    rcases et with ⟨a, b, j, eh, orig, label, same⟩ | ⟨i, eh, same⟩ <;>
      rcases ft with ⟨a', b', j', fh, orig', label', same'⟩ | ⟨i', fh, same'⟩
    · have eq := Sum.inl.inj ((numberedTies k).injective (same.symm.trans same'))
      subst j'
      have beq := proper.tieUnique b b' j label label'
      subst b'
      have aeq := C.origin_unique a a' b orig orig'
      exact finSumFinEquiv.symm.injective (eh.trans (aeq.symm ▸ fh.symm))
    · have h := (numberedTies k).injective (same.symm.trans same')
      nomatch h
    · have h := (numberedTies k).injective (same.symm.trans same')
      nomatch h
    · have eq := Sum.inr.inj ((numberedTies k).injective (same.symm.trans same'))
      subst i'
      exact finSumFinEquiv.symm.injective (eh.trans fh.symm)
  · intro e t label
    rcases C.normalLabel_tie_cases bound label with ⟨a, b, j, eh, orig, label, _⟩ | ⟨i, eh, _⟩
    · rw [C.normalEnds_old bound eh]
      simpa [MarkedHypergraph.stripHeartPrefix, replacementOf, base, orig, C.arity a b orig] using
        proper.tieArity b j label
    · rw [C.normalEnds_new bound eh, List.length_singleton]
  · intro _ empty; exact Empty.elim empty
  · intro _ _ empty; exact Empty.elim empty

private theorem normal_ordinary_inherited (bound : Fin k → 1 ≤ rank) (positive : 0 < h)
    {e : Fin (C.normal bound).edges} {q : InternalOrdinaryLabel Q R}
    (label : (C.normal bound).label e = .original q) (large : h ≤ ((C.normal bound).ends e).length) :
    ∃ (a : Fin C.graph.edges) (f : Fin P.edges) (p : Q), C.origin a = some f ∧
      P.label f = .original p ∧ q = .original p ∧ (P.ends f).length = ((C.normal bound).ends e).length := by
  cases ee : finSumFinEquiv.symm e with
  | inr i => rw [C.normalLabel_new bound ee] at label; cases label
  | inl a =>
    rw [C.normalLabel_old bound ee] at label
    rw [C.normalEnds_old bound ee] at large ⊢
    cases oo : C.origin a with
    | none =>
      have low := C.small a oo
      simp only [replacementOf, base, oo, Option.map_none,
        Option.isNone_none, if_true, List.length_drop] at large
      omega
    | some f =>
      cases oq : P.label f with
      | fresh marker =>
        rcases marker with ⟨t | empty⟩
        · simp [base, oo, oq, rawLabel, encodeTie, renameTie, MarkerLabel.auxiliary] at label
        · exact Empty.elim empty
      | original p =>
        have label' : CompletionLabel.original (.original p) = (CompletionLabel.original q :
            MarkerLabel (InternalOrdinaryLabel Q R) ℕ Empty) := by
          simpa [base, oo, oq, rawLabel, encodeTie, renameTie] using label
        exact ⟨a, f, p, oo, oq, (CompletionLabel.original.inj label').symm, by
          simp [replacementOf, base, oo, C.arity a f oo]⟩

private abbrev reindexWidth {l : ℕ} (width : k = l) : InternalHeartCompletion P old rank l h where
  graph := C.graph
  origin := C.origin
  origin_unique := C.origin_unique
  agrees := C.agrees
  arity := C.arity
  small e he := by simpa only [width] using C.small e he
  ports i := C.ports (i.cast width.symm)
  marchPrefix e he := by
    rw [← List.ofFn_congr width C.ports, ← width]
    exact C.marchPrefix e he

end InternalHeartCompletion

namespace AllMarkedBadSequence

variable (S : AllMarkedBadSequence.{u})

/-- The internal-restriction family comparison for all-ordered hearts, with
strict completion labels in an arbitrary WQO extending the original labels.
Normalization lowers the first affected ordinal shadow row. The smaller
shadow supplies a comparison, which lifts to the completed hearts. -/
theorem compare_internalCompletionFamily
    (minimal : ∀ D : AllMarkedBadSequence.{u}, ¬ D.measure.Less S.measure)
    (wqoR : WellQuasiOrdered ((· ≤ ·) : R → R → Prop))
    (old : MarkerLabel S.Label ℕ Empty →o R) {k h : ℕ}
    (origin : ℕ → ℕ) (C : ∀ i, InternalHeartCompletion (S.graph (origin i)) old rank k h)
    (positive : 0 < h) (leRank : h ≤ S.rank) (bound : Fin k → 1 ≤ rank) (xi : S.Label)
    (hit : ∃ n e q, ((S.graph n).ends e).length = h ∧ (S.graph n).label e = .original q ∧ xi ≤ q)
    (avoided : ∀ i e f q, (C i).origin e = some f → ((S.graph (origin i)).ends f).length = h →
      (S.graph (origin i)).label f = .original q → ¬ xi ≤ q) :
    ∃ i j, i < j ∧ ∃ c : MarkedHypergraph.FreeSimulation (C i).graph (C j).graph,
      (∀ e, ((C i).origin e).isNone = ((C j).origin (c.edge e)).isNone) ∧
      ∀ e, (C j).origin e = none → ∀ (t : Fin k) (x y : {a : Fin (C j).graph.vertices // a ∈ (C j).graph.ends e}),
        x.val = (C j).ports t → (c.grouping e).r x y → x = y := by
  classical
  let normalized (i : ℕ) := (C i).normalized bound positive leRank
  let ties := InternalHeartCompletion.normalizedTiePool k S.ties
  let embed : S.Label ↪o InternalOrdinaryLabel S.Label R := CompletionLabel.originalEmbedding
  have closed (q : S.Label) (x : InternalOrdinaryLabel S.Label R) (below : x ≤ embed q) : x ∈ Set.range embed :=
    CompletionLabel.originalEmbedding_lower q x below
  let O := (MarkerLabel.trace ∅ ties normalized).observe ∅ ties id
  let oldRow (a : ℕ) := lowerClosure {q | ∃ n e, (S.graph n).label e = .original q ∧ ((S.graph n).ends e).length = a}
  let row (a : ℕ) := lowerClosure {q | ∃ n e, (normalized n).label e = .original q ∧ ((normalized n).ends e).length = a}
  have rowsBelow (a : ℕ) (above : h ≤ a) : row a ≤ LowerLabelEmbedding.map embed closed (oldRow a) := by
    intro x hx
    obtain ⟨q, ⟨i, e, label, len⟩, ge⟩ := mem_lowerClosure.mp hx
    obtain ⟨b, f, p, _, orig, ho, lf⟩ := (C i).normal_ordinary_inherited bound positive label (len.symm ▸ above)
    have same : q = embed p := ho
    rw [same] at ge
    obtain ⟨u, eq⟩ := closed p x ge
    refine ⟨u, mem_lowerClosure.mpr ⟨p, ⟨origin i, f, orig, lf.trans len⟩, ?_⟩, eq⟩
    exact embed.le_iff_le.mp (eq.symm ▸ ge)
  have drop : row h < LowerLabelEmbedding.map embed closed (oldRow h) := by
    refine lt_of_le_of_ne (rowsBelow h le_rfl) (fun eq => ?_)
    obtain ⟨n, e, q, len, label, le⟩ := hit
    have xiOld : embed xi ∈ LowerLabelEmbedding.map embed closed (oldRow h) :=
      ⟨xi, mem_lowerClosure.mpr ⟨q, ⟨n, e, label, len⟩, le⟩, rfl⟩
    rw [← eq] at xiOld
    obtain ⟨a, ⟨i, e, label, len⟩, above⟩ := mem_lowerClosure.mp xiOld
    obtain ⟨b, f, p, connects, atF, oldLabel, lf⟩ :=
      (C i).normal_ordinary_inherited bound positive label (len.symm ▸ le_rfl)
    exact avoided i b f p connects (lf.trans len) atF (embed.le_iff_le.mp ((show a = embed p from oldLabel) ▸ above))
  let ordinaryWqo := CompletionLabel.wellQuasiOrdered S.wqo wqoR
  have normalRows (a : ℕ) (ha : a < O.marked.length) : O.marked[a] = row (S.rank - a) := by
    simp only [O, Shadow.Trace.observe, List.getElem_ofFn]
    unfold row
    congr 1
    ext q
    simp only [MarkerLabel.trace, Set.mem_iUnion, Set.mem_setOf_eq, id_eq]
  have originalRows (a : ℕ) (ha : a < S.shadow.marked.length) : S.shadow.marked[a] = oldRow (S.rank - a) := by
    simp only [AllMarkedBadSequence.shadow, Shadow.Trace.observe, List.getElem_ofFn]
    unfold oldRow
    congr 1
    ext q
    simp only [MarkerLabel.trace, Set.mem_iUnion, Set.mem_setOf_eq, id_eq]
  have dropOrd : (O.ordinalMeasure ordinaryWqo).Less S.measure := by
    apply Shadow.ordinalMeasure_less_of_row_drop S.wqo ordinaryWqo embed closed
      (s := O) (t := S.shadow) (by simp [O, AllMarkedBadSequence.shadow, Shadow.Trace.observe])
      (row := S.rank - h) (by simp [O, Shadow.Trace.observe])
      (by simp [AllMarkedBadSequence.shadow, Shadow.Trace.observe])
    · intro a ha hb lt
      rw [normalRows a ha, originalRows a hb]
      exact rowsBelow (S.rank - a) (by omega)
    · rw [normalRows, originalRows, show S.rank - (S.rank - h) = h by omega]
      exact drop
  have proper (i : ℕ) : MarkerLabel.Proper ∅ ties (normalized i) := by
    have p := (C i).normal_proper bound (S.proper (origin i))
    exact ⟨p.bounded, p.tieUnique, p.tieArity, p.starArity, p.starFirst⟩
  obtain ⟨i, j, earlier, ⟨compare⟩⟩ := S.good_below minimal ordinaryWqo ties normalized proper dropOrd
  let restoreRank : MarkedHypergraph.Collapse ((C i).normal bound) ((C j).normal bound) :=
    { edge := compare.edge
      cluster := compare.cluster
      nonempty := compare.nonempty
      disjoint := compare.disjoint
      connected := compare.connected
      labels := compare.labels
      positions := compare.positions }
  have prefixProof (i : ℕ) (e : Fin (C i).graph.edges) (he : (C i).base e = none) :
      ((C i).graph.ends e).take k = List.ofFn (C i).ports := by
    apply (C i).marchPrefix e
    simpa only [InternalHeartCompletion.base, Option.map_eq_none_iff] using he
  obtain ⟨sim, _, same, isolated⟩ := compare_internalHearts old (C i).base_agrees (C j).base_agrees bound
    (prefixProof i) (prefixProof j) ⟨restoreRank⟩
  refine ⟨i, j, earlier, sim, ?_, fun e he => ?_⟩
  · intro e
    simpa [InternalHeartCompletion.base, Option.isNone_map] using same e
  · apply isolated e
    simp [InternalHeartCompletion.base, he]

/-- The family comparison allows any bounded interface sizes. A subsequence
with constant size supplies one common family of marker ties. -/
theorem compare_internalCompletionFamily_boundedWidth
    (minimal : ∀ D : AllMarkedBadSequence.{u}, ¬ D.measure.Less S.measure)
    (wqoR : WellQuasiOrdered ((· ≤ ·) : R → R → Prop))
    (old : MarkerLabel S.Label ℕ Empty →o R) {w h : ℕ}
    (origin width : ℕ → ℕ) (bounded : ∀ i, width i ≤ w)
    (C : ∀ i, InternalHeartCompletion (S.graph (origin i)) old rank (width i) h)
    (positive : 0 < h) (leRank : h ≤ S.rank) (bound : 1 ≤ rank) (xi : S.Label)
    (hit : ∃ n e q, ((S.graph n).ends e).length = h ∧ (S.graph n).label e = .original q ∧ xi ≤ q)
    (avoided : ∀ i e f q, (C i).origin e = some f → ((S.graph (origin i)).ends f).length = h →
      (S.graph (origin i)).label f = .original q → ¬ xi ≤ q) :
    ∃ i j, i < j ∧ ∃ c : MarkedHypergraph.FreeSimulation (C i).graph (C j).graph,
      (∀ e, ((C i).origin e).isNone = ((C j).origin (c.edge e)).isNone) ∧
      ∀ e, (C j).origin e = none → ∀ (t : Fin (width j)) (x y : {a : Fin (C j).graph.vertices // a ∈ (C j).graph.ends e}),
        x.val = (C j).ports t → (c.grouping e).r x y → x = y := by
  let widthTag (i : ℕ) : Fin (w + 1) := ⟨width i, Nat.lt_succ_of_le (bounded i)⟩
  have finiteEq : WellQuasiOrdered ((· = ·) : Fin (w + 1) → Fin (w + 1) → Prop) := Finite.wellQuasiOrdered _
  obtain ⟨idx, sameSize⟩ := finiteEq.exists_monotone_subseq widthTag
  let k := width (idx 0)
  have sizes (i : ℕ) : width (idx i) = k := congrArg Fin.val (sameSize 0 i (Nat.zero_le i)).symm
  let D (i : ℕ) := (C (idx i)).reindexWidth (sizes i)
  obtain ⟨i, j, earlier, sim, same, isolated⟩ := S.compare_internalCompletionFamily minimal wqoR old (origin ∘ idx) D
    positive leRank (fun _ => bound) xi hit (fun i => avoided (idx i))
  refine ⟨idx i, idx j, idx.strictMono earlier, sim, same, fun e he t x y hp hg => ?_⟩
  exact isolated e he (t.cast (sizes j)) x y hp hg

end AllMarkedBadSequence

namespace Tangle.Location

variable {oldRank theta h : ℕ} {P : MarkedHypergraph (MarkerLabel Q ℕ Empty) oldRank}
  {T : Tangle P theta} {J : Finset (Fin P.edges)} {X : Finset (Fin P.vertices)}

private noncomputable def interfaceNames (L : T.Location J X h) : List (Fin (Nat.card L.coreVertices)) :=
  (X.sort.pmap (fun v hv => ⟨v, L.interface_mem_core hv⟩) (fun _ hv => (mem_sort _).mp hv)).map L.vertexNames

omit [Preorder Q] in
private theorem interfaceNames_length (L : T.Location J X h) : L.interfaceNames.length = X.card := by
  simp [interfaceNames]

omit [Preorder Q] in
private theorem interfaceNames_decoded (L : T.Location J X h) :
    L.interfaceNames.map (Subtype.val ∘ L.vertexNames.symm) = X.sort := by
  have h : (Subtype.val ∘ L.vertexNames.symm) ∘ L.vertexNames = Subtype.val :=
    funext (fun x => congrArg Subtype.val (L.vertexNames.symm_apply_apply x))
  rw [interfaceNames, List.map_map, h]
  simp

/-- Use the native heart's vertex and edge numbering to obtain the geometric
and label data of any strict completion in the extended label order. -/
noncomputable def internalCompletion (L : T.Location J X h) (old : MarkerLabel Q ℕ Empty →o R)
    (fresh : L.members → R) {r : ℕ} (oldBound : oldRank ≤ r) (newBound : X.card + h ≤ r) :
    InternalHeartCompletion P old r X.card h := by
  let geom := L.completeHeart fresh
  let graph : MarkedHypergraph R r := {
    vertices := geom.vertices
    edges := geom.edges
    label j := match L.edgeNames.symm j with
      | .inl e => old (P.label e.val)
      | .inr a => fresh a
    ends := geom.ends
    distinct := geom.distinct
    bounded j := (geom.bounded j).trans (max_le oldBound newBound) }
  let origin (e : Fin graph.edges) : Option (Fin P.edges) := match L.edgeNames.symm e with
    | .inl a => some a.val
    | .inr _ => none
  let portList : List (Fin graph.vertices) := L.interfaceNames
  have portLen : portList.length = X.card := L.interfaceNames_length
  let ports (i : Fin X.card) := portList.get (i.cast portLen.symm)
  have portForm : List.ofFn ports = portList := (List.ofFn_congr portLen portList.get).symm.trans (List.ofFn_get _)
  refine ⟨graph, origin, ?_, ?_, ?_, ?_, ports, ?_⟩
  · intro e f a he hf
    apply L.edgeNames.symm.injective
    cases eShape : L.edgeNames.symm e <;> cases fShape : L.edgeNames.symm f
    case inl.inl e' f' =>
      have same : e'.val = f'.val := (Option.some.inj (by simpa [origin, eShape] using he)).trans
        (Option.some.inj (by simpa [origin, fShape] using hf)).symm
      exact congrArg Sum.inl (Subtype.ext same)
    all_goals simp [origin, eShape, fShape] at he hf
  · intro e a he
    cases shape : L.edgeNames.symm e with
    | inr _ => simp [origin, shape] at he
    | inl b =>
      have eq : b.val = a := by simpa [origin, shape] using he
      simp [graph, shape, eq]
  · intro e a he
    cases shape : L.edgeNames.symm e with
    | inr _ => simp [origin, shape] at he
    | inl b =>
      have eq : b.val = a := by simpa [origin, shape] using he
      have index : e = L.edgeNames (.inl b) := (L.edgeNames.apply_symm_apply e).symm.trans (congrArg L.edgeNames shape)
      rw [index, ← eq]
      have len := congrArg List.length (L.completeHeart_inherited fresh b).2
      simp only [List.length_map] at len
      exact len
  · intro e he
    cases shape : L.edgeNames.symm e with
    | inl _ => simp [origin, shape] at he
    | inr b =>
      change ((L.heartMarch (L.edgeNames.symm e)).map L.vertexNames).length < X.card + h
      rw [shape, List.length_map]
      exact L.heartMarch_new_card_lt b
  · intro e he
    cases shape : L.edgeNames.symm e with
    | inl _ => simp [origin, shape] at he
    | inr s =>
      have index : e = L.edgeNames (.inr s) := (L.edgeNames.apply_symm_apply e).symm.trans (congrArg L.edgeNames shape)
      rw [index, portForm]
      let decode (a : Fin graph.vertices) : Fin P.vertices := (L.vertexNames.symm a).val
      have decodeInjective : Function.Injective decode := Subtype.val_injective.comp L.vertexNames.symm.injective
      apply List.map_injective_iff.mpr decodeInjective
      rw [List.map_take]
      have decoded : (graph.ends (L.edgeNames (.inr s))).map decode = X.sort ++ (s.val.boundary \ X).sort := by
        have full := (L.completeHeart_patch fresh s).2
        rw [List.map_map] at full
        exact full
      have len : X.sort.length = X.card := X.length_sort (· ≤ ·)
      have takePrefix : (X.sort ++ (s.val.boundary \ X).sort).take X.card = X.sort := by
        rw [List.take_append_of_le_length len.ge, ← len, List.take_length]
      rw [decoded, takePrefix]
      exact L.interfaceNames_decoded.symm

/-- The encoded tie ports are exactly the vertices of the common interface
in its chosen order. -/
theorem internalCompletion_ports_decoded (L : T.Location J X h) (old : MarkerLabel Q ℕ Empty →o R)
    (fresh : L.members → R) {r : ℕ} (oldBound : oldRank ≤ r) (newBound : X.card + h ≤ r) :
    (List.ofFn (L.internalCompletion old fresh oldBound newBound).ports).map
      (Subtype.val ∘ L.vertexNames.symm) = X.sort := by
  change (List.ofFn (fun i => L.interfaceNames.get (i.cast L.interfaceNames_length.symm))).map
    (Subtype.val ∘ L.vertexNames.symm) = X.sort
  rw [← List.ofFn_congr L.interfaceNames_length L.interfaceNames.get, List.ofFn_get]
  exact L.interfaceNames_decoded

theorem internalCompletion_covers_interface (L : T.Location J X h) (old : MarkerLabel Q ℕ Empty →o R)
    (fresh : L.members → R) {r : ℕ} (oldBound : oldRank ≤ r) (newBound : X.card + h ≤ r)
    {v : Fin P.vertices} (hv : v ∈ X) :
    ∃ i, (L.internalCompletion old fresh oldBound newBound).ports i = L.vertexNames ⟨v, L.interface_mem_core hv⟩ := by
  have present : v ∈ X.sort := (mem_sort _).mpr hv
  rw [← L.internalCompletion_ports_decoded old fresh oldBound newBound] at present
  obtain ⟨a, ha, eqa⟩ := List.mem_map.mp present
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  have agrees : L.vertexNames.symm ((L.internalCompletion old fresh oldBound newBound).ports i) =
      ⟨v, L.interface_mem_core hv⟩ := Subtype.ext eqa
  have named := congrArg L.vertexNames agrees
  rw [Equiv.apply_symm_apply] at named
  exact ⟨i, named⟩

/-- The inherited edges of a completed heart are precisely the old edges
retained in the core. -/
theorem internalCompletion_origin_mem_core (L : T.Location J X h) (old : MarkerLabel Q ℕ Empty →o R)
    (fresh : L.members → R) {r : ℕ} (oldBound : oldRank ≤ r) (newBound : X.card + h ≤ r)
    {e : Fin (L.internalCompletion old fresh oldBound newBound).graph.edges} {f : Fin P.edges}
    (inherited : (L.internalCompletion old fresh oldBound newBound).origin e = some f) : f ∈ L.coreEdges := by
  change (match L.edgeNames.symm e with | .inl a => some a.val | .inr _ => none) = some f at inherited
  rcases eq : L.edgeNames.symm e with a | s
  · have same : a.val = f := by simpa [eq] using inherited
    exact same ▸ a.property
  · simp [eq] at inherited

theorem internalCompletion_avoids (L : T.Location J X h) (old : MarkerLabel Q ℕ Empty →o R)
    (fresh : L.members → R) {r : ℕ} (oldBound : oldRank ≤ r) (newBound : X.card + h ≤ r)
    {xi : Q} (required : ∀ f q, (P.ends f).length = h → P.label f = .original q → xi ≤ q → f ∈ J)
    {e : Fin (L.internalCompletion old fresh oldBound newBound).graph.edges} {f : Fin P.edges} {q : Q}
    (inherited : (L.internalCompletion old fresh oldBound newBound).origin e = some f)
    (arity : (P.ends f).length = h) (label : P.label f = .original q) : ¬ xi ≤ q := by
  intro le
  exact L.required_not_mem_core (required f q arity label le)
    (L.internalCompletion_origin_mem_core old fresh oldBound newBound inherited)

end Tangle.Location
end ImmersionAssembly.RobertsonSeymour
