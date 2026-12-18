import RSBadTangle
import RSOrdinalShadows

namespace ImmersionAssembly.RobertsonSeymour

namespace MarkerLabel

open Finset

universe u

variable {Q : Type u} [Preorder Q]

/-- The labels available to an all-marked sequence with a finite tie pool. -/
abbrev ActiveLabel (Q : Type u) (ties : Finset ℕ) :=
  {label : MarkerLabel Q ℕ Empty // ∀ m, label = auxiliary m → m ∈ ties.disjSum ∅}

def activeOriginal {ties : Finset ℕ} (q : Q) : ActiveLabel Q ties :=
  ⟨.original q, by intro m eq; cases eq⟩

def activeTie {ties : Finset ℕ} (t : ↥ties) : ActiveLabel Q ties :=
  ⟨auxiliary (.inl t.val), fun m eq => by
    have same := congrArg EqualityTag.value (CompletionLabel.fresh.inj eq)
    change (Sum.inl t.val : ℕ ⊕ Empty) = m at same
    exact same ▸ inl_mem_disjSum.mpr t.property⟩

private def asActive {ties : Finset ℕ} : CompletionLabel Q (EqualityTag ↥ties) →o ActiveLabel Q ties where
  toFun
    | .original q => activeOriginal q
    | .fresh tag => activeTie tag.value
  monotone' := by
    rintro (q | ⟨t⟩) (r | ⟨s⟩) agrees
    · exact agrees
    · exact False.elim agrees
    · exact False.elim agrees
    · have eq := congrArg EqualityTag.mk ((EqualityTag.le_iff _ _).mp agrees)
      change t = s at eq
      rw [eq]

theorem active_wqo (wqo : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop)) (ties : Finset ℕ) :
    WellQuasiOrdered ((· ≤ ·) : ActiveLabel Q ties → ActiveLabel Q ties → Prop) := by
  let embed : CompletionLabel Q (EqualityTag ↥ties) →o ActiveLabel Q ties := asActive
  refine (CompletionLabel.wellQuasiOrdered wqo (Finite.wellQuasiOrdered _)).of_surjective
    ⟨embed, (embed.monotone ·)⟩ ?_
  rintro ⟨q | ⟨t | impossible⟩, allowed⟩
  · exact ⟨.original q, rfl⟩
  · exact ⟨.fresh ⟨⟨t, inl_mem_disjSum.mp (allowed (.inl t) rfl)⟩⟩, rfl⟩
  · exact impossible.elim

/-- Assign a default to inactive ties when an order-preserving map is
needed on the full marker order. All labels in the pool are fixed. -/
noncomputable def projectActive {ties : Finset ℕ} (fallback : ActiveLabel Q ties) :
    MarkerLabel Q ℕ Empty →o ActiveLabel Q ties := by
  classical
  refine ⟨fun q => if h : ∀ m, q = auxiliary m → m ∈ ties.disjSum ∅ then ⟨q, h⟩ else fallback, ?_⟩
  rintro (a | a) (b | b) compared
  · have legal (q : Q) : ∀ m : ℕ ⊕ Empty, CompletionLabel.original q = auxiliary m →
        m ∈ ties.disjSum (∅ : Finset Empty) := by intro m eq; cases eq
    dsimp only
    rw [dif_pos (legal a), dif_pos (legal b)]
    exact compared
  · exact False.elim compared
  · exact False.elim compared
  · have eq := congrArg EqualityTag.mk ((EqualityTag.le_iff _ _).mp compared)
    change a = b at eq
    rw [eq]

@[simp] theorem projectActive_val {ties : Finset ℕ} (fallback a : ActiveLabel Q ties) :
    projectActive fallback a.val = a := by
  classical
  exact dif_pos a.property

def activeGraph {rank : ℕ} {G : MarkedHypergraph (MarkerLabel Q ℕ Empty) rank}
    {ties : Finset ℕ} (proper : Proper ∅ ties G) : MarkedHypergraph (ActiveLabel Q ties) rank :=
  { G with label := fun e => ⟨G.label e, proper.bounded e⟩ }

def collapse_of_activeGraph {rank : ℕ} {G H : MarkedHypergraph (MarkerLabel Q ℕ Empty) rank}
    {ties : Finset ℕ} {g : Proper ∅ ties G} {h : Proper ∅ ties H}
    (c : MarkedHypergraph.Collapse (activeGraph g) (activeGraph h)) : MarkedHypergraph.Collapse G H :=
  ⟨c.edge, c.cluster, c.nonempty, c.disjoint, c.connected, c.labels, c.positions⟩

omit [Preorder Q] in
/-- In the absence of coincidences, distinct active ties have different
centers and every marker center comes from an active tie. -/
theorem markerCenters_card_eq_tieMarkers {rank : ℕ}
    (F : ℕ → MarkedHypergraph (MarkerLabel Q ℕ Empty) rank) (ties : Finset ℕ) (i : ℕ)
    (proper : Proper ∅ ties (F i))
    (separate : ∀ a ∈ ties, ∀ b ∈ ties, b ≠ a → ¬ Coincident (F i) a (.inl b)) :
    (markerCenters (F i)).card = ((trace ∅ ties F).tieMarkers i).card := by
  classical
  let live := (trace ∅ ties F).tieMarkers i
  let centers := markerCenters (F i)
  have occurs (t : ↥live) : ∃ e : Fin (F i).edges, (F i).label e = auxiliary (.inl t.val) :=
    (Finset.mem_filter.mp t.property).2
  choose edge label using occurs
  have single (t : ↥live) : ∃ v, (F i).ends (edge t) = [v] :=
    List.length_eq_one_iff.mp (proper.tieArity _ _ (label t))
  choose first singleton using single
  let center (t : ↥live) : ↥centers := ⟨first t, mem_markerCenters.mpr
    ⟨edge t, mem_markerEdges.mpr ⟨.inl t.val, label t⟩, by simp [singleton t]⟩⟩
  have one : Function.Injective center := by
    intro a b equal
    apply Subtype.ext
    by_contra diff
    have same : first a = first b := congrArg Subtype.val equal
    exact separate a.val (Finset.mem_filter.mp a.property).1 b.val (Finset.mem_filter.mp b.property).1
      (Ne.symm diff) ⟨edge a, edge b, first a, label a, label b, singleton a, by simp [singleton b, same]⟩
  have onto : Function.Surjective center := by
    intro v
    obtain ⟨f, member, head⟩ := mem_markerCenters.mp v.property
    obtain ⟨t, tag⟩ := exists_tie_label proper member
    let a : ↥live := ⟨t, Finset.mem_filter.mpr ⟨inl_mem_disjSum.mp (proper.bounded f (.inl t) tag), f, tag⟩⟩
    have same : edge a = f := proper.tieUnique _ _ t (label a) tag
    refine ⟨a, Subtype.ext ?_⟩
    rw [← same, singleton a] at head
    exact Option.some.inj head
  simpa [centers, live] using (Fintype.card_congr (Equiv.ofBijective center ⟨one, onto⟩)).symm

end MarkerLabel

namespace AllMarkedBadSequence

variable (S : AllMarkedBadSequence.{u})

/-- Choose one clique size for all comparisons against the first graph. -/
def comparisonCliqueSize : ℕ := 1 + 3 * ((S.graph 0).edges * (S.graph 0).vertices + (S.graph 0).vertices)

/-- A common tangle order sufficient to find either kind of location. -/
def isolationThreshold : ℕ :=
  max (S.comparisonCliqueSize + 1) ((S.comparisonCliqueSize + S.rank) ^ (S.rank + 1) + S.rank)

theorem isolationThreshold_pos : 1 ≤ S.isolationThreshold :=
  (show 1 ≤ S.comparisonCliqueSize + 1 by omega).trans (le_max_left _ _)

open MarkerLabel in
/-- The native location dichotomy for a tight sequence with its ties
stabilized. The tie outcome loses a port relative to the old tie shadow. -/
theorem bad_pair_location (i : ℕ) (later : 0 < i)
    (nonnull : ∀ e, (S.graph 0).ends e ≠ [])
    (stable : ∀ j, (trace ∅ S.ties S.graph).tieMarkers j = S.shadow.ties)
    (separate : ∀ a ∈ S.ties, ∀ b ∈ S.ties, b ≠ a → ¬ Coincident (S.graph i) a (.inl b))
    (f : Fin (S.graph i).edges) {theta : ℕ} (T : Tangle (S.graph i) theta)
    (model : CliqueModel (markedSkeleton (S.graph i)) S.comparisonCliqueSize)
    (controlled : T.ControlsClique model) (large : S.isolationThreshold ≤ theta) :
    (TieRestrictionLocation T f S.isolationThreshold ∧ (markerCenters (S.graph i)).card = S.shadow.ties.card) ∨
      ∃ (e : Fin (S.graph 0).edges) (q : S.Label), (S.graph 0).label e = .original q ∧
        T.InternalRestrictionLocation f (.original q) S.comparisonCliqueSize
          ((S.graph 0).ends e).length S.isolationThreshold := by
  have size := Nat.lt_of_succ_le (le_max_left (S.comparisonCliqueSize + 1)
    ((S.comparisonCliqueSize + S.rank) ^ (S.rank + 1) + S.rank))
  have order := le_max_right (S.comparisonCliqueSize + 1)
    ((S.comparisonCliqueSize + S.rank) ^ (S.rank + 1) + S.rank)
  have enough : 3 * ((S.graph 0).edges * (S.graph 0).vertices + (S.graph 0).vertices) ≤
      2 * S.comparisonCliqueSize := by unfold comparisonCliqueSize; omega
  have markers := stable_ties_of_eq_trace_tieMarkers S.graph (S.proper 0) (S.proper i)
    ((stable 0).trans (stable i).symm)
  obtain tie | ⟨e, q, label, _, internal⟩ := bad_pair_location_of_controlledClique T f model controlled le_rfl
    size large (S.proper 0) (S.proper i) markers (markerPortsDisjoint_of_no_coincidence (S.proper i) separate)
    nonnull enough order (S.bad 0 i later)
  · exact Or.inl ⟨tie, (markerCenters_card_eq_tieMarkers S.graph S.ties i (S.proper i) separate).trans
      (congrArg Finset.card (stable i))⟩
  · exact Or.inr ⟨e, q, label, internal⟩

end AllMarkedBadSequence
end ImmersionAssembly.RobertsonSeymour
