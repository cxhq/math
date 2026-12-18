import RSRestrictedHeart
import MarkedMinorTies

namespace ImmersionAssembly.RobertsonSeymour

open Finset

namespace Tangle

variable {Q : Type*} {rank theta : ℕ} {G : MarkedHypergraph Q rank} (T : Tangle G theta)

/-- The union of the ends of the specified edges. -/
def edgeFootprint (J : Finset (Fin G.edges)) : Finset (Fin G.vertices) :=
  J.biUnion (fun e => (G.ends e).toFinset)

/-- When the edge footprint has size below the tangle order and is not free,
a smaller separation covers both the footprint and every specified edge. -/
theorem separation_of_nonfree_footprint (J : Finset (Fin G.edges))
    (small : (edgeFootprint J).card < theta) (dependent : ¬T.FreeSet (edgeFootprint J)) :
    ∃ s ∈ T.family, s.order < (edgeFootprint J).card ∧ J ⊆ s.leftEdges := by
  classical
  let W := edgeFootprint J
  have existsSmall : ∃ t ∈ T.family, W ⊆ t.leftVertices ∧ t.order < W.card := by
    by_contra absent
    push Not at absent
    exact dependent ((T.free_iff W).mpr ⟨small.le, absent⟩)
  obtain ⟨t, ht, includes, smallₜ⟩ := existsSmall
  let attach : Separation G := {
    leftVertices := W
    rightVertices := univ
    leftEdges := J
    covers := by simp
    leftClosed := fun e he _ hv => mem_biUnion.mpr ⟨e, he, List.mem_toFinset.mpr hv⟩
    rightClosed := fun _ _ _ _ => mem_univ _ }
  have low : attach.order < theta := by simpa [attach, Separation.order] using small
  have orient : attach ∈ T.family := (T.orients attach low).resolve_right (fun opp => T.proper _ opp rfl)
  have same : (t.join attach).order = t.order := by
    change ((t.leftVertices ∪ W) ∩ (t.rightVertices ∩ univ)).card = t.order
    rw [union_eq_left.mpr includes, inter_univ]
    rfl
  exact ⟨t.join attach, T.join_mem ht orient (by rw [same]; exact T.bounded _ ht),
    same ▸ smallₜ, subset_union_right⟩

/-- The native tie-marker restriction location of Graph Minors XXIII, (5.5). -/
theorem tieRestriction_heart (J : Finset (Fin G.edges)) (f : Fin G.edges)
    (small : (edgeFootprint J).card < theta) (dependent : ¬T.FreeSet (edgeFootprint J)) :
    ∃ L : T.Location J ∅ (edgeFootprint J).card, ∃ t : L.members,
      L.members = {t.val} ∧ Location.Isolates T L f (edgeFootprint J).card ∧
      (∀ e ∈ J, e ∉ L.coreEdges) ∧ (L.heartMarch (.inr t)).length < (edgeFootprint J).card := by
  obtain ⟨s, hs, low, includes⟩ := T.separation_of_nonfree_footprint J small dependent
  exact T.singlePatchHeart J f hs low includes

end Tangle

namespace MarkerLabel

variable {Q A B : Type*} {rank : ℕ} [Preorder Q]

private theorem eq_auxiliary_of_ge {x : MarkerLabel Q A B} {m : A ⊕ B} (h : x ≤ auxiliary m) :
    x = auxiliary m := by
  cases x with
  | original _ => exact False.elim h
  | fresh tag =>
    change tag ≤ (⟨m⟩ : EqualityTag (A ⊕ B)) at h
    exact congrArg CompletionLabel.fresh (congrArg EqualityTag.mk ((EqualityTag.le_iff _ _).mp h))

/-- Add unary ties using distinct marker names already present in the
ambient marker pool of the sharp shadow. -/
abbrev attachNamedTies (G : MarkedHypergraph (MarkerLabel Q A B) rank) {k : ℕ}
    (ports : Fin k → Fin G.vertices) (marks : Fin k ↪ A) (bound : Fin k → 1 ≤ rank) :
    MarkedHypergraph (MarkerLabel Q A B) rank where
  vertices := G.vertices
  edges := G.edges + k
  label e := match finSumFinEquiv.symm e with
    | .inl old => G.label old
    | .inr i => auxiliary (.inl (marks i))
  ends := (G.tiePorts ports bound).ends
  distinct := (G.tiePorts ports bound).distinct
  bounded := (G.tiePorts ports bound).bounded

omit [Preorder Q] in
/-- An edge carrying a marker after tying is necessarily one of the new ties
when the underlying graph had no auxiliary labels. -/
theorem marker_of_attachNamedTies {G : MarkedHypergraph (MarkerLabel Q A B) rank} {k : ℕ}
    {ports : Fin k → Fin G.vertices} {marks : Fin k ↪ A} {bound : Fin k → 1 ≤ rank}
    (ordinary : ∀ e m, G.label e ≠ auxiliary m) {e : Fin (G.edges + k)} {m : A ⊕ B}
    (label : (attachNamedTies G ports marks bound).label e = auxiliary m) :
    ∃ i, finSumFinEquiv.symm e = .inr i ∧ m = .inl (marks i) := by
  cases he : finSumFinEquiv.symm e with
  | inl e' => exact (ordinary e' m (by simpa [attachNamedTies, he] using label)).elim
  | inr i =>
    refine ⟨i, rfl, ?_⟩
    have eq : auxiliary (Q := Q) (.inl (marks i)) = auxiliary m := by simpa [attachNamedTies, he] using label
    exact (congrArg EqualityTag.value (CompletionLabel.fresh.inj eq)).symm

omit [Preorder Q] in
theorem attachNamedTies_proper {G : MarkedHypergraph (MarkerLabel Q A B) rank} {k : ℕ}
    (ports : Fin k → Fin G.vertices) (marks : Fin k ↪ A) (bound : Fin k → 1 ≤ rank)
    (ordinary : ∀ e m, G.label e ≠ auxiliary m) {A₀ : Finset A} {B₀ : Finset B}
    (included : ∀ i, marks i ∈ A₀) : Proper B₀ A₀ (attachNamedTies G ports marks bound) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e m label
    obtain ⟨i, _, rfl⟩ := marker_of_attachNamedTies ordinary label
    exact inl_mem_disjSum.mpr (included i)
  · intro e e' t label label'
    obtain ⟨i, he, eq⟩ := marker_of_attachNamedTies ordinary label
    obtain ⟨j, he', eq'⟩ := marker_of_attachNamedTies ordinary label'
    have ij : i = j := marks.injective (Sum.inl.inj (eq.symm.trans eq'))
    apply finSumFinEquiv.symm.injective
    exact he.trans (ij ▸ he'.symm)
  · intro e t label
    obtain ⟨i, he, _⟩ := marker_of_attachNamedTies ordinary label
    simp [attachNamedTies, MarkedHypergraph.tiePorts, he]
  · intro e s label
    obtain ⟨_, _, eq⟩ := marker_of_attachNamedTies ordinary label
    nomatch eq
  · intro e _ s label _
    obtain ⟨_, _, eq⟩ := marker_of_attachNamedTies ordinary label
    nomatch eq

/-- Comparisons of the named ties are also comparisons in the canonical
port-prescribing construction. -/
def collapse_namedTies {G H : MarkedHypergraph (MarkerLabel Q A B) rank} {k : ℕ}
    {u : Fin k → Fin G.vertices} {v : Fin k → Fin H.vertices} {marks : Fin k ↪ A}
    {bound : Fin k → 1 ≤ rank}
    (ordinaryG : ∀ e m, G.label e ≠ auxiliary m) (ordinaryH : ∀ e m, H.label e ≠ auxiliary m)
    (c : MarkedHypergraph.Collapse (attachNamedTies G u marks bound) (attachNamedTies H v marks bound)) :
    MarkedHypergraph.Collapse (G.tiePorts u bound) (H.tiePorts v bound) where
  edge := c.edge
  cluster := c.cluster
  nonempty := c.nonempty
  disjoint := c.disjoint
  connected := c.connected
  positions := c.positions
  labels e := by
    change (G.tiePorts u bound).label e ≤ (H.tiePorts v bound).label (c.edge e)
    have label := c.labels e
    cases source : finSumFinEquiv.symm e <;> cases target : finSumFinEquiv.symm (c.edge e)
    case inl.inl e' f =>
      simp only [attachNamedTies, source, target] at label
      simp only [MarkedHypergraph.tiePorts, source, target]
      exact label
    case inl.inr e' j =>
      simp only [attachNamedTies, source, target] at label
      exact (ordinaryG e' _ (eq_auxiliary_of_ge label)).elim
    case inr.inl i f =>
      simp only [attachNamedTies, source, target] at label
      exact (ordinaryH f _ (eq_auxiliary_of_le label)).elim
    case inr.inr i j =>
      simp only [attachNamedTies, source, target] at label
      have eq := eq_auxiliary_of_le label
      have same := marks.injective (Sum.inl.inj (congrArg EqualityTag.value (CompletionLabel.fresh.inj eq)))
      simp only [MarkedHypergraph.tiePorts, source, target, same, le_rfl]

private noncomputable abbrev tieSinglePatch (G : MarkedHypergraph (MarkerLabel Q A B) rank)
    (patch : Fin G.edges) {k : ℕ} (size : (G.ends patch).length = k) (marks : Fin k ↪ A) :
    MarkedHypergraph (MarkerLabel Q A B) rank :=
  attachNamedTies (G.eraseEdge patch) (fun i => (G.ends patch).get (i.cast size.symm)) marks
    (fun i => (Nat.zero_lt_of_lt (i.cast size.symm).isLt).trans_le (G.bounded patch))

/-- After comparison of two single-patch hearts with their patches replaced
by named ties, restore the actual edges and their ordered incidence lists. -/
theorem compare_singlePatchHearts_of_ties {G H : MarkedHypergraph (MarkerLabel Q A B) rank}
    {g : Fin G.edges} {h : Fin H.edges} {k : ℕ} {marks : Fin k ↪ A}
    (sg : (G.ends g).length = k) (sh : (H.ends h).length = k)
    (ordinaryG : ∀ e m, G.label e ≠ auxiliary m) (ordinaryH : ∀ e m, H.label e ≠ auxiliary m)
    (ordered : G.label g ≤ H.label h)
    (compares : Nonempty (MarkedHypergraph.Collapse (tieSinglePatch G g sg marks) (tieSinglePatch H h sh marks))) :
    ∃ c : MarkedHypergraph.Collapse G H, c.edge g = h := by
  classical
  obtain ⟨cmp⟩ := compares
  let c := collapse_namedTies (G := G.eraseEdge g) (H := H.eraseEdge h)
    (fun e => ordinaryG (G.erasedEdgeEquiv g e).val) (fun e => ordinaryH (H.erasedEdgeEquiv h e).val) cmp
  have aligned : List.Forall₂ (fun u v => v ∈ c.dropTies.cluster u) (G.ends g) (H.ends h) := by
    apply List.forall₂_of_length_eq_of_get (sg.trans sh.symm)
    intro i hi hj
    exact c.tied_ports_mem ⟨i, sg ▸ hi⟩
  exact ⟨c.dropTies.restoreEdge ordered aligned, by simp [MarkedHypergraph.Collapse.restoreEdge]⟩

omit [Preorder Q] in
private theorem original_of_tieSinglePatch {G : MarkedHypergraph (MarkerLabel Q A B) rank}
    {patch : Fin G.edges} {k : ℕ} {size : (G.ends patch).length = k} {marks : Fin k ↪ A}
    {j : Fin (tieSinglePatch G patch size marks).edges} {q : Q}
    (label : (tieSinglePatch G patch size marks).label j = .original q) :
    ∃ e : Fin G.edges, e ≠ patch ∧ G.label e = .original q ∧
      (G.ends e).length = ((tieSinglePatch G patch size marks).ends j).length := by
  cases hj : finSumFinEquiv.symm j with
  | inl e =>
    let old := G.erasedEdgeEquiv patch e
    refine ⟨old.val, old.property, ?_, ?_⟩
    · have eq : (G.eraseEdge patch).label e = .original q := by simpa only [tieSinglePatch, attachNamedTies, hj] using label
      exact eq
    · simp only [tieSinglePatch, attachNamedTies, MarkedHypergraph.tiePorts, hj]
      rfl
  | inr i =>
    simp [auxiliary, hj] at label

/-- The all-marked, no-star case of Graph Minors XXIII, (5.4). A smaller
single-patch heart can be compared using fewer ties from the old pool.
The strictly smaller shadow is witnessed by the tie row; the original
comparison restores the patch and matches it to the other patch. -/
theorem compare_tieRestrictedHearts_of_sharp
    (hQ : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop)) (B₀ : Finset B) (A₀ : Finset A)
    (F H : ℕ → MarkedHypergraph (MarkerLabel Q A B) rank)
    (origin : ℕ → ℕ) (patch : ∀ i, Fin (H i).edges)
    (ordinary : ∀ i e m, (H i).label e ≠ auxiliary m)
    (inherited : ∀ i (e : Fin (H i).edges), e ≠ patch i → ∃ f : Fin (F (origin i)).edges,
      (F (origin i)).label f = (H i).label e ∧ ((F (origin i)).ends f).length = ((H i).ends e).length)
    (small : ∀ i, ((H i).ends (patch i)).length < ((trace B₀ A₀ F).observe B₀ A₀ id).ties.card)
    (stable : ∀ t ∈ ((trace B₀ A₀ F).observe B₀ A₀ id).ties, ∀ i,
      ∃ e : Fin (F i).edges, (F i).label e = auxiliary (.inl t))
    (goodBelow : ∀ G' : ℕ → MarkedHypergraph (MarkerLabel Q A B) rank,
      (∀ i, Proper B₀ A₀ (G' i)) →
      ((trace B₀ A₀ G').observe B₀ A₀ id).Less ((trace B₀ A₀ F).observe B₀ A₀ id) →
      ∃ i j, i < j ∧ Nonempty (MarkedHypergraph.Collapse (G' i) (G' j))) :
    ∃ i j, i < j ∧ ∃ c : MarkedHypergraph.Collapse (H i) (H j), c.edge (patch i) = patch j := by
  classical
  let R := ((trace B₀ A₀ F).observe B₀ A₀ id).ties
  let sizeSequence (i : ℕ) : Fin R.card := ⟨((H i).ends (patch i)).length, small i⟩
  have finiteEq : WellQuasiOrdered ((· = ·) : Fin R.card → Fin R.card → Prop) := Finite.wellQuasiOrdered _
  obtain ⟨first, sameSize⟩ := finiteEq.exists_monotone_subseq sizeSequence
  let k := (sizeSequence (first 0)).val
  have low : k < R.card := (sizeSequence (first 0)).isLt
  have firstSize (i : ℕ) : ((H (first i)).ends (patch (first i))).length = k :=
    congrArg Fin.val (sameSize 0 i (Nat.zero_le i)).symm
  have named (i : ℕ) : ∃ q, (H i).label (patch i) = .original q := by
    cases eq : (H i).label (patch i) with
    | original q => exact ⟨q, rfl⟩
    | fresh q => exact (ordinary i (patch i) q.value eq).elim
  choose q qEq using named
  obtain ⟨second, monotoneLabels⟩ := hQ.exists_monotone_subseq (q ∘ first)
  let idx (i : ℕ) := first (second i)
  have sizes (i : ℕ) : ((H (idx i)).ends (patch (idx i))).length = k := firstSize (second i)
  have kCard : k ≤ Fintype.card ↥R := by simpa only [Fintype.card_coe] using low.le
  let onto (i : Fin k) : R := (Fintype.equivFin ↥R).symm (Fin.castLE kCard i)
  let marks : Fin k ↪ A := ⟨fun i => (onto i).val, fun _ _ eq =>
    (Fin.castLE_injective kCard) ((Fintype.equivFin ↥R).symm.injective (Subtype.ext eq))⟩
  have marksIn (i : Fin k) : marks i ∈ R := (onto i).property
  have inPool (i : Fin k) : marks i ∈ A₀ := (mem_filter.mp (marksIn i)).1
  let tied (i : ℕ) := tieSinglePatch (H (idx i)) (patch (idx i)) (sizes i) marks
  have clean (i : ℕ) (e : Fin ((H (idx i)).eraseEdge (patch (idx i))).edges) (m : A ⊕ B) :
      ((H (idx i)).eraseEdge (patch (idx i))).label e ≠ auxiliary m :=
    ordinary (idx i) (((H (idx i)).erasedEdgeEquiv (patch (idx i)) e).val) m
  have proper (i : ℕ) : Proper B₀ A₀ (tied i) := attachNamedTies_proper _ marks _ (clean i) inPool
  have normTie (i : ℕ) {e : Fin (tied i).edges} {m : A ⊕ B} (label : (tied i).label e = auxiliary m) :
      ∃ a : Fin k, m = .inl (marks a) := by
    obtain ⟨a, _, eq⟩ := marker_of_attachNamedTies (clean i) label
    exact ⟨a, eq⟩
  have fewer : ((trace B₀ A₀ tied).observe B₀ A₀ id).ties.card ≤ k := by
    have sub : ((trace B₀ A₀ tied).observe B₀ A₀ id).ties ⊆ univ.image marks := by
      intro t ht
      obtain ⟨_, i, hp⟩ := mem_filter.mp ht
      obtain ⟨_, e, label⟩ := mem_filter.mp hp
      obtain ⟨a, eq⟩ := normTie i label
      exact mem_image.mpr ⟨a, mem_univ _, (Sum.inl.inj eq).symm⟩
    exact (card_le_card sub).trans (by simpa using (card_image_le (s := (univ : Finset (Fin k))) (f := marks)))
  have smaller : ((trace B₀ A₀ tied).observe B₀ A₀ id).Less ((trace B₀ A₀ F).observe B₀ A₀ id) := by
    apply Shadow.Trace.less_of_observations_drop B₀ A₀ (origin ∘ idx)
    · intro _ _ he
      exact he
    · intro a i lab hlab
      obtain ⟨e, label, len⟩ := hlab
      obtain ⟨d, hne, hl, hlen⟩ := original_of_tieSinglePatch
        (G := H (idx i)) (patch := patch (idx i)) (size := sizes i) (marks := marks) label
      obtain ⟨f, lf, af⟩ := inherited (idx i) d hne
      exact ⟨f, lf.trans hl, af.trans (hlen.trans len)⟩
    · intro i marker has
      obtain ⟨_, e, label⟩ := mem_filter.mp has
      obtain ⟨_, eq⟩ := normTie i label
      nomatch eq
    · intro i marker has
      obtain ⟨pool, e, label⟩ := mem_filter.mp has
      obtain ⟨a, eq⟩ := normTie i label
      have belongs : marker ∈ R := (Sum.inl.inj eq).symm ▸ marksIn a
      obtain ⟨f, uses⟩ := stable marker belongs (origin (idx i))
      exact mem_filter.mpr ⟨pool, f, uses⟩
    · right
      intro eq
      rw [eq] at fewer
      exact (Nat.not_le_of_lt low) fewer
  obtain ⟨i, j, earlier, comparison⟩ := goodBelow tied proper smaller
  have label : (H (idx i)).label (patch (idx i)) ≤ (H (idx j)).label (patch (idx j)) := by
    rw [qEq, qEq]
    exact monotoneLabels i j earlier.le
  obtain ⟨c, mapsPatch⟩ := compare_singlePatchHearts_of_ties (sizes i) (sizes j)
    (ordinary (idx i)) (ordinary (idx j)) label comparison
  exact ⟨idx i, idx j, first.strictMono (second.strictMono earlier), c, mapsPatch⟩

end MarkerLabel
end ImmersionAssembly.RobertsonSeymour
