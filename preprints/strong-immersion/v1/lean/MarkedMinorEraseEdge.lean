import MarkedHypergraph
import MarkedMinorShadowSteps
import EqualityLabels
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.OrderIsoNat

namespace ImmersionAssembly.MarkedHypergraph

variable {Q : Type*} {rank : ℕ}

private abbrev RetainedEdge (G : MarkedHypergraph Q rank) (removed : Fin G.edges) :=
  {edge : Fin G.edges // edge ≠ removed}

/-- Delete one hyperedge, leaving the vertex set and the other hyperedges intact. -/
noncomputable def eraseEdge (G : MarkedHypergraph Q rank) (removed : Fin G.edges) :
    MarkedHypergraph Q rank where
  vertices := G.vertices
  edges := Nat.card (RetainedEdge G removed)
  label e := G.label ((Finite.equivFin (RetainedEdge G removed)).symm e).val
  ends e := G.ends ((Finite.equivFin (RetainedEdge G removed)).symm e).val
  distinct _ := G.distinct _
  bounded _ := G.bounded _

/-- The correspondence between an edge of the deleted hypergraph and its old identity. -/
noncomputable def erasedEdgeEquiv (G : MarkedHypergraph Q rank) (removed : Fin G.edges) :
    Fin (G.eraseEdge removed).edges ≃ RetainedEdge G removed :=
  (Finite.equivFin (RetainedEdge G removed)).symm

theorem eraseEdge_label (G : MarkedHypergraph Q rank) (removed : Fin G.edges)
    (e : Fin (G.eraseEdge removed).edges) :
    (G.eraseEdge removed).label e = G.label (G.erasedEdgeEquiv removed e).val := rfl

theorem eraseEdge_ends (G : MarkedHypergraph Q rank) (removed : Fin G.edges)
    (e : Fin (G.eraseEdge removed).edges) :
    (G.eraseEdge removed).ends e = G.ends (G.erasedEdgeEquiv removed e).val := rfl

namespace Collapse

variable [Preorder Q] {G H : MarkedHypergraph Q rank}
variable {removedG : Fin G.edges} {removedH : Fin H.edges}

/-- Reinsert the two removed edges if their labels and port comparisons are compatible. -/
noncomputable def restoreEdge (c : Collapse (G.eraseEdge removedG) (H.eraseEdge removedH))
    (label : G.label removedG ≤ H.label removedH)
    (ports : List.Forall₂ (fun u v => v ∈ c.cluster u) (G.ends removedG) (H.ends removedH)) :
    Collapse G H := by
  classical
  let g := G.erasedEdgeEquiv removedG
  let h := H.erasedEdgeEquiv removedH
  let retained : RetainedEdge G removedG ↪ RetainedEdge H removedH :=
    g.symm.toEmbedding.trans (c.edge.trans h.toEmbedding)
  let mapEdge (e : Fin G.edges) : Fin H.edges :=
    if he : e = removedG then removedH else (retained ⟨e, he⟩).val
  have mapRemoved : mapEdge removedG = removedH := dif_pos rfl
  have mapRetained (e : Fin G.edges) (he : e ≠ removedG) :
      mapEdge e = (retained ⟨e, he⟩).val := dif_neg he
  refine {
    edge := ⟨mapEdge, ?_⟩
    cluster := c.cluster
    nonempty := c.nonempty
    disjoint := c.disjoint
    connected := fun v x y => Relation.ReflTransGen.mono
      (r := fun a b : c.cluster v => (H.eraseEdge removedH).Adjacent a.val b.val)
      (by rintro a b ⟨e, ha, hb⟩; exact ⟨(h e).val, ha, hb⟩) x y (c.connected v x y)
    labels := ?_
    positions := ?_ }
  · intro a b same
    by_cases ha : a = removedG
    · subst a
      by_cases hb : b = removedG
      · exact hb.symm
      rw [mapRemoved, mapRetained b hb] at same
      exact ((retained ⟨b, hb⟩).property same.symm).elim
    · by_cases hb : b = removedG
      · subst b
        rw [mapRetained a ha, mapRemoved] at same
        exact ((retained ⟨a, ha⟩).property same).elim
      rw [mapRetained a ha, mapRetained b hb] at same
      exact congrArg Subtype.val (retained.injective (Subtype.ext same))
  · intro e
    change G.label e ≤ H.label (mapEdge e)
    by_cases he : e = removedG
    · subst e
      rwa [mapRemoved]
    rw [mapRetained e he]
    have compares := c.labels (g.symm ⟨e, he⟩)
    change G.label (g (g.symm ⟨e, he⟩)).val ≤ H.label (retained ⟨e, he⟩).val at compares
    simpa only [Equiv.apply_symm_apply] using compares
  · intro e
    change List.Forall₂ (fun u v => v ∈ c.cluster u) (G.ends e) (H.ends (mapEdge e))
    by_cases he : e = removedG
    · subst e
      rwa [mapRemoved]
    rw [mapRetained e he]
    have compares := c.positions (g.symm ⟨e, he⟩)
    change List.Forall₂ (fun u v => v ∈ c.cluster u)
      (G.ends (g (g.symm ⟨e, he⟩)).val) (H.ends (retained ⟨e, he⟩).val) at compares
    simpa only [Equiv.apply_symm_apply] using compares

/-- Restore singleton edges incident to the matching first ports of a retained
hyperedge. This is the extension of a comparison used in Graph Minors XXIII,
(5.3)(2). -/
noncomputable def restoreSingletonAtFirstPort
    (c : Collapse (G.eraseEdge removedG) (H.eraseEdge removedH))
    (label : G.label removedG ≤ H.label removedH)
    (e : Fin (G.eraseEdge removedG).edges)
    {u : Fin G.vertices} {v : Fin H.vertices}
    (singletonG : G.ends removedG = [u]) (singletonH : H.ends removedH = [v])
    (firstG : ((G.eraseEdge removedG).ends e).head? = some u)
    (firstH : ((H.eraseEdge removedH).ends (c.edge e)).head? = some v) : Collapse G H := by
  apply c.restoreEdge label
  obtain ⟨suffixG, endsG⟩ := List.head?_eq_some_iff.mp firstG
  obtain ⟨suffixH, endsH⟩ := List.head?_eq_some_iff.mp firstH
  have positions := c.positions e
  rw [endsG, endsH] at positions
  rw [singletonG, singletonH]
  exact .cons ((List.forall₂_cons.mp positions).1) .nil

end Collapse
end ImmersionAssembly.MarkedHypergraph

namespace ImmersionAssembly.RobertsonSeymour

/-- Ordinary labels and the two families of isolated auxiliary markers in a shadow. -/
abbrev MarkerLabel (Q T S : Type*) :=
  CompletionLabel Q (EqualityTag (T ⊕ S))

namespace MarkerLabel

variable {Q T S : Type*} {rank : ℕ}

def auxiliary (m : T ⊕ S) : MarkerLabel Q T S :=
  .fresh ⟨m⟩

theorem eq_auxiliary_of_le [Preorder Q] {m : T ⊕ S} {x : MarkerLabel Q T S}
    (h : auxiliary m ≤ x) : x = auxiliary m := by
  apply CompletionLabel.eq_fresh_of_fresh_le _ h
  rintro ⟨t⟩ h
  exact congrArg EqualityTag.mk ((EqualityTag.le_iff _ _).mp h).symm

/-- Ties are unique singleton edges. Each star label can occur on several
two-ended edges, with a common first port. -/
structure Proper (S₀ : Finset S) (T₀ : Finset T)
    (G : MarkedHypergraph (MarkerLabel Q T S) rank) : Prop where
  bounded : ∀ e m, G.label e = auxiliary m → m ∈ T₀.disjSum S₀
  tieUnique : ∀ e e' t, G.label e = auxiliary (.inl t) → G.label e' = auxiliary (.inl t) → e = e'
  tieArity : ∀ e t, G.label e = auxiliary (.inl t) → (G.ends e).length = 1
  starArity : ∀ e s, G.label e = auxiliary (.inr s) → (G.ends e).length = 2
  starFirst : ∀ e e' s, G.label e = auxiliary (.inr s) → G.label e' = auxiliary (.inr s) →
    (G.ends e).head? = (G.ends e').head?

namespace Proper

variable {S₀ : Finset S} {T₀ : Finset T} {G : MarkedHypergraph (MarkerLabel Q T S) rank}

theorem eraseEdge (p : Proper S₀ T₀ G) (removed : Fin G.edges) :
    Proper S₀ T₀ (G.eraseEdge removed) := by
  let enum := G.erasedEdgeEquiv removed
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e m h
    exact p.bounded (enum e).val m h
  · intro e e' t h h'
    exact enum.injective (Subtype.ext (p.tieUnique (enum e).val (enum e').val t h h'))
  · intro e t h
    exact p.tieArity (enum e).val t h
  · intro e s h
    exact p.starArity (enum e).val s h
  · intro e e' s h h'
    exact p.starFirst (enum e).val (enum e').val s h h'

theorem markerFirst_eq (p : Proper S₀ T₀ G) {e e' : Fin G.edges} {m : T ⊕ S}
    (main : G.label e = auxiliary m) (other : G.label e' = auxiliary m) :
    (G.ends e).head? = (G.ends e').head? := by
  cases m with
  | inl t => rw [p.tieUnique e e' t main other]
  | inr s => exact p.starFirst e e' s main other

end Proper

/-- The first port of a retained auxiliary marker coincides with the only
port of a tie marker. -/
def Coincident (G : MarkedHypergraph (MarkerLabel Q T S) rank) (tie : T) (other : T ⊕ S) : Prop :=
  ∃ (e e' : Fin G.edges) (v : Fin G.vertices),
    G.label e = auxiliary (.inl tie) ∧ G.label e' = auxiliary other ∧
      G.ends e = [v] ∧ (G.ends e').head? = some v

/-- Observe an all-marked sequence. The marked label ideals are indexed by
arity, from the rank bound through zero. -/
noncomputable def trace
    (S₀ : Finset S) (T₀ : Finset T)
    (f : ℕ → MarkedHypergraph (MarkerLabel Q T S) rank) : Shadow.Trace Q T S (rank + 1) := by
  classical
  exact
    { unmarkedLabels := fun _ => ∅
      markedLabels := fun a n =>
        {q | ∃ e, (f n).label e = .original q ∧ ((f n).ends e).length = rank - a.val}
      starMarkers := fun n => S₀.filter (fun x => ∃ e, (f n).label e = auxiliary (.inr x))
      tieMarkers := fun n => T₀.filter (fun x => ∃ e, (f n).label e = auxiliary (.inl x)) }

variable [Preorder Q]

/-- A bad all-marked sequence has a sharp shadow among sequences over the same
ordinary label order, auxiliary marker sets and rank bound. -/
theorem exists_sharp_sequence
    (hQ : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop))
    (S₀ : Finset S) (T₀ : Finset T) (f : ℕ → MarkedHypergraph (MarkerLabel Q T S) rank)
    (proper : ∀ n, Proper S₀ T₀ (f n))
    (bad : ∀ i j, i < j → ¬ Nonempty (MarkedHypergraph.Collapse (f i) (f j))) :
    ∃ g : ℕ → MarkedHypergraph (MarkerLabel Q T S) rank,
      (∀ n, Proper S₀ T₀ (g n)) ∧
      (∀ i j, i < j → ¬ Nonempty (MarkedHypergraph.Collapse (g i) (g j))) ∧
      ∀ h : ℕ → MarkedHypergraph (MarkerLabel Q T S) rank,
        (∀ n, Proper S₀ T₀ (h n)) →
        ((trace S₀ T₀ h).observe S₀ T₀ id).Less ((trace S₀ T₀ g).observe S₀ T₀ id) →
          ∃ i j, i < j ∧ Nonempty (MarkedHypergraph.Collapse (h i) (h j)) := by
  let actual (g : ℕ → MarkedHypergraph (MarkerLabel Q T S) rank) := (trace S₀ T₀ g).observe S₀ T₀ id
  let evil : Set (Shadow Q T S) :=
    {s | ∃ g, actual g = s ∧ (∀ n, Proper S₀ T₀ (g n)) ∧
      ∀ i j, i < j → ¬ Nonempty (MarkedHypergraph.Collapse (g i) (g j))}
  have witness : evil.Nonempty := ⟨actual f, f, rfl, proper, bad⟩
  obtain ⟨s, ⟨g, gs, goodG, badG⟩, minimal⟩ := Shadow.exists_minimal hQ witness
  refine ⟨g, goodG, badG, fun h goodH below => ?_⟩
  by_contra no
  have evilH : actual h ∈ evil :=
    ⟨h, rfl, goodH, fun i j earlier comparison => no ⟨i, j, earlier, comparison⟩⟩
  exact minimal (actual h) evilH (gs ▸ below)

/-- In a bad sequence of sharp shadow, every marker in the shadow occurs
in each sufficiently late hypergraph. This is the all-marked form of Graph
Minors XXIII, (5.3)(1). -/
theorem eventually_constant_markers
    (S₀ : Finset S) (T₀ : Finset T) (f : ℕ → MarkedHypergraph (MarkerLabel Q T S) rank)
    (proper : ∀ n, Proper S₀ T₀ (f n))
    (goodBelow : ∀ g : ℕ → MarkedHypergraph (MarkerLabel Q T S) rank,
      (∀ n, Proper S₀ T₀ (g n)) →
      ((trace S₀ T₀ g).observe S₀ T₀ id).Less ((trace S₀ T₀ f).observe S₀ T₀ id) →
        ∃ i j, i < j ∧ Nonempty (MarkedHypergraph.Collapse (g i) (g j)))
    (bad : ∀ i j, i < j → ¬ Nonempty (MarkedHypergraph.Collapse (f i) (f j))) :
    ∃ N, ∀ n ≥ N,
      (trace S₀ T₀ f).starMarkers n = ((trace S₀ T₀ f).observe S₀ T₀ id).stars ∧
      (trace S₀ T₀ f).tieMarkers n = ((trace S₀ T₀ f).observe S₀ T₀ id).ties := by
  classical
  apply (trace S₀ T₀ f).eventually_markers_of_no_smaller_subsequence S₀ T₀
  · intro idx increasing smaller
    obtain ⟨i, j, earlier, c⟩ := goodBelow (f ∘ idx) (fun n => proper (idx n)) smaller
    exact bad (idx i) (idx j) (increasing earlier) c
  · exact fun _ => Finset.filter_subset _ _
  · exact fun _ => Finset.filter_subset _ _

private theorem eventually_no_fixed_coincidence
    (S₀ : Finset S) (T₀ : Finset T) (f : ℕ → MarkedHypergraph (MarkerLabel Q T S) rank)
    (proper : ∀ n, Proper S₀ T₀ (f n))
    (goodBelow : ∀ g : ℕ → MarkedHypergraph (MarkerLabel Q T S) rank,
      (∀ n, Proper S₀ T₀ (g n)) →
      ((trace S₀ T₀ g).observe S₀ T₀ id).Less ((trace S₀ T₀ f).observe S₀ T₀ id) →
        ∃ i j, i < j ∧ Nonempty (MarkedHypergraph.Collapse (g i) (g j)))
    (bad : ∀ i j, i < j → ¬ Nonempty (MarkedHypergraph.Collapse (f i) (f j)))
    (tie : T) (bounded : tie ∈ T₀) (other : T ⊕ S) (diff : other ≠ .inl tie) :
    ∀ᶠ n in Filter.atTop, ¬ Coincident (f n) tie other := by
  classical
  by_contra collision
  have frequent : ∃ᶠ n in Filter.atTop, Coincident (f n) tie other := by
    simpa only [not_not] using Filter.not_eventually.mp collision
  obtain ⟨idx, increasing, occurs⟩ := Filter.extraction_of_frequently_atTop frequent
  choose del anchor vertex labelDel labelAnchor singleton first using occurs
  let g (n : ℕ) := (f (idx n)).eraseEdge (del n)
  let enum (n : ℕ) := (f (idx n)).erasedEdgeEquiv (del n)
  have noTie (n : ℕ) (e : Fin (g n).edges) : (g n).label e ≠ auxiliary (.inl tie) := by
    intro same
    exact (enum n e).property ((proper (idx n)).tieUnique _ _ _ same (labelDel n))
  have smaller : ((trace S₀ T₀ g).observe S₀ T₀ id).Less ((trace S₀ T₀ f).observe S₀ T₀ id) := by
    apply Shadow.Trace.less_of_observations_drop S₀ T₀ idx
    · intro n q h
      exact h
    · intro a n q h
      obtain ⟨e, he, len⟩ := h
      exact ⟨(enum n e).val, he, len⟩
    · intro n m h
      obtain ⟨hm, e, he⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hm, (enum n e).val, he⟩
    · intro n m h
      obtain ⟨hm, e, he⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hm, (enum n e).val, he⟩
    · right
      intro same
      have present : tie ∈ ((trace S₀ T₀ f).observe S₀ T₀ id).ties :=
        Finset.mem_filter.mpr ⟨bounded, idx 0, Finset.mem_filter.mpr ⟨bounded, del 0, labelDel 0⟩⟩
      have absent : tie ∉ ((trace S₀ T₀ g).observe S₀ T₀ id).ties := by
        intro h
        obtain ⟨_, n, hn⟩ := Finset.mem_filter.mp h
        obtain ⟨_, e, he⟩ := Finset.mem_filter.mp hn
        exact noTie n e he
      exact absent (same.symm ▸ present)
  obtain ⟨i, j, earlier, ⟨c⟩⟩ := goodBelow g (fun n => (proper (idx n)).eraseEdge (del n)) smaller
  have anchorNe (n : ℕ) : anchor n ≠ del n := by
    intro h
    have same := (labelAnchor n).symm.trans (h.symm ▸ labelDel n)
    exact diff (congrArg EqualityTag.value (CompletionLabel.fresh.inj same))
  let e := (enum i).symm ⟨anchor i, anchorNe i⟩
  have anchorI : (enum i e).val = anchor i :=
    congrArg Subtype.val ((enum i).apply_symm_apply _)
  have anchorJ : ((f (idx j)).ends (enum j (c.edge e)).val).head? =
      ((f (idx j)).ends (anchor j)).head? := by
    have compare := c.labels e
    change (f (idx i)).label (enum i e).val ≤ (f (idx j)).label (enum j (c.edge e)).val at compare
    rw [anchorI, labelAnchor i] at compare
    exact (proper (idx j)).markerFirst_eq (eq_auxiliary_of_le compare) (labelAnchor j)
  have matchingTies : (f (idx i)).label (del i) ≤ (f (idx j)).label (del j) := by
    rw [labelDel i, labelDel j]
  apply bad (idx i) (idx j) (increasing earlier)
  refine ⟨c.restoreSingletonAtFirstPort matchingTies e (singleton i) (singleton j) ?_ ?_⟩
  · change ((f (idx i)).ends (enum i e).val).head? = some (vertex i)
    exact anchorI.symm ▸ first i
  · change ((f (idx j)).ends (enum j (c.edge e)).val).head? = some (vertex j)
    exact anchorJ.trans (first j)

/-- In a bad sequence of sharp shadow, eventually no tie shares a vertex
with the first port of a different auxiliary edge. This is the all-marked
collapse case of the collision argument in Graph Minors XXIII, (5.3)(2). -/
theorem eventually_no_coincident_markers
    (S₀ : Finset S) (T₀ : Finset T) (f : ℕ → MarkedHypergraph (MarkerLabel Q T S) rank)
    (proper : ∀ n, Proper S₀ T₀ (f n))
    (goodBelow : ∀ g : ℕ → MarkedHypergraph (MarkerLabel Q T S) rank,
      (∀ n, Proper S₀ T₀ (g n)) →
      ((trace S₀ T₀ g).observe S₀ T₀ id).Less ((trace S₀ T₀ f).observe S₀ T₀ id) →
        ∃ i j, i < j ∧ Nonempty (MarkedHypergraph.Collapse (g i) (g j)))
    (bad : ∀ i j, i < j → ¬ Nonempty (MarkedHypergraph.Collapse (f i) (f j))) :
    ∃ N, ∀ n ≥ N, ∀ tie ∈ T₀, ∀ other ∈ T₀.disjSum S₀,
      other ≠ Sum.inl tie → ¬ Coincident (f n) tie other := by
  apply Filter.eventually_atTop.mp
  apply (Filter.eventually_all_finset T₀).mpr
  intro tie ht
  apply (Filter.eventually_all_finset (T₀.disjSum S₀)).mpr
  intro other _
  by_cases diff : other = Sum.inl tie
  · exact Filter.Eventually.of_forall fun _ h => (h diff).elim
  · exact (eventually_no_fixed_coincidence S₀ T₀ f proper goodBelow bad tie ht other diff).mono
      fun _ h _ => h

end MarkerLabel

/-- Finitely many labelled star centers have a constant equality pattern
on some infinite subsequence. This is the subsequence step in Graph Minors
XXIII, (9.1)(2). The vertex types may differ between sequence entries. -/
theorem exists_stable_equalities {ι : Type*} [Finite ι] {V : ℕ → Type*}
    (center : (n : ℕ) → ι → V n) :
    ∃ idx : ℕ ↪o ℕ, ∀ n a b, center (idx n) a = center (idx n) b ↔
      center (idx 0) a = center (idx 0) b := by
  classical
  let pattern (n : ℕ) (a b : ι) : Bool := decide (center n a = center n b)
  obtain ⟨value, infinite⟩ := Finite.exists_infinite_fiber pattern
  letI : Infinite (pattern ⁻¹' {value}) := infinite
  let idx := Nat.orderEmbeddingOfSet (pattern ⁻¹' {value})
  have common (n : ℕ) : pattern (idx n) = value :=
    (Nat.Subtype.ofNat (pattern ⁻¹' {value}) n).property
  refine ⟨idx, fun n a b => ?_⟩
  have equals := congrFun (congrFun ((common n).trans (common 0).symm) a) b
  simpa only [pattern, decide_eq_decide] using equals

end ImmersionAssembly.RobertsonSeymour
