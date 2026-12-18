import RSUnrestricted
import RSTieMarkerHeart

namespace ImmersionAssembly.RobertsonSeymour

open Finset

namespace Tangle.Location

variable {Q : Type*} {rank theta h : ℕ} {G : MarkedHypergraph Q rank} {T : Tangle G theta}
  {J : Finset (Fin G.edges)} {W : Finset (Fin G.vertices)} {L : T.Location J W h}
  {f : Fin G.edges} {k k' : ℕ}

/-- Isolation for tangles of order at least `k` also applies at any higher
order threshold. -/
theorem Isolates.mono (isolates : Location.Isolates T L f k) (order : k ≤ k') :
    Location.Isolates T L f k' := by
  refine ⟨isolates.1.trans_le order, fun s hs => (isolates.2.1 s hs).trans_le order, ?_⟩
  intro s hs theta' T' enough opposite d distinction
  exact isolates.2.2 s hs T' (order.trans enough) opposite d distinction

end Tangle.Location

namespace Tangle

variable {Q : Type*} [Preorder Q] {rank theta : ℕ} {G : MarkedHypergraph Q rank}
  (T : Tangle G theta)

/-- The native internal-restriction location and its heart interface at
the required order threshold. -/
def InternalRestrictionLocation (f : Fin G.edges) (label : Q) (w h isolation : ℕ) : Prop :=
  ∃ J : Finset (Fin G.edges), (∀ e, e ∈ J ↔ (G.ends e).length = h ∧ label ≤ G.label e) ∧
    ∃ W : Finset (Fin G.vertices), W.card ≤ (w + h) ^ (h + 1) ∧
    ∃ L : T.Location J W h,
      L.HasBoundaryPaths ∧ (∀ s ∈ L.members, EdgeTieBreaker.Linked T f s) ∧
      Location.Isolates T L f isolation ∧
      (∀ e ∈ J, e ∉ L.coreEdges) ∧
      (∀ s : L.members, ∀ group : SimpleGraph ↑s.val.boundary,
        (∀ a : s.val.boundary, a.val ∈ W → ∀ b, ¬ group.Adj a b) →
        ∃ K : SimpleGraph (Fin G.vertices), K ≤ s.val.leftSkeletonAvoiding ∅ ∧
          (∀ u ∈ W, ∀ v, ¬ K.Adj u v) ∧
          ∀ a b : s.val.boundary, K.Reachable a.val b.val ↔ group.Reachable a b) ∧
      ∃ s : Separation G, ∀ e ∉ J, e ∉ L.coreEdges →
        (∀ v ∈ G.ends e, v ∈ L.coreVertices) → s ∈ L.members ∧ e ∈ s.leftEdges ∧
          ∀ v ∈ G.ends e, v ∈ s.boundary

/-- The native internal-restriction construction with the host's uniform
isolation order. -/
theorem internalRestrictionLocation_of_restricted {f : Fin G.edges} {label : Q} {w h : ℕ}
    (positive : 0 < h) {isolation : ℕ} (large : (w + h) ^ (h + 1) + h ≤ isolation)
    (enoughOrder : isolation ≤ theta)
    (restriction : T.InternallyRestricted label h w) :
    T.InternalRestrictionLocation f label w h isolation := by
  obtain ⟨J, correspond, W, count, L, paths, linked, isolates, required, interfaces, exception⟩ :=
    T.internalRestriction_heart label positive (large.trans enoughOrder) f restriction
  exact ⟨J, correspond, W, count, L, paths, linked, Location.Isolates.mono isolates large,
    required, interfaces, exception⟩

end Tangle

namespace MarkerLabel

variable {Q A B : Type*} [Preorder Q] {rank theta : ℕ}
  {X Y : MarkedHypergraph (MarkerLabel Q A B) rank} {A₀ : Finset A}

omit [Preorder Q] in
/-- With an empty star pool the union of marker incidences is exactly the
set of marker centers. -/
theorem markerFootprint_eq_centers (proper : Proper (∅ : Finset B) A₀ Y) :
    Tangle.edgeFootprint (markerEdges Y) = markerCenters Y := by
  classical
  ext v
  constructor
  · intro inside
    obtain ⟨e, he, endMem⟩ := Finset.mem_biUnion.mp inside
    obtain ⟨a, label⟩ := exists_tie_label proper he
    obtain ⟨u, ends⟩ := List.length_eq_one_iff.mp (proper.tieArity e a label)
    have same : v = u := by simpa [ends] using endMem
    exact mem_markerCenters.mpr ⟨e, he, by simp [ends, same]⟩
  · intro inside
    obtain ⟨e, he, h⟩ := mem_markerCenters.mp inside
    exact Finset.mem_biUnion.mpr ⟨e, he, List.mem_toFinset.mpr (List.mem_of_head? h)⟩

omit [Preorder Q] in
/-- The stable absence of coincidences of distinct tie labels makes the
vertices of different marker edges disjoint. -/
theorem markerPortsDisjoint_of_no_coincidence (proper : Proper (∅ : Finset B) A₀ Y)
    (separate : ∀ a ∈ A₀, ∀ b ∈ A₀, b ≠ a → ¬ Coincident Y a (.inl b))
    (e : Fin Y.edges) (he : e ∈ markerEdges Y) (f : Fin Y.edges) (hf : f ∈ markerEdges Y)
    (different : e ≠ f) : Disjoint (Y.ends e).toFinset (Y.ends f).toFinset := by
  obtain ⟨a, ea⟩ := exists_tie_label proper he
  obtain ⟨b, fb⟩ := exists_tie_label proper hf
  have aIn : a ∈ A₀ := inl_mem_disjSum.mp (proper.bounded e (.inl a) ea)
  have bIn : b ∈ A₀ := inl_mem_disjSum.mp (proper.bounded f (.inl b) fb)
  have diff : b ≠ a := fun h => different (proper.tieUnique e f a ea (h ▸ fb))
  obtain ⟨u, eu⟩ := List.length_eq_one_iff.mp (proper.tieArity e a ea)
  obtain ⟨w, fw⟩ := List.length_eq_one_iff.mp (proper.tieArity f b fb)
  apply Finset.disjoint_left.mpr
  intro v ev fv
  have vu : v = u := by simpa [eu] using ev
  have vw : v = w := by simpa [fw] using fv
  exact separate a aIn b bIn diff ⟨e, f, u, ea, fb, eu, by simp [fw, vu.symm.trans vw]⟩

omit [Preorder Q] in
/-- Equal tie profiles in a proper sequence give the stable occurrence
condition for any pair of its graphs. -/
theorem stable_ties_of_eq_trace_tieMarkers
    (F : ℕ → MarkedHypergraph (MarkerLabel Q A B) rank) {i j : ℕ}
    (properI : Proper (∅ : Finset B) A₀ (F i)) (properJ : Proper (∅ : Finset B) A₀ (F j))
    (same : (trace (∅ : Finset B) A₀ F).tieMarkers i = (trace (∅ : Finset B) A₀ F).tieMarkers j)
    (a : A) : (∃ e : Fin (F i).edges, (F i).label e = auxiliary (.inl a)) ↔
      ∃ f : Fin (F j).edges, (F j).label f = auxiliary (.inl a) := by
  classical
  have mem (l : ℕ) : a ∈ (trace (∅ : Finset B) A₀ F).tieMarkers l ↔
      a ∈ A₀ ∧ ∃ e : Fin (F l).edges, (F l).label e = auxiliary (.inl a) := by
    simp [trace]
  constructor
  · rintro ⟨e, label⟩
    exact ((mem j).mp (same ▸ (mem i).mpr
      ⟨inl_mem_disjSum.mp (properI.bounded e (.inl a) label), ⟨e, label⟩⟩)).2
  · rintro ⟨f, label⟩
    exact ((mem i).mp (same.symm ▸ (mem j).mpr
      ⟨inl_mem_disjSum.mp (properJ.bounded f (.inl a) label), ⟨f, label⟩⟩)).2

/-- The tie-marker location needed when the host ties fail to be free. -/
def TieRestrictionLocation (T : Tangle Y theta) (f : Fin Y.edges) (isolation : ℕ) : Prop :=
  ∃ L : T.Location (markerEdges Y) ∅ (markerCenters Y).card, ∃ t : L.members,
    L.members = {t.val} ∧ Tangle.Location.Isolates T L f isolation ∧
      (∀ e ∈ markerEdges Y, e ∉ L.coreEdges) ∧
      (L.heartMarch (.inr t)).length < (markerCenters Y).card

/-- A noncollapsing all-marked pair with stable separated ties yields an
isolating tie-marker location or an isolating internal-restriction location. -/
theorem bad_pair_location_of_controlledClique {n N isolation : ℕ} (T : Tangle Y theta) (f : Fin Y.edges)
    (model : CliqueModel (markedSkeleton Y) N) (controls : T.ControlsClique model)
    (cliqueSize : n ≤ N) (order : n < isolation) (enoughOrder : isolation ≤ theta)
    (properX : Proper (∅ : Finset B) A₀ X) (properY : Proper (∅ : Finset B) A₀ Y)
    (stable : ∀ a : A, (∃ e : Fin X.edges, X.label e = auxiliary (.inl a)) ↔
      ∃ f : Fin Y.edges, Y.label f = auxiliary (.inl a))
    (separate : ∀ a ∈ markerEdges Y, ∀ b ∈ markerEdges Y, a ≠ b →
      Disjoint (Y.ends a).toFinset (Y.ends b).toFinset)
    (nonnull : ∀ e, X.ends e ≠ []) (enough : 3 * (X.edges * X.vertices + X.vertices) ≤ 2 * n)
    (tangleOrder : (n + rank) ^ (rank + 1) + rank ≤ isolation)
    (bad : ¬ Nonempty (MarkedHypergraph.Collapse X Y)) :
    TieRestrictionLocation T f isolation ∨
      ∃ (e : Fin X.edges) (q : Q), X.label e = .original q ∧
        T.InternallyRestricted (.original q) (X.ends e).length n ∧
        T.InternalRestrictionLocation f (.original q) n (X.ends e).length isolation := by
  classical
  by_cases free : T.FreeSet (markerCenters Y)
  · obtain ⟨e, q, label, restrict⟩ :=
      (collapse_or_internalRestriction_of_ties T model controls cliqueSize (order.trans_le enoughOrder) properX properY
        stable separate free nonnull enough).resolve_left bad
    have hPositive : 0 < (X.ends e).length :=
      Nat.pos_of_ne_zero (fun eq => nonnull e (List.length_eq_zero_iff.mp eq))
    have hLe := X.bounded e
    have powers : (n + (X.ends e).length) ^ ((X.ends e).length + 1) ≤
        (n + rank) ^ (rank + 1) :=
      (Nat.pow_le_pow_left (Nat.add_le_add_left hLe n) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hLe 1))
    have bound := (Nat.add_le_add powers hLe).trans tangleOrder
    exact Or.inr ⟨e, q, label, restrict,
      T.internalRestrictionLocation_of_restricted hPositive bound enoughOrder restrict⟩
  · have presentBack (e : Fin Y.edges) (isMarker : e ∈ markerEdges Y) :
        ∃ f : Fin X.edges, X.label f = Y.label e := by
      obtain ⟨a, label⟩ := exists_tie_label properY isMarker
      obtain ⟨f, same⟩ := (stable a).mpr ⟨e, label⟩
      exact ⟨f, same.trans label.symm⟩
    have centerBound := markerCenters_card_le_source_edges properY presentBack
    have edgeBound : X.edges ≤ X.edges * X.vertices := by
      by_cases empty : X.edges = 0
      · simp [empty]
      obtain ⟨v, _⟩ := List.exists_mem_of_ne_nil _ (nonnull ⟨0, Nat.pos_of_ne_zero empty⟩)
      have positive : 1 ≤ X.vertices := Nat.zero_lt_of_lt v.isLt
      simpa using Nat.mul_le_mul_left X.edges positive
    have centersSmall : (markerCenters Y).card < isolation := by omega
    have footprint := markerFootprint_eq_centers properY
    have small : (Tangle.edgeFootprint (markerEdges Y)).card < theta :=
      footprint.symm ▸ centersSmall.trans_le enoughOrder
    have dependent : ¬ T.FreeSet (Tangle.edgeFootprint (markerEdges Y)) := footprint.symm ▸ free
    have location := T.tieRestriction_heart (markerEdges Y) f small dependent
    rw [footprint] at location
    obtain ⟨L, t, single, isolates, removed, shorter⟩ := location
    exact Or.inl ⟨L, t, single, Tangle.Location.Isolates.mono isolates centersSmall.le, removed, shorter⟩

end MarkerLabel
end ImmersionAssembly.RobertsonSeymour
