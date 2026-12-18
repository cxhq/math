import RSRootedCliqueRouting

namespace ImmersionAssembly.RobertsonSeymour

/-- Select any subfamily of the branches of a clique model. -/
def CliqueModel.restrict {V : Type*} {K : SimpleGraph V} {n m : ℕ}
    (model : CliqueModel K m) (keep : Fin n ↪ Fin m) : CliqueModel K n where
  branch i := model.branch (keep i)
  nonempty i := model.nonempty (keep i)
  connected i := model.connected (keep i)
  disjoint := fun _ _ different => model.disjoint (keep.injective.ne different)
  adjacent i j different := model.adjacent (keep i) (keep j) (keep.injective.ne different)

/-- Control of a clique model descends to any subfamily of its branches. -/
theorem Tangle.ControlsClique.restrict {Q : Type*} {rank theta n m : ℕ}
    {G : MarkedHypergraph Q rank} {T : Tangle G theta} {model : CliqueModel (markedSkeleton G) m}
    (control : T.ControlsClique model) (keep : Fin n ↪ Fin m) :
    T.ControlsClique (model.restrict keep) := by
  have size : n ≤ m := by simpa using Fintype.card_le_of_injective keep keep.injective
  intro s small order i
  exact control s small (order.trans_le size) (keep i)

namespace Tangle

variable {Q : Type*} [Preorder Q] {rank theta : ℕ} {G : MarkedHypergraph Q rank}
  (T : Tangle G theta)

/-- The internal restriction of Graph Minors XXIII (4.2) for marked edges.
A bounded free set blocks every edge of the given arity and label order. -/
def InternallyRestricted (label : Q) (arity width : ℕ) : Prop :=
  ∃ W : Finset (Fin G.vertices), W.card ≤ width ∧ T.FreeSet W ∧
    ∀ e : Fin G.edges, (G.ends e).length = arity → label ≤ G.label e →
      ¬ Disjoint (G.ends e).toFinset W ∨ ¬ T.FreeSet (W ∪ (G.ends e).toFinset)

theorem exists_edge_of_not_internallyRestricted {label : Q} {arity width : ℕ}
    (unrestricted : ¬ T.InternallyRestricted label arity width)
    {W : Finset (Fin G.vertices)} (small : W.card ≤ width) (free : T.FreeSet W) :
    ∃ e : Fin G.edges, label ≤ G.label e ∧ (G.ends e).length = arity ∧
      Disjoint (G.ends e).toFinset W ∧ T.FreeSet (W ∪ (G.ends e).toFinset) := by
  classical
  by_contra absent
  apply unrestricted
  refine ⟨W, small, free, fun e count order => ?_⟩
  by_cases separate : Disjoint (G.ends e).toFinset W
  · exact Or.inr fun extended => absent ⟨e, order, count, separate, extended⟩
  · exact Or.inl separate

end Tangle

namespace MarkerLabel

open Finset

variable {Q A B : Type*} [Preorder Q] {rank : ℕ}
  {X Y : MarkedHypergraph (MarkerLabel Q A B) rank} {A₀ : Finset A}

omit [Preorder Q] in
private theorem noStars (proper : Proper (∅ : Finset B) A₀ X) (e : Fin X.edges) (b : B) :
    X.label e ≠ auxiliary (.inr b) := by
  intro existsStar
  simpa using proper.bounded e (.inr b) existsStar

omit [Preorder Q] in
/-- Without a star pool every auxiliary edge is a tie. -/
theorem exists_tie_label (proper : Proper (∅ : Finset B) A₀ X)
    {e : Fin X.edges} (isMarker : e ∈ markerEdges X) :
    ∃ a : A, X.label e = auxiliary (.inl a) := by
  obtain ⟨a | b, label⟩ := mem_markerEdges.mp isMarker
  · exact ⟨a, label⟩
  · exact (noStars proper e b label).elim

omit [Preorder Q] in
private theorem tie_ports_compatible (properX : Proper (∅ : Finset B) A₀ X)
    (properY : Proper (∅ : Finset B) A₀ Y)
    (separate : ∀ a ∈ markerEdges Y, ∀ b ∈ markerEdges Y, a ≠ b →
      Disjoint (Y.ends a).toFinset (Y.ends b).toFinset) :
    FirstPortsCompatible X Y := by
  apply firstPortsCompatible_of_marker_conditions properX
  · intro a b s t hS hT same
    by_contra different
    have disjoint := separate a (mem_markerEdges.mpr ⟨.inl s, hS⟩)
      b (mem_markerEdges.mpr ⟨.inl t, hT⟩) different
    have one := properY.tieArity a s hS
    cases ends : Y.ends a with
    | nil => simp [ends] at one
    | cons v rest =>
      have firstA : (Y.ends a).head? = some v := by simp [ends]
      have firstB := same.symm.trans firstA
      exact Finset.disjoint_left.mp disjoint (List.mem_toFinset.mpr (List.mem_of_head? firstA))
        (List.mem_toFinset.mpr (List.mem_of_head? firstB))
  · intro _ b _ t _ h
    exact (noStars properY b t h).elim
  · intro e _ _ _ s _ _ h
    exact (noStars properX e s h).elim

/-- The all-marked, no-star case of Graph Minors XXIII (4.2), in the
form used for a nonsimulating pair. A large controlled clique and stable
free ties leave only an ordinary internal restriction as an obstruction. -/
theorem collapse_or_internalRestriction_of_ties {theta n N : ℕ}
    (T : Tangle Y theta) (model : CliqueModel (markedSkeleton Y) N)
    (controls : T.ControlsClique model) (cliqueSize : n ≤ N) (order : n < theta)
    (properX : Proper (∅ : Finset B) A₀ X) (properY : Proper (∅ : Finset B) A₀ Y)
    (stable : ∀ a : A, (∃ e : Fin X.edges, X.label e = auxiliary (.inl a)) ↔
      ∃ f : Fin Y.edges, Y.label f = auxiliary (.inl a))
    (separate : ∀ a ∈ markerEdges Y, ∀ b ∈ markerEdges Y, a ≠ b →
      Disjoint (Y.ends a).toFinset (Y.ends b).toFinset)
    (freeCenters : T.FreeSet (markerCenters Y)) (nonnull : ∀ e, X.ends e ≠ [])
    (enough : 3 * (X.edges * X.vertices + X.vertices) ≤ 2 * n) :
    Nonempty (MarkedHypergraph.Collapse X Y) ∨
      ∃ (e : Fin X.edges) (q : Q), X.label e = .original q ∧
        T.InternallyRestricted (.original q) (X.ends e).length n := by
  classical
  by_cases found : ∃ (e : Fin X.edges) (q : Q), X.label e = .original q ∧
      T.InternallyRestricted (.original q) (X.ends e).length n
  · exact Or.inr found
  apply Or.inl
  have present (e : Fin X.edges) (isMarker : e ∈ markerEdges X) :
      ∃ f : Fin Y.edges, Y.label f = X.label e := by
    obtain ⟨a, label⟩ := exists_tie_label properX isMarker
    obtain ⟨f, same⟩ := (stable a).mp ⟨e, label⟩
    exact ⟨f, same.trans label.symm⟩
  have presentBack (f : Fin Y.edges) (isMarker : f ∈ markerEdges Y) :
      ∃ e : Fin X.edges, X.label e = Y.label f := by
    obtain ⟨a, label⟩ := exists_tie_label properY isMarker
    obtain ⟨e, same⟩ := (stable a).mpr ⟨f, label⟩
    exact ⟨e, same.trans label.symm⟩
  have noStarRestriction (e : Fin X.edges) (isStar : e ∈ starEdges X) : False := by
    obtain ⟨b, label⟩ := mem_starEdges.mp isStar
    exact noStars properX e b label
  let keep := Fin.castLEEmb cliqueSize
  have linkage := freePartitionLinkage_of_cliqueRouting (cliquePartitionRouting _) T order.le
    (model.restrict keep) (controls.restrict keep)
  apply collapse_of_unrestricted_proper_markers T properX properY present presentBack
    (tie_ports_compatible properX properY separate) ((T.free_iff _).mp freeCenters).2
    (fun e isStar => (noStarRestriction e isStar).elim) nonnull enough order linkage
  intro e noMarker W small free
  cases label : X.label e with
  | fresh tag =>
    exact (noMarker (mem_markerEdges.mpr ⟨tag.value, label⟩)).elim
  | original q =>
    have unrestricted : ¬ T.InternallyRestricted (.original q) (X.ends e).length n :=
      fun restricted => found ⟨e, q, label, restricted⟩
    have freeSet := (T.free_iff W).mpr ⟨small.trans order.le, free⟩
    obtain ⟨f, order', arity, disj, anchors⟩ :=
      T.exists_edge_of_not_internallyRestricted unrestricted small freeSet
    exact ⟨f, order', arity.symm, disj, ((T.free_iff _).mp anchors).2⟩

end MarkerLabel
end ImmersionAssembly.RobertsonSeymour
