import RSInternalUpstreamHearts
import RSTieUpstreamHearts

namespace ImmersionAssembly.MarkedHypergraph

open RobertsonSeymour RobertsonSeymour.MarkerLabel
open AllMarkedBadSequence

universe u

/-- Graph Minors XXIII in the free, rootless, all-marked case, the form
needed for the transpose argument in the strong-immersion proof. -/
theorem collapseWQO : CollapseWQO.{u} := by
  classical
  by_contra failure
  obtain ⟨S, minimal, nonnull, hasEdges, stableData⟩ :=
    exists_minimal_with_stable_ties (nonempty_of_not_collapseWQO failure)
  let _ : Inhabited S.Omega := ⟨(activeGraph (S.proper 0)).label ⟨0, hasEdges 0⟩⟩
  have stable (i : ℕ) := (stableData i).1
  let Source := {e : Fin (S.graph 0).edges // ∃ q : S.Label, (S.graph 0).label e = .original q}
  let selected (e : Source) : S.Label := e.property.choose
  let arity (e : Source) := ((S.graph 0).ends e.val).length
  let families (e : Source) := S.internalHearts (selected e) (arity e)
  have positive (e : Source) : 0 < arity e := Nat.pos_of_ne_zero
    (fun empty => nonnull 0 e.val (List.length_eq_zero_iff.mp empty))
  have component (e : Source) : GraphMinor.GM18.WellBehaved (families e) :=
    S.internalHearts_wellBehaved minimal ⟨0, e.val, selected e, rfl, e.property.choose_spec, le_rfl⟩
      (positive e) ((S.graph 0).bounded e.val)
  let family := S.tieHearts ∪ ⋃ e, families e
  have wellBehaved : GraphMinor.GM18.WellBehaved family :=
    (S.tieHearts_wellBehaved minimal stable).union (wellBehaved_iUnion_finite families component)
  apply S.false_of_isolatingHearts hasEdges wellBehaved
  intro i later f theta T enoughClique model controlled
  obtain ⟨tie, size⟩ | ⟨e, q, label, internal⟩ :=
    S.bad_pair_location i later (nonnull 0) stable (stableData i).2 f T model controlled enoughClique
  · obtain ⟨L, patch, only, isolates, _, short⟩ := tie
    obtain ⟨Q, mem, isHeart⟩ := S.exists_tieHeart L patch only size.le (size ▸ short)
    exact ⟨_, _, _, L, isolates, Q, Or.inl mem, isHeart⟩
  · let e' : Source := ⟨e, q, label⟩
    have same : selected e' = q := CompletionLabel.original.inj (e'.property.choose_spec.symm.trans label)
    obtain ⟨J, X, L, isolates, Q, mem, isHeart⟩ := S.internalUpstreamHeart_of_location i T internal
    have belongs : Q ∈ families e' := by
      change Q ∈ S.internalHearts (selected e') (arity e')
      simpa only [same] using mem
    exact ⟨J, X, _, L, isolates, Q, Or.inr (Set.mem_iUnion.mpr ⟨e', belongs⟩), isHeart⟩

end ImmersionAssembly.MarkedHypergraph
