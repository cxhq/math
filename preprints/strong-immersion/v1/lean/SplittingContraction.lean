import SplittingDangerous

/-!
# Contraction of a tight shore

Contracting a tight shore allows an admissible split in the smaller graph
to be lifted to the original graph. The centre keeps its degree and the
hypothesis on single-edge cuts.
-/

namespace ImmersionAssembly.Multigraph
namespace Splitting

open scoped Classical

variable {V E : Type*} (G : Multigraph V E) [Fintype E] {s : V} {T : Set V}

theorem avoids_tight_shore (p : G.SplitPair s)
    (ht : s ∉ T) (tight : surplus G s T = 0)
    (safe : ∀ X : Set V, Dangerous G s X → p.left ∈ X → p.right ∈ X →
      (X ⊆ Tᶜ ∨ T ⊆ X) → False) : p.Admissible := by
  apply (admissible_iff_no_danger G p).mpr
  intro X hX hx hy
  have off : s ∉ X ∪ T := fun h => h.elim hX.1 ht
  have outside : ¬ Dangerous G s (X ∪ T) := fun h =>
    safe _ h (Or.inl hx) (Or.inl hy) (Or.inr Set.subset_union_right)
  have excess : 2 ≤ surplus G s (X ∪ T) := by
    by_contra! h
    exact outside ⟨off, by omega⟩
  rcases requirement_uncross G s X T with h | h
  · have := surplus_inter_union G h
    have := hX.2
    omega
  · have := surplus_sdiff G h
    have := hX.2
    have zero : edgesBetween G (X ∩ T) (X ∪ T)ᶜ = 0 := by omega
    have absent {e : E} {x : V} (he : G.Joins e s x) (hi : x ∈ X) : x ∉ T := by
      intro hi'
      have mem : e ∈ G.between ∅ (X ∩ T) (X ∪ T)ᶜ := by
        rcases he with he | he <;> simp [he.1, he.2, hi, hi', hX.1, ht]
      have positive := Finset.card_pos.mpr ⟨e, mem⟩
      change 0 < (G.between ∅ (X ∩ T) (X ∪ T)ᶜ).card at positive
      exact (Nat.ne_of_gt positive) zero
    exact safe (X \ T) ⟨fun h => hX.1 h.1, by omega⟩ ⟨hx, absent p.first_joins hx⟩
      ⟨hy, absent p.second_joins hy⟩ (Or.inl fun _ h => h.2)

private theorem fiber_center (ht : s ∉ T) :
    plantVertex Tᶜ ⁻¹' ({plantVertex Tᶜ s} : Set (Option (Tᶜ : Set V))) = {s} := by
  ext x
  change (plantVertex Tᶜ x = plantVertex Tᶜ s) ↔ x = s
  have hs : s ∈ Tᶜ := ht
  by_cases hx : x ∈ Tᶜ
  · simp [plantVertex, hx, hs]
  · have ne : x ≠ s := fun h => hx (h.symm ▸ hs)
    simp [plantVertex, hx, hs, ne]

theorem contraction_smaller [Fintype V] {r z : V} (hr : r ∈ T) (hz : z ∈ T) (hne : z ≠ r) :
    Fintype.card (Option (Tᶜ : Set V)) < Fintype.card V := by
  let j := plantEmbedding (S := Tᶜ) (r := r) (fun h => h hr)
  apply Fintype.card_lt_of_injective_not_surjective j j.injective
  intro onto
  obtain ⟨x, hx⟩ := onto z
  cases x with
  | none => exact hne hx.symm
  | some x =>
    change x.val = z at hx
    exact x.property (hx.symm ▸ hz)

theorem contraction_degree (hl : G.Loopless) (ht : s ∉ T)
    [Fintype (G.TorsoEdge (plantVertex Tᶜ))] :
    (G.torso (plantVertex Tᶜ)).incidenceDegree (plantVertex Tᶜ s) = G.incidenceDegree s := by
  rw [← cut_singleton_eq_degree (fun e => e.property),
    ← cut_singleton_eq_degree hl, G.torso_cut_card, fiber_center ht]

omit [Fintype E] in
private theorem contraction_incident (ht : s ∉ T)
    (e : G.TorsoEdge (plantVertex Tᶜ))
    (h : (G.torso (plantVertex Tᶜ)).Incident e (plantVertex Tᶜ s)) : G.Incident e.val s := by
  have atCenter (v : V) (he : plantVertex Tᶜ v = plantVertex Tᶜ s) : v = s := by
    have hmem : v ∈ plantVertex Tᶜ ⁻¹' ({plantVertex Tᶜ s} : Set (Option (Tᶜ : Set V))) := he
    rwa [fiber_center ht] at hmem
  exact h.elim (fun h => Or.inl (atCenter _ h)) (fun h => Or.inr (atCenter _ h))

theorem contraction_noBridge (ht : s ∉ T) (hb : NoBridge G s)
    [Fintype (G.TorsoEdge (plantVertex Tᶜ))] :
    NoBridge (G.torso (plantVertex Tᶜ)) (plantVertex Tᶜ s) := by
  intro X e he hi
  change 2 ≤ ((G.torso (plantVertex Tᶜ)).cut ∅ X).card
  rw [G.torso_cut_card]
  exact hb _ _ ((G.torso_cut_equiv (plantVertex Tᶜ) X ⟨e, he⟩).property)
    (contraction_incident G ht e hi)

omit [Fintype E] in
private theorem contraction_other (ht : s ∉ T)
    {e : G.TorsoEdge (plantVertex Tᶜ)} {x : Option (Tᶜ : Set V)}
    (he : (G.torso (plantVertex Tᶜ)).Joins e (plantVertex Tᶜ s) x) :
    ∃ y, G.Joins e.val s y ∧ plantVertex Tᶜ y = x := by
  obtain ⟨y, hy⟩ := exists_join G (contraction_incident G ht e he.left)
  have hj : (G.torso (plantVertex Tᶜ)).Joins e (plantVertex Tᶜ s) (plantVertex Tᶜ y) :=
    hy.elim (fun h => Or.inl ⟨congrArg (plantVertex Tᶜ) h.1, congrArg (plantVertex Tᶜ) h.2⟩)
      (fun h => Or.inr ⟨congrArg (plantVertex Tᶜ) h.1, congrArg (plantVertex Tᶜ) h.2⟩)
  exact ⟨y, hy, joins_other_unique _ (fun e => e.property) hj he⟩

theorem contraction_lifts (ht : s ∉ T) (r : T)
    (tight : surplus G s T = 0) [Fintype (G.TorsoEdge (plantVertex Tᶜ))]
    (q : (G.torso (plantVertex Tᶜ)).SplitPair (plantVertex Tᶜ s)) (hq : q.Admissible) :
    ∃ p : G.SplitPair s, p.Admissible := by
  obtain ⟨x, hx, ex⟩ := contraction_other G ht q.first_joins
  obtain ⟨y, hy, ey⟩ := contraction_other G ht q.second_joins
  let p : G.SplitPair s := ⟨q.first.val, q.second.val, fun e => q.different (Subtype.ext e),
    x, y, hx, hy⟩
  refine ⟨p, avoids_tight_shore G p ht tight ?_⟩
  intro X hX hxX hyX stable
  let π := plantVertex Tᶜ
  have hr : r.val ∉ Tᶜ := fun h => h r.property
  let j := plantEmbedding hr
  let Y := j ⁻¹' X
  have pre : π ⁻¹' Y = X := by
    ext v
    change (j (plantVertex Tᶜ v) ∈ X) ↔ v ∈ X
    by_cases hv : v ∈ Tᶜ
    · rw [show j (plantVertex Tᶜ v) = v from plantEmbedding_apply_of_mem hr hv]
    · have hvr : v ∈ T := by simpa using hv
      have move : j (plantVertex Tᶜ v) = r.val :=
        plantEmbedding_apply_of_notMem hr hv
      rw [move]
      rcases stable with sub | sub
      · exact ⟨fun h => (sub h r.property).elim, fun h => (sub h hvr).elim⟩
      · exact ⟨fun _ => sub hvr, fun _ => sub r.property⟩
  have same (v : V) : π v ∈ Y ↔ v ∈ X := by
    change v ∈ π ⁻¹' Y ↔ _
    rw [pre]
  have horder : order (G.torso π) Y = order G X := by
    change ((G.torso π).cut ∅ Y).card = _
    rw [G.torso_cut_card, pre]
  have req : requirement G s X ≤ requirement (G.torso π) (π s) Y := by
    apply requirement_le
    intro a b ha hb haX hbX
    have off (v : V) (hv : v ≠ s) : π v ≠ π s := by
      intro he
      apply hv
      have hm : v ∈ π ⁻¹' ({π s} : Set _) := he
      rwa [fiber_center ht] at hm
    have aY := (same a).mpr haX
    have bY : π b ∉ Y := fun h => hbX ((same b).mp h)
    have link : (G.torso π).CutLinked (π a) (π b) (localOrder G a b) :=
      G.torso_cut_bound π (cutLinked_localOrder G a b)
    have hab : π a ≠ π b := fun eq => bY (eq ▸ aY)
    exact (le_localOrder _ hab link).trans
      (localOrder_le_requirement _ (off a ha) (off b hb) aY bY)
  have hsY : π s ∉ Y := fun h => hX.1 ((same s).mp h)
  have xY : q.left ∈ Y := ex ▸ (same x).mpr hxX
  have yY : q.right ∈ Y := ey ▸ (same y).mpr hyX
  have good := (admissible_iff_margin _ q).mp hq Y hsY xY yY
  change requirement (G.torso π) (π s) Y + 2 ≤ order (G.torso π) Y at good
  have := surplus_add_requirement G s X
  have := hX.2
  omega

end Splitting
end ImmersionAssembly.Multigraph
