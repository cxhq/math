import RSShadows
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.WellFoundedSet

namespace ImmersionAssembly.RobertsonSeymour

/-- In a strict completion, assigned labels and new labels lie in
disjoint summands of the order. -/
inductive CompletionLabel (Q R : Type*)
  | original : Q → CompletionLabel Q R
  | fresh : R → CompletionLabel Q R

namespace CompletionLabel

variable {Q R : Type*} [Preorder Q] [Preorder R]

private def le : CompletionLabel Q R → CompletionLabel Q R → Prop
  | .original a, .original b => a ≤ b
  | .fresh a, .fresh b => a ≤ b
  | _, _ => False

instance : Preorder (CompletionLabel Q R) where
  le := le
  le_refl x := by cases x <;> exact le_rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> first | exact le_trans | tauto

theorem wellQuasiOrdered
    (hQ : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop))
    (hR : WellQuasiOrdered ((· ≤ ·) : R → R → Prop)) :
    WellQuasiOrdered ((· ≤ ·) : CompletionLabel Q R → CompletionLabel Q R → Prop) := by
  let r := ((· ≤ ·) : CompletionLabel Q R → CompletionLabel Q R → Prop)
  let originals := Set.range (original : Q → CompletionLabel Q R)
  let fresh := Set.range (fresh : R → CompletionLabel Q R)
  have ho : originals.PartiallyWellOrderedOn r := by
    intro xs
    choose n same using fun i => (xs i).property
    obtain ⟨i, j, earlier, ordered⟩ := hQ n
    refine ⟨i, j, earlier, ?_⟩
    change (xs i).val ≤ (xs j).val
    rw [← same i, ← same j]
    exact ordered
  have hf : fresh.PartiallyWellOrderedOn r := by
    intro xs
    choose n same using fun i => (xs i).property
    obtain ⟨i, j, earlier, ordered⟩ := hR n
    refine ⟨i, j, earlier, ?_⟩
    change (xs i).val ≤ (xs j).val
    rw [← same i, ← same j]
    exact ordered
  intro xs
  let restricted (i : ℕ) : ↥(originals ∪ fresh) := ⟨xs i, by
    cases xs i with
    | original q => exact Or.inl ⟨q, rfl⟩
    | fresh q => exact Or.inr ⟨q, rfl⟩⟩
  exact (ho.union hf) restricted

/-- The old label order embeds as a lower set in the separated order. -/
def originalEmbedding : Q ↪o CompletionLabel Q R where
  toFun := original
  inj' := fun _ _ h => CompletionLabel.original.inj h
  map_rel_iff' := Iff.rfl

theorem originalEmbedding_lower (q : Q) (x : CompletionLabel Q R)
    (below : x ≤ originalEmbedding q) : x ∈ Set.range (originalEmbedding : Q ↪o CompletionLabel Q R) := by
  cases x with
  | original p => exact ⟨p, rfl⟩
  | fresh r => exact False.elim below

theorem originalEmbedding_marker {q : Q}
    (isolated : ∀ x : Q, x ≤ q ∨ q ≤ x → x = q)
    (x : CompletionLabel Q R) (compares : x ≤ original q ∨ original q ≤ x) :
    x = original q := by
  cases x with
  | original p => exact congrArg original (isolated p compares)
  | fresh r => exact False.elim (compares.elim id id)

theorem eq_fresh_of_fresh_le {r : R} (isolated : ∀ s : R, r ≤ s → s = r)
    {x : CompletionLabel Q R} (compares : fresh r ≤ x) : x = fresh r := by
  cases x with
  | original _ => exact False.elim compares
  | fresh s => exact congrArg fresh (isolated s compares)

/-- Compare the separated labels in the original completion order. -/
def forget (includeOld : Q ↪o R) : CompletionLabel Q R →o R where
  toFun
    | original x => includeOld x
    | fresh x => x
  monotone' := by
    rintro (a | a) (b | b) h
    · exact includeOld.monotone h
    · exact False.elim h
    · exact False.elim h
    · exact h

private def separate (base : Option Q) (completed : R) : CompletionLabel Q R :=
  base.elim (.fresh completed) .original

private theorem forget_separate (includeOld : Q ↪o R)
    (base : Option Q) (completed : R)
    (agrees : ∀ q, base = some q → completed = includeOld q) :
    forget includeOld (separate base completed) = completed := by
  cases base with
  | none => rfl
  | some q => exact (agrees q rfl).symm

end CompletionLabel

/-- The relabeling step of Graph Minors XXIII, (5.2). The structural part
of a patchwork simulation is unchanged by label replacement. An earlier
comparison for strict completions therefore gives one for the original
completions. -/
theorem strict_completion_transfer
    {Q R : Type u} [Preorder Q] [Preorder R] {Edge : ℕ → Type*}
    (hQ : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop))
    (hR : WellQuasiOrdered ((· ≤ ·) : R → R → Prop))
    (includeOld : Q ↪o R)
    (base : (n : ℕ) → Edge n → Option Q)
    (completed : (n : ℕ) → Edge n → R)
    (agrees : ∀ n e q, base n e = some q → completed n e = includeOld q)
    (structureOk : (i j : ℕ) → (Edge i → Edge j) → Prop)
    (strictComparison :
      ∀ (R' : Type u) [Preorder R'], WellQuasiOrdered ((· ≤ ·) : R' → R' → Prop) →
        ∀ (old : Q ↪o R') (label : (n : ℕ) → Edge n → R'),
          (∀ n e q, base n e = some q → label n e = old q) →
          (∀ n e, base n e = none → label n e ∉ Set.range old) →
          ∃ i j, i < j ∧ ∃ f : Edge i → Edge j,
            structureOk i j f ∧ ∀ e, label i e ≤ label j (f e)) :
    ∃ i j, i < j ∧ ∃ f : Edge i → Edge j,
      structureOk i j f ∧ ∀ e, completed i e ≤ completed j (f e) := by
  let label (n : ℕ) (e : Edge n) := CompletionLabel.separate (base n e) (completed n e)
  have kept (n e q) (h : base n e = some q) :
      label n e = (CompletionLabel.originalEmbedding : Q ↪o CompletionLabel Q R) q := by
    change label n e = CompletionLabel.original q
    simp [label, CompletionLabel.separate, h]
  have fresh (n e) (h : base n e = none) :
      label n e ∉ Set.range (CompletionLabel.originalEmbedding : Q ↪o CompletionLabel Q R) := by
    rintro ⟨q, same⟩
    change CompletionLabel.original q = label n e at same
    simp [label, CompletionLabel.separate, h] at same
  obtain ⟨i, j, earlier, f, isModel, leLabel⟩ := strictComparison
    (CompletionLabel Q R) (CompletionLabel.wellQuasiOrdered hQ hR)
    CompletionLabel.originalEmbedding label kept fresh
  have oldLabels (n e) : CompletionLabel.forget includeOld (label n e) = completed n e :=
    CompletionLabel.forget_separate includeOld _ _ (agrees n e)
  refine ⟨i, j, earlier, f, isModel, fun e => ?_⟩
  simpa only [oldLabels] using (CompletionLabel.forget includeOld).monotone (leLabel e)

namespace Shadow

variable {Q T S : Type*} [Preorder Q]

private theorem lex_of_forall₂_le_of_ne {L M : List (LowerSet Q)} (h : List.Forall₂ (· ≤ ·) L M)
    (diff : L ≠ M) : List.Lex (· < ·) L M := by
  induction h with
  | nil => exact False.elim (diff rfl)
  | @cons a b L M head _ ih =>
      by_cases same : a = b
      · subst b
        exact .cons (ih (fun h => diff (congrArg (List.cons a) h)))
      · exact .rel (lt_of_le_of_ne head same)

/-- Coordinatewise containment of distinct shadows gives a strict decrease. -/
theorem less_of_contained_of_ne {s t : Shadow Q T S}
    (unmarked : s.unmarked ≤ t.unmarked)
    (marked : List.Forall₂ (· ≤ ·) s.marked t.marked)
    (stars : s.stars ≤ t.stars) (ties : s.ties ≤ t.ties)
    (different : s ≠ t) : s.Less t := by
  rcases s with ⟨u, m, a, b⟩
  rcases t with ⟨u', m', a', b'⟩
  change Prod.Lex (· < ·) (Prod.Lex (List.Shortlex (· < ·)) (Prod.Lex (· < ·) (· < ·)))
    (u, m, a, b) (u', m', a', b')
  by_cases hu : u = u'
  · subst u'
    by_cases hm : m = m'
    · subst m'
      by_cases ha : a = a'
      · subst a'
        exact .right _ (.right _ (.right _ (lt_of_le_of_ne ties (fun h => different (h ▸ rfl)))))
      · exact .right _ (.right _ (.left _ _ (lt_of_le_of_ne stars ha)))
    · exact .right _ (.left _ _ (.of_lex marked.length_eq (lex_of_forall₂_le_of_ne marked hm)))
  · exact .left _ _ (lt_of_le_of_ne unmarked hu)

/-- If each observation is a subset of its original observation, losing
a marker strictly decreases the shadow. -/
theorem less_of_marker_drop {s t : Shadow Q T S}
    (unmarked : s.unmarked ≤ t.unmarked)
    (marked : List.Forall₂ (· ≤ ·) s.marked t.marked)
    (stars : s.stars ≤ t.stars) (ties : s.ties ≤ t.ties)
    (drops : s.stars ≠ t.stars ∨ s.ties ≠ t.ties) : s.Less t := by
  apply less_of_contained_of_ne unmarked marked stars ties
  rintro rfl
  exact drops.elim (fun h => h rfl) (fun h => h rfl)

/-- The observations of a sequence of patchworks at a fixed maximum arity.
Each marked-arity entry records the labels before taking their lower closure. -/
structure Trace (Q T S : Type*) (k : ℕ) where
  unmarkedLabels : ℕ → Set Q
  markedLabels : Fin k → ℕ → Set Q
  starMarkers : ℕ → Finset S
  tieMarkers : ℕ → Finset T

namespace Trace

variable {k : ℕ} (trace : Trace Q T S k)

/-- Collect the shadow observations along an infinite subsequence. The
finite sets bound the two types of auxiliary markers. -/
noncomputable def observe (stars : Finset S) (ties : Finset T) (indices : ℕ → ℕ) :
    Shadow Q T S := by
  classical
  exact
    { unmarked := lowerClosure (⋃ n, trace.unmarkedLabels (indices n))
      marked := List.ofFn fun a => lowerClosure (⋃ n, trace.markedLabels a (indices n))
      stars := stars.filter fun x => ∃ n, x ∈ trace.starMarkers (indices n)
      ties := ties.filter fun x => ∃ n, x ∈ trace.tieMarkers (indices n) }

/-- Compare two traces when the first observations at `n` are contained in
the second observations at `idx n` and the two shadows differ. -/
theorem less_of_observations_ne {smaller larger : Trace Q T S k}
    (S₀ : Finset S) (T₀ : Finset T) (idx : ℕ → ℕ)
    (unmarked : ∀ n, smaller.unmarkedLabels n ⊆ larger.unmarkedLabels (idx n))
    (marked : ∀ a n, smaller.markedLabels a n ⊆ larger.markedLabels a (idx n))
    (stars : ∀ n, smaller.starMarkers n ⊆ larger.starMarkers (idx n))
    (ties : ∀ n, smaller.tieMarkers n ⊆ larger.tieMarkers (idx n))
    (different : smaller.observe S₀ T₀ id ≠ larger.observe S₀ T₀ id) :
    (smaller.observe S₀ T₀ id).Less (larger.observe S₀ T₀ id) := by
  classical
  apply less_of_contained_of_ne _ _ _ _ different
  · exact lowerClosure_mono
      (Set.iUnion_subset fun n => (unmarked n).trans (Set.subset_iUnion _ (idx n)))
  · apply List.forall₂_of_length_eq_of_get (by simp [observe])
    intro i hi hj
    simp only [observe, List.get_eq_getElem, List.getElem_ofFn, id_eq]
    exact lowerClosure_mono
      (Set.iUnion_subset fun n => (marked ⟨i, _⟩ n).trans (Set.subset_iUnion _ (idx n)))
  · intro x mem
    obtain ⟨hS₀, n, occurs⟩ := Finset.mem_filter.mp mem
    exact Finset.mem_filter.mpr ⟨hS₀, idx n, stars n occurs⟩
  · intro x mem
    obtain ⟨hT₀, n, occurs⟩ := Finset.mem_filter.mp mem
    exact Finset.mem_filter.mpr ⟨hT₀, idx n, ties n occurs⟩

/-- Compare observed shadows when some marker disappears. -/
theorem less_of_observations_drop {smaller larger : Trace Q T S k}
    (S₀ : Finset S) (T₀ : Finset T) (idx : ℕ → ℕ)
    (unmarked : ∀ n, smaller.unmarkedLabels n ⊆ larger.unmarkedLabels (idx n))
    (marked : ∀ a n, smaller.markedLabels a n ⊆ larger.markedLabels a (idx n))
    (stars : ∀ n, smaller.starMarkers n ⊆ larger.starMarkers (idx n))
    (ties : ∀ n, smaller.tieMarkers n ⊆ larger.tieMarkers (idx n))
    (drops : (smaller.observe S₀ T₀ id).stars ≠ (larger.observe S₀ T₀ id).stars ∨
      (smaller.observe S₀ T₀ id).ties ≠ (larger.observe S₀ T₀ id).ties) :
    (smaller.observe S₀ T₀ id).Less (larger.observe S₀ T₀ id) := by
  apply less_of_observations_ne S₀ T₀ idx unmarked marked stars ties
  intro eq
  exact drops.elim (fun h => h (congrArg Shadow.stars eq)) (fun h => h (congrArg Shadow.ties eq))

private theorem subsequence_less_of_marker_drop (S₀ : Finset S) (T₀ : Finset T)
    (idx : ℕ → ℕ)
    (drops : (trace.observe S₀ T₀ idx).stars ≠ (trace.observe S₀ T₀ id).stars ∨
      (trace.observe S₀ T₀ idx).ties ≠ (trace.observe S₀ T₀ id).ties) :
    (trace.observe S₀ T₀ idx).Less (trace.observe S₀ T₀ id) :=
  less_of_observations_drop
    (smaller := ⟨trace.unmarkedLabels ∘ idx, fun a => trace.markedLabels a ∘ idx,
      trace.starMarkers ∘ idx, trace.tieMarkers ∘ idx⟩)
    S₀ T₀ idx (fun _ => Set.Subset.rfl) (fun _ _ => Set.Subset.rfl)
    (fun _ => Finset.Subset.rfl) (fun _ => Finset.Subset.rfl) drops

/-- The finite marker stabilization of Graph Minors XXIII, (5.3)(1).
For a bad sequence of sharp shadow, the hypothesis follows by restriction
to subsequences: any such subsequence is still bad. -/
theorem eventually_markers_of_no_smaller_subsequence
    (S₀ : Finset S) (T₀ : Finset T)
    (noSmaller : ∀ idx : ℕ → ℕ, StrictMono idx →
      ¬ (trace.observe S₀ T₀ idx).Less (trace.observe S₀ T₀ id))
    (boundedStars : ∀ n, trace.starMarkers n ⊆ S₀)
    (boundedTies : ∀ n, trace.tieMarkers n ⊆ T₀) :
    ∃ N, ∀ n ≥ N, trace.starMarkers n = (trace.observe S₀ T₀ id).stars ∧
      trace.tieMarkers n = (trace.observe S₀ T₀ id).ties := by
  classical
  let all := trace.observe S₀ T₀ id
  have occursStar (x : S) (hx : x ∈ all.stars) :
      ∀ᶠ n in Filter.atTop, x ∈ trace.starMarkers n := by
    by_contra misses
    obtain ⟨idx, increasing, missing⟩ :=
      Filter.extraction_of_frequently_atTop (Filter.not_eventually.mp misses)
    have drops : (trace.observe S₀ T₀ idx).stars ≠ all.stars := by
      intro same
      have here : x ∈ (trace.observe S₀ T₀ idx).stars := same.symm ▸ hx
      obtain ⟨n, present⟩ := (Finset.mem_filter.mp here).2
      exact missing n present
    exact noSmaller idx increasing (trace.subsequence_less_of_marker_drop S₀ T₀ idx (Or.inl drops))
  have occursTie (x : T) (hx : x ∈ all.ties) :
      ∀ᶠ n in Filter.atTop, x ∈ trace.tieMarkers n := by
    by_contra misses
    obtain ⟨idx, increasing, missing⟩ :=
      Filter.extraction_of_frequently_atTop (Filter.not_eventually.mp misses)
    have drops : (trace.observe S₀ T₀ idx).ties ≠ all.ties := by
      intro same
      have here : x ∈ (trace.observe S₀ T₀ idx).ties := same.symm ▸ hx
      obtain ⟨n, present⟩ := (Finset.mem_filter.mp here).2
      exact missing n present
    exact noSmaller idx increasing (trace.subsequence_less_of_marker_drop S₀ T₀ idx (Or.inr drops))
  have stars := (Filter.eventually_all_finset all.stars).2 occursStar
  have ties := (Filter.eventually_all_finset all.ties).2 occursTie
  apply Filter.eventually_atTop.mp
  exact (stars.and ties).mono fun n ⟨hs, ht⟩ => ⟨
    Finset.Subset.antisymm (fun x mem => Finset.mem_filter.mpr ⟨boundedStars n mem, ⟨n, mem⟩⟩) hs,
    Finset.Subset.antisymm (fun x mem => Finset.mem_filter.mpr ⟨boundedTies n mem, ⟨n, mem⟩⟩) ht⟩

end Trace
end Shadow
end ImmersionAssembly.RobertsonSeymour
