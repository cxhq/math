import Mathlib.Data.List.Shortlex
import Mathlib.Order.UpperLower.Closure
import Mathlib.Order.WellFounded
import Mathlib.Order.WellQuasiOrder

namespace ImmersionAssembly.RobertsonSeymour

/-- Downward-closed sets of labels have no infinite strictly decreasing chain
when the labels are well-quasi-ordered. This is Graph Minors XXIII, (3.1),
with every ideal represented inside the original label order. -/
theorem wellFounded_lowerSets {Q : Type*} [Preorder Q]
    (hQ : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop)) :
    WellFounded ((· < ·) : LowerSet Q → LowerSet Q → Prop) := by
  classical
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨seq, step⟩ => ?_⟩
  have decreasing : Antitone seq := antitone_nat_of_succ_le fun n => (step n).le
  have missing (n : ℕ) : ∃ q, q ∈ seq n ∧ q ∉ seq (n + 1) := by
    by_contra! h
    exact (not_le_of_gt (step n)) h
  choose label source removed using missing
  obtain ⟨i, j, earlier, ordered⟩ := hQ label
  exact removed i ((seq (i + 1)).lower ordered ((decreasing earlier) (source j)))

/-- The data in a shadow from Graph Minors XXIII, Section 3. The list stores
the ideals for marked edges in descending order of arity. Its length is the
maximum arity tracked in the shadow. -/
structure Shadow (Q T S : Type*) [Preorder Q] where
  unmarked : LowerSet Q
  marked : List (LowerSet Q)
  stars : Finset S
  ties : Finset T

namespace Shadow

variable {Q T S : Type*} [Preorder Q]

private abbrev Key (Q T S : Type*) [Preorder Q] :=
  LowerSet Q × List (LowerSet Q) × Finset S × Finset T

private def key (s : Shadow Q T S) : Key Q T S :=
  (s.unmarked, s.marked, s.stars, s.ties)

/-- The strict shadow order compares the unmarked ideal, then the length
and high-to-low entries of the marked list, then the two finite marker sets. -/
def Less (s t : Shadow Q T S) : Prop :=
  Prod.Lex (· < ·) (Prod.Lex (List.Shortlex (· < ·)) (Prod.Lex (· < ·) (· < ·)))
    s.key t.key

/-- The strict shadow order is well-founded. This is Graph Minors XXIII, (3.2). -/
theorem wellFounded (hQ : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop)) :
    WellFounded (Less : Shadow Q T S → Shadow Q T S → Prop) := by
  let ideal : WellFoundedRelation (LowerSet Q) := ⟨(· < ·), wellFounded_lowerSets hQ⟩
  let arities : WellFoundedRelation (List (LowerSet Q)) :=
    ⟨List.Shortlex (· < ·), List.Shortlex.wf (wellFounded_lowerSets hQ)⟩
  let starOrder : WellFoundedRelation (Finset S) := ⟨(· < ·), wellFounded_lt⟩
  let tieOrder : WellFoundedRelation (Finset T) := ⟨(· < ·), wellFounded_lt⟩
  exact InvImage.wf key (Prod.lex ideal (Prod.lex arities (Prod.lex starOrder tieOrder))).wf

/-- Every nonempty set of shadows has a minimal member. In particular,
any class with a bad shadow has a sharp one. -/
theorem exists_minimal (hQ : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop))
    {bad : Set (Shadow Q T S)} (exists_bad : bad.Nonempty) :
    ∃ s ∈ bad, ∀ t ∈ bad, ¬ t.Less s :=
  (wellFounded hQ).has_min bad exists_bad

end Shadow
end ImmersionAssembly.RobertsonSeymour
