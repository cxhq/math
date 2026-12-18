import RSTieBreaker
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Combinatorics.Colex

namespace ImmersionAssembly.RobertsonSeymour

open Finset Polynomial

private theorem exists_transcendental_radix :
    ∃ r : ℝ, 2 < r ∧ r < 3 ∧ Transcendental ℚ r := by
  by_contra! h
  have countable := (Algebraic.countable ℚ ℝ).mono
    (show Set.Ioo (2 : ℝ) 3 ⊆ {x : ℝ | IsAlgebraic ℚ x} from fun x hx =>
      not_not.mp (h x hx.1 hx.2))
  have impossible : (3 : ℝ) ≤ 2 := Cardinal.Real.Ioo_countable_iff.mp countable
  norm_num at impossible

private theorem independent_real_powers {r : ℝ} (transcendental : Transcendental ℚ r) :
    LinearIndependent ℚ (fun n : ℕ => r ^ n) := by
  let eval : ℚ[X] →ₗ[ℚ] ℝ := (Polynomial.aeval r).toLinearMap
  have injective : Function.Injective eval := transcendental_iff_injective.mp transcendental
  have basis := (Polynomial.basisMonomials ℚ).linearIndependent.map' eval
    (LinearMap.ker_eq_bot.mpr injective)
  simpa only [eval, Function.comp_def, Polynomial.coe_basisMonomials,
    AlgHom.toLinearMap_apply, Polynomial.aeval_monomial, map_one, one_mul] using basis

private theorem real_geom_sum_lt {r : ℝ} (large : 2 ≤ r) (n : ℕ) :
    (∑ i ∈ range n, r ^ i) < r ^ n := by
  have nonnegative : 0 ≤ ∑ i ∈ range n, r ^ i :=
    sum_nonneg fun _ _ => pow_nonneg (by linarith) _
  calc
    (∑ i ∈ range n, r ^ i) ≤ (∑ i ∈ range n, r ^ i) * (r - 1) :=
      le_mul_of_one_le_right nonnegative (by linarith)
    _ = r ^ n - 1 := geom_sum_mul r n
    _ < r ^ n := sub_lt_self _ zero_lt_one

private theorem real_geomSum_ofColex_strictMono {r : ℝ} (large : 2 ≤ r) :
    StrictMono (fun S : Colex (Finset ℕ) => ∑ i ∈ ofColex S, r ^ i) := by
  intro S U less
  rw [Colex.lt_iff_exists_forall_lt] at less
  obtain ⟨largest, hitU, missesS, upper⟩ := less
  rw [← sum_sdiff_lt_sum_sdiff]
  have sub : ofColex S \ ofColex U ⊆ range largest := by
    intro i hi
    have members := mem_sdiff.mp hi
    exact mem_range.mpr (upper i members.1 members.2)
  calc
    (∑ i ∈ ofColex S \ ofColex U, r ^ i) ≤ ∑ i ∈ range largest, r ^ i :=
      sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pow_nonneg (by linarith) i)
    _ < r ^ largest := real_geom_sum_lt large largest
    _ ≤ ∑ i ∈ ofColex U \ ofColex S, r ^ i :=
      single_le_sum (fun i _ => pow_nonneg (by linarith) i) (mem_sdiff.mpr ⟨hitU, missesS⟩)

/-- Replace the powers of two indexed by an injection with positive
rationally independent real weights while preserving all comparisons of
finite subset sums. Powers of a transcendental radix above two give the
same colex order and remain independent over the rationals. -/
theorem exists_independent_real_weights {I : Type*} (index : I ↪ ℕ) :
    ∃ weight : I → ℝ, (∀ i, 0 < weight i) ∧ LinearIndependent ℚ weight ∧
      ∀ S U : Finset I,
        ((∑ i ∈ S, weight i) ≤ ∑ i ∈ U, weight i) ↔
          ((∑ i ∈ S, (2 : ℕ) ^ index i) ≤ ∑ i ∈ U, (2 : ℕ) ^ index i) := by
  obtain ⟨r, gt, _, ht⟩ := exists_transcendental_radix
  refine ⟨fun i => r ^ index i, fun _ => pow_pos (by linarith) _, ?_, ?_⟩
  · exact (independent_real_powers ht).comp index index.injective
  · intro S U
    rw [← sum_map S index (fun i : ℕ => r ^ i), ← sum_map U index (fun i : ℕ => r ^ i),
      ← sum_map S index (fun i : ℕ => (2 : ℕ) ^ i), ← sum_map U index (fun i : ℕ => (2 : ℕ) ^ i)]
    rw [geomSum_le_geomSum_iff_toColex_le_toColex (by decide : 2 ≤ 2)]
    exact (real_geomSum_ofColex_strictMono gt.le).le_iff_le

namespace EdgeTieBreaker

variable {Q : Type*} {rank : ℕ} {G : MarkedHypergraph Q rank}

/-- The real edge-based triple from Graph Minors XX (6.2), evaluated on
the finite vertex and edge identities of a marked hypergraph. -/
noncomputable def realScore (weights : Element G → ℝ) (f : Fin G.edges) (s : Separation G) :
    ℝ ×ₗ (ℝ ×ₗ ℝ) :=
  toLex ((s.order : ℝ), toLex
    (∑ x ∈ univ \ markedSide f s, weights x, ∑ x ∈ left s ∩ right s, weights x))

/-- A set of positive rationally independent weights realizes precisely
the order of the native integer scores, simultaneously for every choice
of distinguished edge. -/
theorem exists_independent_real_score (G : MarkedHypergraph Q rank) :
    ∃ weights : Element G → ℝ, (∀ x, 0 < weights x) ∧ LinearIndependent ℚ weights ∧
      ∀ f : Fin G.edges, ∀ s t : Separation G,
        realScore weights f s ≤ realScore weights f t ↔ score f s ≤ score f t := by
  obtain ⟨weights, pos, independent, compares⟩ :=
    exists_independent_real_weights (index (G := G))
  refine ⟨weights, pos, independent, fun f s t => ?_⟩
  have secondaryLe (a b : Separation G) :
      ((∑ x ∈ univ \ markedSide f a, weights x) ≤ ∑ x ∈ univ \ markedSide f b, weights x) ↔
        secondary f a ≤ secondary f b :=
    compares _ _
  have secondaryLt :
      ((∑ x ∈ univ \ markedSide f s, weights x) < ∑ x ∈ univ \ markedSide f t, weights x) ↔
        secondary f s < secondary f t := by
    rw [lt_iff_not_ge, lt_iff_not_ge, secondaryLe]
  have secondaryEq :
      ((∑ x ∈ univ \ markedSide f s, weights x) = ∑ x ∈ univ \ markedSide f t, weights x) ↔
        secondary f s = secondary f t := by
    rw [le_antisymm_iff, le_antisymm_iff, secondaryLe, secondaryLe]
  have tertiaryLe :
      ((∑ x ∈ left s ∩ right s, weights x) ≤ ∑ x ∈ left t ∩ right t, weights x) ↔
        tertiary s ≤ tertiary t :=
    compares _ _
  simp only [realScore, score, Prod.Lex.toLex_le_toLex, Nat.cast_lt, Nat.cast_inj,
    secondaryLt, secondaryEq, tertiaryLe]

end EdgeTieBreaker

end ImmersionAssembly.RobertsonSeymour
