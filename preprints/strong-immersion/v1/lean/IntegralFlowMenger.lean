import IntegralFlowPaths
import Packing

namespace ImmersionAssembly.Multigraph

open Finset DirectedNetwork

variable {V E : Type*} (G : Multigraph V E) [Fintype V] [Fintype E]

private abbrev MengerArc (E : Type*) := (E × Bool) ⊕ Unit

private def mengerNetwork (u v : V) : DirectedNetwork V (MengerArc E) where
  tail
    | .inl (e, b) => if b then G.tail e else G.head e
    | .inr _ => v
  head
    | .inl (e, b) => if b then G.head e else G.tail e
    | .inr _ => u

private def mengerLower (n : ℕ) : MengerArc E → ℤ
  | .inl _ => 0
  | .inr _ => n

private def mengerUpper (n : ℕ) : MengerArc E → ℤ
  | .inl _ => 1
  | .inr _ => n

private def mengerOpposite : MengerArc E → MengerArc E
  | .inl (e, b) => .inl (e, !b)
  | .inr a => .inr a

omit [Fintype V] in
private theorem mengerCut [DecidableEq V] {u v : V} {n : ℕ}
    (lower : ∀ S : Set V, u ∈ S → v ∉ S → n ≤ (G.cut ∅ S).card) :
    (G.mengerNetwork u v).CutCondition (mengerLower n) (mengerUpper n) := by
  classical
  intro S
  let X : Set V := ↑S
  have ordinary : (∑ e : E × Bool, if (G.mengerNetwork u v).tail (.inl e) ∈ S ∧
      (G.mengerNetwork u v).head (.inl e) ∉ S then (1 : ℤ) else 0) = (G.cut ∅ X).card := by
    have filtered : univ.filter (fun e => e ∈ G.cut ∅ X) = G.cut ∅ X := by ext e; simp
    rw [Fintype.sum_prod_type, ← filtered, ← Finset.sum_boole]
    apply sum_congr rfl
    intro e _
    rw [Fintype.sum_bool]
    by_cases hl : G.tail e ∈ S <;> by_cases hr : G.head e ∈ S <;>
      simp [mengerNetwork, mem_cut, X, hl, hr]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [mengerLower, mengerUpper, ite_self, sum_const_zero, zero_add, Fintype.sum_unique,
    mengerNetwork]
  change (if u ∈ S ∧ v ∉ S then (n : ℤ) else 0) ≤
    (∑ e : E × Bool, if (G.mengerNetwork u v).tail (.inl e) ∈ S ∧
      (G.mengerNetwork u v).head (.inl e) ∉ S then (1 : ℤ) else 0) +
      (if v ∈ S ∧ u ∉ S then (n : ℤ) else 0)
  rw [ordinary]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv] <;>
    first | exact lower X hu hv | positivity

/-- Edge Menger for a finite multigraph with distinct endpoints, retaining each
parallel edge's identity. Each of the `n` edge sets connects the endpoints and
the sets are pairwise disjoint. A simple path can be extracted from each set. -/
theorem edge_menger {u v : V} (_hne : u ≠ v) {n : ℕ}
    (lower : ∀ S : Set V, u ∈ S → v ∉ S → n ≤ (G.cut ∅ S).card) :
    ∃ edges : Fin n → Set E, (∀ i, G.Reaches (edges i) u v) ∧
      Pairwise (fun i j => Disjoint (edges i) (edges j)) := by
  classical
  let D := G.mengerNetwork u v
  let back : MengerArc E := .inr ()
  have cap (e : MengerArc E) : mengerLower n e ≤ mengerUpper n e := by cases e <;> simp [mengerLower, mengerUpper]
  obtain ⟨f, hf⟩ := D.exists_circulation cap (G.mengerCut lower)
  have fback : f back = n := le_antisymm (hf.1 back).2 (hf.1 back).1
  have fnonneg (e : MengerArc E) : 0 ≤ f e := by
    refine le_trans ?_ (hf.1 e).1
    cases e <;> simp [mengerLower]
  let residual := Function.update f back (0 : ℤ)
  have rnonneg (e : MengerArc E) : 0 ≤ residual e := by
    by_cases h : e = back
    · subst e
      simp [residual]
    · simpa [residual, h] using fnonneg e
  have inv : Function.Involutive (mengerOpposite (E := E)) := by
    rintro (⟨e, b⟩ | a) <;> simp [mengerOpposite]
  have flip (e : MengerArc E) (he : mengerOpposite e ≠ e) :
      D.tail (mengerOpposite e) = D.head e ∧ D.head (mengerOpposite e) = D.tail e := by
    rcases e with ⟨e, b⟩ | a
    · cases b <;> simp [D, mengerNetwork, mengerOpposite]
    · exact (he rfl).elim
  let reduced := cancel mengerOpposite residual
  have balance (w : V) : D.net reduced w = coefficient u v w * n := by
    change D.net (cancel mengerOpposite residual) w = _
    rw [D.net_cancel inv flip]
    change D.net (Function.update f back 0) w = _
    rw [D.net_remove_return f back hf.2, fback]
    rfl
  have nnonneg : ∀ e, 0 ≤ reduced e := cancel_nonneg mengerOpposite residual rnonneg
  obtain ⟨paths, g, gnonneg, _, used⟩ := D.decompose n nnonneg balance
  have used_le (e : MengerArc E) :
      (∑ i, if e ∈ (paths i).2.arcs then (1 : ℤ) else 0) ≤ reduced e := by
    have h := gnonneg e
    rw [used]
    omega
  have positive {i : Fin n} {e : MengerArc E} (he : e ∈ (paths i).2.arcs) : 1 ≤ reduced e :=
    (one_le_use paths he).trans (used_le e)
  let edges (i : Fin n) : Set E := {e | ∃ b : Bool, .inl (e, b) ∈ (paths i).2.arcs}
  refine ⟨edges, ?_, ?_⟩
  · intro i
    apply (paths i).2.map_reaches id
    intro a ha hdir
    have forward : a.2 = true := hdir
    simp only [id_eq, start, finish, forward, if_true]
    obtain ⟨e | ⟨⟩, _⟩ := a
    · obtain ⟨e, b⟩ := e
      cases b
      · exact Reaches.single (e := e) ⟨false, ha⟩ (Or.inr ⟨rfl, rfl⟩)
      · exact Reaches.single (e := e) ⟨true, ha⟩ (Or.inl ⟨rfl, rfl⟩)
    · have h := positive ha
      have zero : reduced back = 0 := by
        change cancel mengerOpposite residual back = 0
        rw [cancel_fixed (rfl : mengerOpposite back = back)]
        simp [residual]
      change 1 ≤ reduced back at h
      rw [zero] at h
      omega
  · intro i j hij
    rw [Set.disjoint_left]
    rintro e ⟨b, hi⟩ ⟨c, hj⟩
    by_cases same : b = c
    · subst c
      have h := (two_le_use paths hij hi hj).trans (used_le (.inl (e, b)))
      have upper := (cancel_le mengerOpposite residual rnonneg (.inl (e, b))).trans (by
        show residual (.inl (e, b)) ≤ 1
        simpa [residual, back, mengerUpper] using (hf.1 (.inl (e, b))).2)
      change reduced (.inl (e, b)) ≤ 1 at upper
      omega
    · have bc : (!b) = c := by cases b <;> cases c <;> first | rfl | exact (same rfl).elim
      have eq : mengerOpposite (.inl (e, b)) = .inl (e, c) := congrArg (fun d : Bool => (.inl (e, d) : MengerArc E)) bc
      have ne : mengerOpposite (.inl (e, b)) ≠ (.inl (e, b) : MengerArc E) := by
        rw [eq]
        intro h
        exact same (congrArg Prod.snd (Sum.inl.inj h)).symm
      have zero := cancel_one_zero inv residual ne
      rw [eq] at zero
      have h₁ := positive hi
      have h₂ := positive hj
      change reduced (.inl (e, b)) = 0 ∨ reduced (.inl (e, c)) = 0 at zero
      omega

end ImmersionAssembly.Multigraph
