import CliqueFan
import IntegralFlowPaths
import ConsolidationLinkage
import HighLayoutStructural

namespace ImmersionAssembly.Multigraph

open Finset DirectedNetwork

variable {V E : Type*} (G : Multigraph V E) {q : ℕ} (site : Fin q ↪ V) (c : V)

private abbrev FanArc (E : Type*) (q : ℕ) := (E × Bool) ⊕ (Fin q ⊕ Unit)

private def fanNetwork : DirectedNetwork (Option V) (FanArc E q) where
  tail
    | .inl (e, b) => some (if b then G.tail e else G.head e)
    | .inr (.inl j) => some (site j)
    | .inr (.inr _) => none
  head
    | .inl (e, b) => some (if b then G.head e else G.tail e)
    | .inr (.inl _) => none
    | .inr (.inr _) => some c

private def spoke (j : Fin q) : FanArc E q := .inr (.inl j)

private def returnArc : FanArc E q := .inr (.inr ())

private noncomputable def fanUpper (size k : ℕ) : FanArc E q → ℤ := by
  classical
  exact fun a => match a with
  | .inl (e, b) => if (if b then G.tail e else G.head e) ∈ Set.range site then 0 else 1
  | .inr (.inl _) => k
  | .inr (.inr _) => size

private def fanOpposite : FanArc E q → FanArc E q
  | .inl (e, b) => .inl (e, !b)
  | .inr a => .inr a

private theorem fanOpposite_involutive : Function.Involutive (fanOpposite (E := E) (q := q)) := by
  rintro (⟨e, b⟩ | a) <;> simp [fanOpposite]

private theorem fanUpper_nonnegative (size k : ℕ) (a : FanArc E q) : 0 ≤ G.fanUpper site size k a := by
  classical
  rcases a with ⟨e, b⟩ | (j | _) <;> simp only [fanUpper] <;> positivity

private theorem fanCut [Fintype E] [DecidableEq V] {S : Finset (Option V)}
    (source : some c ∈ S) (sink : none ∉ S) {size k : ℕ}
    (small : (∑ e, if (G.fanNetwork site c).tail e ∈ S ∧ (G.fanNetwork site c).head e ∉ S
      then G.fanUpper site size k e else 0) < size)
    (outside : c ∉ Set.range site) :
    ∃ (Y : Finset (Fin q)) (K : Finset E), k * Y.card + K.card < size ∧
      ∀ i, ¬ G.Reaches
        {e | e ∉ K ∧ (∀ j ∈ Y, G.tail e ≠ site j) ∧ (∀ j ∈ Y, G.head e ≠ site j)} c (site i) := by
  classical
  let X : Set V := {v | some v ∈ S}
  let Y : Finset (Fin q) := univ.filter (fun j => site j ∈ X)
  let A : Set V := site '' (↑Y : Set (Fin q))
  let K := G.cut A X
  have inX {v} : v ∈ A ↔ v ∈ Set.range site ∧ v ∈ X := by
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, rfl⟩, (mem_filter.mp hj).2⟩
    · rintro ⟨⟨j, rfl⟩, hv⟩
      exact ⟨j, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩
  have ordinary : (∑ e : E × Bool, if (G.fanNetwork site c).tail (.inl e) ∈ S ∧
      (G.fanNetwork site c).head (.inl e) ∉ S then G.fanUpper site size k (.inl e) else 0) = (K.card : ℤ) := by
    have filtered : univ.filter (fun e => e ∈ K) = K := by ext e; simp
    rw [Fintype.sum_prod_type, ← filtered, ← Finset.sum_boole]
    apply sum_congr rfl
    intro e _
    rw [Fintype.sum_bool]
    by_cases tailX : some (G.tail e) ∈ S <;> by_cases headX : some (G.head e) ∈ S <;>
      by_cases tailSite : G.tail e ∈ Set.range site <;> by_cases headSite : G.head e ∈ Set.range site <;>
      simp [fanNetwork, fanUpper, K, mem_cut, inX, X, tailX, headX, tailSite, headSite]
  have spokes : (∑ j : Fin q, if (G.fanNetwork site c).tail (spoke j) ∈ S ∧
      (G.fanNetwork site c).head (spoke j) ∉ S then G.fanUpper site size k (spoke j) else 0) = (k : ℤ) * Y.card := by
    simp only [spoke, fanNetwork, sink, not_false_eq_true, and_true, fanUpper]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  have weight : k * Y.card + K.card < size := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, ordinary] at small
    simp only [spoke] at spokes
    have hback : (∑ a : Unit, if (G.fanNetwork site c).tail (.inr (.inr a)) ∈ S ∧
        (G.fanNetwork site c).head (.inr (.inr a)) ∉ S then G.fanUpper site size k (.inr (.inr a)) else 0) = 0 := by
      simp [fanNetwork, sink]
    rw [spokes, hback, add_zero] at small
    exact_mod_cast (show ((k : ℤ) * Y.card + K.card) < size by omega)
  refine ⟨Y, K, weight, fun i reach => ?_⟩
  have remain {v : V} (r : G.Reaches
      {e | e ∉ K ∧ (∀ j ∈ Y, G.tail e ≠ site j) ∧ (∀ j ∈ Y, G.head e ≠ site j)} c v) : v ∈ X ∧ v ∉ A := by
    induction r with
    | refl => exact ⟨source, fun h => outside (inX.mp h).1⟩
    | @tail x y pref step ih =>
      obtain ⟨e, allowed, joins⟩ := step
      have tailA : G.tail e ∉ A := by
        rintro ⟨j, hj, eq⟩
        exact allowed.2.1 j hj eq.symm
      have headA : G.head e ∉ A := by
        rintro ⟨j, hj, eq⟩
        exact allowed.2.2 j hj eq.symm
      refine ⟨?_, joins.elim (fun h => h.2 ▸ headA) (fun h => h.1 ▸ tailA)⟩
      by_contra notX
      apply allowed.1
      refine G.mem_cut.mpr ⟨tailA, headA, ?_⟩
      rcases joins with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact fun both => notX (both.mp ih.1)
      · exact fun both => notX (both.mpr ih.1)
  exact (remain reach).2 (inX.mpr ⟨⟨i, rfl⟩, (remain reach).1⟩)

private theorem head_has_successor {W A : Type*} [DecidableEq W] [DecidableEq A]
    {N : DirectedNetwork W A} {u v : W} {visited : Finset W}
    (p : N.DirectedPath (fun a => a.2 = true) u v visited) {e : A}
    (used : e ∈ p.arcs) (nonterminal : N.head e ≠ v) :
    ∃ a ∈ p.arcs, N.tail a = N.head e := by
  induction p with
  | nil => simp [DirectedPath.arcs] at used
  | @cons a v T tail forward fresh ih =>
    rw [DirectedPath.arcs] at used ⊢
    rcases mem_insert.mp used with same | remain
    · subst e
      have departure : N.finish a ≠ v := by simpa [finish, forward] using nonterminal
      obtain ⟨b, hb, _⟩ := tail.unique_tail departure
      exact ⟨b, mem_insert_of_mem hb.1, by simpa [finish, forward] using hb.2⟩
    · obtain ⟨b, hb, same⟩ := ih remain nonterminal
      exact ⟨b, mem_insert_of_mem hb, same⟩

private theorem fanFromCirculation [Fintype V] [Fintype E] [DecidableEq V] {size k : ℕ}
    (outside : c ∉ Set.range site) {f : FanArc E q → ℤ}
    (hf : (G.fanNetwork site c).Circulation (fun _ => 0) (G.fanUpper site size k) f)
    (full : f returnArc = size) : Nonempty (G.TerminalFan c site size k) := by
  classical
  let N := G.fanNetwork site c
  let residual := Function.update f returnArc (0 : ℤ)
  have residualNonnegative (e : FanArc E q) : 0 ≤ residual e := by
    by_cases h : e = returnArc
    · simp [residual, h]
    · simpa [residual, h] using (hf.1 e).1
  let reduced := cancel fanOpposite residual
  have flip (e : FanArc E q) (he : fanOpposite e ≠ e) :
      N.tail (fanOpposite e) = N.head e ∧ N.head (fanOpposite e) = N.tail e := by
    rcases e with ⟨e, b⟩ | a
    · cases b <;> simp [N, fanNetwork, fanOpposite]
    · exact (he rfl).elim
  have balance (w : Option V) : N.net reduced w = coefficient (some c) none w * size := by
    change N.net (cancel fanOpposite residual) w = _
    rw [N.net_cancel fanOpposite_involutive flip]
    change N.net (Function.update f returnArc 0) w = _
    rw [N.net_remove_return f returnArc hf.2, full]
    rfl
  obtain ⟨paths, surplus, surplusNonnegative, _, used⟩ :=
    N.decompose size (cancel_nonneg fanOpposite residual residualNonnegative) balance
  have used_le (e : FanArc E q) :
      (∑ i, if e ∈ (paths i).2.arcs then (1 : ℤ) else 0) ≤ reduced e := by
    change _ ≤ cancel fanOpposite residual e
    rw [used]
    have := surplusNonnegative e
    omega
  have positive {i : Fin size} {e : FanArc E q} (he : e ∈ (paths i).2.arcs) : 1 ≤ reduced e :=
    (one_le_use paths he).trans (used_le e)
  have upper {e : FanArc E q} (he : e ≠ returnArc) : reduced e ≤ G.fanUpper site size k e :=
    (cancel_le fanOpposite residual residualNonnegative e).trans
      (by simpa [residual, he] using (hf.1 e).2)
  have backZero : reduced (returnArc : FanArc E q) = 0 := by
    change cancel fanOpposite residual returnArc = 0
    rw [cancel_fixed (rfl : fanOpposite (returnArc : FanArc E q) = returnArc)]
    simp [residual]
  have tail_not_site {i : Fin size} {e : E × Bool} (he : Sum.inl e ∈ (paths i).2.arcs) :
      (if e.2 then G.tail e.1 else G.head e.1) ∉ Set.range site := by
    intro denied
    have lb := positive he
    have ub := upper (e := .inl e) (by simp [returnArc])
    simp [fanUpper, denied] at ub
    omega
  have exists_spoke (i : Fin size) : ∃ j, spoke j ∈ (paths i).2.arcs := by
    obtain ⟨a, ha, _⟩ := (paths i).2.unique_head (Option.some_ne_none c)
    rcases a with ⟨e, b⟩ | (j | _)
    · exact (Option.some_ne_none _ ha.2).elim
    · exact ⟨j, ha.1⟩
    · exact (Option.some_ne_none _ ha.2).elim
  let endpoint (i : Fin size) := (exists_spoke i).choose
  have spoke_iff (i : Fin size) (j : Fin q) : spoke j ∈ (paths i).2.arcs ↔ endpoint i = j := by
    constructor
    · intro hj
      obtain ⟨a, _, unique⟩ := (paths i).2.unique_head (Option.some_ne_none c)
      have eq := (unique (spoke (endpoint i)) ⟨(exists_spoke i).choose_spec, rfl⟩).trans
        (unique (spoke j) ⟨hj, rfl⟩).symm
      exact Sum.inl.inj (Sum.inr.inj eq)
    · rintro rfl
      exact (exists_spoke i).choose_spec
  have ends_at {i : Fin size} {e : E × Bool} (he : Sum.inl e ∈ (paths i).2.arcs) {j : Fin q}
      (eq : (if e.2 then G.head e.1 else G.tail e.1) = site j) : endpoint i = j := by
    have head : N.head (.inl e) = some (site j) := congrArg some eq
    obtain ⟨a, ha, tail⟩ := head_has_successor (paths i).2 he (head.trans_ne (Option.some_ne_none _))
    rw [head] at tail
    rcases a with ⟨e', b⟩ | (j' | _)
    · exact (tail_not_site ha ⟨j, (Option.some.inj tail).symm⟩).elim
    · have eq := site.injective (Option.some.inj tail)
      subst j'
      exact (spoke_iff i j).mp ha
    · cases tail
  let edges (i : Fin size) : Set E := {e | ∃ b : Bool, .inl (e, b) ∈ (paths i).2.arcs}
  have reaches (i : Fin size) : G.Reaches (edges i) c (site (endpoint i)) := by
    let names (v : Option V) := v.getD (site (endpoint i))
    apply (paths i).2.map_reaches names
    intro a ha forward
    obtain ⟨a, flag⟩ := a
    change flag = true at forward
    subst flag
    rcases a with ⟨e, b⟩ | (j | _)
    · cases b
      · exact Reaches.single (e := e) ⟨false, ha⟩ (Or.inr ⟨rfl, rfl⟩)
      · exact Reaches.single (e := e) ⟨true, ha⟩ (Or.inl ⟨rfl, rfl⟩)
    · have eq := (spoke_iff i j).mp ha
      change G.Reaches (edges i) (site j) (site (endpoint i))
      rw [eq]
      exact Reaches.refl
    · have contradiction : 1 ≤ reduced returnArc := positive ha
      rw [backZero] at contradiction
      omega
  have touches (i : Fin size) {e : E} (he : e ∈ edges i) {j : Fin q}
      (touch : G.Incident e (site j)) : endpoint i = j := by
    obtain ⟨b, hb⟩ := he
    rcases touch with h | h <;> cases b
    · exact ends_at hb h
    · exact (tail_not_site hb ⟨j, h.symm⟩).elim
    · exact (tail_not_site hb ⟨j, h.symm⟩).elim
    · exact ends_at hb h
  have disjointEdges : Pairwise (fun i j => Disjoint (edges i) (edges j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro e ⟨b, hi⟩ ⟨b', hj⟩
    by_cases same : b = b'
    · subst b'
      have low := (two_le_use paths hij hi hj).trans (used_le (.inl (e, b)))
      have high := upper (e := .inl (e, b)) (by simp [returnArc])
      have disabled : G.fanUpper site size k (.inl (e, b)) ≤ 1 := by
        simp only [fanUpper]
        split <;> omega
      omega
    · have flipped : (!b) = b' := by cases b <;> cases b' <;> first | rfl | exact (same rfl).elim
      have eq : fanOpposite (Sum.inl (e, b) : FanArc E q) = Sum.inl (e, b') :=
        congrArg (fun flag : Bool => (Sum.inl (e, flag) : FanArc E q)) flipped
      have ne : fanOpposite (Sum.inl (e, b) : FanArc E q) ≠ Sum.inl (e, b) :=
        fun h => same (congrArg Prod.snd (Sum.inl.inj (h.symm.trans eq)))
      have zero := cancel_one_zero fanOpposite_involutive residual ne
      rw [eq] at zero
      have a := positive hi
      have b := positive hj
      change reduced _ = 0 ∨ reduced _ = 0 at zero
      omega
  have chooseRoute (i : Fin size) : ∃ r : G.Route (insert c (Set.range site)) c (site (endpoint i)),
      r.edges ⊆ edges i := by
    obtain ⟨r, hr⟩ := (reaches i).exists_route (fun h => outside ⟨endpoint i, h.symm⟩)
    refine ⟨{r with contacts := ?_}, hr⟩
    intro e w use branch hit
    apply r.contacts use _ hit
    rcases Set.mem_insert_iff.mp branch with rfl | ⟨j, rfl⟩
    · exact Set.mem_insert _ _
    · rw [← touches i (hr use) hit]
      exact Set.mem_insert_of_mem _ rfl
  choose routes routesSub using chooseRoute
  refine ⟨⟨endpoint, routes, (fun _ _ hij => (disjointEdges hij).mono (routesSub _) (routesSub _)), ?_⟩⟩
  intro j
  have high := upper (e := spoke j) (by simp [spoke, returnArc])
  change reduced (spoke j) ≤ (k : ℤ) at high
  have count : (∑ i, if spoke j ∈ (paths i).2.arcs then (1 : ℤ) else 0) =
      ((univ.filter (fun i => endpoint i = j)).card : ℤ) := by
    simp only [spoke_iff, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have enough := (used_le (spoke j)).trans high
  rw [count] at enough
  exact_mod_cast enough

/-- A capacitated terminal fan of the requested magnitude exists, or there
is a mixed terminal/edge separator of smaller weighted size. -/
theorem terminalFan_or_mixedSeparator [Fintype V] [Fintype E] {size k : ℕ}
    (outside : c ∉ Set.range site) :
    Nonempty (G.TerminalFan c site size k) ∨ ∃ (Y : Finset (Fin q)) (K : Finset E),
      k * Y.card + K.card < size ∧ ∀ i, ¬ G.Reaches
        {e | e ∉ K ∧ (∀ j ∈ Y, G.tail e ≠ site j) ∧ (∀ j ∈ Y, G.head e ≠ site j)} c (site i) := by
  classical
  let N := G.fanNetwork site c
  have zero : N.Circulation (fun _ => 0) (G.fanUpper site size k) (fun _ => 0) :=
    ⟨fun _ => ⟨le_rfl, G.fanUpper_nonnegative site size k _⟩, fun _ => by simp [net]⟩
  obtain ⟨f, hf, maximum⟩ := N.exists_maximum zero returnArc
  have upper : f returnArc ≤ (size : ℤ) := (hf.1 _).2
  rcases upper.lt_or_eq with room | full
  · obtain ⟨S, source, sink, capacity⟩ := N.exists_minimum_cut hf maximum room
    exact Or.inr (G.fanCut site c source sink (capacity.trans_lt room) outside)
  · exact Or.inl (G.fanFromCirculation site c outside hf full)

end ImmersionAssembly.Multigraph

namespace ImmersionAssembly.FiniteGraph

open Multigraph Finset

/-- The weighted mixed separator conclusion of Dvořák–Klimošová follows
from multistar extraction at the same local edge connectivity. -/
theorem CliqueMultistarExtraction.weightedSeparator {t k magnitude : ℕ}
    (extraction : CliqueMultistarExtraction t k magnitude) (wide : t - 1 ≤ k)
    {G : FiniteGraph} {q : ℕ} (site : Fin q ↪ Fin G.vertices) (c : Fin G.vertices)
    (excluded : G.ExcludesClique t) (outside : c ∉ Set.range site)
    (linked : ∀ i, G.EdgeConnected k c (site i)) :
    ∃ (Y : Finset (Fin q)) (K : Finset (Fin G.edges)),
      k * Y.card + K.card < magnitude ∧ ∀ i, ¬ G.graph.Reaches
        {e | e ∉ K ∧ (∀ j ∈ Y, G.graph.tail e ≠ site j) ∧ (∀ j ∈ Y, G.graph.head e ≠ site j)} c (site i) := by
  rcases G.graph.terminalFan_or_mixedSeparator site c outside with fan | separator
  · obtain ⟨ray, ⟨full⟩⟩ := extraction G q site c outside linked fan
    have avoids : c ∉ Set.range (ray.trans site) := by
      rintro ⟨i, eq⟩
      exact outside ⟨ray i, eq⟩
    exact (excluded ⟨(full.restrict wide).clique avoids⟩).elim
  · exact separator

/-- Increasing the required edge connectivity preserves the mixed
separator bound. The cost is in the units used for layout footprints. -/
theorem CliqueMultistarExtraction.to_mixedTerminalSeparatorBound {t k magnitude w : ℕ}
    (extraction : CliqueMultistarExtraction t k magnitude) (wide : t - 1 ≤ k)
    (positive : 0 < k) (threshold : k ≤ w) : MixedTerminalSeparatorBound t w (3 * magnitude) := by
  intro G q site c excluded outside linked
  obtain ⟨Y, K, cost, separated⟩ := extraction.weightedSeparator wide site c excluded outside
    (fun i S hc ht => threshold.trans (linked i S hc ht))
  have rays : Y.card ≤ k * Y.card := Nat.le_mul_of_pos_left _ positive
  exact ⟨Y, K, by omega, separated⟩

end ImmersionAssembly.FiniteGraph
