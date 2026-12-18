import IntegralFlow

namespace ImmersionAssembly.DirectedNetwork

open Finset

variable {V A : Type*} [DecidableEq V] [DecidableEq A] {D : DirectedNetwork V A}

namespace DirectedPath

variable {valid : A × Bool → Prop} {s t : V} {S : Finset V}

/-- The physical network arcs traversed by a directed path. -/
def arcs : {u v : V} → {T : Finset V} → D.DirectedPath valid u v T → Finset A
  | _, _, _, .nil _ => ∅
  | _, _, _, .cons a p _ _ => insert a.1 p.arcs

theorem arc_endpoints (p : D.DirectedPath valid s t S) {a : A} (ha : a ∈ p.arcs) :
    D.tail a ∈ S ∧ D.head a ∈ S := by
  induction p with
  | nil => simp [arcs] at ha
  | @cons b _ T p _ _ ih =>
    rcases mem_insert.mp ha with rfl | ha
    · have h₁ := mem_insert_self (D.start b) T
      have h₂ : D.finish b ∈ insert (D.start b) T := mem_insert_of_mem p.start_mem
      cases h : b.2
      · exact ⟨by simpa only [finish, h, Bool.false_eq_true, if_false] using h₂,
          by simpa only [start, h, Bool.false_eq_true, if_false] using h₁⟩
      · exact ⟨by simpa only [start, h, if_true] using h₁,
          by simpa only [finish, h, if_true] using h₂⟩
    · exact (ih ha).imp mem_insert_of_mem mem_insert_of_mem

theorem arc_fresh {a : A × Bool} {v : V} (p : D.DirectedPath valid (D.finish a) v S)
    (fresh : D.start a ∉ S) : a.1 ∉ p.arcs := by
  intro h
  have ends := p.arc_endpoints h
  exact fresh (by cases h : a.2 <;> simp [start, h, ends.1, ends.2])

/-- Use a weaker arc predicate while preserving the path's vertices and arcs. -/
def mono {allowed : A × Bool → Prop} : {u v : V} → {T : Finset V} →
    D.DirectedPath valid u v T → (∀ a, valid a → allowed a) → D.DirectedPath allowed u v T
  | _, _, _, .nil _, _ => .nil _
  | _, _, _, .cons a tail ha fresh, h => .cons a (tail.mono h) (h a ha) fresh

@[simp] theorem arcs_mono {allowed : A × Bool → Prop} (p : D.DirectedPath valid s t S)
    (h : ∀ a, valid a → allowed a) : (p.mono h).arcs = p.arcs := by
  induction p <;> simp [mono, arcs, *]

/-- A representative residual direction accompanies each arc in a directed path. -/
theorem direction_of_mem (p : D.DirectedPath valid s t S) {e : A} (he : e ∈ p.arcs) :
    ∃ b : Bool, valid (e, b) := by
  induction p with
  | nil => simp [arcs] at he
  | cons a _ ha _ ih =>
    simp only [arcs, mem_insert] at he
    rcases he with rfl | he
    · exact ⟨a.2, ha⟩
    · exact ih he

/-- Lift the steps of a directed path to walks in another relation. -/
theorem map_reaches (p : D.DirectedPath valid s t S) {W : Type*} (φ : V → W)
    {r : W → W → Prop}
    (step : ∀ a, a.1 ∈ p.arcs → valid a → Relation.ReflTransGen r (φ (D.start a)) (φ (D.finish a))) :
    Relation.ReflTransGen r (φ s) (φ t) := by
  induction p with
  | nil => exact .refl
  | cons a _ ha _ ih =>
    exact (step a (mem_insert_self _ _) ha).trans
      (ih fun b hb => step b (mem_insert_of_mem hb))

/-- A forward path uses exactly one arc out of its start. -/
theorem unique_tail (p : D.DirectedPath (fun a => a.2 = true) s t S) (hne : s ≠ t) :
    ∃! e, e ∈ p.arcs ∧ D.tail e = s := by
  cases p with
  | nil => exact (hne rfl).elim
  | @cons a v T p ha fresh =>
    refine ⟨a.1, ⟨mem_insert_self _ _, by simp [start, ha]⟩, ?_⟩
    intro b hb
    rcases mem_insert.mp hb.1 with h | h
    · exact h
    · exact (fresh (hb.2 ▸ (p.arc_endpoints h).1)).elim

private theorem arcs_eq_empty (p : D.DirectedPath valid s t S) (same : s = t) : p.arcs = ∅ := by
  cases p with
  | nil => rfl
  | cons _ p _ fresh => exact (fresh (same.symm ▸ p.finish_mem)).elim

/-- A forward path uses exactly one arc into its finish. -/
theorem unique_head (p : D.DirectedPath (fun a => a.2 = true) s t S) (hne : s ≠ t) :
    ∃! e, e ∈ p.arcs ∧ D.head e = t := by
  induction p with
  | nil => exact (hne rfl).elim
  | @cons a v T p ha fresh ih =>
    have finish_eq : D.finish a = D.head a.1 := by simp [finish, ha]
    by_cases h : D.finish a = v
    · have htail : p.arcs = ∅ := p.arcs_eq_empty h
      refine ⟨a.1, ⟨mem_insert_self _ _, finish_eq.symm.trans h⟩, ?_⟩
      intro e he
      simpa only [arcs, htail, insert_empty_eq, mem_singleton] using he.1
    · obtain ⟨b, hb, unique⟩ := ih h
      refine ⟨b, ⟨mem_insert_of_mem hb.1, hb.2⟩, ?_⟩
      intro e he
      rcases mem_insert.mp he.1 with rfl | hm
      · exact (h (finish_eq.trans he.2)).elim
      · exact unique e ⟨hm, he.2⟩

variable [Fintype A]

/-- Unit flow along a forward path contributes only at the two endpoints. -/
theorem net_indicator (p : D.DirectedPath (fun a => a.2 = true) s t S) (v : V) :
    D.net (fun e => if e ∈ p.arcs then 1 else 0) v = coefficient s t v := by
  induction p with
  | nil => simp [arcs, net]
  | @cons a t T p ha fresh ih =>
    have eq (e : A) : (if e ∈ (.cons a p ha fresh : D.DirectedPath _ _ _ _).arcs then (1 : ℤ) else 0) =
        (if e ∈ p.arcs then 1 else 0) + (if e = a.1 then 1 else 0) := by
      by_cases he : e = a.1
      · subst e
        simp [arcs, p.arc_fresh fresh]
      · simp [arcs, he]
    have unit : D.net (fun e => if e = a.1 then 1 else 0) v =
        coefficient (D.tail a.1) (D.head a.1) v := by
      simp [net, mul_ite]
    calc
      _ = D.net (fun e => if e ∈ p.arcs then 1 else 0) v +
          D.net (fun e => if e = a.1 then 1 else 0) v := by
        simp only [net, eq, mul_add, sum_add_distrib]
      _ = _ := by
        rw [ih, unit, add_comm]
        simpa only [start, finish, ha, if_true] using
          (coefficient_add (D.tail a.1) (D.head a.1) t v)

end DirectedPath

variable [Fintype A]

/-- A forward path has its own finite vertex set. -/
abbrev ForwardPath (D : DirectedNetwork V A) (s t : V) :=
  Σ S : Finset V, D.DirectedPath (fun a => a.2 = true) s t S

omit [DecidableEq A] in
/-- Net outflow is additive in the arc values. -/
theorem net_sub (D : DirectedNetwork V A) (f g : A → ℤ) (v : V) :
    D.net (fun e => f e - g e) v = D.net f v - D.net g v := by
  simp [net, mul_sub, sum_sub_distrib]

/-- Adding the contributions of a finite path family gives its net outflow. -/
theorem net_path_sum {I : Type*} [Fintype I] {s t : V} (paths : I → D.ForwardPath s t) (v : V) :
    D.net (fun e => ∑ i, if e ∈ (paths i).2.arcs then 1 else 0) v =
      coefficient s t v * Fintype.card I := by
  simp only [net, Finset.mul_sum]
  rw [sum_comm]
  change ∑ i, D.net (fun e => if e ∈ (paths i).2.arcs then 1 else 0) v = _
  simp [(paths _).2.net_indicator, mul_comm]

/-- A nonnegative integral flow of value `n` decomposes into `n` directed paths
and a nonnegative circulation. The identity on every arc retains the used
capacity even when several paths may traverse an arc of capacity greater than one. -/
theorem decompose (D : DirectedNetwork V A) {s t : V}
    (n : ℕ) {f : A → ℤ} (nonneg : ∀ e, 0 ≤ f e)
    (balance : ∀ v, D.net f v = coefficient s t v * n) :
    ∃ (paths : Fin n → D.ForwardPath s t) (g : A → ℤ),
      (∀ e, 0 ≤ g e) ∧ (∀ v, D.net g v = 0) ∧
      (∀ e, f e = g e + ∑ i, if e ∈ (paths i).2.arcs then 1 else 0) := by
  classical
  induction n generalizing f with
  | zero =>
    exact ⟨Fin.elim0, f, nonneg, (by simpa using balance), by simp⟩
  | succ n ih =>
    let valid (a : A × Bool) := a.2 = true ∧ 0 < f a.1
    let step (u v : V) := ∃ a, valid a ∧ D.start a = u ∧ D.finish a = v
    let reached := {v | Relation.ReflTransGen step s v}
    have reachable : t ∈ reached := by
      by_contra ht
      -- The argument only sums over vertices supporting the flow, plus the source.
      let vertices := insert s (univ.image D.tail ∪ univ.image D.head)
      let T := vertices.filter (fun v => v ∈ reached)
      have hs : s ∈ T := mem_filter.mpr ⟨mem_insert_self _ _, Relation.ReflTransGen.refl⟩
      have htT : t ∉ T := fun h => ht (mem_filter.mp h).2
      have hsum : ∑ v ∈ T, D.net f v = (n : ℤ) + 1 := by
        simp only [balance, ← sum_mul]
        simp [coefficient, sum_sub_distrib, hs, htT]
      rw [D.sum_net_cut] at hsum
      have out : (∑ e, if D.tail e ∈ T ∧ D.head e ∉ T then f e else 0) = 0 := by
        apply sum_eq_zero
        intro e _
        split
        · rename_i h
          by_contra hzero
          have pos := lt_of_le_of_ne (nonneg e) (Ne.symm hzero)
          have reach : D.head e ∈ reached :=
            (mem_filter.mp h.1).2.tail ⟨(e, true), ⟨rfl, pos⟩, rfl, rfl⟩
          exact h.2 (mem_filter.mpr ⟨mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ e))), reach⟩)
        · rfl
      have hin : 0 ≤ ∑ e, if D.head e ∈ T ∧ D.tail e ∉ T then f e else 0 :=
        sum_nonneg (fun e _ => by split <;> first | exact nonneg e | exact le_rfl)
      rw [out] at hsum
      omega
    obtain ⟨S, ⟨p⟩⟩ := D.exists_directedPath reachable
    let q : D.DirectedPath (fun a => a.2 = true) s t S := p.mono (fun _ h => h.1)
    let f' (e : A) := f e - if e ∈ q.arcs then 1 else 0
    have fnonneg (e : A) : 0 ≤ f' e := by
      by_cases h : e ∈ q.arcs
      · have hp : e ∈ p.arcs := by simpa [q] using h
        obtain ⟨b, _, hpos⟩ := p.direction_of_mem hp
        replace hpos : 0 < f e := hpos
        simp [f', h]
        omega
      · simpa [f', h] using nonneg e
    have fbalance (v : V) : D.net f' v = coefficient s t v * n := by
      change D.net (fun e => f e - (if e ∈ q.arcs then 1 else 0)) v = _
      rw [D.net_sub, q.net_indicator, balance, Nat.cast_succ]
      ring
    obtain ⟨paths, g, hg, gb, usage⟩ := ih fnonneg fbalance
    let family : Fin (n + 1) → D.ForwardPath s t := Fin.cons ⟨S, q⟩ paths
    refine ⟨family, g, hg, gb, ?_⟩
    intro e
    have h := usage e
    change f e - (if e ∈ q.arcs then 1 else 0) = _ at h
    rw [Fin.sum_univ_succ]
    change f e = g e + ((if e ∈ q.arcs then 1 else 0) + ∑ i, if e ∈ (paths i).2.arcs then 1 else 0)
    omega

/-- On each pair of opposite arcs, cancel equal flow in the two directions.
Unpaired arcs are fixed points of `opposite`. -/
def cancel (opposite : A → A) (f : A → ℤ) (e : A) : ℤ :=
  f e - if opposite e = e then 0 else min (f e) (f (opposite e))

omit [Fintype A] in
@[simp] theorem cancel_fixed {opposite : A → A} {e : A} (h : opposite e = e) (f : A → ℤ) :
    cancel opposite f e = f e := by simp [cancel, h]

omit [Fintype A] in
theorem cancel_nonneg (opposite : A → A) (f : A → ℤ) (nonneg : ∀ e, 0 ≤ f e) (e : A) :
    0 ≤ cancel opposite f e := by
  unfold cancel
  split
  · simpa using nonneg e
  · exact sub_nonneg.mpr (min_le_left _ _)

omit [Fintype A] in
theorem cancel_le (opposite : A → A) (f : A → ℤ) (nonneg : ∀ e, 0 ≤ f e) (e : A) :
    cancel opposite f e ≤ f e := by
  unfold cancel
  split
  · simp
  · exact sub_le_self _ (le_min (nonneg e) (nonneg (opposite e)))

omit [Fintype A] in
theorem cancel_one_zero {opposite : A → A} (inv : Function.Involutive opposite) (f : A → ℤ)
    {e : A} (different : opposite e ≠ e) : cancel opposite f e = 0 ∨ cancel opposite f (opposite e) = 0 := by
  have different' : e ≠ opposite e := Ne.symm different
  unfold cancel
  simp only [inv e, different, different', if_false]
  rcases le_total (f e) (f (opposite e)) with h | h
  · left
    simp [min_eq_left h]
  · right
    simp [min_eq_left h]

/-- Cancellation of pairs of oppositely directed arcs preserves net flow. -/
theorem net_cancel (D : DirectedNetwork V A) {opposite : A → A} (inv : Function.Involutive opposite)
    (oppositeEndpoints : ∀ e, opposite e ≠ e →
      D.tail (opposite e) = D.head e ∧ D.head (opposite e) = D.tail e)
    (f : A → ℤ) (v : V) : D.net (cancel opposite f) v = D.net f v := by
  let removed (e : A) := if opposite e = e then (0 : ℤ) else min (f e) (f (opposite e))
  change D.net (fun e => f e - removed e) v = _
  rw [D.net_sub]
  suffices D.net removed v = 0 by omega
  let term (e : A) := coefficient (D.tail e) (D.head e) v * removed e
  have flip (e : A) : term (opposite e) = -term e := by
    by_cases h : opposite e = e
    · simp [term, removed, h]
    · have h' : e ≠ opposite e := Ne.symm h
      obtain ⟨hl, hr⟩ := oppositeEndpoints e h
      simp only [term, hl, hr, removed, h, h', if_false, inv e]
      rw [min_comm (f (opposite e)) (f e)]
      unfold coefficient
      ring
  let perm : A ≃ A := ⟨opposite, opposite, inv, inv⟩
  have sums := perm.sum_comp term
  change (∑ e, term (opposite e)) = ∑ e, term e at sums
  simp only [flip, sum_neg_distrib] at sums
  change (∑ e, term e) = 0
  omega

/-- Removing the return arc of a circulation yields a source-to-sink flow. -/
theorem net_remove_return (D : DirectedNetwork V A) (f : A → ℤ) (a : A)
    (h : ∀ v, D.net f v = 0) (v : V) :
    D.net (Function.update f a 0) v = coefficient (D.head a) (D.tail a) v * f a := by
  have update : Function.update f a 0 = fun e => f e - if e = a then f a else 0 := by
    funext e
    by_cases he : e = a
    · subst e
      simp
    · simp [he]
  rw [update, D.net_sub, h]
  simp [net, mul_ite, coefficient]
  ring

omit [DecidableEq A] in
/-- A nonnegative circulation is zero on arcs leaving a vertex that receives
no positive flow, and dually on arcs entering a vertex with no positive outflow. -/
theorem zero_at_source (D : DirectedNetwork V A) {f : A → ℤ} {s : V}
    (h : D.net f s = 0) (nonneg : ∀ e, 0 ≤ f e) (noIn : ∀ e, D.head e = s → f e = 0)
    {a : A} (ha : D.tail a = s) : f a = 0 := by
  have cut := D.sum_net_cut f {s}
  simp only [sum_singleton, h, mem_singleton] at cut
  have zeroIn : (∑ e, if D.head e = s ∧ D.tail e ≠ s then f e else 0) = 0 := by
    apply sum_eq_zero
    intro e _
    split
    · rename_i he
      exact noIn e he.1
    · rfl
  rw [zeroIn, sub_zero] at cut
  by_cases same : D.head a = s
  · exact noIn a same
  · have le := single_le_sum (f := fun e => if D.tail e = s ∧ D.head e ≠ s then f e else 0)
        (fun e _ => by split <;> first | exact nonneg e | exact le_rfl) (mem_univ a)
    simp [ha, same, ← cut] at le
    exact le_antisymm le (nonneg a)

omit [DecidableEq A] in
theorem zero_at_sink (D : DirectedNetwork V A) {f : A → ℤ} {t : V}
    (h : D.net f t = 0) (nonneg : ∀ e, 0 ≤ f e) (noOut : ∀ e, D.tail e = t → f e = 0)
    {a : A} (ha : D.head a = t) : f a = 0 := by
  let reverse : DirectedNetwork V A := ⟨D.head, D.tail⟩
  have balance : reverse.net f t = 0 := by
    have eq (e : A) : coefficient (D.head e) (D.tail e) t * f e =
        -(coefficient (D.tail e) (D.head e) t * f e) := by
      unfold coefficient
      ring
    simp only [net, reverse, eq, sum_neg_distrib]
    change -D.net f t = 0
    simp [h]
  exact reverse.zero_at_source balance nonneg noOut ha

omit [Fintype A] in
/-- A used arc contributes at least one unit to the path sum. -/
theorem one_le_use {I : Type*} [Fintype I] {s t : V} (paths : I → D.ForwardPath s t)
    {i : I} {e : A} (he : e ∈ (paths i).2.arcs) :
    1 ≤ ∑ j, if e ∈ (paths j).2.arcs then (1 : ℤ) else 0 := by
  have h := single_le_sum (f := fun j => if e ∈ (paths j).2.arcs then (1 : ℤ) else 0)
    (fun j _ => by split <;> omega) (mem_univ i)
  simpa only [he, if_true] using h

omit [Fintype A] in
/-- Two distinct paths using the same arc contribute at least two units. -/
theorem two_le_use {I : Type*} [Fintype I] {s t : V} (paths : I → D.ForwardPath s t)
    {i j : I} {e : A} (different : i ≠ j) (hi : e ∈ (paths i).2.arcs) (hj : e ∈ (paths j).2.arcs) :
    2 ≤ ∑ k, if e ∈ (paths k).2.arcs then (1 : ℤ) else 0 := by
  classical
  let unit (k : I) := if e ∈ (paths k).2.arcs then (1 : ℤ) else 0
  have h := single_le_sum (s := univ.erase i) (f := unit)
    (fun k _ => by unfold unit; split <;> omega) (mem_erase.mpr ⟨different.symm, mem_univ j⟩)
  have split := sum_erase_add univ unit (mem_univ i)
  have h₁ : unit i = 1 := if_pos hi
  have h₂ : unit j = 1 := if_pos hj
  change 2 ≤ ∑ k, unit k
  omega

end ImmersionAssembly.DirectedNetwork
