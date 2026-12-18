import Mathlib

namespace ImmersionAssembly

open Finset

/-- A finite network may have parallel arcs, each with its own identity. -/
structure DirectedNetwork (V A : Type*) where
  tail : A → V
  head : A → V

namespace DirectedNetwork

variable {V A : Type*} [DecidableEq V] (D : DirectedNetwork V A)

/-- Each arc has a forward and a backward residual direction. -/
def start (a : A × Bool) : V := if a.2 then D.tail a.1 else D.head a.1

def finish (a : A × Bool) : V := if a.2 then D.head a.1 else D.tail a.1

/-- A simple directed path indexed by its start, finish, and vertex set. -/
inductive DirectedPath (usable : A × Bool → Prop) : V → V → Finset V → Type _
  | nil (v : V) : DirectedPath usable v v {v}
  | cons (a : A × Bool) {v : V} {S : Finset V}
      (p : DirectedPath usable (D.finish a) v S) (h : usable a) (fresh : D.start a ∉ S) :
      DirectedPath usable (D.start a) v (insert (D.start a) S)

namespace DirectedPath

variable {D} {usable : A × Bool → Prop} {u v : V} {S : Finset V}

theorem start_mem (p : D.DirectedPath usable u v S) : u ∈ S := by
  cases p <;> simp

theorem finish_mem (p : D.DirectedPath usable u v S) : v ∈ S := by
  induction p with
  | nil => simp
  | cons _ _ _ _ ih => exact mem_insert_of_mem ih

theorem suffix (p : D.DirectedPath usable u v S) {w : V} (hw : w ∈ S) :
    ∃ T, T ⊆ S ∧ Nonempty (D.DirectedPath usable w v T) := by
  induction p with
  | nil v =>
    obtain rfl := mem_singleton.mp hw
    exact ⟨_, Subset.rfl, ⟨.nil _⟩⟩
  | @cons a v S p ha fresh ih =>
    rcases mem_insert.mp hw with rfl | hw
    · exact ⟨_, Subset.rfl, ⟨.cons a p ha fresh⟩⟩
    · obtain ⟨T, hT, r⟩ := ih hw
      exact ⟨T, hT.trans (subset_insert _ _), r⟩

end DirectedPath

/-- A vertex reached along usable residual arcs can be reached by a simple path. -/
theorem exists_directedPath {usable : A × Bool → Prop} {u v : V}
    (r : Relation.ReflTransGen (fun x y => ∃ a, usable a ∧ D.start a = x ∧ D.finish a = y) u v) :
    ∃ S, Nonempty (D.DirectedPath usable u v S) := by
  induction r using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨{v}, ⟨.nil v⟩⟩
  | head h _ ih =>
    obtain ⟨a, ha, rfl, rfl⟩ := h
    obtain ⟨S, ⟨p⟩⟩ := ih
    by_cases h : D.start a ∈ S
    · obtain ⟨T, _, p⟩ := p.suffix h
      exact ⟨T, p⟩
    · exact ⟨_, ⟨.cons a p ha h⟩⟩

/-- The contribution of a directed unit from `u` to `w` to the net outflow at `v`. -/
def coefficient (u w v : V) : ℤ :=
  (if u = v then 1 else 0) - (if w = v then 1 else 0)

@[simp] theorem coefficient_self (u v : V) : coefficient u u v = 0 := by
  simp [coefficient]

theorem coefficient_add (u w x v : V) :
    coefficient u w v + coefficient w x v = coefficient u x v := by
  simp only [coefficient]
  ring

variable [Fintype A]

/-- Net outflow at a vertex. -/
def net (f : A → ℤ) (v : V) : ℤ :=
  ∑ e, coefficient (D.tail e) (D.head e) v * f e

/-- Integral values confined to their arc's lower and upper bounds. -/
def Within (lower upper f : A → ℤ) : Prop := ∀ a, lower a ≤ f a ∧ f a ≤ upper a

/-- The arc can carry one more unit in the specified residual direction. -/
def residual (lower upper f : A → ℤ) (a : A × Bool) : Prop :=
  if a.2 then f a.1 < upper a.1 else lower a.1 < f a.1

variable [DecidableEq A]

private def stepValue (f : A → ℤ) (a : A × Bool) (e : A) : ℤ :=
  f e + if e = a.1 then (if a.2 then 1 else -1) else 0

private theorem net_stepValue (f : A → ℤ) (a : A × Bool) (v : V) :
    D.net (stepValue f a) v = D.net f v + coefficient (D.start a) (D.finish a) v := by
  unfold net stepValue
  simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  obtain ⟨e, b⟩ := a
  cases b <;> simp [start, finish, coefficient]

/-- A residual path transfers one unit from start to finish and changes only arcs
with both endpoints on the path. -/
theorem DirectedPath.transfer {lower upper f : A → ℤ} (hf : Within lower upper f)
    {u v : V} {S : Finset V} (p : D.DirectedPath (residual lower upper f) u v S) :
    ∃ g, Within lower upper g ∧
      (∀ w, D.net g w = D.net f w + coefficient u v w) ∧
      (∀ e, D.tail e ∉ S ∨ D.head e ∉ S → g e = f e) := by
  induction p with
  | nil x => exact ⟨f, hf, by simp, fun _ _ => rfl⟩
  | @cons a v S p ha fresh ih =>
    obtain ⟨g, hg, hnet, unchanged⟩ := ih
    have old : g a.1 = f a.1 := unchanged a.1 (by
      have h := fresh
      cases ha' : a.2 <;> simp [start, ha'] at h
      · exact Or.inr h
      · exact Or.inl h)
    refine ⟨stepValue g a, ?_, ?_, ?_⟩
    · intro e
      by_cases he : e = a.1
      · subst e
        have bound := hf a.1
        rw [stepValue, old, if_pos rfl]
        unfold residual at ha
        split at ha <;> simp_all <;> omega
      · simpa [stepValue, he] using hg e
    · intro w
      rw [net_stepValue, hnet, add_right_comm, add_assoc, coefficient_add]
    · intro e he
      have noOld : D.tail e ∉ S ∨ D.head e ∉ S := he.imp
        (fun h h' => h (mem_insert_of_mem h')) (fun h h' => h (mem_insert_of_mem h'))
      have ne : e ≠ a.1 := by
        intro eq
        subst e
        have h1 : D.start a ∈ insert (D.start a) S := mem_insert_self _ _
        have h2 : D.finish a ∈ insert (D.start a) S := mem_insert_of_mem p.start_mem
        cases h : a.2 <;> simp only [start, finish, h, Bool.false_eq_true, if_false, if_true] at h1 h2 he
        · exact he.elim (fun h => h h2) (fun h => h h1)
        · exact he.elim (fun h => h h1) (fun h => h h2)
      simp [stepValue, ne, unchanged e noOld]

variable [Fintype V]

omit [DecidableEq A] [Fintype V] in
/-- Net flow out of a set counts exactly its outgoing flow minus its incoming flow. -/
theorem sum_net_cut (f : A → ℤ) (S : Finset V) :
    ∑ v ∈ S, D.net f v =
      (∑ e, if D.tail e ∈ S ∧ D.head e ∉ S then f e else 0) -
      ∑ e, if D.head e ∈ S ∧ D.tail e ∉ S then f e else 0 := by
  unfold net
  rw [sum_comm, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  rw [← sum_mul]
  simp only [coefficient, sum_sub_distrib]
  by_cases ht : D.tail e ∈ S <;> by_cases hh : D.head e ∈ S <;> simp [ht, hh]

omit [DecidableEq A] in
@[simp] theorem sum_net (f : A → ℤ) : ∑ v, D.net f v = 0 := by
  rw [D.sum_net_cut]
  simp

/-- The lower-bound condition on the arcs entering and leaving a set of vertices. -/
def CutCondition (lower upper : A → ℤ) : Prop :=
  ∀ S : Finset V,
    (∑ e, if D.head e ∈ S ∧ D.tail e ∉ S then lower e else 0) ≤
      ∑ e, if D.tail e ∈ S ∧ D.head e ∉ S then upper e else 0

/-- A circulation respects the bounds and has net outflow zero at every vertex. -/
def Circulation (lower upper f : A → ℤ) : Prop :=
  Within lower upper f ∧ ∀ v, D.net f v = 0

omit [DecidableEq A] [Fintype V] in
/-- Necessity of the lower-bound cut condition. -/
theorem Circulation.cutCondition {lower upper f : A → ℤ} (h : D.Circulation lower upper f) :
    D.CutCondition lower upper := by
  intro S
  have balanced : ∑ v ∈ S, D.net f v = 0 := by simp [h.2]
  rw [D.sum_net_cut] at balanced
  refine le_trans (sum_le_sum (fun e _ => ?_)) (le_trans (le_of_eq (sub_eq_zero.mp balanced).symm)
    (sum_le_sum (fun e _ => ?_)))
  · split
    · exact (h.1 e).1
    · exact le_rfl
  · split
    · exact (h.1 e).2
    · exact le_rfl

/-- Hoffman's integral circulation theorem for an arc-indexed finite network. -/
theorem exists_circulation {lower upper : A → ℤ} (bounds : ∀ a, lower a ≤ upper a)
    (cuts : D.CutCondition lower upper) : ∃ f, D.Circulation lower upper f := by
  classical
  let cost (f : A → ℤ) := ∑ v, (D.net f v).toNat
  have candidate : ∃ n, ∃ f, Within lower upper f ∧ cost f = n :=
    ⟨cost lower, lower, fun a => ⟨le_rfl, bounds a⟩, rfl⟩
  obtain ⟨f, hf, hmin⟩ := Nat.find_spec candidate
  refine ⟨f, hf, ?_⟩
  by_contra! h
  obtain ⟨w, hw⟩ := h
  have negative : ∃ u, D.net f u < 0 := by
    by_contra! hn
    have hs := sum_pos' (fun v _ => hn v) ⟨w, mem_univ w, lt_of_le_of_ne (hn w) (Ne.symm hw)⟩
    rw [D.sum_net] at hs
    exact (lt_irrefl _ hs)
  obtain ⟨u, hu⟩ := negative
  let usable := residual lower upper f
  let step (x y : V) := ∃ a, usable a ∧ D.start a = x ∧ D.finish a = y
  let S := univ.filter (Relation.ReflTransGen step u)
  have hmem {v : V} : v ∈ S ↔ Relation.ReflTransGen step u v := by simp [S]
  have huS : u ∈ S := hmem.mpr .refl
  have closed {a : A × Bool} (hr : usable a) (hs : D.start a ∈ S) : D.finish a ∈ S :=
    hmem.mpr ((hmem.mp hs).tail ⟨a, hr, rfl, rfl⟩)
  have positive : ∃ v ∈ S, 0 < D.net f v := by
    by_contra! hn
    have short := sum_neg' (fun v hv => hn v hv) ⟨u, huS, hu⟩
    rw [D.sum_net_cut] at short
    have outgoing (e : A) (ht : D.tail e ∈ S) (hh : D.head e ∉ S) : f e = upper e := by
      refine le_antisymm (hf e).2 (le_of_not_gt fun h => ?_)
      exact hh (closed (a := (e, true)) h ht)
    have incoming (e : A) (hh : D.head e ∈ S) (ht : D.tail e ∉ S) : f e = lower e := by
      refine le_antisymm (le_of_not_gt fun h => ?_) (hf e).1
      exact ht (closed (a := (e, false)) h hh)
    have outEq : (∑ e, if D.tail e ∈ S ∧ D.head e ∉ S then f e else 0) =
        ∑ e, if D.tail e ∈ S ∧ D.head e ∉ S then upper e else 0 := by
      apply sum_congr rfl
      intro e _
      split
      · rename_i h
        exact outgoing e h.1 h.2
      · rfl
    have inEq : (∑ e, if D.head e ∈ S ∧ D.tail e ∉ S then f e else 0) =
        ∑ e, if D.head e ∈ S ∧ D.tail e ∉ S then lower e else 0 := by
      apply sum_congr rfl
      intro e _
      split
      · rename_i h
        exact incoming e h.1 h.2
      · rfl
    rw [outEq, inEq] at short
    exact (not_lt_of_ge (sub_nonneg.mpr (cuts S))) short
  obtain ⟨v, hv, hp⟩ := positive
  obtain ⟨T, ⟨p⟩⟩ := D.exists_directedPath (hmem.mp hv)
  obtain ⟨g, hg, hnet, _⟩ := DirectedPath.transfer D hf p
  have distinct : u ≠ v := by
    intro eq
    rw [eq] at hu
    omega
  have improve : cost g < cost f := by
    apply sum_lt_sum
    · intro x _
      rw [hnet, coefficient]
      by_cases hx : u = x
      · subst x
        simp [distinct.symm]
        omega
      · simp [hx]
        split <;> omega
    · refine ⟨v, mem_univ v, ?_⟩
      rw [hnet, coefficient]
      simp [distinct]
      omega
  have least := Nat.find_min' candidate (show ∃ g', Within lower upper g' ∧ cost g' = cost g
    from ⟨g, hg, rfl⟩)
  omega

omit [DecidableEq A] [Fintype V] in
/-- The possible values of an arc in an integral circulation have a maximum. -/
theorem exists_maximum {lower upper f : A → ℤ} (hf : D.Circulation lower upper f) (a : A) :
    ∃ g, D.Circulation lower upper g ∧ ∀ h, D.Circulation lower upper h → h a ≤ g a := by
  classical
  let values := (Icc (lower a) (upper a)).filter
    (fun n => ∃ h, D.Circulation lower upper h ∧ h a = n)
  have mem {h : A → ℤ} (hflow : D.Circulation lower upper h) : h a ∈ values :=
    mem_filter.mpr ⟨mem_Icc.mpr (hflow.1 a), ⟨h, hflow, rfl⟩⟩
  obtain ⟨m, hm, largest⟩ := exists_max_image values id ⟨f a, mem hf⟩
  obtain ⟨g, hg, eq⟩ := (mem_filter.mp hm).2
  exact ⟨g, hg, fun h hh => eq ▸ largest (h a) (mem hh)⟩

/-- Raise the flow on the return arc to an unrestricted feasible value. The only
cuts where its raised lower bound enters are the source–sink cuts. Ordinary
arcs entering one of those cuts must have zero lower bound. -/
theorem exists_fixed_return {lower upper f g : A → ℤ} {a : A}
    (hf : D.Circulation lower upper f) (hg : D.Circulation (fun _ => 0) upper g)
    (value : f a ≤ g a)
    (sourceSink : ∀ (S : Finset V), D.head a ∈ S → D.tail a ∉ S →
      ∀ e, e ≠ a → D.head e ∈ S → D.tail e ∉ S → lower e = 0) :
    ∃ h, D.Circulation lower upper h ∧ h a = g a := by
  let lower' := Function.update lower a (g a)
  let upper' := Function.update upper a (g a)
  have hgUpper : ∀ e, g e ≤ upper' e := by
    intro e
    by_cases he : e = a
    · subst e
      simp [upper']
    · simpa [upper', Function.update_of_ne he] using (hg.1 e).2
  have hfUpper : ∀ e, f e ≤ upper' e := by
    intro e
    by_cases he : e = a
    · subst e
      simpa [upper'] using value
    · simpa [upper', Function.update_of_ne he] using (hf.1 e).2
  obtain ⟨h, hh⟩ := D.exists_circulation (lower := lower') (upper := upper') (fun e => by
    by_cases he : e = a
    · subst e
      simp [lower', upper']
    · exact le_trans (by simpa [lower', Function.update_of_ne he] using (hf.1 e).1) (hfUpper e)) (by
    intro S
    by_cases enters : D.head a ∈ S ∧ D.tail a ∉ S
    · have hcut := (Circulation.cutCondition D (lower := g) (upper := upper')
        ⟨fun e => ⟨le_rfl, hgUpper e⟩, hg.2⟩) S
      refine le_trans (sum_le_sum (fun e _ => ?_)) hcut
      split
      · rename_i he
        by_cases eq : e = a
        · subst e
          simp [lower']
        · simpa [lower', Function.update_of_ne eq, sourceSink S enters.1 enters.2 e eq he.1 he.2]
            using (hg.1 e).1
      · exact le_rfl
    · have hcut := (Circulation.cutCondition D (lower := f) (upper := upper')
        ⟨fun e => ⟨le_rfl, hfUpper e⟩, hf.2⟩) S
      refine le_trans (sum_le_sum (fun e _ => ?_)) hcut
      split
      · rename_i he
        have ne : e ≠ a := fun eq => enters (eq ▸ he)
        simpa [lower', Function.update_of_ne ne] using (hf.1 e).1
      · exact le_rfl)
  have eq : h a = g a := le_antisymm (by simpa [upper'] using (hh.1 a).2)
    (by simpa [lower'] using (hh.1 a).1)
  refine ⟨h, ⟨fun e => ?_, hh.2⟩, eq⟩
  by_cases he : e = a
  · subst e
    rw [eq]
    exact ⟨(hf.1 a).1.trans value, (hg.1 a).2⟩
  · simpa [lower', upper', Function.update_of_ne he] using hh.1 e

omit [DecidableEq A] [Fintype V] in
/-- The flow on an entering arc is bounded by the total outgoing cut capacity. -/
theorem Circulation.arc_le_cut {upper f : A → ℤ} (hf : D.Circulation (fun _ => 0) upper f)
    (a : A) (S : Finset V) (enters : D.head a ∈ S ∧ D.tail a ∉ S) :
    f a ≤ ∑ e, if D.tail e ∈ S ∧ D.head e ∉ S then upper e else 0 := by
  have h := (Circulation.cutCondition D (lower := f) (upper := upper)
    ⟨fun e => ⟨le_rfl, (hf.1 e).2⟩, hf.2⟩) S
  have single := single_le_sum (f := fun e => if D.head e ∈ S ∧ D.tail e ∉ S then f e else 0)
    (fun e _ => by split <;> first | exact (hf.1 e).1 | exact le_rfl) (mem_univ a)
  rw [if_pos enters] at single
  exact single.trans h

/-- A maximum return value strictly below the return capacity has a separating
cut with exactly that much outgoing capacity. -/
theorem exists_minimum_cut {upper f : A → ℤ} {a : A}
    (hf : D.Circulation (fun _ => 0) upper f)
    (maximum : ∀ g, D.Circulation (fun _ => 0) upper g → g a ≤ f a)
    (room : f a < upper a) : ∃ S : Finset V, D.head a ∈ S ∧ D.tail a ∉ S ∧
      (∑ e, if D.tail e ∈ S ∧ D.head e ∉ S then upper e else 0) = f a := by
  classical
  let want (e : A) := if e = a then f a + 1 else 0
  have bounds e : want e ≤ upper e := by
    by_cases he : e = a
    · subst e
      simpa [want] using (show f a + 1 ≤ upper a by omega)
    · exact (if_neg he).trans_le ((hf.1 e).1.trans (hf.1 e).2)
  have fail : ¬ D.CutCondition want upper := by
    intro cuts
    obtain ⟨g, hg⟩ := D.exists_circulation bounds cuts
    have gnn e : 0 ≤ g e := by
      refine le_trans ?_ (hg.1 e).1
      unfold want
      split
      · have lb : 0 ≤ f a := (hf.1 a).1
        omega
      · exact le_rfl
    have value := maximum g ⟨fun e => ⟨gnn e, (hg.1 e).2⟩, hg.2⟩
    have low := (hg.1 a).1
    simp only [want, if_pos rfl] at low
    omega
  unfold CutCondition at fail
  push Not at fail
  obtain ⟨S, hS⟩ := fail
  have formula (c : ℤ) : (∑ e, if D.head e ∈ S ∧ D.tail e ∉ S then
      (if e = a then c else 0) else 0) = if D.head a ∈ S ∧ D.tail a ∉ S then c else 0 := by
    have eq (e : A) : (if D.head e ∈ S ∧ D.tail e ∉ S then (if e = a then c else 0) else 0) =
        if e = a then (if D.head a ∈ S ∧ D.tail a ∉ S then c else 0) else 0 := by
      by_cases he : e = a
      · subst e
        simp
      · simp [he]
    simp only [eq, sum_ite_eq', mem_univ, if_true]
  simp only [want, formula] at hS
  have enters : D.head a ∈ S ∧ D.tail a ∉ S := by
    by_contra h
    rw [if_neg h] at hS
    exact (not_lt_of_ge (sum_nonneg (fun e _ => by
      split
      · exact (hf.1 e).1.trans (hf.1 e).2
      · exact le_rfl))) hS
  rw [if_pos enters] at hS
  have bound := (Circulation.cutCondition D (lower := fun e => if e = a then f a else 0)
    (f := f) (upper := upper) ⟨fun e => ⟨by
      by_cases he : e = a
      · subst e
        simp
      · exact (if_neg he).trans_le (hf.1 e).1, (hf.1 e).2⟩, hf.2⟩) S
  rw [formula, if_pos enters] at bound
  exact ⟨S, enters.1, enters.2, by omega⟩

end DirectedNetwork

end ImmersionAssembly
