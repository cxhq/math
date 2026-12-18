import Mathlib

namespace ImmersionAssembly

open Finset

noncomputable section

/-- Complete a partial injective colouring with ordinary paths. -/
theorem complete_partial_colouring {I C : Type*} [Fintype I] [Fintype C] (wire : I → Prop)
    [Fintype {i // wire i}] (used : {i // wire i} ↪ C) (enough : Fintype.card C ≤ Fintype.card I) :
    ∃ colour : I → Option C, (∀ i : {i // wire i}, colour i = some (used i)) ∧
      ∀ c, ∃! i, colour i = some c := by
  classical
  let usedColours := Set.range used
  let missing := {c : C // c ∉ usedColours}
  let ordinary := {i : I // ¬wire i}
  let _ := Fintype.ofFinite (↑usedColours)
  let _ := Fintype.ofFinite missing
  let _ := Fintype.ofFinite ordinary
  let eq : {i // wire i} ≃ ↑usedColours := Equiv.ofInjective used used.injective
  have cards := Fintype.card_congr eq
  have c1 : Fintype.card missing = Fintype.card C - Fintype.card (↑usedColours) :=
    Fintype.card_subtype_compl (· ∈ usedColours)
  have c2 : Fintype.card ordinary = Fintype.card I - Fintype.card {i // wire i} :=
    Fintype.card_subtype_compl wire
  obtain ⟨fill⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card missing ≤ Fintype.card ordinary by omega)
  let owner (c : C) : I := if h : c ∈ usedColours then (eq.symm ⟨c, h⟩).val else (fill ⟨c, h⟩).val
  have owner_used (i : {i // wire i}) : owner (used i) = i := by
    change (if h : used i ∈ usedColours then (eq.symm ⟨used i, h⟩).val else _) = _
    rw [dif_pos (Set.mem_range_self i)]
    exact congrArg Subtype.val (eq.symm_apply_apply i)
  have inj : Function.Injective owner := by
    intro a b same
    by_cases ha : a ∈ usedColours <;> by_cases hb : b ∈ usedColours
    · have h : eq.symm ⟨a, ha⟩ = eq.symm ⟨b, hb⟩ := Subtype.ext (by simpa [owner, ha, hb] using same)
      exact congrArg Subtype.val (eq.symm.injective h)
    · have h : (eq.symm ⟨a, ha⟩).val = (fill ⟨b, hb⟩).val := by simpa [owner, ha, hb] using same
      exact ((fill ⟨b, hb⟩).property (h ▸ (eq.symm ⟨a, ha⟩).property)).elim
    · have h : (fill ⟨a, ha⟩).val = (eq.symm ⟨b, hb⟩).val := by simpa [owner, ha, hb] using same
      exact ((fill ⟨a, ha⟩).property (h.symm ▸ (eq.symm ⟨b, hb⟩).property)).elim
    · have h : fill ⟨a, ha⟩ = fill ⟨b, hb⟩ := Subtype.ext (by simpa [owner, ha, hb] using same)
      exact congrArg Subtype.val (fill.injective h)
  let paint (i : I) := if h : ∃ c, owner c = i then some h.choose else none
  have chosen (c : C) : paint (owner c) = some c := by
    have h : ∃ c', owner c' = owner c := ⟨c, rfl⟩
    unfold paint
    rw [dif_pos h]
    exact congrArg some (inj h.choose_spec)
  refine ⟨paint, fun i => owner_used i ▸ chosen (used i), ?_⟩
  intro c
  refine ⟨owner c, chosen c, ?_⟩
  intro i hi
  unfold paint at hi
  split at hi
  · rename_i h
    obtain rfl := Option.some.inj hi
    exact h.choose_spec.symm
  · contradiction

/-- A path is a wire path when it has a wire endpoint on either side. -/
def HasWire {I W : Type*} (left right : I → Option W) (i : I) : Prop :=
  left i ≠ none ∨ right i ≠ none

instance {I W : Type*} (left right : I → Option W) (i : I) : Decidable (HasWire left right i) := by
  cases hl : left i with
  | some _ => exact isTrue (by simp [HasWire, hl])
  | none =>
    cases hr : right i with
    | none => exact isFalse (by simp [HasWire, hl, hr])
    | some _ => exact isTrue (by simp [HasWire, hr])

/-- The wire paths in a band can be charged injectively to its left and right
wire sets, using the left endpoint whenever it is a wire. -/
theorem wire_load_bound {I W : Type*} [Fintype I] {n : ℕ} (band : I → Fin n)
    (left right : I → Option W) (k : Fin n) (leftWires rightWires : Finset W)
    (leftIn : ∀ ⦃i w⦄, band i = k → left i = some w → w ∈ leftWires)
    (rightIn : ∀ ⦃i w⦄, band i = k → right i = some w → w ∈ rightWires)
    (uniqueLeft : ∀ ⦃i j w⦄, band i = band j → left i = some w → left j = some w → i = j)
    (uniqueRight : ∀ ⦃i j w⦄, band i = band j → right i = some w → right j = some w → i = j) :
    (univ.filter (fun i => band i = k ∧ HasWire left right i)).card ≤ leftWires.card + rightWires.card := by
  classical
  let layer := univ.filter (fun i => band i = k ∧ HasWire left right i)
  have atBand (i : layer) : band i.val = k := (mem_filter.mp i.property).2.1
  have atWire (i : layer) : HasWire left right i.val := (mem_filter.mp i.property).2.2
  have rightExists (i : layer) (h : ¬∃ w, left i.val = some w) : ∃ w, right i.val = some w := by
    have hl : left i.val = none := by
      cases eq : left i.val with
      | none => rfl
      | some w => exact (h ⟨w, eq⟩).elim
    cases hr : right i.val with
    | none => exact (by simpa [HasWire, hl, hr] using atWire i)
    | some w => exact ⟨w, rfl⟩
  let assign (i : layer) : (leftWires : Finset W) ⊕ (rightWires : Finset W) :=
    if h : ∃ w, left i.val = some w then .inl ⟨h.choose, leftIn (atBand i) h.choose_spec⟩
    else .inr ⟨(rightExists i h).choose, rightIn (atBand i) (rightExists i h).choose_spec⟩
  have chooseLeft (i : layer) {w : W} (h : left i.val = some w) :
      assign i = .inl ⟨w, leftIn (atBand i) h⟩ := by
    have he : ∃ w, left i.val = some w := ⟨w, h⟩
    unfold assign
    rw [dif_pos he]
    exact congrArg Sum.inl (Subtype.ext (Option.some.inj (he.choose_spec.symm.trans h)))
  have chooseRight (i : layer) {w : W} (h : left i.val = none) (hr : right i.val = some w) :
      assign i = .inr ⟨w, rightIn (atBand i) hr⟩ := by
    have hn : ¬∃ w, left i.val = some w := by simp [h]
    unfold assign
    rw [dif_neg hn]
    exact congrArg Sum.inr (Subtype.ext (Option.some.inj ((rightExists i hn).choose_spec.symm.trans hr)))
  have inj : Function.Injective assign := by
    intro i j eq
    have bands := (atBand i).trans (atBand j).symm
    cases hi : left i.val with
    | some p =>
      rw [chooseLeft i hi] at eq
      cases hj : left j.val with
      | some q =>
        rw [chooseLeft j hj] at eq
        obtain rfl : p = q := congrArg Subtype.val (Sum.inl.inj eq)
        exact Subtype.ext (uniqueLeft bands hi hj)
      | none =>
        cases hj' : right j.val with
        | some q => rw [chooseRight j hj hj'] at eq; cases eq
        | none => exact (by simpa [HasWire, hj, hj'] using atWire j)
    | none =>
      cases hi' : right i.val with
      | none => exact (by simpa [HasWire, hi, hi'] using atWire i)
      | some p =>
        rw [chooseRight i hi hi'] at eq
        cases hj : left j.val with
        | some q => rw [chooseLeft j hj] at eq; cases eq
        | none =>
          cases hj' : right j.val with
          | none => exact (by simpa [HasWire, hj, hj'] using atWire j)
          | some q =>
            rw [chooseRight j hj hj'] at eq
            obtain rfl : p = q := congrArg Subtype.val (Sum.inr.inj eq)
            exact Subtype.ext (uniqueRight bands hi' hj')
  simpa only [Fintype.card_sum, Fintype.card_coe] using Fintype.card_le_of_injective assign inj

/-- In neighbouring bands the paths of one colour have the same wire endpoint,
or both meet the common site. Coverage on both sides forces every such pair
to agree even when only one endpoint is initially known to be a wire. -/
theorem adjacent_colour_endpoints {I W : Type*} {n b : ℕ}
    (band : I → Fin n) (left right : I → Option W) (paint : I → Option (Fin b))
    (once : ∀ k c, ∃! i, band i = k ∧ paint i = some c)
    (linked : ∀ ⦃i j w⦄, (band j : ℕ) = (band i : ℕ) + 1 → right i = some w → left j = some w →
      paint i = paint j)
    (coverLeft : ∀ ⦃i⦄ (k : Fin n) ⦃w⦄,
      (k : ℕ) = (band i : ℕ) + 1 → right i = some w → ∃ j, band j = k ∧ left j = some w)
    (coverRight : ∀ ⦃j⦄ (k : Fin n) ⦃w⦄,
      (band j : ℕ) = (k : ℕ) + 1 → left j = some w → ∃ i, band i = k ∧ right i = some w)
    {i j : I} (adjacent : (band j : ℕ) = (band i : ℕ) + 1) {c : Fin b}
    (hi : paint i = some c) (hj : paint j = some c) : right i = left j := by
  have unique {a a' : I} (same : band a = band a') (h₁ : paint a = some c) (h₂ : paint a' = some c) :
      a = a' := by
    obtain ⟨_, _, sole⟩ := once (band a') c
    exact (sole a ⟨same, h₁⟩).trans (sole a' ⟨rfl, h₂⟩).symm
  cases hr : right i with
  | some w =>
    obtain ⟨j', k, hw⟩ := coverLeft (band j) adjacent hr
    have aligned : (band j' : ℕ) = (band i : ℕ) + 1 := k ▸ adjacent
    have same := unique k ((linked aligned hr hw).symm.trans hi) hj
    exact (same ▸ hw).symm
  | none =>
    cases hl : left j with
    | none => rfl
    | some w =>
      obtain ⟨i', k, hw⟩ := coverRight (band i) adjacent hl
      have aligned : (band j : ℕ) = (band i' : ℕ) + 1 := k ▸ adjacent
      have same := unique k ((linked aligned hw hl).trans hj) hi
      rw [same, hr] at hw
      contradiction

end

private theorem extend_partial_colours {A C : Type*} [Fintype C]
    {P R : A → Prop} [Fintype {a // R a}] (subset : ∀ a, P a → R a)
    (used : {a // P a} ↪ C) (bound : Fintype.card {a // R a} ≤ Fintype.card C) :
    ∃ full : {a // R a} ↪ C, ∀ a : {a // P a}, full ⟨a.val, subset _ a.property⟩ = used a := by
  classical
  let assigned := Set.range used
  let _ : Fintype assigned := Fintype.ofFinite _
  let eq := Equiv.ofInjective used used.injective
  let reverse : assigned ↪ {a // R a} :=
    eq.symm.toEmbedding.trans ⟨fun a => ⟨a.val, subset _ a.property⟩,
      fun a b he => Subtype.ext (congrArg (fun z : {a // R a} => z.val) he)⟩
  obtain ⟨paint, agrees, once⟩ := complete_partial_colouring (· ∈ assigned) reverse bound
  let full (a : {a // R a}) := (once a).exists.choose
  have specs (a : {a // R a}) : paint (full a) = some a := (once a).exists.choose_spec
  refine ⟨⟨full, ?_⟩, ?_⟩
  · intro a b eq
    exact Option.some.inj ((specs a).symm.trans (eq ▸ specs b))
  · intro a
    have eqPaint := agrees ⟨used a, Set.mem_range_self a⟩
    have eq' : reverse ⟨used a, Set.mem_range_self a⟩ = ⟨a.val, subset _ a.property⟩ :=
      congrArg (fun x : {a // P a} => (⟨x.val, subset _ x.property⟩ : {a // R a}))
        (eq.symm_apply_apply a)
    rw [eq'] at eqPaint
    exact (once ⟨a.val, subset _ a.property⟩).unique (specs _) eqPaint

/-- Inherit the colours on the incoming paths, colour the remaining
wire paths injectively, and fill the remaining colours with ordinary paths.
The induction fixes all previous bands before assigning the current band. -/
theorem colour_run_paths_left_to_right {I W : Type*} [Fintype I] {n b : ℕ}
    (band : I → Fin n) (left right : I → Option W)
    (uniqueLeft : ∀ ⦃i j w⦄, band i = band j → left i = some w → left j = some w → i = j)
    (uniqueRight : ∀ ⦃i j w⦄, band i = band j → right i = some w → right j = some w → i = j)
    (large : ∀ k : Fin n, (univ.filter (fun i => band i = k)).card ≥ b)
    (load : ∀ k : Fin n,
      (univ.filter (fun i => band i = k ∧ HasWire left right i) |>.card) ≤ b) :
    ∃ paint : I → Option (Fin b),
      (∀ k c, ∃! i, band i = k ∧ paint i = some c) ∧
      (∀ i, HasWire left right i → ∃ c, paint i = some c) ∧
      (∀ ⦃i j w⦄, (band j : ℕ) = (band i : ℕ) + 1 → right i = some w → left j = some w →
        paint i = paint j) := by
  classical
  let Linked (i j : I) := (band j).val = (band i).val + 1 ∧ ∃ w, right i = some w ∧ left j = some w
  let Done (k : ℕ) (paint : I → Option (Fin b)) :=
    (∀ s : Fin n, s.val < k → ∀ c, ∃! i, band i = s ∧ paint i = some c) ∧
    (∀ i, (band i).val < k → HasWire left right i → ∃ c, paint i = some c) ∧
    (∀ i j, (band j).val < k → Linked i j → paint i = paint j)
  have all (k : ℕ) (hk : k ≤ n) : ∃ paint, Done k paint := by
    induction k with
    | zero =>
      exact ⟨fun _ => none, fun _ h => (Nat.not_lt_zero _ h).elim,
        fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨old, once, onWire, linked⟩ := ih (by omega)
      let s : Fin n := ⟨k, hk⟩
      let Layer := {i : I // band i = s}
      let _ : Fintype Layer := Fintype.ofFinite _
      let wire (v : Layer) := HasWire left right v.val
      let _ : Fintype {v // wire v} := Fintype.ofFinite _
      let hasPredecessor (v : Layer) := ∃ i, Linked i v.val
      have wireOf (v : Layer) (h : hasPredecessor v) : wire v := by
        obtain ⟨i, _, w, _, hw⟩ := h
        exact Or.inl (by simp [hw])
      have predecessorColour (v : {v : Layer // hasPredecessor v}) :
          ∃ c, old v.property.choose = some c := by
        obtain ⟨next, w, hr, _⟩ := v.property.choose_spec
        have where' : (band v.val.val).val = k := congrArg Fin.val v.val.property
        exact onWire _ (by omega) (Or.inr (by simp [hr]))
      have predecessor_unique {i j : I} (v : Layer) (hi : Linked i v.val) (hj : Linked j v.val) : i = j := by
        obtain ⟨eqi, wi, hri, hli⟩ := hi
        obtain ⟨eqj, wj, hrj, hlj⟩ := hj
        have eq : wi = wj := Option.some.inj (hli.symm.trans hlj)
        exact uniqueRight (Fin.ext (by omega)) hri (eq.symm ▸ hrj)
      let inherited : {v : Layer // hasPredecessor v} ↪ Fin b :=
        ⟨fun v => (predecessorColour v).choose, by
          intro v v' eq
          obtain ⟨loc, w, hr, hl⟩ := v.property.choose_spec
          obtain ⟨loc', w', hr', hl'⟩ := v'.property.choose_spec
          have together : band v.property.choose = band v'.property.choose := by
            have same : (band v.val.val).val = (band v'.val.val).val :=
              congrArg Fin.val (v.val.property.trans v'.val.property.symm)
            exact Fin.ext (by omega)
          have colour : old v'.property.choose = some (predecessorColour v).choose :=
            (predecessorColour v').choose_spec.trans (congrArg some eq.symm)
          have indexLess : (band v.property.choose).val < k := by
            have := congrArg Fin.val v.val.property
            change (band v.val.val).val = k at this
            omega
          obtain ⟨_, _, sole⟩ := once (band v.property.choose) indexLess (predecessorColour v).choose
          have same := (sole _ ⟨rfl, (predecessorColour v).choose_spec⟩).trans
            (sole _ ⟨together.symm, colour⟩).symm
          have nameEq : w = w' := Option.some.inj (hr.symm.trans (same.symm ▸ hr'))
          exact Subtype.ext (Subtype.ext (uniqueLeft (v.val.property.trans v'.val.property.symm)
            hl (nameEq.symm ▸ hl')))⟩
      have width : Fintype.card {v // wire v} ≤ Fintype.card (Fin b) := by
        let eqv : {v // wire v} ≃ {i : I // band i = s ∧ HasWire left right i} :=
          ⟨fun v => ⟨v.val.val, v.val.property, v.property⟩,
            fun i => ⟨⟨i.val, i.property.1⟩, i.property.2⟩, fun _ => rfl, fun _ => rfl⟩
        rw [Fintype.card_congr eqv, Fintype.card_subtype, Fintype.card_fin]
        exact load s
      obtain ⟨wireColour, keeps⟩ := extend_partial_colours wireOf inherited width
      have enough : Fintype.card (Fin b) ≤ Fintype.card Layer := by
        rw [Fintype.card_fin, Fintype.card_subtype]
        exact large s
      obtain ⟨new, paintWires, complete⟩ := complete_partial_colouring wire wireColour enough
      let paint (v : I) := if hv : band v = s then new ⟨v, hv⟩ else old v
      have previous (v : I) (bv : (band v).val < k) : paint v = old v :=
        dif_neg (fun h => (Nat.ne_of_lt bv) (congrArg Fin.val h))
      refine ⟨paint, ?_, ?_, ?_⟩
      · intro t ht c
        by_cases eq : t = s
        · subst t
          obtain ⟨a, ha, sole⟩ := complete c
          refine ⟨a.val, ⟨a.property, (dif_pos a.property).trans ha⟩, ?_⟩
          intro j hj
          exact congrArg Subtype.val (sole ⟨j, hj.1⟩ ((dif_pos hj.1).symm.trans hj.2))
        · have bt : t.val < k := by
            have : t.val ≠ k := fun he => eq (Fin.ext he)
            omega
          obtain ⟨a, ha, sole⟩ := once t bt c
          have ba : (band a).val < k := ha.1.symm ▸ bt
          refine ⟨a, ⟨ha.1, (previous a ba).trans ha.2⟩, ?_⟩
          intro j hj
          have bj : (band j).val < k := hj.1.symm ▸ bt
          exact sole j ⟨hj.1, (previous j bj).symm.trans hj.2⟩
      · intro v hv hw
        by_cases eq : band v = s
        · exact ⟨_, (dif_pos eq).trans (paintWires ⟨⟨v, eq⟩, hw⟩)⟩
        · have lt : (band v).val < k := by
            have : (band v).val ≠ k := fun he => eq (Fin.ext he)
            omega
          obtain ⟨c, hc⟩ := onWire v lt hw
          exact ⟨c, (previous v lt).trans hc⟩
      · intro i j hj link
        have bi := link.1
        have hit : (band i).val < k := by omega
        rw [previous i hit]
        by_cases eq : band j = s
        · let v : {v : Layer // hasPredecessor v} := ⟨⟨j, eq⟩, i, link⟩
          have inherit := (paintWires ⟨v.val, wireOf v.val v.property⟩).trans
            (congrArg some (keeps v))
          have parent : v.property.choose = i :=
            predecessor_unique v.val v.property.choose_spec link
          have atPaint : paint j = new v.val := dif_pos eq
          exact (congrArg old parent).symm.trans
            ((predecessorColour v).choose_spec.trans (inherit.symm.trans atPaint.symm))
        · have lt : (band j).val < k := by
            have : (band j).val ≠ k := fun he => eq (Fin.ext he)
            omega
          exact (linked i j lt link).trans (previous j lt).symm
  obtain ⟨paint, once, onWire, linked⟩ := all n le_rfl
  exact ⟨paint, fun s => once s s.isLt, fun v => onWire v (band v).isLt,
    fun {i j w} eq hr hl => linked i j (band j).isLt ⟨eq, w, hr, hl⟩⟩

end ImmersionAssembly
