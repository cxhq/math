import SplittingContraction

/-!
# Splitting at even degree

In a smallest counterexample every nonempty tight shore off the centre is a
singleton. Maximal dangerous shores through a least-degree neighbour then
force a single-edge cut incident with the centre.
-/

namespace ImmersionAssembly.Multigraph
namespace Splitting

open scoped Classical
open Finset

universe u v

variable {V : Type u} {E : Type v} (G : Multigraph V E) [Fintype E] {s : V}

private theorem danger_ports_le (hl : G.Loopless) (even : Even (G.incidenceDegree s))
    {X : Set V} (hX : Dangerous G s X) :
    2 * (ports G s X).card ≤ G.incidenceDegree s := by
  have bal := order_inter_union G X ({s} : Set V)
  have inter : X ∩ ({s} : Set V) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    exact ⟨fun ⟨hx, he⟩ => hX.1 (he ▸ hx), False.elim⟩
  have diff : X \ ({s} : Set V) = X := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
    rintro hx rfl
    exact hX.1 hx
  have diff' : ({s} : Set V) \ X = {s} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
    rintro rfl
    exact hX.1
  have swap : G.between ∅ X ({s} : Set V) = ports G s X := by
    ext e
    simp [or_comm]
  have zero : order G (∅ : Set V) = 0 := by
    change (G.cut ∅ ∅).card = 0
    simp [cut]
  have opp : (X ∪ ({s} : Set V))ᶜ = opposite s X := by
    ext x
    change ¬ (x ∈ X ∨ x = s) ↔ x ≠ s ∧ x ∉ X
    tauto
  have swapCard : edgesBetween G X {s} = (ports G s X).card := congrArg Finset.card swap
  rw [inter, diff, diff', zero, swapCard, ← order_compl G (X ∪ {s}), opp] at bal
  have deg : order G {s} = G.incidenceDegree s := cut_singleton_eq_degree hl s
  have lower := requirement_le_order G s (opposite s X)
  rw [requirement_opposite] at lower
  have excess := surplus_add_requirement G s X
  have := hX.2
  obtain ⟨d, hd⟩ := even
  omega

private theorem covers_not_one (hl : G.Loopless) (positive : 0 < G.incidenceDegree s)
    (even : Even (G.incidenceDegree s)) {X : Set V} (hX : Dangerous G s X) :
    ∃ x, Neighbor G s x ∧ x ∉ X := by
  by_contra! h
  have := ports_all_card G hl h
  have := danger_ports_le G hl even hX
  omega

private theorem covers_not_two (hl : G.Loopless) (even : Even (G.incidenceDegree s))
    {X Y : Set V} {e : E} (heX : e ∈ ports G s X) (heY : e ∈ ports G s Y)
    (hX : Dangerous G s X) (hY : Dangerous G s Y) :
    ∃ x, Neighbor G s x ∧ x ∉ X ∪ Y := by
  by_contra! h
  have all := ports_all_card G hl h
  rw [ports_union] at all
  have add := Finset.card_union_add_card_inter (ports G s X) (ports G s Y)
  have pos := Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨heX, heY⟩⟩
  have := danger_ports_le G hl even hX
  have := danger_ports_le G hl even hY
  omega

private theorem dangerous_maximal [Fintype V] {X : Set V} (hX : Dangerous G s X) :
    ∃ Y : Set V, Dangerous G s Y ∧ X ⊆ Y ∧
      ∀ Z : Set V, Dangerous G s Z → Y ⊆ Z → Y = Z := by
  let P (n : ℕ) := ∃ Y : Set V, Dangerous G s Y ∧ X ⊆ Y ∧
    Fintype.card V - Y.toFinset.card = n
  have possible : ∃ n, P n := ⟨_, X, hX, Set.Subset.rfl, rfl⟩
  obtain ⟨Y, hY, hXY, hs⟩ := Nat.find_spec possible
  refine ⟨Y, hY, hXY, fun Z hZ sub => ?_⟩
  have le := Nat.find_min' possible (show P (Fintype.card V - Z.toFinset.card) from
    ⟨Z, hZ, hXY.trans sub, rfl⟩)
  have bound := Finset.card_le_univ Z.toFinset
  have card : Z.toFinset.card ≤ Y.toFinset.card := by omega
  have eq := Finset.eq_of_subset_of_card_le
    (show Y.toFinset ⊆ Z.toFinset from fun x h =>
      Set.mem_toFinset.mpr (sub (Set.mem_toFinset.mp h))) card
  ext a
  rw [← Set.mem_toFinset, eq, Set.mem_toFinset]

private theorem requirement_remove_min (hl : G.Loopless)
    (single : ∀ X : Set V, s ∉ X → X.Nonempty → surplus G s X = 0 → ∃ x, X = {x})
    {t u : V}
    (minDegree : ∀ v, Neighbor G s v → order G {t} ≤ order G {v})
    (hu : Neighbor G s u) (hne : u ≠ t) {X : Set V} (huX : u ∈ X) :
    requirement G s X ≤ requirement G s (X \ {t}) := by
  apply requirement_le
  intro a b ha hb haX hbX
  by_cases eq : a = t
  · subst a
    obtain ⟨eu, heu⟩ := hu
    have hus := other_ne G hl heu
    have neu : u ≠ b := fun he => hbX (he ▸ huX)
    have net : t ≠ b := fun he => hbX (he ▸ haX)
    have le : localOrder G t b ≤ localOrder G u b := by
      rw [localOrder_eq_min_of_tight_singletons G single ha hb net,
        localOrder_eq_min_of_tight_singletons G single hus hb neu]
      exact min_le_min (minDegree u ⟨eu, heu⟩) le_rfl
    exact le.trans (localOrder_le_requirement G hus hb
      ⟨huX, by simpa using hne⟩ (fun h => hbX h.1))
  · exact localOrder_le_requirement G ha hb ⟨haX, by simpa using eq⟩ (fun h => hbX h.1)

private theorem dangerous_pair (hl : G.Loopless)
    (single : ∀ X : Set V, s ∉ X → X.Nonempty → surplus G s X = 0 → ∃ x, X = {x})
    {t : V} (ht : Neighbor G s t)
    (minDegree : ∀ v, Neighbor G s v → order G {t} ≤ order G {v})
    {X Y : Set V} (hX : Dangerous G s X) (hY : Dangerous G s Y)
    (htX : t ∈ X) (htY : t ∈ Y)
    (nx : ∃ x ∈ X, Neighbor G s x ∧ x ≠ t) (ny : ∃ y ∈ Y, Neighbor G s y ∧ y ≠ t)
    (notUnion : ¬ Dangerous G s (X ∪ Y))
    (dx : (X \ Y).Nonempty) (dy : (Y \ X).Nonempty) :
    (∃ x, X \ Y = {x}) ∧ (∃ y, Y \ X = {y}) ∧
      edgesBetween G (X ∩ Y) (X ∪ Y)ᶜ = 1 := by
  obtain ⟨e, he⟩ := ht
  have pos : 0 < edgesBetween G (X ∩ Y) (X ∪ Y)ᶜ := by
    apply Finset.card_pos.mpr
    refine ⟨e, ?_⟩
    rcases he with he | he <;> simp [he.1, he.2, htX, htY, hX.1, hY.1]
  have inequality : surplus G s (X \ Y) + surplus G s (Y \ X) +
        2 * edgesBetween G (X ∩ Y) (X ∪ Y)ᶜ ≤ surplus G s X + surplus G s Y := by
    rcases requirement_uncross G s X Y with h | h
    · have hsum := surplus_inter_union G h
      have big : 2 ≤ surplus G s (X ∪ Y) := by
        by_contra! h
        exact notUnion ⟨fun h => h.elim hX.1 hY.1, by omega⟩
      have := hX.2
      have := hY.2
      obtain ⟨z, hz⟩ := single (X ∩ Y) (fun h => hX.1 h.1) ⟨t, htX, htY⟩ (by omega)
      have tz : t = z := by
        have h : t ∈ X ∩ Y := ⟨htX, htY⟩
        rwa [hz, Set.mem_singleton_iff] at h
      subst z
      have diffX : X \ Y = X \ {t} := by
        ext a
        have heq : a ∈ X ∧ a ∈ Y ↔ a = t := by
          change a ∈ X ∩ Y ↔ _
          rw [hz, Set.mem_singleton_iff]
        simp only [Set.mem_sdiff, Set.mem_singleton_iff]
        tauto
      have diffY : Y \ X = Y \ {t} := by
        ext a
        have heq : a ∈ X ∧ a ∈ Y ↔ a = t := by
          change a ∈ X ∩ Y ↔ _
          rw [hz, Set.mem_singleton_iff]
        simp only [Set.mem_sdiff, Set.mem_singleton_iff]
        tauto
      obtain ⟨x, hx, hn, hne⟩ := nx
      obtain ⟨y, hy, hm, hme⟩ := ny
      apply surplus_sdiff G
      rw [diffX, diffY]
      exact Nat.add_le_add (requirement_remove_min G hl single minDegree hn hne hx)
        (requirement_remove_min G hl single minDegree hm hme hy)
    · exact surplus_sdiff G h
  have := hX.2
  have := hY.2
  exact ⟨single _ (fun h => hX.1 h.1) dx (by omega),
    single _ (fun h => hY.1 h.1) dy (by omega), by omega⟩

private theorem common_shore_cut {X Y Z : Set V} {t : V} {e : E} (he : G.Joins e s t)
    (htX : t ∈ X) (htY : t ∈ Y)
    (hsX : s ∉ X) (hsY : s ∉ Y) (hsZ : s ∉ Z)
    (xy : X ∩ Y = X ∩ Z) (yz : X ∩ Y = Y ∩ Z)
    (cxy : edgesBetween G (X ∩ Y) (X ∪ Y)ᶜ = 1)
    (cxz : edgesBetween G (X ∩ Z) (X ∪ Z)ᶜ = 1)
    (cyz : edgesBetween G (Y ∩ Z) (Y ∪ Z)ᶜ = 1) :
    order G (X ∩ Y) ≤ 1 := by
  let M := X ∩ Y
  have htM : t ∈ M := ⟨htX, htY⟩
  have count {A B : Set V} (h : A ∩ B = M) (outA : s ∉ A) (outB : s ∉ B)
      (c : edgesBetween G (A ∩ B) (A ∪ B)ᶜ = 1) {f : E} {a b : V}
      (join : G.Joins f a b) (ha : a ∈ M) (hb : b ∉ A ∪ B) : f = e := by
    have eB : e ∈ G.between ∅ (A ∩ B) (A ∪ B)ᶜ := by
      rw [h]
      have out : s ∈ (A ∪ B)ᶜ := fun h => h.elim outA outB
      apply G.mem_between.mpr
      refine ⟨Set.notMem_empty _, Set.notMem_empty _, ?_⟩
      rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · exact Or.inr ⟨ht.symm ▸ out, hh.symm ▸ htM⟩
      · exact Or.inl ⟨ht.symm ▸ htM, hh.symm ▸ out⟩
    have fB : f ∈ G.between ∅ (A ∩ B) (A ∪ B)ᶜ := by
      rw [h]
      apply G.mem_between.mpr
      refine ⟨Set.notMem_empty _, Set.notMem_empty _, ?_⟩
      rcases join with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · exact Or.inl ⟨ht.symm ▸ ha, hh.symm ▸ hb⟩
      · exact Or.inr ⟨ht.symm ▸ hb, hh.symm ▸ ha⟩
    exact Finset.card_le_one.mp c.le f fB e eB
  apply Finset.card_le_one.mpr
  have uniqueEdge (f : E) (hf : f ∈ G.cut ∅ M) : f = e := by
    have cross := (G.mem_cut.mp hf).2.2
    have choosePair {a b : V} (j : G.Joins f a b) (ha : a ∈ M) (hb : b ∉ M) : f = e := by
      by_cases hX : b ∈ X
      · have hY : b ∉ Y := fun h => hb ⟨hX, h⟩
        have hZ : b ∉ Z := fun h => by
          apply hb
          change b ∈ X ∩ Y
          rw [xy]
          exact ⟨hX, h⟩
        exact count yz.symm hsY hsZ cyz j ha (fun h => h.elim hY hZ)
      · by_cases hY : b ∈ Y
        · have hZ : b ∉ Z := fun h => by
            apply hb
            change b ∈ X ∩ Y
            rw [yz]
            exact ⟨hY, h⟩
          exact count xy.symm hsX hsZ cxz j ha (fun h => h.elim hX hZ)
        · exact count rfl hsX hsY cxy j ha (fun h => h.elim hX hY)
    by_cases h : G.tail f ∈ M
    · exact choosePair (Or.inl ⟨rfl, rfl⟩) h (fun hn => cross (iff_of_true h hn))
    · have hn : G.head f ∈ M := by
        by_contra hn
        exact cross (iff_of_false h hn)
      exact choosePair (Or.inr ⟨rfl, rfl⟩) hn h
  exact fun f hf g hg => (uniqueEdge f hf).trans (uniqueEdge g hg).symm

private theorem even_of_tight_singletons [Fintype V] (hl : G.Loopless) (safe : NoBridge G s)
    (large : 2 ≤ G.incidenceDegree s) (even : Even (G.incidenceDegree s))
    (single : ∀ X : Set V, s ∉ X → X.Nonempty → surplus G s X = 0 → ∃ x, X = {x}) :
    ∃ p : G.SplitPair s, p.Admissible := by
  by_contra! none
  let P (n : ℕ) := ∃ t, Neighbor G s t ∧ order G {t} = n
  have npos : 0 < (G.cut ∅ {s}).card := by rw [cut_singleton_eq_degree hl]; omega
  obtain ⟨f, hf⟩ := Finset.card_pos.mp npos
  have incident {f : E} (hf : f ∈ G.cut ∅ {s}) : G.Incident f s := by
    by_contra no
    simp only [Incident, not_or] at no
    simp [no.1, no.2] at hf
  obtain ⟨a, ha⟩ := exists_join G (incident hf)
  have poss : ∃ n, P n := ⟨_, a, ⟨f, ha⟩, rfl⟩
  obtain ⟨t, ⟨e, he⟩, ht⟩ := Nat.find_spec poss
  have minDegree (w : V) (hw : Neighbor G s w) : order G {t} ≤ order G {w} :=
    ht.trans_le (Nat.find_min' poss ⟨w, hw, rfl⟩)
  have paired {f : E} {a : V} (h : G.Joins f s a) (hne : e ≠ f) :
      ∃ X : Set V, Dangerous G s X ∧ t ∈ X ∧ a ∈ X := by
    let p : G.SplitPair s := ⟨e, f, hne, t, a, he, h⟩
    by_contra! absent
    exact none p ((admissible_iff_no_danger G p).mpr absent)
  obtain ⟨g, hg, hge⟩ := Finset.exists_mem_ne (s := G.cut ∅ {s}) (a := e)
    (by rw [cut_singleton_eq_degree hl]; omega)
  obtain ⟨b, hb⟩ := exists_join G (incident hg)
  obtain ⟨A, hA, htA, _⟩ := paired hb (Ne.symm hge)
  obtain ⟨a, ⟨ea, hea⟩, haA⟩ := covers_not_one G hl (by omega) even hA
  have hat : a ≠ t := fun h => haA (h.symm ▸ htA)
  have select {w : V} (hw : Neighbor G s w) (hwt : w ≠ t) :
      ∃ X : Set V, Dangerous G s X ∧ t ∈ X ∧ w ∈ X ∧
        ∀ Z : Set V, Dangerous G s Z → X ⊆ Z → X = Z := by
    obtain ⟨ew, hew⟩ := hw
    have diff : e ≠ ew := by
      rintro rfl
      exact hwt (joins_other_unique G hl hew he)
    obtain ⟨B, hB, htB, hwB⟩ := paired hew diff
    obtain ⟨X, hX, sub, maximal⟩ := dangerous_maximal G hB
    exact ⟨X, hX, sub htB, sub hwB, maximal⟩
  obtain ⟨X, hX, htX, haX, maxX⟩ := select ⟨ea, hea⟩ hat
  obtain ⟨b, hb, hbX⟩ := covers_not_one G hl (by omega) even hX
  have bt : b ≠ t := fun h => hbX (h.symm ▸ htX)
  obtain ⟨Y, hY, htY, hbY, maxY⟩ := select hb bt
  have memPort {Q : Set V} (h : t ∈ Q) : e ∈ ports G s Q := (mem_ports G).mpr ⟨t, h, he⟩
  obtain ⟨c, hc, hcXY⟩ := covers_not_two G hl even (memPort htX) (memPort htY) hX hY
  have ct : c ≠ t := fun h => hcXY (Or.inl (h.symm ▸ htX))
  obtain ⟨Z, hZ, htZ, hcZ, _⟩ := select hc ct
  have pair {U W : Set V} (hU : Dangerous G s U) (hW : Dangerous G s W)
      (htU : t ∈ U) (htW : t ∈ W)
      (nU : ∃ x ∈ U, Neighbor G s x ∧ x ≠ t) (nW : ∃ x ∈ W, Neighbor G s x ∧ x ≠ t)
      (mU : ∀ Q : Set V, Dangerous G s Q → U ⊆ Q → U = Q)
      (outside : (W \ U).Nonempty) :
      (∃ x, U \ W = {x}) ∧ (∃ y, W \ U = {y}) ∧
        edgesBetween G (U ∩ W) (U ∪ W)ᶜ = 1 := by
    obtain ⟨w, hw, hwu⟩ := outside
    have noUnion : ¬ Dangerous G s (U ∪ W) := fun h =>
      hwu (mU _ h Set.subset_union_left ▸ (show w ∈ U ∪ W from Or.inr hw))
    have noSub : ¬ U ⊆ W := fun sub => hwu (mU _ hW sub ▸ hw)
    have dx : (U \ W).Nonempty := by
      by_contra hn
      exact noSub (fun x hx => by by_contra h; exact hn ⟨x, hx, h⟩)
    exact dangerous_pair G hl single ⟨e, he⟩ minDegree hU hW htU htW nU nW noUnion dx
      ⟨w, hw, hwu⟩
  have na : ∃ w ∈ X, Neighbor G s w ∧ w ≠ t := ⟨a, haX, ⟨ea, hea⟩, hat⟩
  have nb : ∃ w ∈ Y, Neighbor G s w ∧ w ≠ t := ⟨b, hbY, hb, bt⟩
  have nc : ∃ w ∈ Z, Neighbor G s w ∧ w ≠ t := ⟨c, hcZ, hc, ct⟩
  obtain ⟨⟨x, ex⟩, _, cxy⟩ := pair hX hY htX htY na nb maxX ⟨b, hbY, hbX⟩
  obtain ⟨⟨x', ex'⟩, ⟨c', ec⟩, cxz⟩ :=
    pair hX hZ htX htZ na nc maxX ⟨c, hcZ, fun h => hcXY (Or.inl h)⟩
  obtain ⟨_, ⟨c'', ec'⟩, cyz⟩ :=
    pair hY hZ htY htZ nb nc maxY ⟨c, hcZ, fun h => hcXY (Or.inr h)⟩
  have eq : c = c' := by
    have h : c ∈ Z \ X := ⟨hcZ, fun h => hcXY (Or.inl h)⟩
    rwa [ec, Set.mem_singleton_iff] at h
  have eq' : c = c'' := by
    have h : c ∈ Z \ Y := ⟨hcZ, fun h => hcXY (Or.inr h)⟩
    rwa [ec', Set.mem_singleton_iff] at h
  subst c'
  subst c''
  have equal : X ∩ Z = Y ∩ Z := by
    ext w
    have h1 : w ∈ Z ∧ w ∉ X ↔ w = c := by
      change w ∈ Z \ X ↔ _
      rw [ec, Set.mem_singleton_iff]
    have h2 : w ∈ Z ∧ w ∉ Y ↔ w = c := by
      change w ∈ Z \ Y ↔ _
      rw [ec', Set.mem_singleton_iff]
    simp only [Set.mem_inter_iff]
    tauto
  have common : X ∩ Y = X ∩ Z := by
    apply Set.Subset.antisymm
    · intro w hw
      by_contra h
      have hx : w ∈ X \ Z := ⟨hw.1, fun hz => h ⟨hw.1, hz⟩⟩
      have dx : (X \ Y).Nonempty := ⟨x, ex.symm ▸ Set.mem_singleton x⟩
      obtain ⟨q, hqX, hqY⟩ := dx
      have hqZ : q ∉ Z := fun hq => hqY ((show q ∈ Y ∩ Z from equal ▸ ⟨hqX, hq⟩).1)
      have qx : q ∈ X \ Z := ⟨hqX, hqZ⟩
      rw [ex', Set.mem_singleton_iff] at hx qx
      exact hqY ((qx.trans hx.symm).symm ▸ hw.2)
    · intro w hw
      have h : w ∈ Y ∩ Z := equal ▸ hw
      exact ⟨hw.1, h.1⟩
  have cut := common_shore_cut G he htX htY hX.1 hY.1 hZ.1 common (common.trans equal) cxy cxz cyz
  have exposed := safe (X ∩ Y) e
    (joins_cut G he (fun h => hX.1 h.1) ⟨htX, htY⟩) he.left
  omega

/-- Frank's even-degree splitting theorem. -/
theorem even_splitting [Fintype V] (hl : G.Loopless) (safe : NoBridge G s)
    (large : 2 ≤ G.incidenceDegree s) (even : Even (G.incidenceDegree s)) :
    ∃ p : G.SplitPair s, p.Admissible := by
  suffices reduce : ∀ n : ℕ, ∀ {W : Type u} {D : Type v} [Fintype W] [Fintype D]
      (H : Multigraph W D) (t : W), Fintype.card W = n →
      H.Loopless → NoBridge H t → 2 ≤ H.incidenceDegree t → Even (H.incidenceDegree t) →
      ∃ p : H.SplitPair t, p.Admissible from reduce _ G s rfl hl safe large even
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W D _ _ H t hn loop bridge big parity
    by_cases ht : ∃ T : Set W, t ∉ T ∧ surplus H t T = 0 ∧ ∃ r ∈ T, ∃ z ∈ T, z ≠ r
    · obtain ⟨T, off, tight, r, hr, z, hz, hne⟩ := ht
      let π := plantVertex Tᶜ
      letI : Fintype (H.TorsoEdge π) := by unfold TorsoEdge; infer_instance
      let H' := H.torso π
      have deg := contraction_degree H loop off
      have smaller := contraction_smaller hr hz hne
      rw [hn] at smaller
      obtain ⟨q, hq⟩ := ih _ smaller H' (π t) rfl (fun e => e.property)
        (contraction_noBridge H off bridge) (deg.symm ▸ big) (deg.symm ▸ parity)
      exact contraction_lifts H off ⟨r, hr⟩ tight q hq
    · apply even_of_tight_singletons H loop bridge big parity
      intro T off ⟨r, hr⟩ tight
      refine ⟨r, ?_⟩
      ext z
      simp only [Set.mem_singleton_iff]
      exact ⟨fun hz => by by_contra h; exact ht ⟨T, off, tight, r, hr, z, hz, h⟩,
        fun h => h.symm ▸ hr⟩

end Splitting
end ImmersionAssembly.Multigraph
