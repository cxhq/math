import RSVertexMenger

namespace ImmersionAssembly.RobertsonSeymour

open Finset SimpleGraph

variable {Q : Type*} {rank : ℕ} {G : MarkedHypergraph Q rank}

namespace Separation.ExtensionRoutes

variable {s t : Separation G} (P : s.ExtensionRoutes t)

/-- The new interface consists of the starting vertices of paths that end in `X`. -/
noncomputable def pullback (X : Finset (Fin G.vertices)) : Finset (Fin G.vertices) := by
  classical
  exact t.boundary.filter (fun v => ∃ a : t.boundary, a.val = v ∧ (P.target a).val ∈ X)

theorem pullback_subset (X : Finset (Fin G.vertices)) : P.pullback X ⊆ t.boundary := filter_subset _ _

@[simp] theorem mem_pullback (X : Finset (Fin G.vertices)) (a : t.boundary) :
    a.val ∈ P.pullback X ↔ (P.target a).val ∈ X := by
  classical
  unfold pullback
  refine ⟨?_, fun h => mem_filter.mpr ⟨a.property, a, rfl, h⟩⟩
  intro h
  obtain ⟨b, eq, hb⟩ := (mem_filter.mp h).2
  have same : b = a := Subtype.ext eq
  simpa only [same] using hb

theorem pullback_card_le (X : Finset (Fin G.vertices)) : (P.pullback X).card ≤ X.card := by
  classical
  let source (a : P.pullback X) : t.boundary := ⟨a.val, P.pullback_subset X a.property⟩
  let into (a : P.pullback X) : X := ⟨(P.target (source a)).val, (P.mem_pullback X (source a)).mp a.property⟩
  have injective : Function.Injective into := by
    intro a b eq
    have same := P.target_injective (Subtype.ext (congrArg (fun x : X => x.val) eq))
    exact Subtype.ext (congrArg (fun x : t.boundary => x.val) same)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective into injective

theorem pullback_compl_card_le (X : Finset (Fin G.vertices)) :
    (t.boundary \ P.pullback X).card ≤ (s.boundary \ X).card := by
  classical
  let source (a : ↥(t.boundary \ P.pullback X)) : t.boundary := ⟨a.val, (mem_sdiff.mp a.property).1⟩
  let into (a : ↥(t.boundary \ P.pullback X)) : ↥(s.boundary \ X) :=
    ⟨(P.target (source a)).val, mem_sdiff.mpr ⟨(P.target (source a)).property,
      fun h => (mem_sdiff.mp a.property).2 ((P.mem_pullback X (source a)).mpr h)⟩⟩
  have injective : Function.Injective into := by
    intro a b eq
    have same := P.target_injective (Subtype.ext (congrArg (fun x : ↥(s.boundary \ X) => x.val) eq))
    exact Subtype.ext (congrArg (fun x : t.boundary => x.val) same)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective into injective

private theorem left_walk_meets_boundary {q t : Separation G} {C : Set (Fin G.vertices)} {u v : Fin G.vertices}
    (p : (t.leftSkeletonAvoiding C).Walk u v) (hu : u ∈ q.leftVertices) (hv : v ∈ q.rightVertices) :
    ∃ z ∈ p.support, z ∈ q.boundary := by
  classical
  induction p with
  | nil => exact ⟨_, by simp, mem_inter.mpr ⟨hu, hv⟩⟩
  | @cons a b c adj p ih =>
    by_cases ar : a ∈ q.rightVertices
    · exact ⟨a, Walk.start_mem_support _, mem_inter.mpr ⟨hu, ar⟩⟩
    · obtain ⟨_, e, _, aEnd, bEnd⟩ := adj.1
      have eLeft : e ∈ q.leftEdges := by
        by_contra hn
        exact ar (q.rightClosed e hn a aEnd)
      obtain ⟨z, zp, zb⟩ := ih (q.leftClosed e eLeft b bEnd) hv
      exact ⟨z, List.mem_cons_of_mem _ zp, zb⟩

theorem pullback_subset_reroute_boundary (q : Separation G) (X : Finset (Fin G.vertices)) :
    P.pullback X ⊆ (q.reroute t (P.pullback X)).boundary := by
  intro v hv
  have ⟨htl, htr⟩ := mem_inter.mp (P.pullback_subset X hv)
  exact mem_inter.mpr ⟨mem_inter.mpr ⟨mem_union_right _ hv, htr⟩, mem_union_right _ htl⟩

/-- Rerouting cannot increase the number of vertices outside the common interface.
Every new boundary vertex lost from the old routing region can be matched
along a distinct path to an old boundary vertex. -/
theorem reroute_extra_card_le {X : Finset (Fin G.vertices)} (hx : X ⊆ s.boundary)
    {q : Separation G} (qs : q ≤ s.flip) (st : s ≤ t) :
    ((q.reroute t (P.pullback X)).boundary \ P.pullback X).card ≤ (q.boundary \ X).card := by
  classical
  let Y := P.pullback X
  let D := (q.reroute t Y).boundary \ Y
  let B := q.boundary \ X
  have matchOld (v : D) : ∃ w : B, (v.val ∉ t.leftVertices ∧ w.val = v.val) ∨
      ∃ a : t.boundary, v.val = a.val ∧ w.val ∈ (P.walk a).support := by
    have hv := mem_sdiff.mp v.property
    have hL : v.val ∈ q.leftVertices ∨ v.val ∈ Y := mem_union.mp (mem_inter.mp (mem_inter.mp hv.1).1).1
    have oldLeft : v.val ∈ q.leftVertices := hL.resolve_right hv.2
    by_cases h : v.val ∈ t.leftVertices
    · have hR : v.val ∈ t.rightVertices := (mem_inter.mp (mem_inter.mp hv.1).1).2
      let a : t.boundary := ⟨v, mem_inter.mpr ⟨h, hR⟩⟩
      have targetNot : (P.target a).val ∉ X := fun hz => hv.2 ((P.mem_pullback X a).mpr hz)
      have targetRight : (P.target a).val ∈ q.rightVertices := qs.2.1 (mem_inter.mp (P.target a).property).1
      obtain ⟨z, hz, zb⟩ := left_walk_meets_boundary (P.walk a) oldLeft targetRight
      have outside : z ∉ X := fun hm => targetNot (P.firstTarget a z hz (hx hm) ▸ hm)
      exact ⟨⟨z, mem_sdiff.mpr ⟨zb, outside⟩⟩, Or.inr ⟨a, rfl, hz⟩⟩
    · have rightUnion : (v.val ∈ q.rightVertices ∨ v.val ∈ Y) ∨ v.val ∈ t.leftVertices :=
        (mem_union.mp (mem_inter.mp hv.1).2).imp_left mem_union.mp
      have oldRight : v.val ∈ q.rightVertices := (rightUnion.resolve_right h).resolve_right hv.2
      have outside : v.val ∉ X := fun hm => h (st.1 (mem_inter.mp (hx hm)).1)
      exact ⟨⟨v, mem_sdiff.mpr ⟨mem_inter.mpr ⟨oldLeft, oldRight⟩, outside⟩⟩, Or.inl ⟨h, rfl⟩⟩
  choose into chosen using matchOld
  have injective : Function.Injective into := by
    intro a b eq
    have valEq : (into a).val = (into b).val := congrArg Subtype.val eq
    rcases chosen a with ⟨ha, ha'⟩ | ⟨x, ex, hx⟩
    · rcases chosen b with ⟨hb, hb'⟩ | ⟨y, ey, hy⟩
      · exact Subtype.ext (ha'.symm.trans (valEq.trans hb'))
      · exact (ha (ha' ▸ valEq.symm ▸ P.support_in_left y hy)).elim
    · rcases chosen b with ⟨hb, hb'⟩ | ⟨y, ey, hy⟩
      · exact (hb (hb' ▸ valEq ▸ P.support_in_left x hx)).elim
      · have xy : x = y := by
          by_contra ne
          exact Set.disjoint_left.mp (P.disjoint ne) hx (valEq.symm ▸ hy)
        exact Subtype.ext (ex.trans (xy ▸ ey.symm))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective into injective

end Separation.ExtensionRoutes

namespace Tangle.Location

open Separation

variable {theta h : ℕ} {T : Tangle G theta} {J : Finset (Fin G.edges)} {X : Finset (Fin G.vertices)}

private noncomputable def redirect {s t : Separation G} (P : s.ExtensionRoutes t)
    (X : Finset (Fin G.vertices)) (q : Separation G) : Separation G := by
  classical
  exact if q = s then t else q.reroute t (P.pullback X)

private theorem reroute_order_le {s t q : Separation G} (P : s.ExtensionRoutes t) (st : s ≤ t)
    (parts : q ≤ s.flip) (hx : X ⊆ s.boundary) (hqx : X ⊆ q.boundary) :
    (q.reroute t (P.pullback X)).order ≤ q.order := by
  have h₁ := card_sdiff_add_card_eq_card hqx
  have h₂ := card_sdiff_add_card_eq_card (P.pullback_subset_reroute_boundary q X)
  change (q.boundary \ X).card + X.card = q.order at h₁
  change ((q.reroute t (P.pullback X)).boundary \ P.pullback X).card + (P.pullback X).card =
    (q.reroute t (P.pullback X)).order at h₂
  have count := P.reroute_extra_card_le hx parts st
  have size := P.pullback_card_le X
  omega

private theorem reroute_mem_tangle {q t : Separation G} {Y : Finset (Fin G.vertices)} (hq : q ∈ T.family)
    (ht : t ∈ T.family) (small : (q.reroute t Y).order < theta) : q.reroute t Y ∈ T.family := by
  rcases T.orients _ small with hr | hr
  · exact hr
  · exfalso
    have vc : q.leftVertices ∪ t.leftVertices ∪ (q.reroute t Y).flip.leftVertices = univ := by
      ext v
      use fun _ => mem_univ _, fun _ => ?_
      rcases q.coversVertex v with hl | hr
      · exact mem_union_left _ (mem_union_left _ hl)
      · exact mem_union_right _ (mem_union_left _ (mem_union_left _ hr))
    have ec : q.leftEdges ∪ t.leftEdges ∪ (q.reroute t Y).flip.leftEdges = univ := by
      ext e
      use fun _ => mem_univ _, fun _ => ?_
      by_cases eLeft : e ∈ q.leftEdges
      · exact mem_union_left _ (mem_union_left _ eLeft)
      · exact mem_union_right _ (mem_rightEdges.mpr (fun he => eLeft (mem_inter.mp he).1))
    exact (T.noThreeCover q hq t ht _ hr).elim (fun h => h vc) (fun h => h ec)

private theorem reroute_separated {q r t : Separation G} {Y : Finset (Fin G.vertices)}
    (qr : q ≤ r.flip) (hy : Y ⊆ t.leftVertices) : q.reroute t Y ≤ (r.reroute t Y).flip := by
  have inside {p o : Separation G} (h : p.leftVertices ⊆ o.rightVertices) :
      (p.reroute t Y).leftVertices ⊆ (o.reroute t Y).rightVertices := by
    intro v hv
    rcases mem_union.mp (mem_inter.mp hv).1 with hv | hv
    · exact mem_union_left _ (mem_union_left _ (h hv))
    · exact mem_union_right _ (hy hv)
  refine ⟨inside qr.1, inside qr.2.1, ?_⟩
  intro e he
  exact mem_rightEdges.mpr (fun hm => mem_rightEdges.mp (qr.2.2 (mem_inter.mp he).1) (mem_inter.mp hm).1)

private theorem redirect_order_le (L : T.Location J X h) {s t : Separation G} (P : s.ExtensionRoutes t)
    (hs : s ∈ L.members) (st : s ≤ t) (small : t.order ≤ s.order)
    (q : Separation G) (hq : q ∈ L.members) : (redirect P X q).order ≤ q.order := by
  classical
  by_cases eq : q = s
  · subst q
    simpa [redirect] using small
  · simpa only [redirect, if_neg eq] using reroute_order_le P st (L.disjointSides q hq s hs eq)
      (L.small s hs).2.1 (L.small q hq).2.1

private noncomputable def reroutedLocation (L : T.Location J X h) {s t : Separation G} (P : s.ExtensionRoutes t)
    (hs : s ∈ L.members) (st : s ≤ t) (ht : t ∈ T.family) :
    T.Location J (P.pullback X) h := by
  classical
  refine ⟨redirect P X '' L.members, ?_, ?_, ?_⟩
  · rintro p ⟨q, hq, rfl⟩
    by_cases eq : q = s
    · subst q
      simpa only [redirect, if_pos rfl, if_true] using show t ∈ T.family ∧ P.pullback X ⊆ t.boundary ∧
          (t.boundary \ P.pullback X).card < h from
        ⟨ht, P.pullback_subset X, (P.pullback_compl_card_le X).trans_lt (L.small s hs).2.2⟩
    · have hsmall := L.small q hq
      have apart := L.disjointSides q hq s hs eq
      have low := reroute_order_le P st apart (L.small s hs).2.1 hsmall.2.1
      simp only [redirect, if_neg eq]
      exact ⟨reroute_mem_tangle hsmall.1 ht (low.trans_lt (T.bounded _ hsmall.1)),
        P.pullback_subset_reroute_boundary q X,
        (P.reroute_extra_card_le (L.small s hs).2.1 apart st).trans_lt hsmall.2.2⟩
  · rintro p ⟨a, ha, rfl⟩ q ⟨b, hb, rfl⟩ ne
    have ab : a ≠ b := fun eq => ne (congrArg (redirect P X) eq)
    by_cases eqa : a = s <;> by_cases eqb : b = s
    · exact (ab (eqa.trans eqb.symm)).elim
    · subst a
      simpa only [redirect, if_pos rfl, if_true, if_neg eqb, Separation.flip_flip] using
        flip_le_flip (b.reroute_le_flip t (P.pullback X))
    · subst b
      simpa only [redirect, if_pos rfl, if_true, if_neg eqa] using a.reroute_le_flip t (P.pullback X)
    · simpa only [redirect, if_neg eqa, if_neg eqb] using
        reroute_separated (L.disjointSides a ha b hb ab) ((P.pullback_subset X).trans inter_subset_left)
  · intro e he
    by_cases ht' : e ∈ t.leftEdges
    · exact ⟨t, ⟨s, hs, by simp [redirect]⟩, ht'⟩
    · obtain ⟨q, hq, hqe⟩ := L.covers e he
      have ne : q ≠ s := fun eq => ht' (st.2.2 (eq ▸ hqe))
      refine ⟨redirect P X q, ⟨q, hq, rfl⟩, ?_⟩
      rw [redirect, if_neg ne]
      exact mem_inter.mpr ⟨hqe, mem_rightEdges.mpr ht'⟩


private theorem sum_image_le {A B : Type*} [DecidableEq B] (F : Finset A) (f : A → B) (w : B → ℕ) :
    ∑ y ∈ F.image f, w y ≤ ∑ x ∈ F, w (f x) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [image_insert, sum_insert ha]
    by_cases h : f a ∈ S.image f
    · rw [insert_eq_of_mem h]
      omega
    · rw [sum_insert h]
      exact Nat.add_le_add_left ih _

private theorem image_sum_le {A B : Type*} [DecidableEq B] {F : Finset A}
    {f : A → B} {w : B → ℕ} {u : A → ℕ} (le : ∀ q ∈ F, w (f q) ≤ u q) :
    ∑ y ∈ F.image f, w y ≤ ∑ q ∈ F, u q := (sum_image_le F f w).trans (sum_le_sum le)

private theorem eq_of_image_sum_ge {A B : Type*} [DecidableEq B] {F : Finset A}
    {f : A → B} {w : B → ℕ} {u : A → ℕ} (le : ∀ q ∈ F, w (f q) ≤ u q)
    (ge : ∑ q ∈ F, u q ≤ ∑ y ∈ F.image f, w y) {a : A} (ha : a ∈ F) : w (f a) = u a := by
  classical
  have h := ge.trans (sum_image_le F f w)
  have erase := sum_le_sum (s := F.erase a) (fun q hq => le q (mem_of_mem_erase hq))
  have whole₁ := sum_erase_add F u ha
  have whole₂ := sum_erase_add F (fun a => w (f a)) ha
  have localLe := le a ha
  omega

private theorem reroutedLocation_membersFinset (L : T.Location J X h) {s t : Separation G}
    (P : s.ExtensionRoutes t) (hs : s ∈ L.members) (st : s ≤ t) (ht : t ∈ T.family)
    [DecidableEq (Separation G)] :
    (L.reroutedLocation P hs st ht).members.toFinite.toFinset =
      L.members.toFinite.toFinset.image (redirect P X) := by
  ext q
  simp only [Set.Finite.mem_toFinset, mem_image, reroutedLocation, Set.mem_image]

/-- The sum of the secondary scores of all the parts. -/
noncomputable def secondaryWeight (f : Fin G.edges) (L : T.Location J X h) : ℕ :=
  ∑ q ∈ L.members.toFinite.toFinset, EdgeTieBreaker.secondary f q

/-- Graph Minors XXIII, (7.3)(ii). A location minimizing the primary and
secondary weights subject to the interface size constraint is linked. -/
theorem linked_of_minimal_weights (f : Fin G.edges) (L : T.Location J X h)
    (primary : ∀ Y : Finset (Fin G.vertices), Y.card ≤ X.card →
      ∀ M : T.Location J Y h, L.orderWeight ≤ M.orderWeight)
    (secondary : ∀ Y : Finset (Fin G.vertices), Y.card ≤ X.card →
      ∀ M : T.Location J Y h, M.orderWeight = L.orderWeight → L.secondaryWeight f ≤ M.secondaryWeight f) :
    ∀ s ∈ L.members, EdgeTieBreaker.Linked T f s := by
  classical
  intro s hs
  by_contra unlinked
  unfold EdgeTieBreaker.Linked at unlinked
  push Not at unlinked
  obtain ⟨p, hp, sp, better⟩ := unlinked
  let E := ({t | t ∈ T.family ∧ s ≤ t} : Set (Separation G)).toFinite.toFinset
  have eMem {t : Separation G} : t ∈ E ↔ t ∈ T.family ∧ s ≤ t := Set.Finite.mem_toFinset _
  obtain ⟨t, hmem, least⟩ := E.exists_min_image (EdgeTieBreaker.score f)
    ⟨s, eMem.mpr ⟨(L.small s hs).1, le_rfl⟩⟩
  obtain ⟨ht, st⟩ := eMem.mp hmem
  have strict := (least p (eMem.mpr ⟨hp, sp⟩)).trans_lt better
  have low := EdgeTieBreaker.order_le_of_score_le strict.le
  obtain ⟨P⟩ := Separation.extensionRoutesOfMinOrder T st ht (fun r hr sr =>
    EdgeTieBreaker.order_le_of_score_le (least r (eMem.mpr ⟨hr, sr⟩)))
  let Y := P.pullback X
  let changed := L.reroutedLocation P hs st ht
  let parts := L.members.toFinite.toFinset
  let weight (q : Separation G) := (G.edges + 1) ^ q.order
  have memberEq : changed.members.toFinite.toFinset = parts.image (redirect P X) :=
    reroutedLocation_membersFinset L P hs st ht
  have base : 1 < G.edges + 1 := by have := f.isLt; omega
  have termwise : ∀ q ∈ parts, weight (redirect P X q) ≤ weight q := by
    intro q hq
    apply Nat.pow_le_pow_right (by omega)
    exact redirect_order_le L P hs st low q (Set.Finite.mem_toFinset _ |>.mp hq)
  have whole := primary Y (P.pullback_card_le X) changed
  change (∑ q ∈ parts, weight q) ≤ ∑ q ∈ changed.members.toFinite.toFinset, weight q at whole
  rw [memberEq] at whole
  have sameOrderWeight : changed.orderWeight = L.orderWeight := by
    change (∑ q ∈ changed.members.toFinite.toFinset, weight q) = ∑ q ∈ parts, weight q
    rw [memberEq]
    exact le_antisymm (image_sum_le termwise) whole
  have sameWeight := eq_of_image_sum_ge termwise whole (Set.Finite.mem_toFinset _ |>.mpr hs)
  have ord : s.order = t.order := by
    have h : (G.edges + 1) ^ t.order = (G.edges + 1) ^ s.order := by simpa [weight, redirect] using sameWeight
    exact (Nat.pow_right_injective (by omega) h).symm
  have special := EdgeTieBreaker.specialEdge_of_score_lt_of_le_order_eq st ord strict
  have sec := EdgeTieBreaker.secondary_le_of_score_lt_of_order_eq ord strict
  have termwise' : ∀ q ∈ parts, EdgeTieBreaker.secondary f (redirect P X q) ≤ EdgeTieBreaker.secondary f q := by
    intro q hq
    by_cases eq : q = s
    · subst q
      simpa [redirect] using sec
    · have hq' := Set.Finite.mem_toFinset _ |>.mp hq
      simpa only [redirect, if_neg eq] using
        EdgeTieBreaker.secondary_reroute_le (Y := Y) (L.disjointSides q hq' s hs eq) special sec
  have whole' := secondary Y (P.pullback_card_le X) changed sameOrderWeight
  unfold secondaryWeight at whole'
  rw [memberEq] at whole'
  have tie := eq_of_image_sum_ge termwise' whole' (Set.Finite.mem_toFinset _ |>.mpr hs)
  have secEq : EdgeTieBreaker.secondary f t = EdgeTieBreaker.secondary f s := by simpa [redirect] using tie
  have eq := EdgeTieBreaker.eq_of_secondary_eq_of_le_order_eq T ht st ord special secEq
  rw [eq] at strict
  exact (lt_irrefl _) strict


/-- Graph Minors XXIII, (7.3). The interface need not grow. Every part is linked
and has the specified boundary paths, and any part with an extra boundary
edge contains the distinguished edge of the tie-breaker. -/
theorem exists_linked_location (f : Fin G.edges) (available : Nonempty (T.Location J X h)) :
    ∃ Y : Finset (Fin G.vertices), Y.card ≤ X.card ∧ ∃ L : T.Location J Y h,
      L.HasBoundaryPaths ∧ (∀ s ∈ L.members, EdgeTieBreaker.Linked T f s) ∧
      ∀ s ∈ L.members, (∃ e ∈ s.leftEdges \ J, ∀ v ∈ G.ends e, v ∈ s.boundary) → f ∈ s.leftEdges := by
  classical
  let admissible (n : ℕ) := ∃ Y : Finset (Fin G.vertices), Y.card ≤ X.card ∧
    ∃ L : T.Location J Y h, L.orderWeight = n
  have achievable : ∃ n, admissible n := by
    obtain ⟨L⟩ := available
    exact ⟨_, X, le_rfl, L, rfl⟩
  let best := Nat.find achievable
  let admissibleSecond (n : ℕ) := ∃ Y : Finset (Fin G.vertices), Y.card ≤ X.card ∧
    ∃ L : T.Location J Y h, L.orderWeight = best ∧ L.secondaryWeight f = n
  have achievableSecond : ∃ n, admissibleSecond n := by
    obtain ⟨Y, bound, L, eq⟩ := Nat.find_spec achievable
    exact ⟨_, Y, bound, L, eq, rfl⟩
  obtain ⟨Y, bound, L, first, second⟩ := Nat.find_spec achievableSecond
  have primary (Z : Finset (Fin G.vertices)) (le : Z.card ≤ Y.card) (M : T.Location J Z h) :
      L.orderWeight ≤ M.orderWeight := by
    rw [first]
    exact Nat.find_min' achievable ⟨Z, le.trans bound, M, rfl⟩
  have secondary (Z : Finset (Fin G.vertices)) (le : Z.card ≤ Y.card) (M : T.Location J Z h)
      (eq : M.orderWeight = L.orderWeight) : L.secondaryWeight f ≤ M.secondaryWeight f := by
    rw [second]
    exact Nat.find_min' achievableSecond ⟨Z, le.trans bound, M, eq.trans first, rfl⟩
  have linked := linked_of_minimal_weights f L primary secondary
  have minimal := L.no_smaller_separation_of_min_orderWeight (primary Y le_rfl)
  have paths : L.HasBoundaryPaths := by
    intro s hs
    obtain ⟨e, he, minSeparation⟩ := minimal s hs
    exact ⟨e, he, s.boundaryPaths_of_no_smaller_separation (L.small s hs).2.1 (mem_inter.mp he).2 minSeparation⟩
  exact ⟨Y, bound, exists_location_with_specialEdge f ⟨L, paths, linked⟩⟩

/-- The order on the interface is common to all parts of the rooted location. -/
def boundaryOrder (q : Separation G) (X : Finset (Fin G.vertices)) : List (Fin G.vertices) :=
  X.sort ++ (q.boundary \ X).sort

theorem boundaryOrder_nodup (q : Separation G) (X : Finset (Fin G.vertices)) :
    (boundaryOrder q X).Nodup := by
  refine List.nodup_append.mpr ⟨sort_nodup _ _, sort_nodup _ _, ?_⟩
  intro u hu v hv eq
  subst v
  exact (mem_sdiff.mp ((mem_sort _).mp hv)).2 ((mem_sort _).mp hu)

theorem boundaryOrder_toFinset (q : Separation G) {X : Finset (Fin G.vertices)} (hx : X ⊆ q.boundary) :
    (boundaryOrder q X).toFinset = q.boundary := by
  simp only [boundaryOrder, List.toFinset_append, sort_toFinset]
  rw [union_comm, sdiff_union_of_subset hx]

theorem boundaryOrder_prefix (q : Separation G) (X : Finset (Fin G.vertices)) :
    (boundaryOrder q X).take X.card = X.sort := by
  have le : X.card ≤ X.sort.length := by simp
  rw [boundaryOrder, List.take_append_of_le_length le]
  have len : X.sort.length = X.card := X.length_sort (· ≤ ·)
  rw [← len, List.take_length]

end Tangle.Location

namespace Tangle

open Separation

variable {theta : ℕ} (T : Tangle G theta)

/-- A minimum-score separation on which the two tangles disagree. -/
def IsDistinction {theta' : ℕ} (T' : Tangle G theta') (f : Fin G.edges) (d : Separation G) : Prop :=
  d ∈ T.family ∧ d.flip ∈ T'.family ∧
    ∀ q ∈ T.family, q.flip ∈ T'.family → EdgeTieBreaker.score f d ≤ EdgeTieBreaker.score f q

private theorem not_mem_flip_of_mem {s : Separation G} (hs : s ∈ T.family) : s.flip ∉ T.family := by
  intro hf
  have cv : s.leftVertices ∪ s.flip.leftVertices ∪ s.leftVertices = univ := by
    change s.leftVertices ∪ s.rightVertices ∪ s.leftVertices = univ
    rw [s.covers]
    simp
  have ce : s.leftEdges ∪ s.flip.leftEdges ∪ s.leftEdges = univ := by
    ext e
    by_cases h : e ∈ s.leftEdges <;> simp [Separation.flip, h]
  exact (T.noThreeCover s hs s.flip hf s hs).elim (fun h => h cv) (fun h => h ce)

/-- Graph Minors XVIII, (7.1), in the native separation representation.
A linked member of a tangle contains each minimum distinction to a tangle
that orients the member the other way. -/
theorem distinction_le_of_linked {theta' : ℕ} {T' : Tangle G theta'} {f : Fin G.edges}
    {s d : Separation G} (hs : s ∈ T.family) (reverse : s.flip ∈ T'.family)
    (linked : EdgeTieBreaker.Linked T f s) (distinction : T.IsDistinction T' f d) : d ≤ s := by
  have joinLower : EdgeTieBreaker.score f s ≤ EdgeTieBreaker.score f (s.join d) := by
    by_contra! h
    have order := EdgeTieBreaker.order_le_of_score_le h.le
    exact (not_lt_of_ge (linked _ (T.join_mem hs distinction.1 (order.trans_lt (T.bounded _ hs)))
      (s.le_join_left d))) h
  have meetLower : EdgeTieBreaker.score f d ≤ EdgeTieBreaker.score f (s.meet d) := by
    by_contra! h
    have order := EdgeTieBreaker.order_le_of_score_le h.le
    have dred : s.meet d ≤ d := ⟨inter_subset_right, subset_union_right, inter_subset_right⟩
    have inFirst := T.of_le dred distinction.1 (order.trans_lt (T.bounded _ distinction.1))
    have inSecond : (s.meet d).flip ∈ T'.family := by
      have size : (s.meet d).order < theta' := order.trans_lt (by
        simpa only [Separation.order_flip] using T'.bounded _ distinction.2.1)
      rcases T'.orients _ size with bad | good
      · exfalso
        have cv : s.flip.leftVertices ∪ d.flip.leftVertices ∪ (s.meet d).leftVertices = univ := by
          ext v
          have h₁ := s.coversVertex v
          have h₂ := d.coversVertex v
          simp only [Separation.flip, Separation.meet, mem_union, mem_inter, mem_univ, iff_true]
          tauto
        have ce : s.flip.leftEdges ∪ d.flip.leftEdges ∪ (s.meet d).leftEdges = univ := by
          ext e
          simp only [Separation.flip, Separation.meet, Separation.mem_rightEdges, mem_union, mem_inter, mem_univ,
            iff_true]
          tauto
        exact (T'.noThreeCover s.flip reverse d.flip distinction.2.1 _ bad).elim (fun ne => ne cv) (fun ne => ne ce)
      · exact good
    exact (not_lt_of_ge (distinction.2.2 _ inFirst inSecond)) h
  have joinUpper := (EdgeTieBreaker.score_corner f s d).resolve_right (not_lt_of_ge meetLower)
  have eq := le_antisymm joinUpper joinLower
  rcases (EdgeTieBreaker.score_eq_iff f (s.join d) s).mp eq with same | flipped
  · exact same ▸ s.le_join_right d
  · have size := EdgeTieBreaker.order_le_of_score_le joinUpper
    have inT := T.join_mem hs distinction.1 (size.trans_lt (T.bounded _ hs))
    exact ((T.not_mem_flip_of_mem hs) (flipped ▸ inT)).elim

/-- A bounded location isolates its tangle when every minimum distinction
from an oppositely orienting tangle lies within the corresponding part. -/
def Location.Isolates {X : Finset (Fin G.vertices)} {h : ℕ} {J : Finset (Fin G.edges)}
    (L : T.Location J X h) (f : Fin G.edges) (k : ℕ) : Prop :=
  0 < k ∧ (∀ s ∈ L.members, s.order < k) ∧
    ∀ s ∈ L.members, ∀ {theta' : ℕ} (T' : Tangle G theta'), k ≤ theta' → s.flip ∈ T'.family →
      ∀ d : Separation G, T.IsDistinction T' f d → d ≤ s

/-- The isolation theorem for the locations produced in Graph Minors XXIII. -/
theorem Location.isolates_of_linked {X : Finset (Fin G.vertices)} {h : ℕ} {J : Finset (Fin G.edges)}
    (L : T.Location J X h) (f : Fin G.edges) {k : ℕ} (positive : 0 < k) (size : X.card + h ≤ k)
    (linked : ∀ s ∈ L.members, EdgeTieBreaker.Linked T f s) : Location.Isolates T L f k := by
  refine ⟨positive, ?_, ?_⟩
  · intro s hs
    have small := L.small s hs
    have sep := card_sdiff_add_card_eq_card small.2.1
    change (s.boundary \ X).card + X.card = s.order at sep
    have rest := small.2.2
    omega
  · intro s hs theta' T' _ reverse d distinction
    exact T.distinction_le_of_linked (L.small s hs).1 reverse (linked s hs) distinction

/-- Graph Minors XXIII, (7.4). A restricted set of equal-arity hyperedges
admits a linked location with the stated interface bound and with the local
paths to selected required edges. -/
theorem linkedLocationOfRestrictedEdges {W : Finset (Fin G.vertices)} {w h : ℕ}
    (free : T.Free W) (bound : W.card ≤ w) (positive : 0 < h) (large : (w + h) ^ (h + 1) + h ≤ theta)
    (J : Finset (Fin G.edges)) (f : Fin G.edges)
    (arity : ∀ e ∈ J, (G.ends e).length = h)
    (restricted : ∀ e ∈ J, ¬ Disjoint (G.ends e).toFinset W ∨ ¬ T.Free (W ∪ (G.ends e).toFinset)) :
    ∃ X : Finset (Fin G.vertices), X.card ≤ (w + h) ^ (h + 1) ∧ ∃ L : T.Location J X h,
      L.HasBoundaryPaths ∧ (∀ s ∈ L.members, EdgeTieBreaker.Linked T f s) ∧
      ∀ s ∈ L.members, (∃ e ∈ s.leftEdges \ J, ∀ v ∈ G.ends e, v ∈ s.boundary) → f ∈ s.leftEdges := by
  obtain ⟨X₀, _, size, L₀⟩ := T.locationOfRestrictedEdges free bound positive large J arity restricted
  obtain ⟨X, small, L⟩ := Location.exists_linked_location f L₀
  exact ⟨X, small.trans size, L⟩

end Tangle
end ImmersionAssembly.RobertsonSeymour
