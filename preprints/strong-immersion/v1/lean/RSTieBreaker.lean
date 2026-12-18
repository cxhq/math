import RSSeparations
import Mathlib.Combinatorics.Colex
import Mathlib.Data.List.Chain

namespace ImmersionAssembly.RobertsonSeymour

open Finset

variable {Q : Type*} {rank : ℕ} {G : MarkedHypergraph Q rank}

namespace Separation

@[simp] theorem flip_flip (s : Separation G) : s.flip.flip = s := by
  refine Separation.ext ?_ ?_ ?_ <;> try rfl
  ext e
  simp [flip]

theorem flip_le_flip {s t : Separation G} (h : s ≤ t) : t.flip ≤ s.flip := by
  refine ⟨h.2.1, h.1, ?_⟩
  intro e he
  exact mem_rightEdges.mpr (fun hm => mem_rightEdges.mp he (h.2.2 hm))

/-- Move a hyperedge whose ends are all on the boundary from the left to the right. -/
def shiftRight (s : Separation G) (e : Fin G.edges)
    (endsInside : ∀ v ∈ G.ends e, v ∈ s.boundary) : Separation G where
  leftVertices := s.leftVertices
  rightVertices := s.rightVertices
  leftEdges := s.leftEdges.erase e
  covers := s.covers
  leftClosed f hf := s.leftClosed f (mem_of_mem_erase hf)
  rightClosed f hf v hv := by
    by_cases h : f = e
    · subst f
      exact (mem_inter.mp (endsInside v hv)).2
    · exact s.rightClosed f (fun he => hf (mem_erase.mpr ⟨h, he⟩)) v hv

@[simp] theorem shiftRight_order (s : Separation G) (e : Fin G.edges)
    (endsInside : ∀ v ∈ G.ends e, v ∈ s.boundary) : (s.shiftRight e endsInside).order = s.order := rfl

@[simp] theorem shiftRight_boundary (s : Separation G) (e : Fin G.edges)
    (endsInside : ∀ v ∈ G.ends e, v ∈ s.boundary) : (s.shiftRight e endsInside).boundary = s.boundary := rfl

theorem shiftRight_le (s : Separation G) (e : Fin G.edges)
    (endsInside : ∀ v ∈ G.ends e, v ∈ s.boundary) : s.shiftRight e endsInside ≤ s :=
  ⟨Subset.rfl, Subset.rfl, erase_subset _ _⟩

/-- Reroute a different part of a location around an extending separation. -/
def reroute (q t : Separation G) (Y : Finset (Fin G.vertices)) : Separation G :=
  (q.pad Y).meet t.flip

theorem reroute_le_flip (q t : Separation G) (Y : Finset (Fin G.vertices)) :
    q.reroute t Y ≤ t.flip := ⟨inter_subset_right, subset_union_right, inter_subset_right⟩

end Separation

namespace EdgeTieBreaker

abbrev Element (G : MarkedHypergraph Q rank) := Fin G.vertices ⊕ Fin G.edges

/-- The vertices and edges on the left of the separation. -/
def left (s : Separation G) : Finset (Element G) :=
  s.leftVertices.disjSum s.leftEdges

/-- The vertices and edges on the right of the separation. -/
def right (s : Separation G) : Finset (Element G) :=
  s.rightVertices.disjSum s.rightEdges

private theorem support_union (s : Separation G) : left s ∪ right s = univ := by
  ext (v | e)
  · simpa [left, right] using s.coversVertex v
  · simp [left, right, em]

private theorem left_flip (s : Separation G) : left s.flip = right s := rfl

private theorem right_flip (s : Separation G) : right s.flip = left s := by
  rw [← left_flip, s.flip_flip]

private theorem left_meet (s t : Separation G) : left (s.meet t) = left s ∩ left t := by
  ext (v | e) <;> simp [left, Separation.meet]

private theorem left_join (s t : Separation G) : left (s.join t) = left s ∪ left t := by
  ext (v | e) <;> simp [left, Separation.join]

private theorem right_meet (s t : Separation G) : right (s.meet t) = right s ∪ right t := by
  ext (v | e)
  · simp [right, Separation.meet]
  · simp [right, Separation.meet]
    tauto

private theorem right_join (s t : Separation G) : right (s.join t) = right s ∩ right t := by
  ext (v | e) <;> simp [right, Separation.join]

private theorem left_injective_right (s t : Separation G) (hl : left s = left t)
    (hr : right s = right t) : s = t := by
  refine Separation.ext ?_ ?_ ?_
  · ext v
    simpa [left] using (Finset.ext_iff.mp hl (Sum.inl v))
  · ext v
    simpa [right] using (Finset.ext_iff.mp hr (Sum.inl v))
  · ext e
    simpa [left] using (Finset.ext_iff.mp hl (Sum.inr e))

noncomputable section

/-- Distinct exponents for the vertices and edges of the graph. -/
def index : Element G ↪ ℕ :=
  (Fintype.equivFin (Element G)).toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩

private def weight (S : Finset (Element G)) : ℕ := ∑ x ∈ S, 2 ^ index x

private theorem weight_mono {S U : Finset (Element G)} (h : S ⊆ U) : weight S ≤ weight U :=
  sum_le_sum_of_subset h

private theorem weight_strict {S U : Finset (Element G)} (h : S ⊂ U) : weight S < weight U := by
  have sub := (Finset.ssubset_iff_subset_ne.mp h).1
  have nonempty : (U \ S).Nonempty := sdiff_nonempty.mpr (fun rev =>
    (Finset.ssubset_iff_subset_ne.mp h).2 (Subset.antisymm sub rev))
  have pos : 0 < weight (U \ S) := sum_pos (fun _ _ => by positivity) nonempty
  have eq : weight (U \ S) + weight S = weight U := sum_sdiff sub
  omega

private theorem weight_inj : Function.Injective (weight (G := G)) := by
  intro S U h
  have H (X : Finset (Element G)) : weight X = ∑ n ∈ X.map index, 2 ^ n :=
    (sum_map X index (fun n : ℕ => 2 ^ n)).symm
  rw [H S, H U] at h
  exact Finset.map_injective index (Finset.geomSum_injective (by decide : 2 ≤ 2) h)

private theorem weight_modular (S U : Finset (Element G)) :
    weight (S ∪ U) + weight (S ∩ U) = weight S + weight U := by
  classical
  exact sum_union_inter

/-- The vertices and edges on the side containing the distinguished edge. -/
def markedSide (f : Fin G.edges) (s : Separation G) : Finset (Element G) :=
  if f ∈ s.leftEdges then left s else right s

private theorem markedSide_flip (f : Fin G.edges) (s : Separation G) :
    markedSide f s.flip = markedSide f s := by
  change (if f ∈ s.rightEdges then left s.flip else right s.flip) = markedSide f s
  by_cases hf : f ∈ s.leftEdges <;> simp [markedSide, hf, left_flip, right_flip]

/-- The weight of the elements outside the side containing the distinguished edge. -/
def secondary (f : Fin G.edges) (s : Separation G) : ℕ := weight (univ \ markedSide f s)

/-- The weight of the elements in both sides of the separation. -/
def tertiary (s : Separation G) : ℕ := weight (left s ∩ right s)

/-- The edge-based tie-breaker in Graph Minors XXIII, (7.3). -/
def score (f : Fin G.edges) (s : Separation G) : ℕ ×ₗ (ℕ ×ₗ ℕ) :=
  toLex (s.order, toLex (secondary f s, tertiary s))

@[simp] theorem score_flip (f : Fin G.edges) (s : Separation G) : score f s.flip = score f s := by
  simp [score, secondary, markedSide_flip, tertiary, left_flip, right_flip, inter_comm]

theorem order_lt_of_lt {f : Fin G.edges} {s t : Separation G} (h : s.order < t.order) :
    score f s < score f t := Prod.Lex.left _ _ h

theorem order_le_of_score_le {f : Fin G.edges} {s t : Separation G} (h : score f s ≤ score f t) :
    s.order ≤ t.order := by
  by_contra! h'
  exact (not_lt_of_ge h) (order_lt_of_lt h')

private theorem secondary_submodular (f : Fin G.edges) (s t : Separation G) :
    secondary f (s.meet t) + secondary f (s.join t) ≤ secondary f s + secondary f t := by
  classical
  have complementUnion (A B : Finset (Element G)) : univ \ (A ∪ B) = (univ \ A) ∩ (univ \ B) := by
    ext x
    simp
  have complementInter (A B : Finset (Element G)) : univ \ (A ∩ B) = (univ \ A) ∪ (univ \ B) := by
    ext x
    simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_inter]
    tauto
  have reverseSubset {A B : Finset (Element G)} (h : A ⊆ B) : univ \ B ⊆ univ \ A :=
    fun _ hx => mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun hx' => (mem_sdiff.mp hx).2 (h hx')⟩
  by_cases hs : f ∈ s.leftEdges <;> by_cases ht : f ∈ t.leftEdges
  · simp only [secondary, markedSide, Separation.meet, Separation.join, mem_inter, mem_union,
      hs, ht, and_self, or_self, if_true]
    change weight (univ \ left (s.meet t)) + weight (univ \ left (s.join t)) ≤
      weight (univ \ left s) + weight (univ \ left t)
    rw [left_meet, left_join, complementInter, complementUnion, weight_modular]
  · have hm : f ∉ (s.meet t).leftEdges := fun hx => ht (mem_inter.mp hx).2
    have hj : f ∈ (s.join t).leftEdges := mem_union_left _ hs
    simp only [secondary, markedSide, hs, ht, hm, hj, if_true, if_false, right_meet, left_join]
    have h₁ := weight_mono (reverseSubset (subset_union_right (s₁ := right s) (s₂ := right t)))
    have h₂ := weight_mono (reverseSubset (subset_union_left (s₁ := left s) (s₂ := left t)))
    omega
  · have hm : f ∉ (s.meet t).leftEdges := fun hx => hs (mem_inter.mp hx).1
    have hj : f ∈ (s.join t).leftEdges := mem_union_right _ ht
    simp only [secondary, markedSide, hs, ht, hm, hj, if_true, if_false, right_meet, left_join]
    exact Nat.add_le_add (weight_mono (reverseSubset subset_union_left))
      (weight_mono (reverseSubset subset_union_right))
  · have hm : f ∉ (s.meet t).leftEdges := fun hx => hs (mem_inter.mp hx).1
    have hj : f ∉ (s.join t).leftEdges := fun hx => (mem_union.mp hx).elim hs ht
    simp only [secondary, markedSide, hs, ht, hm, hj, if_false, right_meet, right_join,
      complementInter, complementUnion, add_comm (weight ((univ \ right s) ∩ (univ \ right t))),
      weight_modular, le_refl]

private theorem tertiary_modular (s t : Separation G) :
    tertiary (s.meet t) + tertiary (s.join t) = tertiary s + tertiary t := by
  classical
  have split (p : Separation G) : weight (univ : Finset (Element G)) + tertiary p =
      weight (left p) + weight (right p) := by
    rw [tertiary, ← support_union p, weight_modular]
  have hm := split (s.meet t)
  have hj := split (s.join t)
  have hs := split s
  have ht := split t
  rw [left_meet, right_meet] at hm
  rw [left_join, right_join] at hj
  have hl := weight_modular (left s) (left t)
  have hr := weight_modular (right s) (right t)
  omega

/-- The uncrossing axiom for the edge-based tie-breaker. -/
theorem score_corner (f : Fin G.edges) (s t : Separation G) :
    score f (s.join t) ≤ score f s ∨ score f (s.meet t) < score f t := by
  have h₁ := s.order_meet_add_order_join t
  have h₂ := secondary_submodular f s t
  have h₃ := tertiary_modular s t
  by_contra! h
  rcases h with ⟨hjoin, hmeet⟩
  rw [Prod.Lex.lt_iff] at hjoin
  rw [Prod.Lex.le_iff] at hmeet
  simp only [score, ofLex_toLex] at hjoin hmeet
  rcases hjoin with hjoin | ⟨hjoin, hjoin'⟩
  · rcases hmeet with hmeet | ⟨hmeet, _⟩ <;> omega
  · rcases hmeet with hmeet | ⟨hmeet, hmeet'⟩
    · omega
    · rw [Prod.Lex.lt_iff] at hjoin'
      rw [Prod.Lex.le_iff] at hmeet'
      simp only [ofLex_toLex] at hjoin' hmeet'
      rcases hjoin' with hjoin' | ⟨hjoin', hjoin''⟩
      · rcases hmeet' with hmeet' | ⟨hmeet', _⟩ <;> omega
      · rcases hmeet' with hmeet' | ⟨hmeet', hmeet''⟩ <;> omega


private theorem equal_of_score_of_left {f : Fin G.edges} {s t : Separation G}
    (hs : f ∈ s.leftEdges) (ht : f ∈ t.leftEdges) (eq : score f s = score f t) : s = t := by
  have second := congrArg (fun x => (ofLex (ofLex x).2).1) eq
  have third := congrArg (fun x => (ofLex (ofLex x).2).2) eq
  have complements : univ \ left s = univ \ left t := weight_inj (by
    simpa [score, secondary, markedSide, hs, ht] using second)
  have boundaryEq : left s ∩ right s = left t ∩ right t := weight_inj (by
    simpa [score, tertiary] using third)
  have leftEq : left s = left t := by
    ext x
    have H := Finset.ext_iff.mp complements x
    simp only [mem_sdiff, mem_univ, true_and] at H
    tauto
  have aux (p : Separation G) : right p = (univ \ left p) ∪ (left p ∩ right p) := by
    ext x
    have H := mem_union.mp (support_union p ▸ (mem_univ x))
    simp only [mem_union, mem_sdiff, mem_univ, true_and, mem_inter]
    tauto
  exact left_injective_right s t leftEq ((aux s).trans (by rw [complements, boundaryEq, ← aux t]))

/-- The score identifies both sides up to reversal. -/
theorem score_eq_iff (f : Fin G.edges) (s t : Separation G) :
    score f s = score f t ↔ s = t ∨ s = t.flip := by
  refine ⟨?_, ?_⟩
  · intro eq
    by_cases hs : f ∈ s.leftEdges <;> by_cases ht : f ∈ t.leftEdges
    · exact Or.inl (equal_of_score_of_left hs ht eq)
    · exact Or.inr (equal_of_score_of_left hs (Separation.mem_rightEdges.mpr ht) (by rwa [score_flip]))
    · have h : s.flip = t := equal_of_score_of_left (Separation.mem_rightEdges.mpr hs) ht (by rwa [score_flip])
      exact Or.inr (by simpa using congrArg Separation.flip h)
    · have h : s.flip = t.flip := equal_of_score_of_left (Separation.mem_rightEdges.mpr hs)
        (Separation.mem_rightEdges.mpr ht) (by rwa [score_flip, score_flip])
      exact Or.inl (by simpa using congrArg Separation.flip h)
  · rintro (rfl | rfl) <;> simp

private theorem score_corner' (f : Fin G.edges) (s t : Separation G) :
    score f (s.join t) < score f s ∨ score f (s.meet t) ≤ score f t := by
  have h₁ := s.order_meet_add_order_join t
  have h₂ := secondary_submodular f s t
  have h₃ := tertiary_modular s t
  by_contra! h
  rcases h with ⟨hjoin, hmeet⟩
  rw [Prod.Lex.le_iff] at hjoin
  rw [Prod.Lex.lt_iff] at hmeet
  simp only [score, ofLex_toLex] at hjoin hmeet
  rcases hmeet with hmeet | ⟨hmeet, hmeet'⟩
  · rcases hjoin with hjoin | ⟨hjoin, _⟩ <;> omega
  · rcases hjoin with hjoin | ⟨hjoin, hjoin'⟩
    · omega
    · rw [Prod.Lex.lt_iff] at hmeet'
      rw [Prod.Lex.le_iff] at hjoin'
      simp only [ofLex_toLex] at hmeet' hjoin'
      rcases hmeet' with hmeet' | ⟨hmeet', hmeet''⟩
      · rcases hjoin' with hjoin' | ⟨hjoin', _⟩ <;> omega
      · rcases hjoin' with hjoin' | ⟨hjoin', hjoin''⟩ <;> omega

private theorem score_shiftRight_lt {f e : Fin G.edges} {s : Separation G}
    {endsInside : ∀ v ∈ G.ends e, v ∈ s.boundary}
    (he : e ∈ s.leftEdges) (hf : f ∉ s.leftEdges) :
    score f (s.shiftRight e endsInside) < score f s := by
  let r := s.shiftRight e endsInside
  have hfr : f ∉ r.leftEdges := fun hx => hf (mem_of_mem_erase hx)
  have hsubset : univ \ right r ⊆ univ \ right s := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _, fun hm => (mem_sdiff.mp hx).2 ?_⟩
    rcases x with v | j
    · simpa [right, r, Separation.shiftRight] using hm
    · simp only [right, inr_mem_disjSum, Separation.mem_rightEdges] at hm ⊢
      exact fun he => hm (mem_of_mem_erase he)
  have hstrict : univ \ right r ⊂ univ \ right s := (Finset.ssubset_iff_of_subset hsubset).mpr
    ⟨Sum.inr e, by simp [right, he], by simp [right, r, Separation.shiftRight]⟩
  have second : secondary f r < secondary f s := by
    simpa [secondary, markedSide, hf, hfr] using weight_strict hstrict
  exact Prod.Lex.right _ (Prod.Lex.left _ _ second)

/-- A separation is linked to a tangle if every extending separation in it
has at least the same edge-based score. -/
def Linked {theta : ℕ} (T : Tangle G theta) (f : Fin G.edges) (s : Separation G) : Prop :=
  ∀ t ∈ T.family, s ≤ t → score f s ≤ score f t

/-- The edge-shift obstruction in Graph Minors XXIII, (7.3)(iv).
A linked small side can contain a removable boundary edge whose shift destroys
linkage only if it also contains the distinguished edge. -/
theorem specialEdge_of_not_linked_shift {theta : ℕ} (T : Tangle G theta)
    {f e : Fin G.edges} {s : Separation G} (hs : s ∈ T.family) (linked : Linked T f s)
    (he : e ∈ s.leftEdges) (endsInside : ∀ v ∈ G.ends e, v ∈ s.boundary)
    (notLinked : ¬ Linked T f (s.shiftRight e endsInside)) : f ∈ s.leftEdges := by
  classical
  by_contra hf
  let r := s.shiftRight e endsInside
  have lower : score f r < score f s := score_shiftRight_lt he hf
  unfold Linked at notLinked
  push Not at notLinked
  obtain ⟨t, ht, rt, hlow⟩ := notLinked
  have ht' : score f t < score f s := hlow.trans lower
  have he' : e ∉ t.leftEdges := by
    intro h
    have st : s ≤ t := ⟨rt.1, rt.2.1, fun j hj => by
      by_cases eq : j = e
      · simpa [eq] using h
      · exact rt.2.2 (mem_erase.mpr ⟨eq, hj⟩)⟩
    exact (not_lt_of_ge (linked t ht st)) ht'
  have meetEq : s.meet t = r := by
    refine Separation.ext (inter_eq_left.mpr rt.1) (union_eq_left.mpr rt.2.1) ?_
    ext j
    change j ∈ s.leftEdges ∩ t.leftEdges ↔ j ∈ s.leftEdges.erase e
    exact ⟨fun h => mem_erase.mpr ⟨fun eq => he' (eq ▸ (mem_inter.mp h).2), (mem_inter.mp h).1⟩,
      fun h => mem_inter.mpr ⟨mem_of_mem_erase h, rt.2.2 h⟩⟩
  rcases score_corner' f s t with hj | hm
  · have ho := order_le_of_score_le hj.le
    exact (not_lt_of_ge (linked _ (T.join_mem hs ht (ho.trans_lt (T.bounded _ hs)))
      (s.le_join_left t))) hj
  · rw [meetEq] at hm
    exact (not_lt_of_ge hm) hlow

private theorem left_subset_of_le {s t : Separation G} (h : s ≤ t) : left s ⊆ left t := by
  intro x hx
  rcases x with v | e
  · simpa only [left, inl_mem_disjSum] using h.1 (by simpa only [left, inl_mem_disjSum] using hx)
  · simpa only [left, inr_mem_disjSum] using h.2.2 (by simpa only [left, inr_mem_disjSum] using hx)

private theorem right_subset_of_le {s t : Separation G} (h : s ≤ t) : right t ⊆ right s := by
  rw [← left_flip, ← left_flip]
  exact left_subset_of_le (Separation.flip_le_flip h)

private theorem outside_antitone {A B : Finset (Element G)} (h : A ⊆ B) :
    weight (univ \ B) ≤ weight (univ \ A) :=
  weight_mono (fun _ hx => mem_sdiff.mpr ⟨mem_univ _, fun h' => (mem_sdiff.mp hx).2 (h h')⟩)

private theorem outside_injective : Function.Injective (fun A : Finset (Element G) => weight (univ \ A)) := by
  intro A B eq
  have complements := weight_inj eq
  ext v
  have h := Finset.ext_iff.mp complements v
  simp only [mem_sdiff, mem_univ, true_and] at h
  tauto

private theorem eq_of_left_eq_of_le_eq_order {s t : Separation G} (st : s ≤ t) (ord : s.order = t.order)
    (eq : left s = left t) : s = t := by
  have eqV : s.leftVertices = t.leftVertices := by
    ext v
    simpa [left] using (Finset.ext_iff.mp eq (Sum.inl v))
  have eqE : s.leftEdges = t.leftEdges := by
    ext e
    simpa [left] using (Finset.ext_iff.mp eq (Sum.inr e))
  have hs := s.order_identity
  have ht := t.order_identity
  rw [ord, eqV] at hs
  exact Separation.ext eqV (eq_of_subset_of_card_le st.2.1 (by omega)).symm eqE

private theorem eq_of_right_eq_of_le_eq_order {s t : Separation G} (st : s ≤ t) (ord : s.order = t.order)
    (eq : right s = right t) : s = t := by
  have h : t.flip = s.flip := eq_of_left_eq_of_le_eq_order (Separation.flip_le_flip st)
    (by simpa using ord.symm) eq.symm
  simpa using (congrArg Separation.flip h).symm

theorem secondary_le_of_score_lt_of_order_eq {f : Fin G.edges} {s t : Separation G}
    (ord : s.order = t.order) (better : score f t < score f s) : secondary f t ≤ secondary f s := by
  rw [Prod.Lex.lt_iff] at better
  simp only [score, ofLex_toLex, ord, lt_self_iff_false, true_and, false_or] at better
  rw [Prod.Lex.lt_iff] at better
  simp only [ofLex_toLex] at better
  exact better.elim le_of_lt (fun h => h.1.le)

/-- A same-order improvement extending the left side must contain the
edge on which the tie-breaker is based. -/
theorem specialEdge_of_score_lt_of_le_order_eq {f : Fin G.edges} {s t : Separation G}
    (st : s ≤ t) (ord : s.order = t.order) (better : score f t < score f s) : f ∈ t.leftEdges := by
  by_contra ht
  have hs : f ∉ s.leftEdges := fun hx => ht (st.2.2 hx)
  have lower := secondary_le_of_score_lt_of_order_eq ord better
  have upper := outside_antitone (right_subset_of_le st)
  have eq : right s = right t := outside_injective (le_antisymm upper (by
    simpa only [secondary, markedSide, if_neg hs, if_neg ht] using lower))
  have h := eq_of_right_eq_of_le_eq_order st ord eq
  rw [h] at better
  exact (lt_irrefl _) better

/-- Once an extending separation has retained both the order and secondary
score, a strict improvement is impossible inside the tangle. -/
theorem eq_of_secondary_eq_of_le_order_eq {theta : ℕ} (T : Tangle G theta) {f : Fin G.edges}
    {s t : Separation G} (ht : t ∈ T.family) (st : s ≤ t) (ord : s.order = t.order)
    (hf : f ∈ t.leftEdges) (heq : secondary f t = secondary f s) : s = t := by
  by_cases hs : f ∈ s.leftEdges
  · have eq : left s = left t := outside_injective (by simpa [secondary, markedSide, hs, hf] using heq.symm)
    exact eq_of_left_eq_of_le_eq_order st ord eq
  · have eq : left t = right s := outside_injective (by simpa [secondary, markedSide, hs, hf] using heq)
    have eqV : t.leftVertices = s.rightVertices := by
      ext v
      simpa [left, right] using (Finset.ext_iff.mp eq (Sum.inl v))
    have all : t.leftVertices = univ := by
      rw [← s.covers]
      exact Subset.antisymm (by rw [s.covers]; exact subset_univ _) (union_subset st.1 (by rw [eqV]))
    exact (T.proper _ ht all).elim

/-- Rerouting the remaining parts of the location does not increase their
secondary scores when the extending separation improves the old one. -/
theorem secondary_reroute_le {f : Fin G.edges} {q s t : Separation G} {Y : Finset (Fin G.vertices)}
    (qs : q ≤ s.flip) (hf : f ∈ t.leftEdges) (hs : secondary f t ≤ secondary f s) :
    secondary f (q.reroute t Y) ≤ secondary f q := by
  have nR : f ∉ (q.reroute t Y).leftEdges := fun h => Separation.mem_rightEdges.mp (mem_inter.mp h).2 hf
  have rightT : left t ⊆ right (q.reroute t Y) := by
    have h := right_subset_of_le (q.reroute_le_flip t Y)
    simpa only [right_flip] using h
  by_cases hq : f ∈ q.leftEdges
  · have ns : f ∉ s.leftEdges := Separation.mem_rightEdges.mp (qs.2.2 hq)
    have lq : left q ⊆ right s := left_subset_of_le qs
    have steps := (outside_antitone rightT).trans
      ((show weight (univ \ left t) ≤ weight (univ \ right s) by
        simpa [secondary, markedSide, hf, ns] using hs).trans (outside_antitone lq))
    simpa [secondary, markedSide, hq, nR] using steps
  · have h : right q ⊆ right (q.reroute t Y) := by
      rw [Separation.reroute, right_meet]
      refine Subset.trans ?_ (subset_union_left (s₁ := right (q.pad Y)))
      intro x hx
      rcases x with v | e
      · have hv : v ∈ q.rightVertices := by simpa [right] using hx
        simpa [right, Separation.pad] using (mem_union_left Y hv)
      · simpa [right, Separation.pad] using hx
    simpa [secondary, markedSide, hq, nR] using outside_antitone h

end
end EdgeTieBreaker

namespace Separation

/-- The skeleton of the left subhypergraph. -/
def LeftAdjacent (s : Separation G) (u v : Fin G.vertices) : Prop :=
  u ≠ v ∧ ∃ e ∈ s.leftEdges, u ∈ G.ends e ∧ v ∈ G.ends e

/-- Vertex-disjoint paths from the boundary outside `X` to the ends of `e`
in the left skeleton with `X` deleted. The listed part of each path follows
its prescribed starting vertex. -/
structure BoundaryPaths (s : Separation G) (X : Finset (Fin G.vertices)) (e : Fin G.edges) where
  tail : ↥(s.boundary \ X) → List (Fin G.vertices)
  nodup : ∀ a, (a.val :: tail a).Nodup
  adjacent : ∀ a, (a.val :: tail a).IsChain s.LeftAdjacent
  outside : ∀ a, ∀ v ∈ a.val :: tail a, v ∈ s.leftVertices \ X
  ends : ∀ a, ∃ v ∈ G.ends e, (a.val :: tail a).getLast? = some v
  disjoint : ∀ a b, a ≠ b → (a.val :: tail a).Disjoint (b.val :: tail b)

/-- A boundary edge can only join two different path start vertices. Therefore
shifting it to the right preserves every vertex-disjoint boundary linkage. -/
def BoundaryPaths.shiftRight {s : Separation G} {X : Finset (Fin G.vertices)} {e : Fin G.edges}
    (P : s.BoundaryPaths X e) (j : Fin G.edges)
    (endsInside : ∀ v ∈ G.ends j, v ∈ s.boundary) : (s.shiftRight j endsInside).BoundaryPaths X e where
  tail := P.tail
  nodup := P.nodup
  outside := P.outside
  ends := P.ends
  disjoint := P.disjoint
  adjacent a := by
    have onBoundary (v : Fin G.vertices) (hv : v ∈ a.val :: P.tail a)
        (bv : v ∈ s.boundary) : v = a.val := by
      let b : ↥(s.boundary \ X) := ⟨v, mem_sdiff.mpr ⟨bv, (mem_sdiff.mp (P.outside a v hv)).2⟩⟩
      by_contra h
      have neq : a ≠ b := fun heq => h (congrArg Subtype.val heq).symm
      exact P.disjoint a b neq hv (List.mem_cons_self ..)
    apply (P.adjacent a).imp_of_mem_imp
    intro u v hu hv h
    obtain ⟨ne, k, hk, hk1, hk2⟩ := h
    refine ⟨ne, k, mem_erase.mpr ⟨?_, hk⟩, hk1, hk2⟩
    rintro rfl
    exact ne ((onBoundary u hu (endsInside u hk1)).trans (onBoundary v hv (endsInside v hk2)).symm)

end Separation

namespace Tangle.Location

variable {theta h : ℕ} {T : Tangle G theta} {J : Finset (Fin G.edges)}
  {X : Finset (Fin G.vertices)}

open Separation

/-- The pointwise change of a location after shifting a nonrequired boundary edge. -/
def shiftRight (L : T.Location J X h) {s : Separation G} (hs : s ∈ L.members)
    (e : Fin G.edges) (notRequired : e ∉ J)
    (endsInside : ∀ v ∈ G.ends e, v ∈ s.boundary) : T.Location J X h where
  members := insert (s.shiftRight e endsInside) (L.members \ {s})
  small p hp := by
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · have hsmall := L.small s hs
      refine ⟨T.of_le (s.shiftRight_le e endsInside) hsmall.1 (by simpa using T.bounded s hsmall.1),
        hsmall.2.1, hsmall.2.2⟩
    · exact L.small p hp.1
  disjointSides p hp q hq neq := by
    rcases Set.mem_insert_iff.mp hp with rfl | hp <;> rcases Set.mem_insert_iff.mp hq with rfl | hq
    · exact (neq rfl).elim
    · exact (s.shiftRight_le e endsInside).trans (L.disjointSides s hs q hq.1 (Ne.symm hq.2))
    · exact (L.disjointSides p hp.1 s hs hp.2).trans (flip_le_flip (s.shiftRight_le e endsInside))
    · exact L.disjointSides p hp.1 q hq.1 neq
  covers j hj := by
    obtain ⟨p, hp, hpj⟩ := L.covers j hj
    by_cases ep : p = s
    · subst p
      exact ⟨_, Set.mem_insert _ _, mem_erase.mpr ⟨fun eq => notRequired (eq ▸ hj), hpj⟩⟩
    · exact ⟨p, Set.mem_insert_of_mem _ ⟨hp, ep⟩, hpj⟩

/-- The finite set of edges covered by the left sides of a location. -/
noncomputable def leftEdgeUnion (L : T.Location J X h) : Finset (Fin G.edges) :=
  ({e | ∃ s ∈ L.members, e ∈ s.leftEdges} : Set (Fin G.edges)).toFinite.toFinset

@[simp] theorem mem_leftEdgeUnion {L : T.Location J X h} {e : Fin G.edges} :
    e ∈ L.leftEdgeUnion ↔ ∃ s ∈ L.members, e ∈ s.leftEdges := Set.Finite.mem_toFinset _

private theorem leftEdgeUnion_shiftRight_ssubset (L : T.Location J X h) {s : Separation G}
    (hs : s ∈ L.members) {e : Fin G.edges} (he : e ∈ s.leftEdges) (notRequired : e ∉ J)
    (endsInside : ∀ v ∈ G.ends e, v ∈ s.boundary) :
    (L.shiftRight hs e notRequired endsInside).leftEdgeUnion ⊂ L.leftEdgeUnion := by
  have sub : (L.shiftRight hs e notRequired endsInside).leftEdgeUnion ⊆ L.leftEdgeUnion := by
    intro f hf
    obtain ⟨p, hp, hpf⟩ := mem_leftEdgeUnion.mp hf
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · exact mem_leftEdgeUnion.mpr ⟨s, hs, mem_of_mem_erase hpf⟩
    · exact mem_leftEdgeUnion.mpr ⟨p, hp.1, hpf⟩
  refine (Finset.ssubset_iff_of_subset sub).mpr ⟨e, mem_leftEdgeUnion.mpr ⟨s, hs, he⟩, ?_⟩
  intro hf
  obtain ⟨p, hp, hpe⟩ := mem_leftEdgeUnion.mp hf
  rcases Set.mem_insert_iff.mp hp with rfl | hp
  · exact (mem_erase.mp hpe).1 rfl
  · exact mem_rightEdges.mp ((L.disjointSides p hp.1 s hs hp.2).2.2 hpe) he

/-- Every part of the location has the disjoint paths specified in (7.3)(iii). -/
def HasBoundaryPaths (L : T.Location J X h) : Prop :=
  ∀ s ∈ L.members, ∃ e ∈ J ∩ s.leftEdges, Nonempty (s.BoundaryPaths X e)

private theorem hasBoundaryPaths_shiftRight (L : T.Location J X h) {s : Separation G}
    (hs : s ∈ L.members) (e : Fin G.edges) (notRequired : e ∉ J)
    (endsInside : ∀ v ∈ G.ends e, v ∈ s.boundary) (paths : L.HasBoundaryPaths) :
    (L.shiftRight hs e notRequired endsInside).HasBoundaryPaths := by
  intro p hp
  rcases Set.mem_insert_iff.mp hp with rfl | hp
  · obtain ⟨j, hj, ⟨P⟩⟩ := paths s hs
    have hj' := mem_inter.mp hj
    exact ⟨j, mem_inter.mpr ⟨hj'.1, mem_erase.mpr ⟨fun eq => notRequired (eq ▸ hj'.1), hj'.2⟩⟩,
      ⟨P.shiftRight e endsInside⟩⟩
  · exact paths p hp.1

/-- Graph Minors XXIII, (7.3)(iv), given a location satisfying (ii) and (iii).
A location can be chosen so that the distinguished edge is on the left of
any part with a nonrequired edge entirely within its boundary. -/
theorem exists_location_with_specialEdge (f : Fin G.edges)
    (existsLoc : ∃ L : T.Location J X h, L.HasBoundaryPaths ∧
      ∀ s ∈ L.members, EdgeTieBreaker.Linked T f s) :
    ∃ L : T.Location J X h, L.HasBoundaryPaths ∧
      (∀ s ∈ L.members, EdgeTieBreaker.Linked T f s) ∧
      ∀ s ∈ L.members, (∃ e ∈ s.leftEdges \ J, ∀ v ∈ G.ends e, v ∈ s.boundary) →
        f ∈ s.leftEdges := by
  classical
  let admissible (n : ℕ) := ∃ L : T.Location J X h,
    L.leftEdgeUnion.card = n ∧ L.HasBoundaryPaths ∧ ∀ s ∈ L.members, EdgeTieBreaker.Linked T f s
  have admissibleExists : ∃ n, admissible n := by
    obtain ⟨L, paths, linked⟩ := existsLoc
    exact ⟨_, L, rfl, paths, linked⟩
  obtain ⟨L, size, paths, linked⟩ := Nat.find_spec admissibleExists
  refine ⟨L, paths, linked, ?_⟩
  intro s hs exception
  obtain ⟨e, he, endsInside⟩ := exception
  obtain ⟨isLeft, notRequired⟩ := mem_sdiff.mp he
  let L' := L.shiftRight hs e notRequired endsInside
  have notLinked : ¬EdgeTieBreaker.Linked T f (s.shiftRight e endsInside) := by
    intro hlink
    have changedLinks : ∀ p ∈ L'.members, EdgeTieBreaker.Linked T f p := by
      intro p hp
      rcases Set.mem_insert_iff.mp hp with rfl | hp
      · exact hlink
      · exact linked p hp.1
    have hmin := Nat.find_min' admissibleExists ⟨L', rfl,
      hasBoundaryPaths_shiftRight L hs e notRequired endsInside paths, changedLinks⟩
    have decreased := card_lt_card (leftEdgeUnion_shiftRight_ssubset L hs isLeft notRequired endsInside)
    exact (not_lt_of_ge (size.trans_le hmin)) decreased
  exact EdgeTieBreaker.specialEdge_of_not_linked_shift T (L.small s hs).1 (linked s hs)
    isLeft endsInside notLinked

/-- At most one part of a location can have the distinguished edge on its left. -/
theorem eq_of_specialEdge {L : T.Location J X h} {s t : Separation G} (hs : s ∈ L.members)
    (ht : t ∈ L.members) {f : Fin G.edges} (fs : f ∈ s.leftEdges) (ft : f ∈ t.leftEdges) : s = t := by
  by_contra ne
  exact mem_rightEdges.mp ((L.disjointSides s hs t ht ne).2.2 fs) ft


/-- The exponentially weighted sum of the orders, as used in (7.3). -/
noncomputable def orderWeight (L : T.Location J X h) : ℕ :=
  ∑ s ∈ L.members.toFinite.toFinset, (G.edges + 1) ^ s.order

private theorem member_count_le {K : Finset (Fin G.edges)} {k : ℕ} (L : T.Location K X k)
    (witness : ∀ s ∈ L.members, ∃ e ∈ K, e ∈ s.leftEdges) :
    L.members.toFinite.toFinset.card ≤ G.edges := by
  classical
  let E (s : ↥L.members.toFinite.toFinset) : Fin G.edges :=
    (witness s (Set.Finite.mem_toFinset _ |>.mp s.property)).choose
  have covers (s : ↥L.members.toFinite.toFinset) : E s ∈ s.val.leftEdges :=
    (witness s (Set.Finite.mem_toFinset _ |>.mp s.property)).choose_spec.2
  have inj : Function.Injective E := by
    intro s t same
    by_contra different
    have ne : s.val ≠ t.val := fun eq => different (Subtype.ext eq)
    exact mem_rightEdges.mp ((L.disjointSides s (Set.Finite.mem_toFinset _ |>.mp s.property) t
      (Set.Finite.mem_toFinset _ |>.mp t.property) ne).2.2 (covers s)) (same ▸ covers t)
  simpa using Fintype.card_le_of_injective E inj

private def splice (L : T.Location J X h) {s : Separation G} (hs : s ∈ L.members)
    (M : T.Location (J ∩ s.leftEdges) X (s.boundary \ X).card)
    (below : ∀ q ∈ M.members, q ≤ s) : T.Location J X h where
  members := M.members ∪ (L.members \ {s})
  small p hp := by
    rcases hp with hp | hp
    · have hsmall := M.small p hp
      exact ⟨hsmall.1, hsmall.2.1, hsmall.2.2.trans (L.small s hs).2.2⟩
    · exact L.small p hp.1
  disjointSides p hp q hq neq := by
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact M.disjointSides p hp q hq neq
    · exact (below p hp).trans (L.disjointSides s hs q hq.1 (Ne.symm hq.2))
    · exact (L.disjointSides p hp.1 s hs hp.2).trans (flip_le_flip (below q hq))
    · exact L.disjointSides p hp.1 q hq.1 neq
  covers e he := by
    by_cases h : e ∈ s.leftEdges
    · obtain ⟨p, hp, hpe⟩ := M.covers e (mem_inter.mpr ⟨he, h⟩)
      exact ⟨p, Or.inl hp, hpe⟩
    · obtain ⟨p, hp, hpe⟩ := L.covers e he
      exact ⟨p, Or.inr ⟨hp, fun eq => h (eq ▸ hpe)⟩, hpe⟩

private theorem splice_orderWeight_lt (L : T.Location J X h) {s : Separation G} (hs : s ∈ L.members)
    (M : T.Location (J ∩ s.leftEdges) X (s.boundary \ X).card)
    (below : ∀ q ∈ M.members, q ≤ s) (witness : ∀ q ∈ M.members, ∃ e ∈ J ∩ s.leftEdges, e ∈ q.leftEdges) :
    (L.splice hs M below).orderWeight < L.orderWeight := by
  classical
  let L' := L.splice hs M below
  let weight (q : Separation G) := (G.edges + 1) ^ q.order
  let K := M.members.toFinite.toFinset
  let F := L.members.toFinite.toFinset
  have cover : L'.members.toFinite.toFinset = K ∪ F.erase s := by
    ext q
    simp [L', splice, K, F, and_comm]
  have split := sum_union_inter (s₁ := K) (s₂ := F.erase s) (f := weight)
  have entire := sum_erase_add F weight (Set.Finite.mem_toFinset _ |>.mpr hs)
  have small : M.orderWeight < weight s := by
    rcases K.eq_empty_or_nonempty with hK | ⟨q, hq⟩
    · change ∑ q ∈ K, weight q < weight s
      rw [hK, sum_empty]
      dsimp [weight]
      positivity
    · have smaller {p : Separation G} (hp : p ∈ K) : p.order < s.order := by
        have hs' := card_sdiff_add_card_eq_card (L.small s hs).2.1
        have qsmall := M.small p (Set.Finite.mem_toFinset _ |>.mp hp)
        have hp' := card_sdiff_add_card_eq_card qsmall.2.1
        change (s.boundary \ X).card + X.card = s.order at hs'
        change (p.boundary \ X).card + X.card = p.order at hp'
        have low := qsmall.2.2
        omega
      have lower := smaller hq
      let n := s.order - 1
      have eq : n + 1 = s.order := by omega
      have pos : 0 < G.edges + 1 := Nat.succ_pos _
      have uniform : ∑ p ∈ K, weight p ≤ K.card * (G.edges + 1) ^ n := by
        calc
          ∑ p ∈ K, weight p ≤ ∑ _ ∈ K, (G.edges + 1) ^ n := by
            refine sum_le_sum (fun p hp => ?_)
            have below : p.order < s.order := smaller hp
            exact Nat.pow_le_pow_right pos (show p.order ≤ n by omega)
          _ = K.card * (G.edges + 1) ^ n := by simp
      change ∑ p ∈ K, weight p < weight s
      have bound := Nat.mul_le_mul_right ((G.edges + 1) ^ n) (member_count_le M witness)
      have tight := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self G.edges) (pow_pos pos n)
      have estimate := uniform.trans_lt (bound.trans_lt tight)
      rwa [mul_comm (G.edges + 1), ← pow_succ, eq] at estimate
  change (∑ q ∈ L'.members.toFinite.toFinset, weight q) < ∑ q ∈ F, weight q
  rw [cover]
  change (∑ q ∈ K, weight q) < weight s at small
  omega

/-- The minimum-order consequence of Graph Minors XXIII, (7.3)(iii).
Each part has an edge for which no smaller separation contained in that part
covers the edge and retains the common boundary. -/
theorem no_smaller_separation_of_min_orderWeight (L : T.Location J X h)
    (minimal : ∀ M : T.Location J X h, L.orderWeight ≤ M.orderWeight) :
    ∀ s ∈ L.members, ∃ e ∈ J ∩ s.leftEdges,
      ∀ p : Separation G, p ≤ s → X ⊆ p.boundary → e ∈ p.leftEdges → s.order ≤ p.order := by
  classical
  intro s hs
  by_contra! h
  have ssmall := L.small s hs
  have eligible (e : Fin G.edges) (he : e ∈ J ∩ s.leftEdges) :
      ∃ p ∈ T.family, X ⊆ p.boundary ∧ (p.boundary \ X).card < (s.boundary \ X).card ∧
        e ∈ p.leftEdges ∧ p ≤ s := by
    obtain ⟨p, ps, inside, contains, smaller⟩ := h e he
    have small : (p.boundary \ X).card < (s.boundary \ X).card := by
      have hp := card_sdiff_add_card_eq_card inside
      have hs := card_sdiff_add_card_eq_card ssmall.2.1
      change (p.boundary \ X).card + X.card = p.order at hp
      change (s.boundary \ X).card + X.card = s.order at hs
      omega
    exact ⟨p, T.of_le ps ssmall.1 (smaller.trans (T.bounded _ ssmall.1)), inside, small, contains, ps⟩
  obtain ⟨M, m⟩ := T.locationOfSmallSeparationsBelow s eligible
  have lt := splice_orderWeight_lt L hs M (fun p hp => (m p hp).1) (fun p hp => (m p hp).2)
  exact (not_lt_of_ge (minimal _)) lt

/-- The order-minimal location exists whenever a location is available. -/
theorem exists_location_with_no_smaller_separation (available : Nonempty (T.Location J X h)) :
    ∃ L : T.Location J X h, ∀ s ∈ L.members, ∃ e ∈ J ∩ s.leftEdges,
      ∀ p : Separation G, p ≤ s → X ⊆ p.boundary → e ∈ p.leftEdges → s.order ≤ p.order := by
  classical
  let admissible (n : ℕ) := ∃ L : T.Location J X h, L.orderWeight = n
  have existsWeight : ∃ n, admissible n := by
    obtain ⟨L⟩ := available
    exact ⟨_, L, rfl⟩
  obtain ⟨L, eq⟩ := Nat.find_spec existsWeight
  refine ⟨L, L.no_smaller_separation_of_min_orderWeight (fun M => ?_)⟩
  rw [eq]
  exact Nat.find_min' existsWeight ⟨M, rfl⟩

end Tangle.Location
end ImmersionAssembly.RobertsonSeymour
