import MarkedHypergraph
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.Preorder.Finite

namespace ImmersionAssembly.RobertsonSeymour

open Finset

variable {Q : Type*} {rank : ℕ} {G : MarkedHypergraph Q rank}

/-- A hypergraph separation in the sense of Graph Minors X and XXIII.
The two subhypergraphs cover the vertices and partition the hyperedges. -/
@[ext] structure Separation (G : MarkedHypergraph Q rank) where
  leftVertices : Finset (Fin G.vertices)
  rightVertices : Finset (Fin G.vertices)
  leftEdges : Finset (Fin G.edges)
  covers : leftVertices ∪ rightVertices = Finset.univ
  leftClosed : ∀ e ∈ leftEdges, ∀ v ∈ G.ends e, v ∈ leftVertices
  rightClosed : ∀ e ∉ leftEdges, ∀ v ∈ G.ends e, v ∈ rightVertices

instance : Finite (Separation G) :=
  Finite.of_injective (fun s => (s.leftVertices, s.rightVertices, s.leftEdges)) (by
    intro s t equal
    have h := Prod.mk.inj equal
    exact Separation.ext h.1 (Prod.mk.inj h.2).1 (Prod.mk.inj h.2).2)

namespace Separation

def rightEdges (s : Separation G) : Finset (Fin G.edges) := Finset.univ \ s.leftEdges

@[simp] theorem mem_rightEdges {s : Separation G} {e : Fin G.edges} :
    e ∈ s.rightEdges ↔ e ∉ s.leftEdges := by simp [rightEdges]

theorem coversVertex (s : Separation G) (v : Fin G.vertices) :
    v ∈ s.leftVertices ∨ v ∈ s.rightVertices :=
  mem_union.mp (s.covers ▸ mem_univ v)

/-- Extend the left subhypergraph and shrink the right one. -/
instance : PartialOrder (Separation G) where
  le s t := s.leftVertices ⊆ t.leftVertices ∧ t.rightVertices ⊆ s.rightVertices ∧
    s.leftEdges ⊆ t.leftEdges
  le_refl _ := ⟨Subset.rfl, Subset.rfl, Subset.rfl⟩
  le_trans _ _ _ a b := ⟨a.1.trans b.1, b.2.1.trans a.2.1, a.2.2.trans b.2.2⟩
  le_antisymm _ _ a b := Separation.ext
    (Subset.antisymm a.1 b.1) (Subset.antisymm b.2.1 a.2.1) (Subset.antisymm a.2.2 b.2.2)

def flip (s : Separation G) : Separation G where
  leftVertices := s.rightVertices
  rightVertices := s.leftVertices
  leftEdges := s.rightEdges
  covers := by rw [union_comm, s.covers]
  leftClosed e he := s.rightClosed e (mem_rightEdges.mp he)
  rightClosed e he := s.leftClosed e (by simpa using he)

def meet (s t : Separation G) : Separation G where
  leftVertices := s.leftVertices ∩ t.leftVertices
  rightVertices := s.rightVertices ∪ t.rightVertices
  leftEdges := s.leftEdges ∩ t.leftEdges
  covers := by
    ext v
    have hs := s.coversVertex v
    have ht := t.coversVertex v
    simp only [mem_union, mem_inter, mem_univ, iff_true]
    tauto
  leftClosed e he v hv := by
    rcases mem_inter.mp he with ⟨hes, het⟩
    exact mem_inter.mpr ⟨s.leftClosed e hes v hv, t.leftClosed e het v hv⟩
  rightClosed e he v hv := by
    by_cases hes : e ∈ s.leftEdges
    · exact mem_union_right _ (t.rightClosed e (fun het => he (mem_inter.mpr ⟨hes, het⟩)) v hv)
    · exact mem_union_left _ (s.rightClosed e hes v hv)

def join (s t : Separation G) : Separation G where
  leftVertices := s.leftVertices ∪ t.leftVertices
  rightVertices := s.rightVertices ∩ t.rightVertices
  leftEdges := s.leftEdges ∪ t.leftEdges
  covers := by
    ext v
    have hs := s.coversVertex v
    have ht := t.coversVertex v
    simp only [mem_union, mem_inter, mem_univ, iff_true]
    tauto
  leftClosed e he v hv := by
    rcases mem_union.mp he with hes | het
    · exact mem_union_left _ (s.leftClosed e hes v hv)
    · exact mem_union_right _ (t.leftClosed e het v hv)
  rightClosed e he v hv := mem_inter.mpr
    ⟨s.rightClosed e (fun hes => he (mem_union_left _ hes)) v hv,
      t.rightClosed e (fun het => he (mem_union_right _ het)) v hv⟩

theorem meet_le_left (s t : Separation G) : s.meet t ≤ s :=
  ⟨inter_subset_left, subset_union_left, inter_subset_left⟩

theorem le_meet {a s t : Separation G} (hs : a ≤ s) (ht : a ≤ t) : a ≤ s.meet t :=
  ⟨subset_inter hs.1 ht.1, union_subset hs.2.1 ht.2.1, subset_inter hs.2.2 ht.2.2⟩

theorem le_join_left (s t : Separation G) : s ≤ s.join t :=
  ⟨subset_union_left, inter_subset_left, subset_union_left⟩

theorem le_join_right (s t : Separation G) : t ≤ s.join t :=
  ⟨subset_union_right, inter_subset_right, subset_union_right⟩

theorem join_le {s t a : Separation G} (hs : s ≤ a) (ht : t ≤ a) : s.join t ≤ a :=
  ⟨union_subset hs.1 ht.1, subset_inter hs.2.1 ht.2.1, union_subset hs.2.2 ht.2.2⟩

/-- The separation with all vertices and edges on the left. -/
def entire (G : MarkedHypergraph Q rank) : Separation G where
  leftVertices := univ
  rightVertices := ∅
  leftEdges := univ
  covers := by simp
  leftClosed _ _ _ _ := mem_univ _
  rightClosed e he := (he (mem_univ e)).elim

theorem le_entire (s : Separation G) : s ≤ entire G :=
  ⟨subset_univ _, empty_subset _, subset_univ _⟩

def order (s : Separation G) : ℕ := (s.leftVertices ∩ s.rightVertices).card

@[simp] theorem order_flip (s : Separation G) : s.flip.order = s.order := by
  simp [order, flip, inter_comm]

theorem order_identity (s : Separation G) :
    G.vertices + s.order = s.leftVertices.card + s.rightVertices.card := by
  simpa only [order, s.covers, card_univ, Fintype.card_fin] using
    (card_union_add_card_inter s.leftVertices s.rightVertices)

/-- Both corners of a separation pair account for the original total order. -/
theorem order_meet_add_order_join (s t : Separation G) :
    (s.meet t).order + (s.join t).order = s.order + t.order := by
  have hl := card_union_add_card_inter s.leftVertices t.leftVertices
  have hr := card_union_add_card_inter s.rightVertices t.rightVertices
  have hm := (s.meet t).order_identity
  have hj := (s.join t).order_identity
  have hs := s.order_identity
  have ht := t.order_identity
  change G.vertices + (s.meet t).order = (s.leftVertices ∩ t.leftVertices).card +
    (s.rightVertices ∪ t.rightVertices).card at hm
  change G.vertices + (s.join t).order = (s.leftVertices ∪ t.leftVertices).card +
    (s.rightVertices ∩ t.rightVertices).card at hj
  omega

def boundary (s : Separation G) : Finset (Fin G.vertices) := s.leftVertices ∩ s.rightVertices

def initial (W : Finset (Fin G.vertices)) : Separation G where
  leftVertices := W
  rightVertices := univ
  leftEdges := ∅
  covers := by simp
  leftClosed _ he := (notMem_empty _ he).elim
  rightClosed _ _ _ _ := mem_univ _

@[simp] theorem boundary_initial (W : Finset (Fin G.vertices)) :
    (initial (G := G) W).boundary = W := by simp [boundary, initial]

def pad (s : Separation G) (W : Finset (Fin G.vertices)) : Separation G where
  leftVertices := s.leftVertices ∪ W
  rightVertices := s.rightVertices ∪ W
  leftEdges := s.leftEdges
  covers := by
    ext v
    refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
    rcases s.coversVertex v with hl | hr
    · exact mem_union_left _ (mem_union_left _ hl)
    · exact mem_union_right _ (mem_union_left _ hr)
  leftClosed e he v hv := mem_union_left _ (s.leftClosed e he v hv)
  rightClosed e he v hv := mem_union_left _ (s.rightClosed e he v hv)

@[simp] theorem boundary_pad (s : Separation G) (W : Finset (Fin G.vertices)) :
    (s.pad W).boundary = s.boundary ∪ W := by
  ext v
  simp only [boundary, pad, mem_inter, mem_union]
  tauto

end Separation

/-- A tangle orients every separation below its order and satisfies the
three-small-sides and proper-left-side axioms of Graph Minors X. -/
structure Tangle (G : MarkedHypergraph Q rank) (theta : ℕ) where
  family : Set (Separation G)
  bounded : ∀ s ∈ family, s.order < theta
  orients : ∀ s : Separation G, s.order < theta → s ∈ family ∨ s.flip ∈ family
  noThreeCover : ∀ a ∈ family, ∀ b ∈ family, ∀ c ∈ family,
    a.leftVertices ∪ b.leftVertices ∪ c.leftVertices ≠ Finset.univ ∨
      a.leftEdges ∪ b.leftEdges ∪ c.leftEdges ≠ Finset.univ
  proper : ∀ s ∈ family, s.leftVertices ≠ Finset.univ

namespace Tangle

variable {theta : ℕ} (T : Tangle G theta)

theorem of_le {s t : Separation G} (st : s ≤ t) (ht : t ∈ T.family)
    (low : s.order < theta) : s ∈ T.family := by
  rcases T.orients s low with hs | hf
  · exact hs
  · exfalso
    have coverV : t.leftVertices ∪ t.leftVertices ∪ s.flip.leftVertices = univ := by
      ext v
      use fun _ => mem_univ _, fun _ => ?_
      rcases s.coversVertex v with hl | hr
      · exact mem_union_left _ (mem_union_left _ (st.1 hl))
      · exact mem_union_right _ hr
    have coverE : t.leftEdges ∪ t.leftEdges ∪ s.flip.leftEdges = univ := by
      ext e
      use fun _ => mem_univ _, fun _ => ?_
      by_cases he : e ∈ s.leftEdges
      · exact mem_union_left _ (mem_union_left _ (st.2.2 he))
      · exact mem_union_right _ (Separation.mem_rightEdges.mpr he)
    exact (T.noThreeCover t ht t ht s.flip hf).elim (fun h => h coverV) (fun h => h coverE)

theorem join_mem {s t : Separation G} (hs : s ∈ T.family) (ht : t ∈ T.family)
    (low : (s.join t).order < theta) : s.join t ∈ T.family := by
  rcases T.orients (s.join t) low with hj | hf
  · exact hj
  · exfalso
    have coverV : s.leftVertices ∪ t.leftVertices ∪ (s.join t).flip.leftVertices = univ := by
      ext v
      use fun _ => mem_univ _, fun _ => ?_
      exact (s.join t).coversVertex v |>.elim (mem_union_left _) (mem_union_right _)
    have coverE : s.leftEdges ∪ t.leftEdges ∪ (s.join t).flip.leftEdges = univ := by
      ext e
      use fun _ => mem_univ _, fun _ => ?_
      by_cases he : e ∈ (s.join t).leftEdges
      · exact mem_union_left _ he
      · exact mem_union_right _ (Separation.mem_rightEdges.mpr he)
    exact (T.noThreeCover s hs t ht (s.join t).flip hf).elim (fun h => h coverV) (fun h => h coverE)

theorem initial_mem {W : Finset (Fin G.vertices)} (low : W.card < theta) :
    Separation.initial (G := G) W ∈ T.family := by
  have ho : (Separation.initial (G := G) W).order < theta := by simpa [Separation.order, Separation.initial]
  rcases T.orients _ ho with hi | hf
  · exact hi
  · exact (T.proper _ hf rfl).elim

theorem pad_mem {s : Separation G} (hs : s ∈ T.family) {W : Finset (Fin G.vertices)}
    (low : (s.pad W).order < theta) : s.pad W ∈ T.family := by
  rcases T.orients (s.pad W) low with hj | hf
  · exact hj
  · exfalso
    have coverV : s.leftVertices ∪ s.leftVertices ∪ (s.pad W).flip.leftVertices = univ := by
      ext v
      refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
      rcases s.coversVertex v with hl | hr
      · exact mem_union_left _ (mem_union_left _ hl)
      · exact mem_union_right _ (mem_union_left _ hr)
    have coverE : s.leftEdges ∪ s.leftEdges ∪ (s.pad W).flip.leftEdges = univ := by
      ext e
      refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
      by_cases he : e ∈ s.leftEdges
      · exact mem_union_left _ (mem_union_left _ he)
      · exact mem_union_right _ (Separation.mem_rightEdges.mpr he)
    exact (T.noThreeCover s hs s hs (s.pad W).flip hf).elim (fun h => h coverV) (fun h => h coverE)

def SuccessorCandidate (s : Separation G) (v : Fin G.vertices) (t : Separation G) : Prop :=
  t ∈ T.family ∧ s ≤ t ∧ v ∉ t.rightVertices

/-- A successor pushes a boundary vertex out of the right side, first
minimizing order and then the right subhypergraph by inclusion. -/
structure IsSuccessor (s : Separation G) (v : Fin G.vertices) (t : Separation G) : Prop where
  candidate : T.SuccessorCandidate s v t
  minOrder : ∀ u, T.SuccessorCandidate s v u → t.order ≤ u.order
  minRight : ∀ u, T.SuccessorCandidate s v u → u.order = t.order →
    u.rightVertices ⊆ t.rightVertices → t.leftEdges ⊆ u.leftEdges →
    t.rightVertices ⊆ u.rightVertices ∧ u.leftEdges ⊆ t.leftEdges

/-- Graph Minors XXIII, (7.1). Two successors through the same vertex
are identical after uncrossing their two corners. -/
theorem successor_unique {s a b : Separation G} {v : Fin G.vertices}
    (ha : T.IsSuccessor s v a) (hb : T.IsSuccessor s v b) : a = b := by
  have sameOrder := le_antisymm (ha.minOrder b hb.candidate) (hb.minOrder a ha.candidate)
  by_cases lowMeet : (a.meet b).order < theta
  · have meetCandidate : T.SuccessorCandidate s v (a.meet b) :=
      ⟨T.of_le (a.meet_le_left b) ha.candidate.1 lowMeet,
        Separation.le_meet ha.candidate.2.1 hb.candidate.2.1,
        by
          intro h
          exact (mem_union.mp h).elim ha.candidate.2.2 hb.candidate.2.2⟩
    have hm := ha.minOrder _ meetCandidate
    have sum := a.order_meet_add_order_join b
    have hj : (a.join b).order ≤ a.order := by omega
    have joinCandidate : T.SuccessorCandidate s v (a.join b) :=
      ⟨T.join_mem ha.candidate.1 hb.candidate.1 (hj.trans_lt (T.bounded _ ha.candidate.1)),
        ha.candidate.2.1.trans (a.le_join_left b),
        fun h => ha.candidate.2.2 (mem_inter.mp h).1⟩
    have je := le_antisymm hj (ha.minOrder _ joinCandidate)
    have ja := ha.minRight _ joinCandidate je inter_subset_left subset_union_left
    have jb := hb.minRight _ joinCandidate (je.trans sameOrder) inter_subset_right subset_union_right
    have rightEq := Subset.antisymm (ja.1.trans inter_subset_right) (jb.1.trans inter_subset_left)
    have edgeEq := Subset.antisymm (subset_union_left.trans jb.2) (subset_union_right.trans ja.2)
    have cardMeet := (a.meet b).order_identity
    have cardA := a.order_identity
    have cardB := b.order_identity
    change G.vertices + (a.meet b).order = (a.leftVertices ∩ b.leftVertices).card +
      (a.rightVertices ∪ b.rightVertices).card at cardMeet
    rw [rightEq, union_self] at cardMeet
    rw [rightEq] at cardA
    have leftSubA : a.leftVertices ∩ b.leftVertices ⊆ a.leftVertices := inter_subset_left
    have leftSubB : a.leftVertices ∩ b.leftVertices ⊆ b.leftVertices := inter_subset_right
    have leftA := Finset.eq_of_subset_of_card_le leftSubA (by omega)
    have leftB := Finset.eq_of_subset_of_card_le leftSubB (by omega)
    exact Separation.ext (leftA.symm.trans leftB) rightEq edgeEq
  · have sum := a.order_meet_add_order_join b
    have lowA := T.bounded a ha.candidate.1
    have small : (a.join b).order < a.order := by omega
    have joinCandidate : T.SuccessorCandidate s v (a.join b) :=
      ⟨T.join_mem ha.candidate.1 hb.candidate.1 (small.trans lowA),
        ha.candidate.2.1.trans (a.le_join_left b),
        fun h => ha.candidate.2.2 (mem_inter.mp h).1⟩
    exact (not_lt_of_ge (ha.minOrder _ joinCandidate) small).elim

theorem exists_successor {s : Separation G} {v : Fin G.vertices}
    (h : ∃ t, T.SuccessorCandidate s v t) : ∃ t, T.IsSuccessor s v t := by
  classical
  let canOrder (k : ℕ) := ∃ t, T.SuccessorCandidate s v t ∧ t.order = k
  have orderExists : ∃ k, canOrder k := by
    obtain ⟨t, ht⟩ := h
    exact ⟨t.order, t, ht, rfl⟩
  let bestOrder := Nat.find orderExists
  let rhsSize (t : Separation G) := t.rightVertices.card + t.rightEdges.card
  let canSize (k : ℕ) := ∃ t, T.SuccessorCandidate s v t ∧ t.order = bestOrder ∧ rhsSize t = k
  have sizeExists : ∃ k, canSize k := by
    obtain ⟨t, ht, ho⟩ := Nat.find_spec orderExists
    exact ⟨rhsSize t, t, ht, ho, rfl⟩
  obtain ⟨t, ht, ho, hz⟩ := Nat.find_spec sizeExists
  refine ⟨t, ht, ?_, ?_⟩
  · intro u hu
    rw [ho]
    exact Nat.find_min' orderExists (show canOrder u.order from ⟨u, hu, rfl⟩)
  · intro u hu orderEq verticesSub edgesSub
    have sizeBound : rhsSize t ≤ rhsSize u := by
      rw [hz]
      exact Nat.find_min' sizeExists (show canSize (rhsSize u) from ⟨u, hu, orderEq.trans ho, rfl⟩)
    have rightEdgesSub : u.rightEdges ⊆ t.rightEdges := by
      intro e he
      exact Separation.mem_rightEdges.mpr (fun hm => Separation.mem_rightEdges.mp he (edgesSub hm))
    have hv := card_le_card verticesSub
    have he := card_le_card rightEdgesSub
    change t.rightVertices.card + t.rightEdges.card ≤ u.rightVertices.card + u.rightEdges.card at sizeBound
    have equalVertices := eq_of_subset_of_card_le verticesSub (by omega)
    have equalEdges := eq_of_subset_of_card_le rightEdgesSub (by omega)
    refine ⟨equalVertices.symm.subset, fun e hm => ?_⟩
    by_contra outside
    have present : e ∈ t.rightEdges := Separation.mem_rightEdges.mpr outside
    exact (Separation.mem_rightEdges.mp (equalEdges ▸ present)) hm

/-- After the initial step, pushing another boundary vertex into the left
side strictly raises the order. The right side strictly decreases. -/
theorem successor_order_increases {s a b : Separation G} {v w : Fin G.vertices}
    (ha : T.IsSuccessor s v a) (hb : T.IsSuccessor a w b) (hw : w ∈ a.rightVertices) :
    a.order < b.order := by
  have bCandidate : T.SuccessorCandidate s v b :=
    ⟨hb.candidate.1, ha.candidate.2.1.trans hb.candidate.2.1,
      fun hv => ha.candidate.2.2 (hb.candidate.2.1.2.1 hv)⟩
  rcases (ha.minOrder b bCandidate).lt_or_eq with h | h
  · exact h
  · have rightNotShrunk := ha.minRight b bCandidate h.symm hb.candidate.2.1.2.1 hb.candidate.2.1.2.2
    exact (hb.candidate.2.2 (rightNotShrunk.1 hw)).elim

/-- No tangle separation of smaller order covers this vertex set on its
left side. This is the only aspect of tangle matroid freedom needed here. -/
def Free (W : Finset (Fin G.vertices)) : Prop :=
  ∀ s ∈ T.family, W ⊆ s.leftVertices → W.card ≤ s.order

private noncomputable def children (cap : ℕ) (s : Separation G) : Finset (Separation G) := by
  classical
  letI : Fintype (Separation G) := Fintype.ofFinite _
  exact s.boundary.biUnion fun v => univ.filter (fun t => T.IsSuccessor s v t ∧ t.order < cap)

private theorem mem_children {cap : ℕ} {s t : Separation G} : t ∈ T.children cap s ↔
    ∃ v ∈ s.boundary, T.IsSuccessor s v t ∧ t.order < cap := by
  classical
  simp [children]

private theorem card_children (cap : ℕ) (s : Separation G) :
    (T.children cap s).card ≤ s.boundary.card := by
  classical
  unfold children
  refine (card_biUnion_le).trans ?_
  simpa only [sum_const, smul_eq_mul, mul_one] using
    (sum_le_sum (g := fun _ => 1) (fun v _ => card_le_one.mpr (by
      intro a ha b hb
      exact T.successor_unique (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1)))

private noncomputable def level (W : Finset (Fin G.vertices)) (cap : ℕ) : ℕ → Finset (Separation G)
  | 0 => {Separation.initial W}
  | n + 1 => by classical exact (level W cap n).biUnion (T.children cap)

private theorem mem_level_succ {W : Finset (Fin G.vertices)} {cap n : ℕ} {t : Separation G} :
    t ∈ T.level W cap (n + 1) ↔
      ∃ s ∈ T.level W cap n, ∃ v ∈ s.boundary, T.IsSuccessor s v t ∧ t.order < cap := by
  classical
  simp only [level, mem_biUnion, mem_children]

private theorem level_above_initial {W : Finset (Fin G.vertices)} {cap n : ℕ} {s : Separation G}
    (mem : s ∈ T.level W cap n) : Separation.initial W ≤ s := by
  induction n generalizing s with
  | zero =>
    have hs : s = Separation.initial W := mem_singleton.mp mem
    exact hs ▸ le_rfl
  | succ n ih =>
    obtain ⟨pred, hp, _, _, hsucc, _⟩ := (T.mem_level_succ).mp mem
    exact (ih hp).trans hsucc.candidate.2.1

private theorem level_order_lt {W : Finset (Fin G.vertices)} {cap n : ℕ} {s : Separation G}
    (base : W.card < cap) (mem : s ∈ T.level W cap n) : s.order < cap := by
  cases n with
  | zero =>
    have hs : s = Separation.initial W := mem_singleton.mp mem
    simpa [hs, Separation.order, Separation.initial] using base
  | succ _ =>
    obtain ⟨_, _, _, _, _, low⟩ := (T.mem_level_succ).mp mem
    exact low

private theorem level_order_ge {W : Finset (Fin G.vertices)} {cap n : ℕ} {s : Separation G}
    (free : T.Free W) (mem : s ∈ T.level W cap (n + 1)) : W.card + n ≤ s.order := by
  induction n generalizing s with
  | zero =>
    obtain ⟨_, _, _, _, hsucc, _⟩ := (T.mem_level_succ).mp mem
    exact free s hsucc.candidate.1 (T.level_above_initial mem).1
  | succ n ih =>
    obtain ⟨a, ha, w, hw, hs, _⟩ := (T.mem_level_succ).mp mem
    obtain ⟨_, _, _, _, haSucc, _⟩ := (T.mem_level_succ).mp ha
    exact (ih ha).trans_lt (T.successor_order_increases haSucc hs (mem_inter.mp hw).2)

private theorem card_level {W : Finset (Fin G.vertices)} {cap n : ℕ} (base : W.card < cap) :
    (T.level W cap n).card ≤ cap ^ n := by
  classical
  induction n with
  | zero => simp [level]
  | succ n ih =>
    simp only [level, pow_succ]
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => cap) (fun s hs => ?_)).trans ?_)
    · exact (T.card_children cap s).trans (T.level_order_lt base hs).le
    · simpa only [sum_const, smul_eq_mul] using Nat.mul_le_mul_right cap ih

private noncomputable def interfaces (T : Tangle G theta) (W : Finset (Fin G.vertices))
    (cap depth : ℕ) : Finset (Fin G.vertices) := by
  classical
  exact (range (depth + 1)).biUnion fun n => (T.level W cap n).biUnion Separation.boundary

private theorem subset_interfaces {W : Finset (Fin G.vertices)} {cap n depth : ℕ} {s : Separation G}
    (levelMem : s ∈ T.level W cap n) (leDepth : n ≤ depth) :
    s.boundary ⊆ T.interfaces W cap depth := by
  classical
  intro v hv
  exact mem_biUnion.mpr ⟨n, mem_range.mpr (Nat.lt_succ_iff.mpr leDepth),
    mem_biUnion.mpr ⟨s, levelMem, hv⟩⟩

private theorem card_interfaces {W : Finset (Fin G.vertices)} {cap depth : ℕ}
    (base : W.card < cap) : (T.interfaces W cap depth).card + 1 ≤ cap ^ (depth + 1) := by
  classical
  have cap_pos : 0 < cap := Nat.zero_lt_of_lt base
  induction depth with
  | zero =>
    simpa [interfaces, level, range_one] using base
  | succ depth ih =>
    have addLayer : T.interfaces W cap (depth + 1) =
        (T.level W cap (depth + 1)).biUnion Separation.boundary ∪ T.interfaces W cap depth := by
      rw [interfaces, range_add_one (n := depth + 1), biUnion_insert]
      rfl
    have eachCard : ∀ s ∈ T.level W cap (depth + 1), s.boundary.card ≤ cap - 1 :=
      fun s hs => Nat.le_sub_one_of_lt (T.level_order_lt base hs)
    have layerCard : ((T.level W cap (depth + 1)).biUnion Separation.boundary).card ≤
        (cap - 1) * cap ^ (depth + 1) := by
      refine card_biUnion_le.trans ((sum_le_sum eachCard).trans ?_)
      simpa only [sum_const, smul_eq_mul, Nat.mul_comm] using
        Nat.mul_le_mul_left (cap - 1) (T.card_level base (n := depth + 1))
    calc
      (T.interfaces W cap (depth + 1)).card + 1 ≤
          ((T.level W cap (depth + 1)).biUnion Separation.boundary).card +
            ((T.interfaces W cap depth).card + 1) := by
        rw [addLayer, ← Nat.add_assoc]
        exact Nat.add_le_add_right (card_union_le _ _) 1
      _ ≤ (cap - 1) * cap ^ (depth + 1) + cap ^ (depth + 1) := Nat.add_le_add layerCard ih
      _ = cap ^ (depth + 1 + 1) := by
        rw [← Nat.succ_mul, show (cap - 1).succ = cap by omega]
        exact (Nat.mul_comm _ _).trans (pow_succ _ _).symm

private theorem level_mem_family {W : Finset (Fin G.vertices)} {cap n : ℕ} {s : Separation G}
    (initial : Separation.initial W ∈ T.family) (mem : s ∈ T.level W cap n) : s ∈ T.family := by
  cases n with
  | zero =>
    have hs : s = Separation.initial W := mem_singleton.mp mem
    exact hs ▸ initial
  | succ n =>
    obtain ⟨_, _, _, _, hsucc, _⟩ := (T.mem_level_succ).mp mem
    exact hsucc.candidate.1

/-- Graph Minors XXIII, (7.2). A free set has a bounded enlargement which
can be included in the boundary of every small separation covering the
original set, after extending the left side and retaining its left edges. -/
theorem commonInterface {W : Finset (Fin G.vertices)} {w h : ℕ} (free : T.Free W)
    (bound : W.card ≤ w) (positive : 0 < h) (large : (w + h) ^ (h + 1) + h ≤ theta) :
    ∃ W' : Finset (Fin G.vertices), W ⊆ W' ∧ W'.card ≤ (w + h) ^ (h + 1) ∧
      ∀ c ∈ T.family, c.order < W.card + h → W ⊆ c.leftVertices →
        ∃ d ∈ T.family, W' ⊆ d.boundary ∧ (d.boundary \ W').card < h ∧
          c.leftVertices ⊆ d.leftVertices ∧ d.rightEdges ⊆ c.rightEdges := by
  classical
  let cap := W.card + h
  let W' := T.interfaces W cap h
  have cap_gt : W.card < cap := by dsimp [cap]; omega
  have sizeW' : W'.card ≤ (w + h) ^ (h + 1) :=
    (Nat.le_succ W'.card).trans ((T.card_interfaces (depth := h) cap_gt).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right bound h) _))
  have containsW : W ⊆ W' := by
    rw [← Separation.boundary_initial (G := G) W]
    exact T.subset_interfaces (n := 0) (by simp [level]) (Nat.zero_le h)
  refine ⟨W', containsW, sizeW', ?_⟩
  intro input inFamily inputLow contains
  let extensions := {c : Separation G | c ∈ T.family ∧ c.order < cap ∧ input ≤ c}
  obtain ⟨c, maximal⟩ := (Set.toFinite extensions).exists_maximal ⟨input, inFamily, inputLow, le_rfl⟩
  obtain ⟨hc, cLow, growth⟩ : c ∈ T.family ∧ c.order < cap ∧ input ≤ c := maximal.prop
  let available := (range (h + 1)).filter (fun n => ∃ a ∈ T.level W cap n, a ≤ c)
  have atZero : 0 ∈ available := by
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.zero_lt_succ _), Separation.initial W,
      by simp [level], ⟨contains.trans growth.1, fun _ _ => mem_univ _, empty_subset _⟩⟩
  let i := available.max' ⟨0, atZero⟩
  have iAvailable : i ∈ available := max'_mem _ _
  obtain ⟨iDepth, a, aLevel, ac⟩ := mem_filter.mp iAvailable
  have i_le : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp iDepth)
  have boundaryInside : a.boundary ⊆ c.boundary := by
    intro v hv
    have left : v ∈ c.leftVertices := ac.1 (mem_inter.mp hv).1
    by_contra outside
    have right : v ∉ c.rightVertices := fun hr => outside (mem_inter.mpr ⟨left, hr⟩)
    obtain ⟨b, hb⟩ := T.exists_successor ⟨c, hc, ac, right⟩
    have bLow := (hb.minOrder c ⟨hc, ac, right⟩).trans_lt cLow
    have bLevel : b ∈ T.level W cap (i + 1) :=
      (T.mem_level_succ).mpr ⟨a, aLevel, v, hv, hb, bLow⟩
    have i_lt : i < h := by
      have lower := T.level_order_ge free bLevel
      dsimp [cap] at bLow
      omega
    have not_le : ¬ b ≤ c := by
      intro bc
      have next : i + 1 ∈ available := mem_filter.mpr ⟨mem_range.mpr (by omega), b, bLevel, bc⟩
      have maxBound : i + 1 ≤ i := le_max' _ _ next
      omega
    let m := b.meet c
    let j := b.join c
    have compared : j.order ≤ c.order := by
      have total := b.order_meet_add_order_join c
      by_cases small : m.order < theta
      · have mCandidate : T.SuccessorCandidate a v m :=
          ⟨T.of_le (b.meet_le_left c) hb.candidate.1 small,
            Separation.le_meet hb.candidate.2.1 ac,
            fun hit => (mem_union.mp hit).elim hb.candidate.2.2 right⟩
        have minimum := hb.minOrder _ mCandidate
        change b.order ≤ (b.meet c).order at minimum
        change (b.join c).order ≤ c.order
        omega
      · have bBounded := T.bounded b hb.candidate.1
        change ¬ (b.meet c).order < theta at small
        change (b.join c).order ≤ c.order
        omega
    have member : j ∈ T.family := T.join_mem hb.candidate.1 hc (compared.trans_lt (T.bounded _ hc))
    have below : c ≤ j := b.le_join_right c
    have same := le_antisymm below (maximal.le_of_ge
      (show j ∈ extensions from ⟨member, compared.trans_lt cLow, growth.trans below⟩) below)
    exact not_le (same ▸ b.le_join_left c)
  have startsBelow : Separation.initial W ≤ a := T.level_above_initial aLevel
  have initialIn : Separation.initial W ∈ T.family :=
    T.initial_mem ((free c hc (contains.trans growth.1)).trans_lt (T.bounded c hc))
  have aOrder : W.card ≤ a.order := free a (T.level_mem_family initialIn aLevel) startsBelow.1
  have aIn : a.boundary ⊆ W' := T.subset_interfaces aLevel i_le
  have overlap : a.boundary ⊆ c.boundary ∩ W' := subset_inter boundaryInside aIn
  have remainder : (c.boundary \ W').card < h := by
    have intersection := card_le_card overlap
    have sum := card_sdiff_add_card_inter c.boundary W'
    change a.order ≤ (c.boundary ∩ W').card at intersection
    change (c.boundary \ W').card + (c.boundary ∩ W').card = c.order at sum
    dsimp [cap] at cLow
    omega
  let d := c.pad W'
  have small : d.order < theta := by
    change d.boundary.card < theta
    rw [Separation.boundary_pad]
    have sum := card_sdiff_add_card c.boundary W'
    omega
  refine ⟨d, T.pad_mem hc small, ?_, ?_, ?_, ?_⟩
  · rw [Separation.boundary_pad]
    exact subset_union_right
  · have eq : d.boundary \ W' = c.boundary \ W' := by
      rw [Separation.boundary_pad]
      ext v
      simp only [mem_sdiff, mem_union]
      tauto
    rwa [eq]
  · exact growth.1.trans subset_union_left
  · intro e he
    exact Separation.mem_rightEdges.mpr (fun hm => Separation.mem_rightEdges.mp he (growth.2.2 hm))

private def edgeSeparation (e : Fin G.edges) (W : Finset (Fin G.vertices))
    (endsInside : ∀ v ∈ G.ends e, v ∈ W) : Separation G where
  leftVertices := W
  rightVertices := univ
  leftEdges := {e}
  covers := by simp
  leftClosed f hf v hv := by
    have eq := mem_singleton.mp hf
    subst f
    exact endsInside v hv
  rightClosed _ _ _ _ := mem_univ _

private theorem edgeSeparation_mem (e : Fin G.edges) {W : Finset (Fin G.vertices)}
    (endsInside : ∀ v ∈ G.ends e, v ∈ W) (low : W.card < theta) :
    edgeSeparation e W endsInside ∈ T.family := by
  have ho : (edgeSeparation e W endsInside).order < theta := by simpa [Separation.order, edgeSeparation]
  rcases T.orients _ ho with he | flip
  · exact he
  · exact (T.proper _ flip rfl).elim

private def moveEdge (s : Separation G) (e : Fin G.edges)
    (endsInside : ∀ v ∈ G.ends e, v ∈ s.leftVertices) : Separation G where
  leftVertices := s.leftVertices
  rightVertices := s.rightVertices
  leftEdges := insert e s.leftEdges
  covers := s.covers
  leftClosed f hf v hv := by
    rcases mem_insert.mp hf with rfl | hf
    · exact endsInside v hv
    · exact s.leftClosed f hf v hv
  rightClosed f hf := s.rightClosed f (fun he => hf (mem_insert_of_mem he))

private theorem moveEdge_mem {s : Separation G} (hs : s ∈ T.family) (e : Fin G.edges)
    (endsInside : ∀ v ∈ G.ends e, v ∈ s.leftVertices) (low : (G.ends e).length < theta) :
    moveEdge s e endsInside ∈ T.family := by
  have eIn : edgeSeparation e (G.ends e).toFinset (fun _ hv => List.mem_toFinset.mpr hv) ∈ T.family :=
    T.edgeSeparation_mem e _ (by simpa only [List.toFinset_card_of_nodup (G.distinct e)] using low)
  let d := moveEdge s e endsInside
  rcases T.orients d (T.bounded s hs) with hd | hf
  · exact hd
  · exfalso
    let b := edgeSeparation e (G.ends e).toFinset (fun _ hv => List.mem_toFinset.mpr hv)
    have vertsCover : s.leftVertices ∪ b.leftVertices ∪ d.flip.leftVertices = univ := by
      ext v
      refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
      rcases s.coversVertex v with hl | hr
      · exact mem_union_left _ (mem_union_left _ hl)
      · exact mem_union_right _ hr
    have edgesCover : s.leftEdges ∪ b.leftEdges ∪ d.flip.leftEdges = univ := by
      ext f
      refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
      by_cases hf' : f ∈ d.leftEdges
      · rcases mem_insert.mp hf' with rfl | hPrev
        · exact mem_union_left _ (mem_union_right _ (mem_singleton.mpr rfl))
        · exact mem_union_left _ (mem_union_left _ hPrev)
      · exact mem_union_right _ (Separation.mem_rightEdges.mpr hf')
    exact (T.noThreeCover s hs b eIn d.flip hf).elim (fun h => h vertsCover) (fun h => h edgesCover)

/-- The first step in Graph Minors XXIII, (7.4). A restricted hyperedge
lies on the left of a separation of order less than `|W| + h`. -/
theorem smallSeparationForRestrictedEdge {W : Finset (Fin G.vertices)} {e : Fin G.edges} {h : ℕ}
    (arity : (G.ends e).length = h) (large : W.card + h < theta)
    (restricted : ¬ Disjoint (G.ends e).toFinset W ∨ ¬ T.Free (W ∪ (G.ends e).toFinset)) :
    ∃ c ∈ T.family, c.order < W.card + h ∧ W ⊆ c.leftVertices ∧ e ∈ c.leftEdges := by
  classical
  let U := (G.ends e).toFinset
  have cardU : U.card = h := (List.toFinset_card_of_nodup (G.distinct e)).trans arity
  have basicBound : (W ∪ U).card ≤ W.card + h := by
    rw [← cardU]
    exact card_union_le _ _
  rcases restricted with overlap | notFree
  · have intersection : (W ∩ U).Nonempty := by
      by_contra empty
      have eqEmpty := not_nonempty_iff_eq_empty.mp empty
      exact overlap (disjoint_iff_inter_eq_empty.mpr (by rw [inter_comm, eqEmpty]))
    have count := card_union_add_card_inter W U
    have smaller : (W ∪ U).card < W.card + h := by
      have pos := card_pos.mpr intersection
      omega
    have endsInside : ∀ v ∈ G.ends e, v ∈ W ∪ U :=
      fun v hv => mem_union_right _ (List.mem_toFinset.mpr hv)
    refine ⟨edgeSeparation e (W ∪ U) endsInside, T.edgeSeparation_mem e endsInside (smaller.trans large),
      ?_, subset_union_left, mem_singleton_self e⟩
    simpa [Separation.order, edgeSeparation] using smaller
  · change ¬ (∀ c ∈ T.family, W ∪ U ⊆ c.leftVertices → (W ∪ U).card ≤ c.order) at notFree
    push Not at notFree
    obtain ⟨c, hc, includes, small⟩ := notFree
    have endsInside : ∀ v ∈ G.ends e, v ∈ c.leftVertices :=
      fun v hv => includes (mem_union_right _ (List.mem_toFinset.mpr hv))
    exact ⟨moveEdge c e endsInside, T.moveEdge_mem hc e endsInside (by omega), small.trans_le basicBound,
      subset_union_left.trans includes, mem_insert_self _ _⟩

/-- A collection of small separations sharing an interface, with pairwise
left sides contained on the right of every other separation. -/
structure Location (J : Finset (Fin G.edges)) (X : Finset (Fin G.vertices)) (h : ℕ) where
  members : Set (Separation G)
  small : ∀ s ∈ members, s ∈ T.family ∧ X ⊆ s.boundary ∧ (s.boundary \ X).card < h
  disjointSides : ∀ s ∈ members, ∀ t ∈ members, s ≠ t → s ≤ t.flip
  covers : ∀ e ∈ J, ∃ s ∈ members, e ∈ s.leftEdges

private def Eligible (J : Finset (Fin G.edges)) (X : Finset (Fin G.vertices)) (h : ℕ)
    (e : Fin G.edges) (cap s : Separation G) : Prop :=
  e ∈ J ∧ s ∈ T.family ∧ X ⊆ s.boundary ∧ (s.boundary \ X).card < h ∧ e ∈ s.leftEdges ∧ s ≤ cap

private structure LeastSmall (J : Finset (Fin G.edges)) (X : Finset (Fin G.vertices)) (h : ℕ)
    (e : Fin G.edges) (cap s : Separation G) : Prop where
  eligible : T.Eligible J X h e cap s
  minOrder : ∀ t, T.Eligible J X h e cap t → s.order ≤ t.order
  minLeft : ∀ t, T.Eligible J X h e cap t → t.order = s.order →
    s.leftVertices.card + s.leftEdges.card ≤ t.leftVertices.card + t.leftEdges.card

private theorem exists_leastSmall {J : Finset (Fin G.edges)} {X : Finset (Fin G.vertices)} {h : ℕ}
    {e : Fin G.edges} {cap : Separation G} (valid : ∃ s, T.Eligible J X h e cap s) : ∃ s, T.LeastSmall J X h e cap s := by
  classical
  let orderExists : ∃ k, ∃ s, T.Eligible J X h e cap s ∧ s.order = k := ⟨_, valid.choose, valid.choose_spec, rfl⟩
  let bestOrder := Nat.find orderExists
  let leftSize (s : Separation G) := s.leftVertices.card + s.leftEdges.card
  let sizeExists : ∃ k, ∃ s, T.Eligible J X h e cap s ∧ s.order = bestOrder ∧ leftSize s = k := by
    obtain ⟨s, eligible, orderEq⟩ := Nat.find_spec orderExists
    exact ⟨_, s, eligible, orderEq, rfl⟩
  obtain ⟨s, es, best, size⟩ := Nat.find_spec sizeExists
  refine ⟨s, es, ?_, ?_⟩
  · intro t et
    rw [best]
    exact Nat.find_min' orderExists ⟨t, et, rfl⟩
  · intro t et orderEq
    change leftSize s ≤ leftSize t
    rw [size]
    exact Nat.find_min' sizeExists ⟨t, et, orderEq.trans best, rfl⟩

private theorem eligible_of_order_le {J : Finset (Fin G.edges)} {X : Finset (Fin G.vertices)} {h : ℕ}
    {e : Fin G.edges} {cap s t : Separation G} (es : T.Eligible J X h e cap s)
    (ht : t ∈ T.family) (inside : X ⊆ t.boundary) (used : e ∈ t.leftEdges) (orderLe : t.order ≤ s.order)
    (below : t ≤ cap) :
    T.Eligible J X h e cap t := by
  refine ⟨es.1, ht, inside, ?_, used, below⟩
  have countT := card_sdiff_add_card_eq_card inside
  have countS := card_sdiff_add_card_eq_card es.2.2.1
  change (t.boundary \ X).card + X.card = t.order at countT
  change (s.boundary \ X).card + X.card = s.order at countS
  have low := es.2.2.2.1
  omega

private theorem left_eq_of_le_least {J : Finset (Fin G.edges)} {X : Finset (Fin G.vertices)} {h : ℕ}
    {e : Fin G.edges} {cap s t : Separation G} (least : T.LeastSmall J X h e cap s)
    (et : T.Eligible J X h e cap t) (orderEq : t.order = s.order) (ts : t ≤ s) : t = s := by
  have size := least.minLeft t et orderEq
  have vl := card_le_card ts.1
  have el := card_le_card ts.2.2
  have right := card_le_card ts.2.1
  have vertices := eq_of_subset_of_card_le ts.1 (by omega)
  have edges := eq_of_subset_of_card_le ts.2.2 (by omega)
  have ct := t.order_identity
  have cs := s.order_identity
  rw [orderEq, vertices] at ct
  have coverRight := (eq_of_subset_of_card_le ts.2.1 (by omega)).symm
  exact Separation.ext vertices coverRight edges

/-- Separations of prescribed small order that cover individual edges can be
chosen simultaneously as a location within a common upper bound. -/
theorem locationOfSmallSeparationsBelow {J : Finset (Fin G.edges)}
    {X : Finset (Fin G.vertices)} {h : ℕ} (cap : Separation G)
    (ex : ∀ e ∈ J, ∃ s ∈ T.family, X ⊆ s.boundary ∧ (s.boundary \ X).card < h ∧
      e ∈ s.leftEdges ∧ s ≤ cap) :
    ∃ L : T.Location J X h, ∀ s ∈ L.members, s ≤ cap ∧ ∃ e ∈ J, e ∈ s.leftEdges := by
  classical
  have ex (e : J) : ∃ s, T.Eligible J X h e.val cap s := by
    obtain ⟨s, hs⟩ := ex e e.property
    exact ⟨s, e.property, hs⟩
  choose pick best using fun e : J => T.exists_leastSmall (ex e)
  have laminar (e f : J) : pick e ≤ pick f ∨ pick f ≤ pick e ∨ pick e ≤ (pick f).flip := by
    let s := pick e
    let t := pick f
    have hs := (best e).eligible
    have ht := (best f).eligible
    have meetInterface {a b : Separation G} (ha : X ⊆ a.boundary) (hb : X ⊆ b.boundary) :
        X ⊆ (a.meet b).boundary := by
      intro v hv
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp (ha hv)).1, (mem_inter.mp (hb hv)).1⟩,
        mem_union_left _ (mem_inter.mp (ha hv)).2⟩
    have compareMeet {a b : J} (present : a.val ∈ (pick b).leftEdges) : pick a ≤ pick b := by
      let aS := pick a
      let bS := pick b
      have aE := (best a).eligible
      have bE := (best b).eligible
      have bOrder : bS.order ≤ (aS.join bS).order := by
        by_contra! less
        have good := T.join_mem aE.2.1 bE.2.1 (less.trans (T.bounded _ bE.2.1))
        have all : X ⊆ (aS.join bS).boundary := by
          intro v hv
          obtain ⟨as, ar⟩ := mem_inter.mp (aE.2.2.1 hv)
          obtain ⟨_, br⟩ := mem_inter.mp (bE.2.2.1 hv)
          exact mem_inter.mpr ⟨mem_union_left _ as, mem_inter.mpr ⟨ar, br⟩⟩
        have qualifies := T.eligible_of_order_le bE good all (mem_union_right _ bE.2.2.2.2.1) less.le (Separation.join_le aE.2.2.2.2.2 bE.2.2.2.2.2)
        exact (not_lt_of_ge ((best b).minOrder _ qualifies)) less
      have sum := aS.order_meet_add_order_join bS
      have smaller : (aS.meet bS).order ≤ aS.order := by omega
      have meetIn := T.of_le (aS.meet_le_left bS) aE.2.1 (smaller.trans_lt (T.bounded _ aE.2.1))
      have em := T.eligible_of_order_le aE meetIn (meetInterface aE.2.2.1 bE.2.2.1)
        (mem_inter.mpr ⟨aE.2.2.2.2.1, present⟩) smaller ((aS.meet_le_left bS).trans aE.2.2.2.2.2)
      have equals := T.left_eq_of_le_least (best a) em (le_antisymm smaller ((best a).minOrder _ em))
        (aS.meet_le_left bS)
      have low : aS.meet bS ≤ bS := ⟨inter_subset_right, subset_union_right, inter_subset_right⟩
      exact equals ▸ low
    by_cases hasE : e.val ∈ t.leftEdges
    · exact Or.inl (compareMeet hasE)
    by_cases hasF : f.val ∈ s.leftEdges
    · exact Or.inr (Or.inl (compareMeet hasF))
    have crossed {a b : J} (misses : a.val ∉ (pick b).leftEdges) :
        (pick a).order ≤ ((pick a).meet (pick b).flip).order := by
      by_contra! smaller
      have aE := (best a).eligible
      have bE := (best b).eligible
      have inFlip : X ⊆ (pick b).flip.boundary := by
        intro v hv
        obtain ⟨l, r⟩ := mem_inter.mp (bE.2.2.1 hv)
        exact mem_inter.mpr ⟨r, l⟩
      have inside := meetInterface aE.2.2.1 inFlip
      have inFamily := T.of_le ((pick a).meet_le_left (pick b).flip) aE.2.1 (smaller.trans (T.bounded _ aE.2.1))
      have qualifies := T.eligible_of_order_le aE inFamily inside
        (mem_inter.mpr ⟨aE.2.2.2.2.1, Separation.mem_rightEdges.mpr misses⟩) smaller.le
        (((pick a).meet_le_left (pick b).flip).trans aE.2.2.2.2.2)
      exact (not_lt_of_ge ((best a).minOrder _ qualifies)) smaller
    have st := crossed hasE
    have ts := crossed hasF
    have opposite : (s.join t.flip).order = (t.meet s.flip).order := by
      simp [Separation.order, Separation.join, Separation.meet, Separation.flip, inter_comm, union_comm]
    have total := s.order_meet_add_order_join t.flip
    rw [opposite, Separation.order_flip] at total
    have eq : (s.meet t.flip).order = s.order := by
      change s.order ≤ (s.meet t.flip).order at st
      change t.order ≤ (t.meet s.flip).order at ts
      omega
    have inFlip : X ⊆ t.flip.boundary := by
      intro v hv
      obtain ⟨l, r⟩ := mem_inter.mp (ht.2.2.1 hv)
      exact mem_inter.mpr ⟨r, l⟩
    have inFamily := T.of_le (s.meet_le_left t.flip) hs.2.1 (eq ▸ T.bounded _ hs.2.1)
    have em := T.eligible_of_order_le hs inFamily (meetInterface hs.2.2.1 inFlip)
      (mem_inter.mpr ⟨hs.2.2.2.2.1, Separation.mem_rightEdges.mpr hasE⟩) eq.le
      ((s.meet_le_left t.flip).trans hs.2.2.2.2.2)
    have equals := T.left_eq_of_le_least (best e) em eq (s.meet_le_left t.flip)
    have low : s.meet t.flip ≤ t.flip := ⟨inter_subset_right, subset_union_right, inter_subset_right⟩
    exact Or.inr (Or.inr (equals ▸ low))
  let L : Set (Separation G) := {s | Maximal (· ∈ Set.range pick) s}
  let loc : T.Location J X h := by
    refine ⟨L, ?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨e, rfl⟩ := hs.prop
      exact ⟨(best e).eligible.2.1, (best e).eligible.2.2.1, (best e).eligible.2.2.2.1⟩
    · intro s hs t ht different
      obtain ⟨e, rfl⟩ := hs.prop
      obtain ⟨f, rfl⟩ := ht.prop
      rcases laminar e f with le | le | apart
      · exact (different (le_antisymm le (hs.le_of_ge ht.prop le))).elim
      · exact (different (le_antisymm (ht.le_of_ge hs.prop le) le)).elim
      · exact apart
    · intro e he
      let source := pick ⟨e, he⟩
      let candidates := {s | s ∈ Set.range pick ∧ source ≤ s}
      obtain ⟨s, max⟩ := (Set.toFinite candidates).exists_maximal ⟨source, Set.mem_range_self _, le_rfl⟩
      have good : s ∈ L := ⟨max.prop.1, fun t ht le => max.le_of_ge ⟨ht, max.prop.2.trans le⟩ le⟩
      exact ⟨s, good, max.prop.2.2.2 ((best ⟨e, he⟩).eligible.2.2.2.2.1)⟩
  exact ⟨loc, fun s hs => by
    obtain ⟨e, rfl⟩ := hs.prop
    exact ⟨(best e).eligible.2.2.2.2.2, e, e.property, (best e).eligible.2.2.2.2.1⟩⟩

/-- The first conclusion of Graph Minors XXIII, (7.4), before choosing a
tie-breaker-minimal location and proving linkage. The interface and every
separator are constructed from the tangle and the restricted edges. -/
theorem locationOfRestrictedEdges {W : Finset (Fin G.vertices)} {w h : ℕ}
    (free : T.Free W) (bound : W.card ≤ w) (positive : 0 < h) (large : (w + h) ^ (h + 1) + h ≤ theta)
    (J : Finset (Fin G.edges))
    (arity : ∀ e ∈ J, (G.ends e).length = h)
    (restricted : ∀ e ∈ J, ¬ Disjoint (G.ends e).toFinset W ∨ ¬ T.Free (W ∪ (G.ends e).toFinset)) :
    ∃ X : Finset (Fin G.vertices), W ⊆ X ∧ X.card ≤ (w + h) ^ (h + 1) ∧
      Nonempty (T.Location J X h) := by
  classical
  obtain ⟨X, contains, size, interface⟩ := T.commonInterface free bound positive large
  have below : W.card + h < theta := by
    have w_pos : 0 < w + h := by omega
    have noShrink : w + h ≤ (w + h) ^ (h + 1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right w_pos (show 1 ≤ h + 1 by omega)
    omega
  have ex (e : J) : ∃ s, T.Eligible J X h e.val (Separation.entire G) s := by
    obtain ⟨s, inT, small, coverW, left⟩ := T.smallSeparationForRestrictedEdge
      (arity e.val e.property) below (restricted e.val e.property)
    obtain ⟨t, ht, interfaceSub, size, _, keeps⟩ := interface s inT small coverW
    have retains : e.val ∈ t.leftEdges := by
      by_contra misses
      exact (Separation.mem_rightEdges.mp (keeps (Separation.mem_rightEdges.mpr misses))) left
    exact ⟨t, e.property, ht, interfaceSub, size, retains, t.le_entire⟩
  obtain ⟨L, _⟩ := T.locationOfSmallSeparationsBelow (J := J) (X := X) (h := h) (Separation.entire G)
    (fun e he => by
      obtain ⟨s, _, hs⟩ := ex ⟨e, he⟩
      exact ⟨s, hs⟩)
  exact ⟨X, contains, size, ⟨L⟩⟩

end Tangle
end ImmersionAssembly.RobertsonSeymour
