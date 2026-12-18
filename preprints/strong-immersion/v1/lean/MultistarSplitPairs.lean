import MaderSplit

namespace ImmersionAssembly.Multigraph

open Finset
open scoped Classical

universe u v

variable {V : Type u} {E : Type v} {G : Multigraph V E} {center : V}

namespace SplitPair

variable (p : G.SplitPair center)

/-- A split can only reduce the size of a cut on the same vertex set. -/
theorem cut_nonincreasing [Fintype E] (S : Set V) :
    (p.graph.cut ∅ S).card ≤ (G.cut ∅ S).card := by
  by_cases off : center ∉ S
  · rw [p.cut_card S off]
    exact Nat.le_add_right _ _
  · have off' : center ∉ Sᶜ := by simpa using off
    rw [← p.graph.cut_compl S, ← G.cut_compl S, p.cut_card Sᶜ off']
    exact Nat.le_add_right _ _

private theorem new_not_incident (hl : G.Loopless) (e : Subtype fun _ : Unit => p.left ≠ p.right) :
    ¬ p.graph.Incident (.inr e) center := by
  rintro (eq | eq)
  · change p.left = center at eq
    rcases p.first_joins with h | h
    · exact hl p.first (h.1.trans (eq.symm.trans h.2.symm))
    · exact hl p.first (h.1.trans (eq.trans h.2.symm))
  · change p.right = center at eq
    rcases p.second_joins with h | h
    · exact hl p.second (h.1.trans (eq.symm.trans h.2.symm))
    · exact hl p.second (h.1.trans (eq.trans h.2.symm))

private def originalEdge (hl : G.Loopless) (e : p.Edges)
    (incident : p.graph.Incident e center) : p.RemainingEdges :=
  match e with
  | .inl old => old
  | .inr new => (p.new_not_incident hl new incident).elim

private theorem originalEdge_spec (hl : G.Loopless) (e : p.Edges)
    (incident : p.graph.Incident e center) : Sum.inl (p.originalEdge hl e incident) = e := by
  cases e with
  | inl _ => rfl
  | inr e => exact (p.new_not_incident hl e incident).elim

/-- Every later split at the same center uses two original physical
edges. Their unordered endpoints do not depend on the earlier split. -/
def pullback (hl : G.Loopless) (later : p.graph.SplitPair center) : G.SplitPair center := by
  let a := p.originalEdge hl later.first later.first_joins.left
  let b := p.originalEdge hl later.second later.second_joins.left
  have ha : Sum.inl a = later.first := p.originalEdge_spec hl later.first later.first_joins.left
  have hb : Sum.inl b = later.second := p.originalEdge_spec hl later.second later.second_joins.left
  refine ⟨a.val, b.val, fun h => later.different (ha.symm.trans ((congrArg Sum.inl (Subtype.ext h)).trans hb)),
    later.left, later.right, ?_, ?_⟩
  · have joins := later.first_joins
    rw [← ha] at joins
    exact joins
  · have joins := later.second_joins
    rw [← hb] at joins
    exact joins

end SplitPair

/-- The order bound of every cut separating `u` from `v`. -/
def CutLinked [Fintype E] (G : Multigraph V E) (u v : V) (k : ℕ) : Prop :=
  ∀ S : Set V, u ∈ S → v ∉ S → k ≤ (G.cut ∅ S).card

/-- The local cut bounds between vertices other than the split center. -/
def LinkedOff [Fintype E] (G : Multigraph V E) (center : V) (k : ℕ) : Prop :=
  ∀ u v : V, u ≠ center → v ≠ center → G.CutLinked u v k

/-- The physical degree at a vertex. -/
noncomputable def incidenceDegree (G : Multigraph V E) (x : V) : ℕ :=
  Nat.card {e : E // G.Incident e x}

namespace SplitPair

variable (p : G.SplitPair center)

/-- A split is admissible if it preserves every local cut bound away from its center. -/
def Admissible [Fintype E] : Prop :=
  ∀ u v : V, u ≠ center → v ≠ center → ∀ k : ℕ,
    G.CutLinked u v k → p.graph.CutLinked u v k

/-- The two original physical edges of the split. -/
def support : Set E := {p.first, p.second}

theorem first_mem_support : p.first ∈ p.support := Set.mem_insert _ _

theorem second_mem_support : p.second ∈ p.support := Set.mem_insert_of_mem _ rfl

private theorem admissible_pullback [Fintype E] (hl : G.Loopless) (later : p.graph.SplitPair center)
    (early : p.Admissible) (late : later.Admissible) : (p.pullback hl later).Admissible := by
  intro u v hu hv k before
  apply ((p.pullback hl later).preserves_cutBound_iff before).mpr
  intro S off left right sep
  have previously := early u v hu hv k before
  have safe := (later.preserves_cutBound_iff previously).mp (late u v hu hv k previously)
  exact (safe S off left right sep).trans (p.cut_nonincreasing S)

private theorem pullback_support_iff (hl : G.Loopless) (later : p.graph.SplitPair center)
    (e : p.RemainingEdges) : e.val ∈ (p.pullback hl later).support ↔ Sum.inl e ∈ later.support := by
  have ha := p.originalEdge_spec hl later.first later.first_joins.left
  have hb := p.originalEdge_spec hl later.second later.second_joins.left
  change (e.val = (p.originalEdge hl later.first later.first_joins.left).val ∨
    e.val = (p.originalEdge hl later.second later.second_joins.left).val) ↔ _
  simp only [support, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact or_congr
    ⟨fun h => (congrArg Sum.inl (Subtype.ext h)).trans ha,
      fun h => congrArg Subtype.val (Sum.inl.inj (h.trans ha.symm))⟩
    ⟨fun h => (congrArg Sum.inl (Subtype.ext h)).trans hb,
      fun h => congrArg Subtype.val (Sum.inl.inj (h.trans hb.symm))⟩

private theorem pullback_support_external (hl : G.Loopless) (later : p.graph.SplitPair center)
    {e : E} (he : e ∈ (p.pullback hl later).support) : e ≠ p.first ∧ e ≠ p.second := by
  rcases Set.mem_insert_iff.mp he with h | h
  · subst e
    exact (p.originalEdge hl later.first later.first_joins.left).property
  · obtain rfl := Set.mem_singleton_iff.mp h
    exact (p.originalEdge hl later.second later.second_joins.left).property

private theorem disjoint_pullback (hl : G.Loopless) (later : p.graph.SplitPair center) :
    Disjoint p.support (p.pullback hl later).support := by
  rw [Set.disjoint_left]
  intro e he hf
  have ext := p.pullback_support_external hl later hf
  exact (Set.mem_insert_iff.mp he).elim ext.1 (fun h => ext.2 (Set.mem_singleton_iff.mp h))

private theorem disjoint_pullbacks (hl : G.Loopless) {a b : p.graph.SplitPair center}
    (disj : Disjoint a.support b.support) : Disjoint (p.pullback hl a).support (p.pullback hl b).support := by
  rw [Set.disjoint_left]
  intro e ha hb
  let old : p.RemainingEdges := ⟨e, p.pullback_support_external hl a ha⟩
  exact Set.disjoint_left.mp disj ((p.pullback_support_iff hl a old).mp ha)
    ((p.pullback_support_iff hl b old).mp hb)

end SplitPair

/-- Ordinary admissible splitting at a vertex of degree at least four.
The graph has no cut of order one crossing an edge incident with the vertex. -/
def OrdinarySplitting : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Multigraph V E) (center : V),
    G.Loopless → 3 < G.incidenceDegree center →
    (∀ S : Set V, ∀ e ∈ G.cut ∅ S, G.Incident e center → 2 ≤ (G.cut ∅ S).card) →
    ∃ p : G.SplitPair center, p.Admissible

/-- A singleton cut counts precisely the physical incidences in a loopless graph. -/
theorem cut_singleton_eq_degree [Fintype E] (hl : G.Loopless) (x : V) :
    (G.cut ∅ ({x} : Set V)).card = G.incidenceDegree x := by
  have equal (e : E) : e ∈ G.cut ∅ ({x} : Set V) ↔ G.Incident e x := by
    rw [G.mem_cut]
    simp only [Set.notMem_empty, Set.mem_singleton_iff, Incident]
    by_cases h : G.tail e = x
    · have off : G.head e ≠ x := fun t => hl e (h.trans t.symm)
      simp [h, off]
    · simp [h]
  let eqv : (G.cut ∅ ({x} : Set V) : Finset E) ≃ {e : E // G.Incident e x} :=
    Equiv.subtypeEquivProp (funext fun e => propext (equal e))
  rw [incidenceDegree, ← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Splitting off edges cannot increase any vertex's physical degree. -/
theorem SplitPair.degree_nonincreasing [Fintype E] (p : G.SplitPair center)
    (hl : G.Loopless) (x : V) : p.graph.incidenceDegree x ≤ G.incidenceDegree x := by
  rw [← cut_singleton_eq_degree (p.loopless hl) x, ← cut_singleton_eq_degree hl x]
  exact p.cut_nonincreasing _

private theorem SplitPair.degree_after [Fintype E] (p : G.SplitPair center) (hl : G.Loopless) :
    p.graph.incidenceDegree center + 2 = G.incidenceDegree center := by
  have dim (u : V) {e : E} (he : G.Joins e center u) : u ≠ center := by
    intro eq
    subst u
    exact hl e (he.elim (fun h => h.1.trans h.2.symm) (fun h => h.1.trans h.2.symm))
  have cut := p.cut_card ({center} : Set V)ᶜ (by simp)
  have hi : p.left ∈ ({center} : Set V)ᶜ ∧ p.right ∈ ({center} : Set V)ᶜ :=
    ⟨by simpa using dim p.left p.first_joins, by simpa using dim p.right p.second_joins⟩
  rw [if_pos hi, cut_compl, cut_compl, cut_singleton_eq_degree hl, cut_singleton_eq_degree (p.loopless hl)] at cut
  exact cut.symm

private theorem no_incident_small_cut [Fintype E] (hl : G.Loopless)
    (large : 3 < G.incidenceDegree center) (linked : G.LinkedOff center 3) :
    ∀ S : Set V, ∀ e ∈ G.cut ∅ S, G.Incident e center → 2 ≤ (G.cut ∅ S).card := by
  suffices away : ∀ S : Set V, center ∉ S → (∃ x, x ∈ S) → 2 ≤ (G.cut ∅ S).card by
    intro S e he _
    have cross := (G.mem_cut.mp he).2.2
    by_cases h : center ∈ S
    · rw [← G.cut_compl S]
      apply away Sᶜ (by simpa using h)
      by_contra! empty
      exact cross ⟨fun _ => not_not.mp (empty (G.head e)), fun _ => not_not.mp (empty (G.tail e))⟩
    · apply away S h
      by_contra! empty
      exact cross ⟨fun h => (empty _ h).elim, fun h => (empty _ h).elim⟩
  intro S off ⟨x, hx⟩
  have hx_ne : x ≠ center := fun h => off (h ▸ hx)
  by_cases other : ∃ y : V, y ≠ center ∧ y ∉ S
  · obtain ⟨y, hy, outside⟩ := other
    exact (by decide : 2 ≤ 3).trans (linked x y hx_ne hy S hx outside)
  · have eq : S = ({center} : Set V)ᶜ := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ⟨fun h eq => off (eq ▸ h), fun hy => by_contra fun h => other ⟨y, hy, h⟩⟩
    rw [eq, G.cut_compl, cut_singleton_eq_degree hl]
    omega

/-- A list of disjoint splittable pairs of original edge identities, with at
most three center incidences left outside the list. -/
structure DisjointAdmissiblePairs [Fintype E] (G : Multigraph V E) (center : V) where
  pairs : List (G.SplitPair center)
  disjoint : pairs.Pairwise fun p q => Disjoint p.support q.support
  admissible : ∀ p ∈ pairs, p.Admissible
  uncovered_le : Nat.card {e : E // G.Incident e center ∧ ∀ p ∈ pairs, e ∉ p.support} ≤ 3

namespace SplitPair

private def extendPairs [Fintype E] (p : G.SplitPair center) (hl : G.Loopless) (hp : p.Admissible)
    (rest : p.graph.DisjointAdmissiblePairs center) : G.DisjointAdmissiblePairs center where
  pairs := p :: rest.pairs.map (p.pullback hl)
  disjoint := by
    rw [List.pairwise_cons, List.pairwise_map]
    refine ⟨?_, rest.disjoint.imp fun {a b} h => p.disjoint_pullbacks hl h⟩
    intro q hq
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hq
    exact p.disjoint_pullback hl q
  admissible := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      exact p.admissible_pullback hl r hp (rest.admissible r hr)
  uncovered_le := by
    let original := {e : E // G.Incident e center ∧ ∀ q ∈ p :: rest.pairs.map (p.pullback hl), e ∉ q.support}
    let remains := {e : p.Edges // p.graph.Incident e center ∧ ∀ q ∈ rest.pairs, e ∉ q.support}
    let lift (e : original) : p.RemainingEdges :=
      ⟨e.val, fun h => e.property.2 p List.mem_cons_self (h.symm ▸ p.first_mem_support),
        fun h => e.property.2 p List.mem_cons_self (h.symm ▸ p.second_mem_support)⟩
    let project (e : original) : remains :=
      ⟨.inl (lift e), e.property.1, fun q hq hs =>
        e.property.2 (p.pullback hl q) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
          ((p.pullback_support_iff hl q (lift e)).mpr hs)⟩
    have injective : Function.Injective project := by
      intro e f eq
      have equal : (Sum.inl (lift e) : p.Edges) = Sum.inl (lift f) := congrArg Subtype.val eq
      exact Subtype.ext (congrArg (fun x : p.RemainingEdges => x.val) (Sum.inl.inj equal))
    exact (Nat.card_le_card_of_injective project injective).trans rest.uncovered_le

end SplitPair

/-- Iterating ordinary admissible splitting leaves at most three incident
edges. Each pair remains admissible as a split in the original graph. -/
theorem exists_disjointAdmissiblePairs [Fintype V] [Fintype E]
    (splitting : OrdinarySplitting.{u, v}) (loopless : G.Loopless) (linked : G.LinkedOff center 3) :
    Nonempty (G.DisjointAdmissiblePairs center) := by
  suffices reduce : ∀ d : ℕ, ∀ {D : Type v} [Fintype D] (H : Multigraph V D),
      H.incidenceDegree center = d → H.Loopless → H.LinkedOff center 3 →
        Nonempty (H.DisjointAdmissiblePairs center) from
    reduce _ G rfl loopless linked
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro D _ H hdegree hl hlinked
    by_cases small : H.incidenceDegree center ≤ 3
    · refine ⟨⟨[], List.Pairwise.nil, (by simp), ?_⟩⟩
      let map (e : {e : D // H.Incident e center ∧ ∀ p ∈ ([] : List (H.SplitPair center)), e ∉ p.support}) :
          {e : D // H.Incident e center} := ⟨e.val, e.property.1⟩
      exact (Nat.card_le_card_of_injective map (fun _ _ h =>
        Subtype.ext (congrArg (fun x : {e : D // H.Incident e center} => x.val) h))).trans small
    · have large := Nat.lt_of_not_ge small
      obtain ⟨p, hp⟩ := splitting H center hl large (no_incident_small_cut hl large hlinked)
      have fewer : p.graph.incidenceDegree center < d := by
        have eq := p.degree_after hl
        omega
      have hnext : p.graph.LinkedOff center 3 := fun x y hx hy => hp x y hx hy _ (hlinked x y hx hy)
      obtain ⟨rest⟩ := ih _ fewer p.graph rfl (p.loopless hl) hnext
      exact ⟨p.extendPairs hl hp rest⟩

/-- Among more than three specified center incidences, some edge participates
in an original admissible split. -/
theorem exists_admissible_split_touching [Fintype V] [Fintype E]
    (splitting : OrdinarySplitting.{u, v}) (loopless : G.Loopless) (linked : G.LinkedOff center 3)
    (P : E → Prop) (large : 3 < Nat.card {e : E // G.Incident e center ∧ P e}) :
    ∃ p : G.SplitPair center, p.Admissible ∧ (P p.first ∨ P p.second) := by
  obtain ⟨many⟩ := exists_disjointAdmissiblePairs splitting loopless linked
  by_contra noSplit
  have avoids {e : E} (he : P e) (p : G.SplitPair center) (hp : p ∈ many.pairs) : e ∉ p.support := by
    intro hs
    apply noSplit
    refine ⟨p, many.admissible p hp, ?_⟩
    rcases Set.mem_insert_iff.mp hs with eq | eq
    · exact Or.inl (eq ▸ he)
    · exact Or.inr (Set.mem_singleton_iff.mp eq ▸ he)
  let map (e : {e : E // G.Incident e center ∧ P e}) :
      {e : E // G.Incident e center ∧ ∀ p ∈ many.pairs, e ∉ p.support} :=
    ⟨e.val, e.property.1, avoids e.property.2⟩
  have injective : Function.Injective map := by
    intro a b eq
    exact Subtype.ext (congrArg (fun x : {e : E // G.Incident e center ∧ ∀ p ∈ many.pairs, e ∉ p.support} => x.val) eq)
  exact (not_le_of_gt large) ((Nat.card_le_card_of_injective map injective).trans many.uncovered_le)

namespace SplitPair

/-- Reverse the names of the two ports of a split without changing its cut effect. -/
def swap (p : G.SplitPair center) : G.SplitPair center :=
  ⟨p.second, p.first, p.different.symm, p.right, p.left, p.second_joins, p.first_joins⟩

theorem swap_admissible [Fintype E] {p : G.SplitPair center} (hp : p.Admissible) : p.swap.Admissible := by
  intro x y hx hy k before
  apply (p.swap.preserves_cutBound_iff before).mpr
  intro S off right left sep
  exact ((p.preserves_cutBound_iff before).mp (hp x y hx hy k before)) S off left right sep

end SplitPair

/-- When at least four incidences are specified, one can orient an admissible
split to start with a specified edge and leave a further specified edge free. -/
theorem exists_admissible_split_with_spare [Fintype V] [Fintype E]
    (splitting : OrdinarySplitting.{u, v}) (loopless : G.Loopless) (linked : G.LinkedOff center 3)
    (P : E → Prop) (large : 3 < Nat.card {e : E // G.Incident e center ∧ P e}) :
    ∃ p : G.SplitPair center, p.Admissible ∧ P p.first ∧
      ∃ e : E, G.Incident e center ∧ P e ∧ e ≠ p.first ∧ e ≠ p.second := by
  obtain ⟨q, hq, found⟩ := exists_admissible_split_touching splitting loopless linked P large
  have oriented : ∃ p : G.SplitPair center, p.Admissible ∧ P p.first := by
    rcases found with h | h
    · exact ⟨q, hq, h⟩
    · exact ⟨q.swap, SplitPair.swap_admissible hq, h⟩
  obtain ⟨p, hp, chosen⟩ := oriented
  refine ⟨p, hp, chosen, ?_⟩
  by_contra noSpare
  let candidates := (Finset.univ : Finset E).filter fun e => G.Incident e center ∧ P e
  let pair : Finset E := {p.first, p.second}
  have sub : candidates ⊆ pair := by
    intro e he
    obtain ⟨hi, hP⟩ := (Finset.mem_filter.mp he).2
    by_contra off
    simp only [pair, Finset.mem_insert, Finset.mem_singleton, not_or] at off
    exact noSpare ⟨e, hi, hP, off⟩
  let eqv : candidates ≃ {e : E // G.Incident e center ∧ P e} :=
    Equiv.subtypeEquivProp (funext fun e => propext (by simp [candidates]))
  rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe] at large
  have upper := (Finset.card_le_card sub).trans (Finset.card_le_two (a := p.first) (b := p.second))
  exact (not_le_of_gt large) (upper.trans (by decide))

end ImmersionAssembly.Multigraph
