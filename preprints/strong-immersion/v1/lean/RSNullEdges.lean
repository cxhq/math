import MarkedHypergraph
import Components

namespace ImmersionAssembly.MarkedHypergraph

universe u

variable {Q : Type*} {rank : ℕ}

private abbrev NullEdge (G : MarkedHypergraph Q rank) := {e : Fin G.edges // G.ends e = []}
private abbrev OtherEdge (G : MarkedHypergraph Q rank) := {e : Fin G.edges // G.ends e ≠ []}

noncomputable def withoutNullEdges (G : MarkedHypergraph Q rank) :
    MarkedHypergraph Q rank where
  vertices := G.vertices
  edges := Nat.card (OtherEdge G)
  label e := G.label ((Finite.equivFin (OtherEdge G)).symm e).val
  ends e := G.ends ((Finite.equivFin (OtherEdge G)).symm e).val
  distinct _ := G.distinct _
  bounded _ := G.bounded _

theorem withoutNullEdges_nonnull (G : MarkedHypergraph Q rank) (e) :
    G.withoutNullEdges.ends e ≠ [] := ((Finite.equivFin (OtherEdge G)).symm e).property

noncomputable def withoutNullEdges_edge (G : MarkedHypergraph Q rank) :
    Fin G.withoutNullEdges.edges ↪ Fin G.edges :=
  (Finite.equivFin (OtherEdge G)).symm.toEmbedding.trans (Function.Embedding.subtype _)

@[simp] theorem withoutNullEdges_label (G : MarkedHypergraph Q rank) (e : Fin G.withoutNullEdges.edges) :
    G.withoutNullEdges.label e = G.label (G.withoutNullEdges_edge e) := rfl

@[simp] theorem withoutNullEdges_ends (G : MarkedHypergraph Q rank) (e : Fin G.withoutNullEdges.edges) :
    G.withoutNullEdges.ends e = G.ends (G.withoutNullEdges_edge e) := rfl

private theorem adjacent_withoutNullEdges (G : MarkedHypergraph Q rank) {u v : Fin G.vertices} :
    G.withoutNullEdges.Adjacent u v → G.Adjacent u v := by
  rintro ⟨e, hu, hv⟩
  exact ⟨((Finite.equivFin (OtherEdge G)).symm e).val, hu, hv⟩

section Comparison

variable [Preorder Q] {G H : MarkedHypergraph Q rank}

private noncomputable def restoreNullEdges
    (c : Collapse G.withoutNullEdges H.withoutNullEdges) (null : NullEdge G ↪ NullEdge H)
    (labels : ∀ e : NullEdge G, G.label e.val ≤ H.label (null e).val) : Collapse G H := by
  classical
  let g := Finite.equivFin (OtherEdge G)
  let h := Finite.equivFin (OtherEdge H)
  let other : OtherEdge G ↪ OtherEdge H := g.toEmbedding.trans (c.edge.trans h.symm.toEmbedding)
  let mapEdge (e : Fin G.edges) : Fin H.edges :=
    if he : G.ends e = [] then (null ⟨e, he⟩).val else (other ⟨e, he⟩).val
  have mapNull (e : Fin G.edges) (he : G.ends e = []) : mapEdge e = (null ⟨e, he⟩).val := dif_pos he
  have mapOther (e : Fin G.edges) (he : G.ends e ≠ []) : mapEdge e = (other ⟨e, he⟩).val := dif_neg he
  have hostNull (e : Fin G.edges) (he : G.ends e = []) : H.ends (mapEdge e) = [] := by
    rw [mapNull e he]
    exact (null ⟨e, he⟩).property
  have hostOther (e : Fin G.edges) (he : G.ends e ≠ []) : H.ends (mapEdge e) ≠ [] := by
    rw [mapOther e he]
    exact (other ⟨e, he⟩).property
  refine {
    edge := ⟨mapEdge, ?_⟩
    cluster := c.cluster
    nonempty := c.nonempty
    disjoint := c.disjoint
    connected := fun v x y => Relation.ReflTransGen.mono
      (r := fun a b : c.cluster v => H.withoutNullEdges.Adjacent a.val b.val) (by
      intro a b hab
      exact adjacent_withoutNullEdges H hab) x y (c.connected v x y)
    labels := ?_
    positions := ?_ }
  · intro a b hab
    by_cases ha : G.ends a = [] <;> by_cases hb : G.ends b = []
    · rw [mapNull a ha, mapNull b hb] at hab
      exact congrArg Subtype.val (null.injective (Subtype.ext hab))
    · exact (hostOther b hb (hab ▸ hostNull a ha)).elim
    · exact (hostOther a ha (hab.symm ▸ hostNull b hb)).elim
    · rw [mapOther a ha, mapOther b hb] at hab
      exact congrArg Subtype.val (other.injective (Subtype.ext hab))
  · intro e
    change G.label e ≤ H.label (mapEdge e)
    by_cases he : G.ends e = []
    · rw [mapNull e he]
      exact labels ⟨e, he⟩
    · rw [mapOther e he]
      let a : OtherEdge G := ⟨e, he⟩
      have matchLabel := c.labels (g a)
      change G.label (g.symm (g a)).val ≤ H.label (other a).val at matchLabel
      rwa [Equiv.symm_apply_apply] at matchLabel
  · intro e
    change List.Forall₂ (fun u v => v ∈ c.cluster u) (G.ends e) (H.ends (mapEdge e))
    by_cases he : G.ends e = []
    · rw [he, hostNull e he]
      exact List.Forall₂.nil
    · rw [mapOther e he]
      let a : OtherEdge G := ⟨e, he⟩
      have matchPositions := c.positions (g a)
      change List.Forall₂ (fun u v => v ∈ c.cluster u)
        (G.ends (g.symm (g a)).val) (H.ends (other a).val) at matchPositions
      rwa [Equiv.symm_apply_apply] at matchPositions

end Comparison

/-- Well-quasi-ordering for marked hypergraphs with all hyperedges non-null. -/
def NonnullCollapseWQO : Prop :=
  ∀ (Q : Type u) [Preorder Q], WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop) →
    ∀ rank, WellQuasiOrdered
      (fun G H : {G : MarkedHypergraph Q rank // ∀ e, G.ends e ≠ []} =>
        Nonempty (Collapse G.val H.val))

private abbrev LabelFamily (Q : Type*) := Σ k : ℕ, Fin k → Q

private def LabelEmbeds [Preorder Q] (a b : LabelFamily Q) : Prop :=
  ∃ e : Fin a.1 ↪ Fin b.1, ∀ i, a.2 i ≤ b.2 (e i)

private instance [Preorder Q] : IsPreorder (LabelFamily Q) LabelEmbeds where
  refl a := ⟨Function.Embedding.refl _, fun _ => le_rfl⟩
  trans _ _ _ ab bc := by
    obtain ⟨f, hf⟩ := ab
    obtain ⟨g, hg⟩ := bc
    exact ⟨f.trans g, fun i => (hf i).trans (hg (f i))⟩

private theorem labelEmbeds_wqo [Preorder Q] (hq : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop)) :
    WellQuasiOrdered (LabelEmbeds : LabelFamily Q → LabelFamily Q → Prop) := by
  intro f
  exact FiniteGraph.match_indexed_components hq (fun n => (f n).1) (fun n => (f n).2)

/-- Choose a subsequence on which comparisons after null-edge deletion
can be extended to comparisons of the original hypergraphs. Only labels
of null edges need belong to a well-quasi-order. -/
theorem exists_restoreNullEdges_subsequence_of {R : Type*} [Preorder Q] [Preorder R]
    (hq : WellQuasiOrdered ((· ≤ ·) : R → R → Prop)) (f : ℕ → MarkedHypergraph Q rank)
    (label : ∀ i (e : Fin (f i).edges), (f i).ends e = [] → R)
    (reflects : ∀ {i j e d} {en : (f i).ends e = []} {dn : (f j).ends d = []},
      label i e en ≤ label j d dn → (f i).label e ≤ (f j).label d) :
    ∃ idx : ℕ ↪o ℕ, ∀ i j, i ≤ j →
      Nonempty (Collapse (f (idx i)).withoutNullEdges (f (idx j)).withoutNullEdges) →
      Nonempty (Collapse (f (idx i)) (f (idx j))) := by
  let family (i : ℕ) : LabelFamily R :=
    ⟨Nat.card (NullEdge (f i)), fun e =>
      let a := (Finite.equivFin (NullEdge (f i))).symm e
      label i a.val a.property⟩
  obtain ⟨idx, monotone⟩ := (labelEmbeds_wqo hq).exists_monotone_subseq family
  refine ⟨idx, fun i j earlier ⟨compare⟩ => ?_⟩
  let A := f (idx i)
  let B := f (idx j)
  let a := Finite.equivFin (NullEdge A)
  let b := Finite.equivFin (NullEdge B)
  obtain ⟨embed, labels⟩ := monotone i j earlier
  let mapNull : NullEdge A ↪ NullEdge B := a.toEmbedding.trans (embed.trans b.symm.toEmbedding)
  refine ⟨restoreNullEdges compare mapNull (fun e => reflects (en := e.property) (dn := (mapNull e).property) ?_)⟩
  have lab := labels (a e)
  change label (idx i) (a.symm (a e)).val (a.symm (a e)).property ≤
    label (idx j) (b.symm (embed (a e))).val (b.symm (embed (a e))).property at lab
  change label (idx i) e.val e.property ≤ label (idx j) (b.symm (embed (a e))).val _
  simpa only [Equiv.symm_apply_apply] using lab

private theorem collapseWqo_at_rank_of_nonnull {Q : Type*} [Preorder Q] {rank : ℕ}
    (hq : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop))
    (hn : WellQuasiOrdered
      (fun G H : {G : MarkedHypergraph Q rank // ∀ e, G.ends e ≠ []} =>
        Nonempty (Collapse G.val H.val))) :
    WellQuasiOrdered (fun G H : MarkedHypergraph Q rank => Nonempty (Collapse G H)) := by
  intro f
  obtain ⟨chooseIndex, restore⟩ := exists_restoreNullEdges_subsequence_of hq f
    (fun i e _ => (f i).label e) (fun h => h)
  let g (i : ℕ) : {G : MarkedHypergraph Q rank // ∀ e, G.ends e ≠ []} :=
    ⟨(f (chooseIndex i)).withoutNullEdges, withoutNullEdges_nonnull _⟩
  obtain ⟨i, j, earlier, compare⟩ := hn g
  exact ⟨chooseIndex i, chooseIndex j, chooseIndex.strictMono earlier, restore i j earlier.le compare⟩

/-- Null hyperedges can be ordered separately using Higman's lemma.
This formalizes the null-edge reduction in Graph Minors XXIII, (9.1)(1)
for the all-marked collapse relation. -/
theorem collapseWQO_of_nonnull (hn : NonnullCollapseWQO.{u}) : CollapseWQO.{u} := by
  intro Q _ hq rank
  exact collapseWqo_at_rank_of_nonnull hq (hn Q hq rank)

private theorem exists_single_endpoint {G : MarkedHypergraph Q rank} (small : rank ≤ 1)
    (e : Fin G.edges) (nonnull : G.ends e ≠ []) : ∃ v, G.ends e = [v] := by
  have bound := G.bounded e
  cases he : G.ends e with
  | nil => exact (nonnull he).elim
  | cons v rest =>
    cases rest with
    | nil => exact ⟨v, rfl⟩
    | cons w rest => rw [he, List.length_cons, List.length_cons] at bound; omega

private abbrev SingletonHypergraph (Q : Type*) (rank : ℕ) :=
  {G : MarkedHypergraph Q rank // ∀ e, G.ends e ≠ []}

private noncomputable def endpoint {rank : ℕ} (small : rank ≤ 1) (G : SingletonHypergraph Q rank)
    (e : Fin G.val.edges) : Fin G.val.vertices :=
  (exists_single_endpoint small e (G.property e)).choose

private theorem endpoint_spec (small : rank ≤ 1) (G : SingletonHypergraph Q rank) (e : Fin G.val.edges) :
    G.val.ends e = [endpoint small G e] := (exists_single_endpoint small e (G.property e)).choose_spec

private abbrev AtVertex (small : rank ≤ 1) (G : SingletonHypergraph Q rank) (v : Fin G.val.vertices) :=
  {e : Fin G.val.edges // endpoint small G e = v}

private noncomputable def vertexLabelFamily (small : rank ≤ 1) (G : SingletonHypergraph Q rank)
    (v : Fin G.val.vertices) : LabelFamily Q :=
  ⟨Nat.card (AtVertex small G v), fun i => G.val.label ((Finite.equivFin (AtVertex small G v)).symm i).val⟩

private noncomputable def singletonCollapse [Preorder Q] (small : rank ≤ 1)
    {G H : SingletonHypergraph Q rank} (vm : Fin G.val.vertices ↪ Fin H.val.vertices)
    (vmLabel : ∀ v, LabelEmbeds (vertexLabelFamily small G v) (vertexLabelFamily small H (vm v))) :
    Collapse G.val H.val := by
  classical
  choose embed smaller using vmLabel
  let localMap (v : Fin G.val.vertices) : AtVertex small G v ↪ AtVertex small H (vm v) :=
    (Finite.equivFin (AtVertex small G v)).toEmbedding.trans
      ((embed v).trans (Finite.equivFin (AtVertex small H (vm v))).symm.toEmbedding)
  let em (e : Fin G.val.edges) : Fin H.val.edges := (localMap (endpoint small G e) ⟨e, rfl⟩).val
  have endpointPreserved (e : Fin G.val.edges) : endpoint small H (em e) = vm (endpoint small G e) :=
    (localMap _ ⟨e, rfl⟩).property
  have emAt (e : Fin G.val.edges) {v : Fin G.val.vertices} (hv : endpoint small G e = v) :
      em e = (localMap v ⟨e, hv⟩).val := by
    subst v
    rfl
  have emInj : Function.Injective em := by
    intro a b eq
    have same := vm.injective ((endpointPreserved a).symm.trans
      ((congrArg (endpoint small H) eq).trans (endpointPreserved b)))
    let c : AtVertex small G (endpoint small G a) := ⟨b, same.symm⟩
    have eqLeft : em b = (localMap (endpoint small G a) c).val := emAt b same.symm
    exact congrArg Subtype.val ((localMap _).injective (Subtype.ext (eq.trans eqLeft)))
  refine {
    edge := ⟨em, emInj⟩
    cluster := fun v => {vm v}
    nonempty := fun v => Set.singleton_nonempty (vm v)
    disjoint := fun _ _ neq => Set.disjoint_singleton.mpr (vm.injective.ne neq)
    connected := ?_
    labels := ?_
    positions := ?_ }
  · intro v x y
    have same : x = y := Subtype.ext (x.property.trans y.property.symm)
    subst y
    exact Relation.ReflTransGen.refl
  · intro e
    let a : AtVertex small G (endpoint small G e) := ⟨e, rfl⟩
    let g := Finite.equivFin (AtVertex small G (endpoint small G e))
    have matchLabel := smaller (endpoint small G e) (g a)
    change G.val.label (g.symm (g a)).val ≤ H.val.label (em e) at matchLabel
    change G.val.label e ≤ H.val.label (em e)
    rwa [Equiv.symm_apply_apply] at matchLabel
  · intro e
    change List.Forall₂ (fun u v => v ∈ ({vm u} : Set _)) (G.val.ends e) (H.val.ends (em e))
    rw [endpoint_spec small G e, endpoint_spec small H (em e), endpointPreserved e]
    exact List.Forall₂.cons rfl List.Forall₂.nil

/-- Marked hypergraphs of maximum arity one are well-quasi-ordered by collapse.
Apply Higman's lemma to the multiset of labels at each vertex, and then to
the family of vertex profiles, with a separate comparison of null edges. -/
theorem collapseWqo_of_rank_le_one (small : rank ≤ 1) [Preorder Q]
    (hq : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop)) :
    WellQuasiOrdered (fun G H : MarkedHypergraph Q rank => Nonempty (Collapse G H)) := by
  apply collapseWqo_at_rank_of_nonnull hq
  letI : Preorder (LabelFamily Q) := {
    le := LabelEmbeds
    lt a b := LabelEmbeds a b ∧ ¬ LabelEmbeds b a
    le_refl := refl_of LabelEmbeds
    le_trans _ _ _ ab bc := _root_.trans ab bc
    lt_iff_le_not_ge := fun _ _ => Iff.rfl }
  intro f
  obtain ⟨i, j, earlier, vm, labels⟩ := FiniteGraph.match_indexed_components (labelEmbeds_wqo hq)
    (fun n => (f n).val.vertices) (fun n => vertexLabelFamily small (f n))
  exact ⟨i, j, earlier, ⟨singletonCollapse small vm labels⟩⟩

end ImmersionAssembly.MarkedHypergraph
