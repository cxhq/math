import MarkedMinorSimulation
import MarkedMinorEraseEdge
import RSTangleRank

namespace ImmersionAssembly.RobertsonSeymour

open Finset

variable {Q : Type*} [Preorder Q] {rank : ℕ} {G H : MarkedHypergraph Q rank}

/-- A partial marked-edge assignment. Repeated host ports must correspond
to the same source vertex, as happens at the common centers of marker stars. -/
structure PortMatching (G H : MarkedHypergraph Q rank) (F : Finset (Fin G.edges)) where
  edge : ↥F ↪ Fin H.edges
  labels : ∀ e, G.label e.val ≤ H.label (edge e)
  arity : ∀ e, (G.ends e.val).length = (H.ends (edge e)).length
  consistent : ∀ e f u v x,
    (u, x) ∈ (G.ends e.val).zip (H.ends (edge e)) →
    (v, x) ∈ (G.ends f.val).zip (H.ends (edge f)) → u = v

namespace PortMatching

variable {F : Finset (Fin G.edges)} (M : PortMatching G H F)

/-- The set of host vertices already used as ports by a partial matching. -/
def footprint : Finset (Fin H.vertices) :=
  F.attach.biUnion (fun e => (H.ends (M.edge e)).toFinset)

theorem mem_footprint {x : Fin H.vertices} :
    x ∈ M.footprint ↔ ∃ e : ↥F, x ∈ H.ends (M.edge e) := by
  simp [footprint]

theorem footprint_card_le : M.footprint.card ≤ G.edges * G.vertices := by
  calc
    M.footprint.card ≤ ∑ e ∈ F.attach, ((H.ends (M.edge e)).toFinset).card :=
      card_biUnion_le
    _ ≤ ∑ _ ∈ F.attach, G.vertices := by
      apply sum_le_sum
      intro e _
      rw [List.toFinset_card_of_nodup (H.distinct _), ← M.arity,
        ← List.toFinset_card_of_nodup (G.distinct _)]
      simpa using card_le_univ (G.ends e.val).toFinset
    _ = F.card * G.vertices := by simp
    _ ≤ G.edges * G.vertices := by
      apply Nat.mul_le_mul_right
      simpa using card_le_univ F

private theorem consistent_one {U V : Type*} {l : List U} {r : List V} (hr : r.Nodup)
    {u v : U} {x : V} (first : (u, x) ∈ l.zip r) (second : (v, x) ∈ l.zip r) : u = v := by
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp first
  obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp second
  rw [List.getElem_zip] at hix hjx
  have hostEq : r[i]'(List.lt_length_right_of_zip hi) =
      r[j]'(List.lt_length_right_of_zip hj) :=
    (congrArg Prod.snd hix).trans (congrArg Prod.snd hjx).symm
  have indexEq : i = j := hr.getElem_inj_iff.mp hostEq
  subst j
  exact (congrArg Prod.fst hix).symm.trans (congrArg Prod.fst hjx)

variable {new : Fin G.edges} {host : Fin H.edges}

private def retained (e : ↥(insert new F)) (hne : e.val ≠ new) : ↥F :=
  ⟨e.val, (mem_insert.mp e.property).resolve_left hne⟩

private def addedTarget (host : Fin H.edges) (e : ↥(insert new F)) : Fin H.edges :=
  if h : e.val = new then host else M.edge (retained e h)

private theorem addedTarget_new (e : ↥(insert new F)) (he : e.val = new) :
    M.addedTarget host e = host := dif_pos he

private theorem addedTarget_old (e : ↥(insert new F)) (he : e.val ≠ new) :
    M.addedTarget host e = M.edge (retained e he) := dif_neg he

/-- Extend the assignment by an edge whose ports avoid all previously used
ports. Its positive arity also guarantees a fresh host edge identity. -/
def add (label : G.label new ≤ H.label host)
    (arity : (G.ends new).length = (H.ends host).length)
    (hasPort : H.ends host ≠ []) (fresh : Disjoint (H.ends host).toFinset M.footprint) :
    PortMatching G H (insert new F) := by
  have freshEdge (e : ↥F) : M.edge e ≠ host := by
    intro same
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hasPort
    exact disjoint_left.mp fresh (List.mem_toFinset.mpr hx)
      (M.mem_footprint.mpr ⟨e, same.symm ▸ hx⟩)
  refine {
    edge := ⟨M.addedTarget host, ?_⟩
    labels := ?_
    arity := ?_
    consistent := ?_ }
  · intro a b same
    change M.addedTarget host a = M.addedTarget host b at same
    apply Subtype.ext
    by_cases ha : a.val = new <;> by_cases hb : b.val = new
    · exact ha.trans hb.symm
    · rw [M.addedTarget_new a ha, M.addedTarget_old b hb] at same
      exact (freshEdge (retained b hb) same.symm).elim
    · rw [M.addedTarget_old a ha, M.addedTarget_new b hb] at same
      exact (freshEdge (retained a ha) same).elim
    · rw [M.addedTarget_old a ha, M.addedTarget_old b hb] at same
      exact congrArg (fun e : ↥F => e.val) (M.edge.injective same)
  · intro e
    change G.label e.val ≤ H.label (M.addedTarget host e)
    by_cases he : e.val = new
    · rwa [M.addedTarget_new e he, he]
    · rw [M.addedTarget_old e he]
      exact M.labels (retained e he)
  · intro e
    change (G.ends e.val).length = (H.ends (M.addedTarget host e)).length
    by_cases he : e.val = new
    · rwa [M.addedTarget_new e he, he]
    · rw [M.addedTarget_old e he]
      exact M.arity (retained e he)
  · intro a b u v x first second
    change (u, x) ∈ (G.ends a.val).zip (H.ends (M.addedTarget host a)) at first
    change (v, x) ∈ (G.ends b.val).zip (H.ends (M.addedTarget host b)) at second
    by_cases ha : a.val = new <;> by_cases hb : b.val = new
    · rw [M.addedTarget_new a ha, ha] at first
      rw [M.addedTarget_new b hb, hb] at second
      exact consistent_one (H.distinct host) first second
    · rw [M.addedTarget_new a ha] at first
      rw [M.addedTarget_old b hb] at second
      exact (disjoint_left.mp fresh (List.mem_toFinset.mpr (List.of_mem_zip first).2)
        (M.mem_footprint.mpr ⟨retained b hb, (List.of_mem_zip second).2⟩)).elim
    · rw [M.addedTarget_old a ha] at first
      rw [M.addedTarget_new b hb] at second
      exact (disjoint_left.mp fresh (List.mem_toFinset.mpr (List.of_mem_zip second).2)
        (M.mem_footprint.mpr ⟨retained a ha, (List.of_mem_zip first).2⟩)).elim
    · rw [M.addedTarget_old a ha] at first
      rw [M.addedTarget_old b hb] at second
      exact M.consistent (retained a ha) (retained b hb) u v x first second

theorem add_footprint (missing : new ∉ F) (label : G.label new ≤ H.label host)
    (arity : (G.ends new).length = (H.ends host).length)
    (hasPort : H.ends host ≠ []) (fresh : Disjoint (H.ends host).toFinset M.footprint) :
    (M.add label arity hasPort fresh).footprint = M.footprint ∪ (H.ends host).toFinset := by
  ext x
  simp only [mem_footprint, mem_union, List.mem_toFinset]
  constructor
  · rintro ⟨e, he⟩
    change x ∈ H.ends (M.addedTarget host e) at he
    by_cases h : e.val = new
    · exact Or.inr (M.addedTarget_new (host := host) e h ▸ he)
    · exact Or.inl ⟨retained e h, M.addedTarget_old (host := host) e h ▸ he⟩
  · rintro (⟨e, he⟩ | he)
    · let old : ↥(insert new F) := ⟨e.val, mem_insert_of_mem e.property⟩
      have h : old.val ≠ new := fun eq => missing (eq ▸ e.property)
      refine ⟨old, ?_⟩
      change x ∈ H.ends (M.addedTarget host old)
      rwa [M.addedTarget_old old h]
    · let justAdded : ↥(insert new F) := ⟨new, mem_insert_self _ _⟩
      refine ⟨justAdded, ?_⟩
      change x ∈ H.ends (M.addedTarget host justAdded)
      rwa [M.addedTarget_new justAdded rfl]

end PortMatching

/-- Greedily extend an initial collection of paired marker edges by ordinary
marked edges while keeping all selected host ports free. The hypothesis on
ordinary edges is the absence of the internal restriction in XXIII (4.2). -/
theorem extend_free_port_matching {theta n : ℕ} (T : Tangle H theta) (seed : Finset (Fin G.edges))
    (initial : PortMatching G H seed) (free : T.Free initial.footprint)
    (nonnull : ∀ e, G.ends e ≠ []) (big : G.edges * G.vertices ≤ n)
    (unrestricted : ∀ e ∉ seed, ∀ W : Finset (Fin H.vertices), W.card ≤ n → T.Free W →
      ∃ f : Fin H.edges, G.label e ≤ H.label f ∧ (G.ends e).length = (H.ends f).length ∧
        Disjoint (H.ends f).toFinset W ∧ T.Free (W ∪ (H.ends f).toFinset)) :
    ∃ M : PortMatching G H univ, T.Free M.footprint := by
  classical
  let possible (k : ℕ) := ∃ F : Finset (Fin G.edges), G.edges - F.card = k ∧ seed ⊆ F ∧
    ∃ M : PortMatching G H F, T.Free M.footprint
  have existsPossible : ∃ k, possible k :=
    ⟨_, seed, rfl, Subset.rfl, initial, free⟩
  obtain ⟨F, count, includesSeed, M, good⟩ := Nat.find_spec existsPossible
  by_cases all : F = univ
  · subst F
    exact ⟨M, good⟩
  have someMissing : ∃ e : Fin G.edges, e ∉ F := by
    by_contra! h
    exact all (eq_univ_of_forall h)
  obtain ⟨e, missing⟩ := someMissing
  obtain ⟨f, label, arity, fresh, free'⟩ :=
    unrestricted e (fun he => missing (includesSeed he)) M.footprint (M.footprint_card_le.trans big) good
  have hasPort : H.ends f ≠ [] := by
    intro eq
    exact nonnull e (List.length_eq_zero_iff.mp (arity.trans (by simp [eq])))
  let M' := M.add label arity hasPort fresh
  have freeNext : T.Free M'.footprint := M.add_footprint missing label arity hasPort fresh ▸ free'
  have countBefore : F.card < G.edges := by simpa using card_lt_card (ssubset_univ_iff.mpr all)
  have smaller : G.edges - (insert e F).card < Nat.find existsPossible := by
    rw [← count, card_insert_of_notMem missing]
    omega
  exact (Nat.find_min existsPossible smaller
    ⟨_, rfl, includesSeed.trans (subset_insert _ _), M', freeNext⟩).elim

omit [Preorder Q] in
private theorem reserve_free_vertices {theta : ℕ} (T : Tangle H theta)
    {W : Finset (Fin H.vertices)} (free : T.Free W) (m : ℕ) (room : W.card + m ≤ theta) :
    ∃ U : Finset (Fin H.vertices), Disjoint W U ∧ U.card = m ∧ T.Free (W ∪ U) := by
  induction m with
  | zero => exact ⟨∅, disjoint_empty_right _, card_empty, by simpa using free⟩
  | succ m ih =>
      obtain ⟨U, off, count, remainsFree⟩ := ih (by omega)
      have size := card_union_le W U
      have capacity : (W ∪ U).card ≤ theta := by omega
      have freeSet := (T.free_iff _).mpr ⟨capacity, remainsFree⟩
      have moreRank : T.vertexRank (W ∪ U) < T.vertexRank univ := by
        rw [show T.vertexRank (W ∪ U) = (W ∪ U).card from freeSet, T.vertexRank_univ]
        omega
      obtain ⟨x, _, fresh, extension⟩ := T.extend_free_of_rank_lt freeSet moreRank
      have xNotW : x ∉ W := fun hx => fresh (mem_union_left _ hx)
      have xNotU : x ∉ U := fun hx => fresh (mem_union_right _ hx)
      refine ⟨insert x U, disjoint_insert_right.mpr ⟨xNotW, off⟩, ?_, ?_⟩
      · rw [card_insert_of_notMem xNotU, count]
      · rw [union_insert]
        exact ((T.free_iff _).mp extension).2

private theorem mem_zip_of_position {A B : Type*} (l : List A) (r : List B)
    {i : ℕ} (hi : i < l.length) (hj : i < r.length) : (l[i], r[i]) ∈ l.zip r := by
  have hzip : i < (l.zip r).length := by simpa only [List.length_zip] using lt_min hi hj
  rw [← List.getElem_zip (h := hzip)]
  exact List.getElem_mem hzip

/-- This is the free-partition linkage offered by Graph Minors XIII (5.4)
when the tangle controls a sufficiently large clique minor. -/
def FreePartitionLinkage {theta : ℕ} (T : Tangle H theta) (n : ℕ) : Prop :=
  ∀ (m : ℕ) (W : Finset (Fin H.vertices)) (parts : Fin m → Set (Fin H.vertices)),
    T.Free W → 3 * W.card ≤ 2 * n →
    (∀ i, (parts i).Nonempty) → Pairwise (fun i j => Disjoint (parts i) (parts j)) →
    (⋃ i, parts i) = (W : Set (Fin H.vertices)) →
    ∃ regions : Fin m → Set (Fin H.vertices),
      (∀ i, (W : Set (Fin H.vertices)) ∩ regions i = parts i) ∧
      Pairwise (fun i j => Disjoint (regions i) (regions j)) ∧
      ∀ i (x y : regions i),
        Relation.ReflTransGen (fun a b : regions i => H.Adjacent a.val b.val) x y

/-- The marked instance of the construction in Graph Minors XXIII (4.2).
The matched marker seed supplies the initial ports, unrestrictedness extends
it, and free-partition linkage connects the prescribed ports into clusters. -/
theorem collapse_of_unrestricted_marked_tangle {theta n : ℕ} (T : Tangle H theta)
    (seed : Finset (Fin G.edges)) (initial : PortMatching G H seed) (free : T.Free initial.footprint)
    (nonnull : ∀ e, G.ends e ≠ []) (large : 3 * (G.edges * G.vertices + G.vertices) ≤ 2 * n)
    (order : n < theta) (linkage : FreePartitionLinkage T n)
    (unrestricted : ∀ e ∉ seed, ∀ W : Finset (Fin H.vertices), W.card ≤ n → T.Free W →
      ∃ f : Fin H.edges, G.label e ≤ H.label f ∧ (G.ends e).length = (H.ends f).length ∧
        Disjoint (H.ends f).toFinset W ∧ T.Free (W ∪ (H.ends f).toFinset)) :
    Nonempty (MarkedHypergraph.Collapse G H) := by
  classical
  obtain ⟨M, portsFree⟩ := extend_free_port_matching T seed initial free nonnull
    (show G.edges * G.vertices ≤ n by omega) unrestricted
  have size := M.footprint_card_le
  obtain ⟨U, disjoint, cardinal, allFree⟩ :=
    reserve_free_vertices T portsFree G.vertices (by omega)
  let rep : Fin G.vertices ≃ ↥U := (Fintype.equivFinOfCardEq (by simpa using cardinal)).symm
  let parts (v : Fin G.vertices) : Set (Fin H.vertices) :=
    {x | x = (rep v).val ∨ ∃ e : ↥(univ : Finset (Fin G.edges)),
      (v, x) ∈ (G.ends e.val).zip (H.ends (M.edge e))}
  have nonempty (v : Fin G.vertices) : (parts v).Nonempty := ⟨(rep v).val, Or.inl rfl⟩
  have pairwise : Pairwise (fun i j => Disjoint (parts i) (parts j)) := by
    intro i j diff
    apply Set.disjoint_left.mpr
    rintro x (eqI | ⟨e, he⟩) (eqJ | ⟨f, hf⟩)
    · exact diff (rep.injective (Subtype.ext (eqI.symm.trans eqJ)))
    · exact disjoint_left.mp disjoint (M.mem_footprint.mpr ⟨f, (List.of_mem_zip hf).2⟩)
        (eqI.symm ▸ (rep i).property)
    · exact disjoint_left.mp disjoint (M.mem_footprint.mpr ⟨e, (List.of_mem_zip he).2⟩)
        (eqJ.symm ▸ (rep j).property)
    · exact diff (M.consistent e f i j x he hf)
  have covers : (⋃ i, parts i) = ((M.footprint ∪ U : Finset _) : Set _) := by
    ext x
    simp only [Set.mem_iUnion, mem_coe, mem_union, M.mem_footprint]
    constructor
    · rintro ⟨v, eq | ⟨e, he⟩⟩
      · exact Or.inr (eq.symm ▸ (rep v).property)
      · exact Or.inl ⟨e, (List.of_mem_zip he).2⟩
    · rintro (⟨e, he⟩ | present)
      · obtain ⟨i, hi, same⟩ := List.mem_iff_getElem.mp he
        have hj : i < (G.ends e.val).length := (M.arity e).symm ▸ hi
        exact ⟨(G.ends e.val)[i], Or.inr ⟨e, same ▸ mem_zip_of_position _ _ hj hi⟩⟩
      · obtain ⟨v, hv⟩ := rep.surjective ⟨x, present⟩
        exact ⟨v, Or.inl (congrArg Subtype.val hv).symm⟩
  have allBound := card_union_le M.footprint U
  obtain ⟨regions, chosen, disjRegions, connected⟩ :=
    linkage G.vertices (M.footprint ∪ U) parts allFree (by omega) nonempty pairwise covers
  have includes (v : Fin G.vertices) : parts v ⊆ regions v := by
    rw [← chosen v]
    exact Set.inter_subset_right
  let asMember (e : Fin G.edges) : ↥(univ : Finset (Fin G.edges)) := ⟨e, mem_univ _⟩
  refine ⟨{
    edge := ⟨fun e => M.edge (asMember e), fun _ _ h => congrArg Subtype.val (M.edge.injective h)⟩
    cluster := regions
    nonempty := fun v => (nonempty v).mono (includes v)
    disjoint := disjRegions
    connected := connected
    labels := fun e => M.labels (asMember e)
    positions := ?_ }⟩
  intro e
  apply List.forall₂_of_length_eq_of_get (M.arity (asMember e))
  intro i hi hj
  exact includes _ (Or.inr ⟨asMember e, mem_zip_of_position _ _ hi hj⟩)

omit [Preorder Q] in
/-- If no small left side contains all the specified edges, the vertices
of those edges have large tangle rank. Edges entirely on a boundary are
transferred to the left without changing the order of the separation. -/
theorem vertexRank_end_union_of_no_small_left {theta n : ℕ} (T : Tangle H theta)
    (nLe : n ≤ theta) (E : Finset (Fin H.edges))
    (uncontained : ∀ s ∈ T.family, s.order < n → ¬ E ⊆ s.leftEdges) :
    n ≤ T.vertexRank (E.biUnion fun e => (H.ends e).toFinset) := by
  classical
  by_contra! less
  obtain ⟨s, hs, cover, order⟩ := T.exists_cover_of_vertexRank_lt (less.trans_le nLe)
  let boundaryPart : Separation H :=
    { leftVertices := s.boundary
      rightVertices := univ
      leftEdges := E.filter (· ∉ s.leftEdges)
      covers := by simp
      leftClosed := fun e he v hv => by
        have h := mem_filter.mp he
        exact mem_inter.mpr ⟨cover (mem_biUnion.mpr ⟨e, h.1, List.mem_toFinset.mpr hv⟩),
          s.rightClosed e h.2 v hv⟩
      rightClosed := fun _ _ _ _ => mem_univ _ }
  have sameOrder : boundaryPart.order = s.order := by simp [boundaryPart, Separation.order, Separation.boundary]
  have boundaryMember : boundaryPart ∈ T.family := by
    rcases T.orients boundaryPart (sameOrder.symm ▸ T.bounded s hs) with good | flipped
    · exact good
    · exact (T.proper _ flipped rfl).elim
  have leftEq : (s.join boundaryPart).leftVertices = s.leftVertices := by
    change s.leftVertices ∪ (s.leftVertices ∩ s.rightVertices) = s.leftVertices
    exact union_eq_left.mpr inter_subset_left
  have rightEq : (s.join boundaryPart).rightVertices = s.rightVertices := by
    change s.rightVertices ∩ univ = s.rightVertices
    simp
  have joinOrder : (s.join boundaryPart).order = s.order := by
    rw [Separation.order, leftEq, rightEq]
    rfl
  have joinMember : s.join boundaryPart ∈ T.family :=
    T.join_mem hs boundaryMember (joinOrder.symm ▸ T.bounded s hs)
  refine uncontained _ joinMember (joinOrder.symm ▸ order.symm ▸ less) ?_
  intro e he
  change e ∈ s.leftEdges ∪ E.filter (· ∉ s.leftEdges)
  by_cases he' : e ∈ s.leftEdges
  · exact mem_union_left _ he'
  · exact mem_union_right _ (mem_filter.mpr ⟨he, he'⟩)

omit [Preorder Q] in
/-- Choose one vertex from each specified set, with all choices distinct
and extending the given free set. Rank, rather than cardinality, controls
whether there is a new independent choice. -/
theorem choose_free_distinct_vertices {I : Type*} [DecidableEq I] {theta : ℕ} (T : Tangle H theta)
    (J : Finset I) (D₀ : Finset (Fin H.vertices)) (free : T.Free D₀)
    (region : I → Finset (Fin H.vertices))
    (large : ∀ i ∈ J, D₀.card + J.card ≤ T.vertexRank (region i)) :
    ∃ choice : ↥J ↪ Fin H.vertices, (∀ i, choice i ∈ region i.val) ∧
      Disjoint D₀ (J.attach.image choice) ∧ T.Free (D₀ ∪ J.attach.image choice) := by
  induction J using Finset.induction_on with
  | empty =>
      refine ⟨⟨fun i => (notMem_empty _ i.property).elim, fun i => (notMem_empty _ i.property).elim⟩,
        fun i => (notMem_empty _ i.property).elim, ?_, ?_⟩
      · simp
      · simpa using free
  | @insert i J fresh ih =>
      have prevLarge (j : I) (hj : j ∈ J) : D₀.card + J.card ≤ T.vertexRank (region j) :=
        (Nat.add_le_add_left (card_le_card (subset_insert i J)) D₀.card).trans
          (large j (mem_insert_of_mem hj))
      obtain ⟨choice, selected, disjoint, freeUnion⟩ := ih prevLarge
      let W := D₀ ∪ J.attach.image choice
      have Wcard : W.card ≤ D₀.card + J.card := by
        refine (card_union_le _ _).trans ?_
        rw [card_image_of_injective _ choice.injective, card_attach]
      have nextLarge := large i (mem_insert_self _ _)
      rw [card_insert_of_notMem fresh] at nextLarge
      have capacity : W.card ≤ theta := by
        have rankBound := T.vertexRank_le_order (region i)
        omega
      have freeW := (T.free_iff _).mpr ⟨capacity, freeUnion⟩
      have rankUp : T.vertexRank W < T.vertexRank (region i) := by
        rw [show T.vertexRank W = W.card from freeW]
        omega
      obtain ⟨x, xRegion, xNotW, freeX⟩ := T.extend_free_of_rank_lt freeW rankUp
      have nonequal (a : ↥J) : choice a ≠ x := by
        intro same
        exact xNotW (mem_union_right _ (mem_image.mpr ⟨a, mem_attach _ _, same⟩))
      let extend : Option ↥J ↪ Fin H.vertices :=
        ⟨fun o => o.elim x choice, by
          rintro (a | a) (b | b) eq
          · rfl
          · exact (nonequal b eq.symm).elim
          · exact (nonequal a eq).elim
          · exact congrArg some (choice.injective eq)⟩
      let reindex := subtypeInsertEquivOption fresh
      let choice' := reindex.toEmbedding.trans extend
      have nextSelected (a : ↥(insert i J)) : choice' a ∈ region a.val := by
        obtain ⟨o, rfl⟩ := reindex.symm.surjective a
        change extend (reindex (reindex.symm o)) ∈ region (reindex.symm o).val
        rw [Equiv.apply_symm_apply]
        cases o with
        | none => exact xRegion
        | some b => exact selected b
      have nextImage : (insert i J).attach.image choice' = insert x (J.attach.image choice) := by
        ext y
        simp only [mem_image, mem_attach, true_and, mem_insert]
        constructor
        · rintro ⟨a, rfl⟩
          change extend (reindex a) = x ∨ _
          cases h : reindex a with
          | none => exact Or.inl rfl
          | some b =>
              refine Or.inr ⟨b, ?_⟩
              change choice b = extend (reindex a)
              rw [h]
              rfl
        · rintro (hy | ⟨b, hy⟩)
          · subst y
            refine ⟨reindex.symm none, ?_⟩
            change extend (reindex (reindex.symm none)) = x
            rw [Equiv.apply_symm_apply]
            rfl
          · subst y
            refine ⟨reindex.symm (some b), ?_⟩
            change extend (reindex (reindex.symm (some b))) = choice b
            rw [Equiv.apply_symm_apply]
            rfl
      refine ⟨choice', nextSelected, ?_, ?_⟩
      · rw [nextImage]
        exact disjoint_insert_right.mpr ⟨fun hx => xNotW (mem_union_left _ hx), disjoint⟩
      · rw [nextImage, union_insert]
        exact ((T.free_iff _).mp freeX).2

namespace MarkerLabel

variable {A B : Type*}
variable {X Y : MarkedHypergraph (MarkerLabel Q A B) rank}

/-- Every edge with an auxiliary tie or star label. -/
noncomputable def markerEdges (X : MarkedHypergraph (MarkerLabel Q A B) rank) :
    Finset (Fin X.edges) := by
  classical
  exact univ.filter (fun e => ∃ m : A ⊕ B, X.label e = auxiliary m)

/-- Every edge with an auxiliary star label. -/
noncomputable def starEdges (X : MarkedHypergraph (MarkerLabel Q A B) rank) :
    Finset (Fin X.edges) := by
  classical
  exact univ.filter (fun e => ∃ s : B, X.label e = auxiliary (.inr s))

/-- The first vertices of all auxiliary edges, counting coincident star
centers once. -/
noncomputable def markerCenters (X : MarkedHypergraph (MarkerLabel Q A B) rank) :
    Finset (Fin X.vertices) := by
  classical
  exact univ.filter (fun v => ∃ e ∈ markerEdges X, (X.ends e).head? = some v)

omit [Preorder Q] in
theorem mem_markerEdges {e : Fin X.edges} :
    e ∈ markerEdges X ↔ ∃ m : A ⊕ B, X.label e = auxiliary m := by
  classical
  simp [markerEdges]

omit [Preorder Q] in
theorem mem_starEdges {e : Fin X.edges} :
    e ∈ starEdges X ↔ ∃ s : B, X.label e = auxiliary (.inr s) := by
  classical
  simp [starEdges]

omit [Preorder Q] in
theorem mem_markerCenters {x : Fin X.vertices} :
    x ∈ markerCenters X ↔ ∃ e ∈ markerEdges X, (X.ends e).head? = some x := by
  classical
  simp [markerCenters]

/-- All host edges with the same label as the indicated source edge. -/
noncomputable def correspondingEdges (e : Fin X.edges) : Finset (Fin Y.edges) := by
  classical
  exact univ.filter (fun f => Y.label f = X.label e)

omit [Preorder Q] in
theorem mem_correspondingEdges {e : Fin X.edges} {f : Fin Y.edges} :
    f ∈ correspondingEdges (Y := Y) e ↔ Y.label f = X.label e := by
  classical
  simp [correspondingEdges]

/-- Corresponding host marker edges send coincident first ports to
coincident source first ports. For proper markers this combines the
disjoint tie condition and the star-center condition of XXIII (4.2). -/
def FirstPortsCompatible (X Y : MarkedHypergraph (MarkerLabel Q A B) rank) : Prop :=
  ∀ (e f : ↥(markerEdges X)) (a b : Fin Y.edges),
    Y.label a = X.label e.val → Y.label b = X.label f.val →
    (Y.ends a).head? = (Y.ends b).head? → (X.ends e.val).head? = (X.ends f.val).head?

/-- Construct the marker seed for the marked instance of Graph Minors
XXIII (4.2). Each star contributes the needed number of fresh distinct
leaves, chosen jointly so that all centers and leaves remain free. -/
theorem exists_marker_port_matching {A₀ : Finset A} {B₀ : Finset B} {theta n : ℕ}
    (T : Tangle Y theta) (properX : Proper B₀ A₀ X) (properY : Proper B₀ A₀ Y)
    (present : ∀ e ∈ markerEdges X, ∃ f : Fin Y.edges, Y.label f = X.label e)
    (compatible : FirstPortsCompatible X Y) (freeCenters : T.Free (markerCenters Y))
    (small : (markerCenters Y).card + (starEdges X).card ≤ n) (nLe : n ≤ theta)
    (uncontained : ∀ e ∈ starEdges X, ∀ s ∈ T.family, s.order < n →
      ¬ correspondingEdges (Y := Y) e ⊆ s.leftEdges) :
    ∃ M : PortMatching X Y (markerEdges X), T.Free M.footprint := by
  classical
  let centers := markerCenters Y
  let stars := starEdges X
  let region (e : Fin X.edges) :=
    (correspondingEdges (Y := Y) e).biUnion fun f => (Y.ends f).toFinset
  have rankBound (e : Fin X.edges) (he : e ∈ stars) : n ≤ T.vertexRank (region e) :=
    vertexRank_end_union_of_no_small_left T nLe _ (uncontained e he)
  obtain ⟨leaf, leafIn, leavesOff, leavesFree⟩ :=
    choose_free_distinct_vertices T stars centers freeCenters region
      (fun e he => small.trans (rankBound e he))
  have leafAvoids (e : ↥stars) : leaf e ∉ centers :=
    fun he => disjoint_left.mp leavesOff he (mem_image.mpr ⟨e, mem_attach _ _, rfl⟩)
  have starTarget (e : ↥stars) : ∃ f : Fin Y.edges, Y.label f = X.label e.val ∧
      ∃ c : Fin Y.vertices, Y.ends f = [c, leaf e] := by
    obtain ⟨f, same, inEnds⟩ := mem_biUnion.mp (leafIn e)
    have same := mem_correspondingEdges.mp same
    obtain ⟨label, hl⟩ := mem_starEdges.mp e.property
    have targetLabel := same.trans hl
    obtain ⟨center, tip, shape⟩ := List.length_eq_two.mp (properY.starArity f label targetLabel)
    have centerIn : center ∈ centers :=
      mem_markerCenters.mpr ⟨f, mem_markerEdges.mpr ⟨.inr label, targetLabel⟩, by simp [shape]⟩
    have located := List.mem_toFinset.mp inEnds
    rw [shape, List.mem_cons, List.mem_singleton] at located
    rcases located with atCenter | atTip
    · exact (leafAvoids e (atCenter.symm ▸ centerIn)).elim
    · exact ⟨f, same, center, atTip.symm ▸ shape⟩
  let target (e : ↥(markerEdges X)) : Fin Y.edges :=
    if h : e.val ∈ stars then (starTarget ⟨e, h⟩).choose else (present e.val e.property).choose
  have targetLabel (e : ↥(markerEdges X)) : Y.label (target e) = X.label e.val := by
    by_cases h : e.val ∈ stars
    · have value : target e = (starTarget ⟨e, h⟩).choose := dif_pos h
      rw [value]
      exact (starTarget ⟨e, h⟩).choose_spec.1
    · have value : target e = (present e.val e.property).choose := dif_neg h
      rw [value]
      exact (present e.val e.property).choose_spec
  have hostMarked (e : ↥(markerEdges X)) : target e ∈ markerEdges Y := by
    obtain ⟨m, hm⟩ := mem_markerEdges.mp e.property
    exact mem_markerEdges.mpr ⟨m, (targetLabel e).trans hm⟩
  have starShape (e : ↥(markerEdges X)) (h : e.val ∈ stars) : ∃ u v c,
      X.ends e.val = [u, v] ∧ Y.ends (target e) = [c, leaf ⟨e, h⟩] := by
    obtain ⟨label, hl⟩ := mem_starEdges.mp h
    obtain ⟨u, v, source⟩ := List.length_eq_two.mp (properX.starArity e.val label hl)
    obtain ⟨c, host⟩ := (starTarget ⟨e, h⟩).choose_spec.2
    have value : target e = (starTarget ⟨e, h⟩).choose := dif_pos h
    exact ⟨u, v, c, source, by rw [value]; exact host⟩
  have tieShape (e : ↥(markerEdges X)) (h : e.val ∉ stars) : ∃ label u c,
      X.label e.val = auxiliary (.inl label) ∧ X.ends e.val = [u] ∧ Y.ends (target e) = [c] := by
    obtain ⟨label | label, hl⟩ := mem_markerEdges.mp e.property
    · obtain ⟨u, source⟩ := List.length_eq_one_iff.mp (properX.tieArity _ _ hl)
      obtain ⟨c, host⟩ := List.length_eq_one_iff.mp (properY.tieArity _ _ ((targetLabel e).trans hl))
      exact ⟨label, u, c, hl, source, host⟩
    · exact (h (mem_starEdges.mpr ⟨label, hl⟩)).elim
  have targetInj : Function.Injective target := by
    intro e f same
    have sameLabel : X.label e.val = X.label f.val :=
      (targetLabel e).symm.trans (same.symm ▸ targetLabel f)
    by_cases star : e.val ∈ stars
    · obtain ⟨label, hl⟩ := mem_starEdges.mp star
      have star' : f.val ∈ stars := mem_starEdges.mpr ⟨label, sameLabel ▸ hl⟩
      obtain ⟨_, _, c, _, he⟩ := starShape e star
      obtain ⟨_, _, d, _, hf⟩ := starShape f star'
      have tails : leaf ⟨e, star⟩ = leaf ⟨f, star'⟩ := by
        have eq := he.symm.trans (same.symm ▸ hf)
        exact (List.cons.inj (List.cons.inj eq).2).1
      exact Subtype.ext (congrArg (fun e : ↥stars => e.val) (leaf.injective tails))
    · obtain ⟨label, _, _, hl, _, _⟩ := tieShape e star
      exact Subtype.ext (properX.tieUnique e.val f.val label hl (sameLabel ▸ hl))
  have portCase (e : ↥(markerEdges X)) (u : Fin X.vertices) (x : Fin Y.vertices)
      (p : (u, x) ∈ (X.ends e.val).zip (Y.ends (target e))) :
      ((X.ends e.val).head? = some u ∧ (Y.ends (target e)).head? = some x ∧ x ∈ centers) ∨
      (∃ h : e.val ∈ stars, x = leaf ⟨e, h⟩ ∧ (X.ends e.val)[1]? = some u) := by
    by_cases star : e.val ∈ stars
    · obtain ⟨a, b, c, source, host⟩ := starShape e star
      have pairs : (u = a ∧ x = c) ∨ (u = b ∧ x = leaf ⟨e, star⟩) := by
        simpa [source, host] using p
      rcases pairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have first : (Y.ends (target e)).head? = some x := by simp [host]
        exact Or.inl ⟨by simp [source], first, mem_markerCenters.mpr ⟨_, hostMarked e, first⟩⟩
      · exact Or.inr ⟨star, rfl, by simp [source]⟩
    · obtain ⟨_, a, c, _, source, host⟩ := tieShape e star
      have pair : u = a ∧ x = c := by simpa [source, host] using p
      obtain ⟨rfl, rfl⟩ := pair
      have first : (Y.ends (target e)).head? = some x := by simp [host]
      exact Or.inl ⟨by simp [source], first, mem_markerCenters.mpr ⟨_, hostMarked e, first⟩⟩
  let M : PortMatching X Y (markerEdges X) :=
    { edge := ⟨target, targetInj⟩
      labels := fun e => (targetLabel e).symm ▸ le_rfl
      arity := fun e => by
        change (X.ends e.val).length = (Y.ends (target e)).length
        by_cases h : e.val ∈ stars
        · obtain ⟨_, _, _, source, host⟩ := starShape e h
          rw [source, host]
          rfl
        · obtain ⟨_, _, _, _, source, host⟩ := tieShape e h
          rw [source, host]
          rfl
      consistent := by
        intro e f u v x he hf
        rcases portCase e u x he with ⟨su, xu, inCenters⟩ | ⟨se, xu, su⟩
        · rcases portCase f v x hf with ⟨sv, xv, _⟩ | ⟨sf, xv, _⟩
          · have equalHead := compatible e f _ _ (targetLabel e) (targetLabel f) (xu.trans xv.symm)
            exact Option.some.inj (su.symm.trans (equalHead.trans sv))
          · exact (leafAvoids ⟨f, sf⟩ (xv ▸ inCenters)).elim
        · rcases portCase f v x hf with ⟨_, _, inCenters⟩ | ⟨sf, xv, sv⟩
          · exact (leafAvoids ⟨e, se⟩ (xu ▸ inCenters)).elim
          · have sameEdge : e.val = f.val :=
              congrArg (fun e : ↥stars => e.val) (leaf.injective (xu.symm.trans xv))
            exact Option.some.inj (su.symm.trans (sameEdge.symm ▸ sv)) }
  refine ⟨M, ?_⟩
  let usable := centers ∪ stars.attach.image leaf
  have usableBound : usable.card ≤ theta := by
    have card := card_union_le centers (stars.attach.image leaf)
    rw [card_image_of_injective _ leaf.injective, card_attach] at card
    exact card.trans (small.trans nLe)
  have footprintSub : M.footprint ⊆ usable := by
    intro x hx
    obtain ⟨e, he⟩ := M.mem_footprint.mp hx
    obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp he
    have hG := (M.arity e).symm ▸ hi
    have pair : ((X.ends e.val)[i], x) ∈ (X.ends e.val).zip (Y.ends (target e)) :=
      hxi ▸ mem_zip_of_position _ _ hG hi
    rcases portCase e _ x pair with ⟨_, _, center⟩ | ⟨star, xEq, _⟩
    · exact mem_union_left _ center
    · exact mem_union_right _ (mem_image.mpr ⟨⟨e, star⟩, mem_attach _ _, xEq.symm⟩)
  exact ((T.free_iff _).mp (T.free_subset ((T.free_iff _).mpr ⟨usableBound, leavesFree⟩) footprintSub)).2

omit [Preorder Q] in
/-- The tie and star disjointness conditions in XXIII (4.2) give
compatibility of every pair of corresponding first ports. -/
theorem firstPortsCompatible_of_marker_conditions {A₀ : Finset A} {B₀ : Finset B}
    (properX : Proper B₀ A₀ X)
    (tiesSeparate : ∀ a b (s t : A), Y.label a = auxiliary (.inl s) →
      Y.label b = auxiliary (.inl t) → (Y.ends a).head? = (Y.ends b).head? → a = b)
    (tiesOffStars : ∀ a b (s : A) (t : B), Y.label a = auxiliary (.inl s) →
      Y.label b = auxiliary (.inr t) → (Y.ends a).head? ≠ (Y.ends b).head?)
    (starsAgree : ∀ (e f : Fin X.edges) (a b : Fin Y.edges) (s t : B), s ≠ t →
      X.label e = auxiliary (.inr s) → X.label f = auxiliary (.inr t) →
      Y.label a = auxiliary (.inr s) → Y.label b = auxiliary (.inr t) →
      (Y.ends a).head? = (Y.ends b).head? → (X.ends e).head? = (X.ends f).head?) :
    FirstPortsCompatible X Y := by
  intro e f a b ea fb same
  obtain ⟨s | s, se⟩ := mem_markerEdges.mp e.property <;>
    obtain ⟨t | t, tf⟩ := mem_markerEdges.mp f.property
  · have equalHost := tiesSeparate a b s t (ea.trans se) (fb.trans tf) same
    have labelF := fb.symm.trans (equalHost ▸ (ea.trans se))
    rw [properX.tieUnique e.val f.val s se labelF]
  · exact (tiesOffStars a b s t (ea.trans se) (fb.trans tf) same).elim
  · exact (tiesOffStars b a t s (fb.trans tf) (ea.trans se) same.symm).elim
  · by_cases eq : s = t
    · exact properX.starFirst e.val f.val s se (eq.symm ▸ tf)
    · exact starsAgree e.val f.val a b s t eq se tf (ea.trans se) (fb.trans tf) same

omit [Preorder Q] in
/-- Each distinct host center corresponds to a distinct source edge, provided
each host marker label occurs in the source. -/
theorem markerCenters_card_le_source_edges {A₀ : Finset A} {B₀ : Finset B}
    (properY : Proper B₀ A₀ Y)
    (presentBack : ∀ f ∈ markerEdges Y, ∃ e : Fin X.edges, X.label e = Y.label f) :
    (markerCenters Y).card ≤ X.edges := by
  classical
  have host (x : ↥(markerCenters Y)) :
      ∃ f ∈ markerEdges Y, (Y.ends f).head? = some x.val := mem_markerCenters.mp x.property
  let a (x : ↥(markerCenters Y)) := (host x).choose
  have aMarked (x : ↥(markerCenters Y)) : a x ∈ markerEdges Y := (host x).choose_spec.1
  have aFirst (x : ↥(markerCenters Y)) : (Y.ends (a x)).head? = some x.val := (host x).choose_spec.2
  let b (x : ↥(markerCenters Y)) := (presentBack (a x) (aMarked x)).choose
  have bLabel (x : ↥(markerCenters Y)) : X.label (b x) = Y.label (a x) :=
    (presentBack (a x) (aMarked x)).choose_spec
  have inj : Function.Injective b := by
    intro x y same
    obtain ⟨m, hm⟩ := mem_markerEdges.mp (aMarked x)
    have compare : Y.label (a y) = auxiliary m := (bLabel y).symm.trans (same ▸ (bLabel x).trans hm)
    exact Subtype.ext (Option.some.inj ((aFirst x).symm.trans
      ((properY.markerFirst_eq hm compare).trans (aFirst y))))
  simpa using Fintype.card_le_of_injective b inj

/-- Graph Minors XXIII (4.2) for the all-marked collapse relation, with
the Graph Minors XIII free-partition linkage as an input. -/
theorem collapse_of_unrestricted_proper_markers {A₀ : Finset A} {B₀ : Finset B} {theta n : ℕ}
    (T : Tangle Y theta) (properX : Proper B₀ A₀ X) (properY : Proper B₀ A₀ Y)
    (present : ∀ e ∈ markerEdges X, ∃ f : Fin Y.edges, Y.label f = X.label e)
    (presentBack : ∀ f ∈ markerEdges Y, ∃ e : Fin X.edges, X.label e = Y.label f)
    (compatible : FirstPortsCompatible X Y) (freeCenters : T.Free (markerCenters Y))
    (uncontained : ∀ e ∈ starEdges X, ∀ s ∈ T.family, s.order < n →
      ¬ correspondingEdges (Y := Y) e ⊆ s.leftEdges)
    (nonnull : ∀ e, X.ends e ≠ []) (large : 3 * (X.edges * X.vertices + X.vertices) ≤ 2 * n)
    (order : n < theta) (linkage : FreePartitionLinkage T n)
    (unrestricted : ∀ e ∉ markerEdges X, ∀ W : Finset (Fin Y.vertices), W.card ≤ n → T.Free W →
      ∃ f : Fin Y.edges, X.label e ≤ Y.label f ∧ (X.ends e).length = (Y.ends f).length ∧
        Disjoint (Y.ends f).toFinset W ∧ T.Free (W ∪ (Y.ends f).toFinset)) :
    Nonempty (MarkedHypergraph.Collapse X Y) := by
  have centerBound := markerCenters_card_le_source_edges properY presentBack
  have edgeBound : X.edges ≤ X.edges * X.vertices := by
    by_cases zero : X.edges = 0
    · simp [zero]
    obtain ⟨v, _⟩ := List.exists_mem_of_ne_nil _ (nonnull ⟨0, Nat.pos_of_ne_zero zero⟩)
    have positive : 1 ≤ X.vertices := Nat.zero_lt_of_lt v.isLt
    simpa using Nat.mul_le_mul_left X.edges positive
  have small : (markerCenters Y).card + (starEdges X).card ≤ n := by
    by_cases empty : starEdges X = ∅
    · simp only [empty, card_empty, Nat.add_zero]
      omega
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨label, hl⟩ := mem_starEdges.mp he
    have twoVertices : 2 ≤ X.vertices := by
      simpa only [List.toFinset_card_of_nodup (X.distinct e), properX.starArity e label hl,
        Fintype.card_fin] using card_le_univ (X.ends e).toFinset
    have starsBound : (starEdges X).card ≤ X.edges := by simpa using card_le_univ (starEdges X)
    have bound := Nat.mul_le_mul_left X.edges twoVertices
    omega
  obtain ⟨seed, seedFree⟩ := exists_marker_port_matching T properX properY present compatible
    freeCenters small order.le uncontained
  exact collapse_of_unrestricted_marked_tangle T (markerEdges X) seed seedFree nonnull large order
    linkage unrestricted

end MarkerLabel

end ImmersionAssembly.RobertsonSeymour
