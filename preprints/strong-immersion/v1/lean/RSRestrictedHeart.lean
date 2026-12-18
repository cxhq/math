import RSBoundaryGrouping
import RSLocationLinkage
import RSTangleRank
import MarkedMinorShadowSteps

namespace ImmersionAssembly.RobertsonSeymour.Tangle

open Finset

variable {Q : Type*} {rank : ℕ} {G : MarkedHypergraph Q rank} {theta : ℕ} {T : Tangle G theta}

namespace Location

variable {J : Finset (Fin G.edges)} {X : Finset (Fin G.vertices)} {h : ℕ} (L : T.Location J X h)

/-- The vertices of the core belong to the right side of every piece. -/
def coreVertices : Set (Fin G.vertices) := {v | ∀ s ∈ L.members, v ∈ s.rightVertices}

/-- The inherited heart edges belong to the right side of every piece. -/
def coreEdges : Set (Fin G.edges) := {e | ∀ s ∈ L.members, e ∉ s.leftEdges}

theorem boundary_mem_core {s : Separation G} (hs : s ∈ L.members)
    {v : Fin G.vertices} (hv : v ∈ s.boundary) : v ∈ L.coreVertices := by
  intro t ht
  by_cases eq : s = t
  · subst t
    exact (mem_inter.mp hv).2
  · exact (L.disjointSides s hs t ht eq).1 (mem_inter.mp hv).1

theorem interface_mem_core {v : Fin G.vertices} (hv : v ∈ X) : v ∈ L.coreVertices := by
  intro s hs
  exact (mem_inter.mp ((L.small s hs).2.1 hv)).2

theorem coreEdge_end_mem {e : Fin G.edges} (he : e ∈ L.coreEdges) {v : Fin G.vertices}
    (hv : v ∈ G.ends e) : v ∈ L.coreVertices :=
  fun s hs => s.rightClosed e (he s hs) v hv

theorem required_not_mem_core {e : Fin G.edges} (he : e ∈ J) : e ∉ L.coreEdges := by
  obtain ⟨s, hs, left⟩ := L.covers e he
  exact fun h => h s hs left

/-- Every part of the location contributes one fresh edge to the heart. -/
abbrev HeartEdge := L.coreEdges ⊕ L.members

/-- The ordered ends of the old edges are retained, and the new edges use
the boundary order starting with the common interface. -/
def heartMarch : L.HeartEdge → List L.coreVertices
  | .inl e => (G.ends e.val).pmap (fun v hv => ⟨v, L.coreEdge_end_mem e.property hv⟩) (fun _ hv => hv)
  | .inr s => (boundaryOrder s.val X).pmap
      (fun v hv => ⟨v, L.boundary_mem_core s.property hv⟩)
      (fun v hv => by
        rw [← boundaryOrder_toFinset s.val (L.small s.val s.property).2.1]
        exact List.mem_toFinset.mpr hv)

/-- The new edges are precisely the edges awaiting a label completion. -/
def heartLabel : L.HeartEdge → Option Q
  | .inl e => some (G.label e.val)
  | .inr _ => none

@[simp] theorem heartMarch_old (e : L.coreEdges) :
    (L.heartMarch (.inl e)).map Subtype.val = G.ends e.val := by
  simp [heartMarch]

@[simp] theorem heartMarch_new (s : L.members) :
    (L.heartMarch (.inr s)).map Subtype.val = boundaryOrder s.val X := by
  simp [heartMarch]

theorem heartMarch_nodup (f : L.HeartEdge) : (L.heartMarch f).Nodup := by
  apply List.Nodup.of_map (f := Subtype.val)
  cases f with
  | inl e => rw [L.heartMarch_old]; exact G.distinct e.val
  | inr s => rw [L.heartMarch_new]; exact boundaryOrder_nodup s.val X

theorem heartMarch_new_card_lt (s : L.members) : (L.heartMarch (.inr s)).length < X.card + h := by
  have p := L.small s.val s.property
  have hcard := card_sdiff_add_card_eq_card p.2.1
  have newSize := congrArg List.length (L.heartMarch_new s)
  simp only [List.length_map, boundaryOrder, List.length_append, Finset.length_sort] at newSize
  omega

theorem heartMarch_new_prefix (s : L.members) :
    ((L.heartMarch (.inr s)).map Subtype.val).take X.card = X.sort := by
  rw [L.heartMarch_new]
  exact boundaryOrder_prefix s.val X

noncomputable def vertexNames : L.coreVertices ≃ Fin (Nat.card L.coreVertices) := by
  letI : Fintype L.coreVertices := Fintype.ofFinite _
  exact Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm

noncomputable def edgeNames : L.HeartEdge ≃ Fin (Nat.card L.HeartEdge) := by
  letI : Fintype L.HeartEdge := Fintype.ofFinite _
  exact Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm

/-- Number the vertices and edges of a strictly completed heart. The new
edges receive fresh labels and the inherited labels stay in their old order. -/
noncomputable def completeHeart {P : Type*} (fresh : L.members → P) :
    MarkedHypergraph (CompletionLabel Q P) (max rank (X.card + h)) where
  vertices := Nat.card L.coreVertices
  edges := Nat.card L.HeartEdge
  label j := match L.edgeNames.symm j with
    | .inl e => .original (G.label e.val)
    | .inr s => .fresh (fresh s)
  ends j := (L.heartMarch (L.edgeNames.symm j)).map L.vertexNames
  distinct j := (L.heartMarch_nodup _).map L.vertexNames.injective
  bounded j := by
    rw [List.length_map]
    cases he : L.edgeNames.symm j with
    | inl e =>
      have size := congrArg List.length (L.heartMarch_old e)
      simp only [List.length_map] at size
      rw [size]
      exact (G.bounded e.val).trans (le_max_left _ _)
    | inr s => exact (L.heartMarch_new_card_lt s).le.trans (le_max_right _ _)

/-- The auxiliary edges of a completed heart are exactly the replacement
parts, with their full common prefix before the remaining boundary ends. -/
theorem completeHeart_patch {P : Type*} (fresh : L.members → P) (s : L.members) :
    (L.completeHeart fresh).label (L.edgeNames (.inr s)) = .fresh (fresh s) ∧
    (((L.completeHeart fresh).ends (L.edgeNames (.inr s))).map L.vertexNames.symm).map Subtype.val =
      X.sort ++ (s.val.boundary \ X).sort := by
  constructor
  · simp [completeHeart]
  · change (((L.heartMarch (L.edgeNames.symm (L.edgeNames (.inr s)))).map L.vertexNames).map
      L.vertexNames.symm).map Subtype.val = _
    have undo : Subtype.val ∘ ((L.vertexNames.symm : _ → _) ∘ L.vertexNames) = Subtype.val :=
      funext (fun x => congrArg Subtype.val (L.vertexNames.symm_apply_apply x))
    simp only [Equiv.symm_apply_apply, List.map_map, undo, L.heartMarch_new]
    rfl

theorem completeHeart_inherited {P : Type*} (fresh : L.members → P) (e : L.coreEdges) :
    (L.completeHeart fresh).label (L.edgeNames (.inl e)) = .original (G.label e.val) ∧
    (((L.completeHeart fresh).ends (L.edgeNames (.inl e))).map L.vertexNames.symm).map Subtype.val =
      G.ends e.val := by
  constructor
  · simp [completeHeart]
  · change (((L.heartMarch (L.edgeNames.symm (L.edgeNames (.inl e)))).map L.vertexNames).map
      L.vertexNames.symm).map Subtype.val = _
    have undo : Subtype.val ∘ ((L.vertexNames.symm : _ → _) ∘ L.vertexNames) = Subtype.val :=
      funext (fun x => congrArg Subtype.val (L.vertexNames.symm_apply_apply x))
    simp only [Equiv.symm_apply_apply, List.map_map, undo, L.heartMarch_old]

/-- An old edge lost from the heart but with all its ends retained is in a
left part and has all its ends on that part's boundary. -/
theorem missing_boundary_edge {e : Fin G.edges} (missing : e ∉ L.coreEdges)
    (stays : ∀ v ∈ G.ends e, v ∈ L.coreVertices) :
    ∃ s ∈ L.members, e ∈ s.leftEdges ∧ ∀ v ∈ G.ends e, v ∈ s.boundary := by
  classical
  change ¬ ∀ s ∈ L.members, e ∉ s.leftEdges at missing
  push Not at missing
  obtain ⟨s, hs, he⟩ := missing
  exact ⟨s, hs, he, fun v hv => mem_inter.mpr ⟨s.leftClosed e he v hv, stays v hv s hs⟩⟩

/-- All unselected old edges lost on the retained boundary are accounted
for by one exceptional part of the heart. -/
theorem one_exceptional_boundary (f : Fin G.edges)
    (special : ∀ s ∈ L.members, (∃ e ∈ s.leftEdges \ J, ∀ v ∈ G.ends e, v ∈ s.boundary) → f ∈ s.leftEdges) :
    ∃ s : Separation G, ∀ e ∉ J, e ∉ L.coreEdges →
      (∀ v ∈ G.ends e, v ∈ L.coreVertices) → s ∈ L.members ∧ e ∈ s.leftEdges ∧
        ∀ v ∈ G.ends e, v ∈ s.boundary := by
  classical
  by_cases has : ∃ s ∈ L.members, f ∈ s.leftEdges
  · obtain ⟨s, hs, left⟩ := has
    refine ⟨s, fun e eJ missing stays => ?_⟩
    obtain ⟨t, ht, he, border⟩ := L.missing_boundary_edge missing stays
    have atT := special t ht ⟨e, mem_sdiff.mpr ⟨he, eJ⟩, border⟩
    have same : t = s := by
      by_contra ne
      exact (Separation.mem_rightEdges.mp ((L.disjointSides t ht s hs ne).2.2 atT)) left
    exact same ▸ ⟨ht, he, border⟩
  · refine ⟨Separation.entire G, fun e eJ missing stays => ?_⟩
    obtain ⟨s, hs, he, border⟩ := L.missing_boundary_edge missing stays
    exact (has ⟨s, hs, special s hs ⟨e, mem_sdiff.mpr ⟨he, eJ⟩, border⟩⟩).elim

/-- Each new edge admits every grouping which keeps the common interface
vertices isolated. -/
theorem realize_patch_grouping (paths : L.HasBoundaryPaths) (s : L.members)
    (group : SimpleGraph ↑s.val.boundary)
    (isolated : ∀ a : s.val.boundary, a.val ∈ X → ∀ b, ¬ group.Adj a b) :
    ∃ K : SimpleGraph (Fin G.vertices), K ≤ s.val.leftSkeletonAvoiding ∅ ∧
      (∀ u ∈ X, ∀ v, ¬ K.Adj u v) ∧
      ∀ a b : s.val.boundary, K.Reachable a.val b.val ↔ group.Reachable a b := by
  obtain ⟨e, he, ⟨P⟩⟩ := paths s.val s.property
  exact P.realize_grouping (mem_inter.mp he).2 group isolated

end Location

variable [Preorder Q]

/-- For an internally restricted family of marked hyperedges, the linked
location produces the inherited and replacement edges of the heart. The
replacement patches have a common ordered interface and realize all
partitions isolating that interface. -/
theorem internalRestriction_heart (xi : Q) {w h : ℕ} (positive : 0 < h)
    (large : (w + h) ^ (h + 1) + h ≤ theta) (f : Fin G.edges)
    (restricted : ∃ W : Finset (Fin G.vertices), W.card ≤ w ∧ T.FreeSet W ∧
      ∀ e : Fin G.edges, (G.ends e).length = h → xi ≤ G.label e →
        ¬ Disjoint (G.ends e).toFinset W ∨ ¬ T.FreeSet (W ∪ (G.ends e).toFinset)) :
    ∃ J : Finset (Fin G.edges), (∀ e, e ∈ J ↔ (G.ends e).length = h ∧ xi ≤ G.label e) ∧
      ∃ X : Finset (Fin G.vertices), X.card ≤ (w + h) ^ (h + 1) ∧
      ∃ L : T.Location J X h,
        L.HasBoundaryPaths ∧ (∀ s ∈ L.members, EdgeTieBreaker.Linked T f s) ∧
        Location.Isolates T L f ((w + h) ^ (h + 1) + h) ∧
        (∀ e ∈ J, e ∉ L.coreEdges) ∧
        (∀ s : L.members, ∀ group : SimpleGraph ↑s.val.boundary,
          (∀ a : s.val.boundary, a.val ∈ X → ∀ b, ¬ group.Adj a b) →
          ∃ K : SimpleGraph (Fin G.vertices), K ≤ s.val.leftSkeletonAvoiding ∅ ∧
            (∀ u ∈ X, ∀ v, ¬ K.Adj u v) ∧
            ∀ a b : s.val.boundary, K.Reachable a.val b.val ↔ group.Reachable a b) ∧
        ∃ s : Separation G, ∀ e ∉ J, e ∉ L.coreEdges →
          (∀ v ∈ G.ends e, v ∈ L.coreVertices) → s ∈ L.members ∧ e ∈ s.leftEdges ∧
            ∀ v ∈ G.ends e, v ∈ s.boundary := by
  classical
  obtain ⟨W, small, free, restrict⟩ := restricted
  let J := univ.filter (fun e : Fin G.edges => (G.ends e).length = h ∧ xi ≤ G.label e)
  have arity (e : Fin G.edges) (he : e ∈ J) := (mem_filter.mp he).2.1
  have usable (e : Fin G.edges) (he : e ∈ J) :
      ¬ Disjoint (G.ends e).toFinset W ∨ ¬ T.Free (W ∪ (G.ends e).toFinset) := by
    refine (restrict e (arity e he) (mem_filter.mp he).2.2).imp id ?_
    intro notFree cover
    apply notFree
    apply (T.free_iff _).mpr
    refine ⟨?_, cover⟩
    have extra := card_union_le W (G.ends e).toFinset
    have arityCount : (G.ends e).toFinset.card = h := (List.toFinset_card_of_nodup (G.distinct e)).trans (arity e he)
    have base : w + h ≤ (w + h) ^ (h + 1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < w + h by omega) (show 1 ≤ h + 1 by omega)
    omega
  obtain ⟨X, bound, L, paths, linked, special⟩ := T.linkedLocationOfRestrictedEdges
    ((T.free_iff W).mp free).2 small positive large J f arity usable
  have isolates := Location.isolates_of_linked T L f (show 0 < (w + h) ^ (h + 1) + h by omega)
    (Nat.add_le_add_right bound h) linked
  exact ⟨J, fun e => by simp [J], X, bound, L, paths, linked, isolates,
    fun _ => L.required_not_mem_core, L.realize_patch_grouping paths, L.one_exceptional_boundary f special⟩

omit [Preorder Q] in
/-- A set of marked edges lying on one small side can be replaced by a
single unlabelled patch of smaller arity. This is the location construction
used for the tie and star marker cases in Graph Minors XXIII, Section 5. -/
theorem singlePatchHeart (J : Finset (Fin G.edges)) {h : ℕ} (f : Fin G.edges) {s : Separation G}
    (small : s ∈ T.family) (order : s.order < h) (covers : J ⊆ s.leftEdges) :
    ∃ L : T.Location J ∅ h, ∃ t : L.members,
      L.members = {t.val} ∧ Location.Isolates T L f h ∧
      (∀ e ∈ J, e ∉ L.coreEdges) ∧ (L.heartMarch (.inr t)).length < h := by
  classical
  let choices := ({t : Separation G | t ∈ T.family ∧ s ≤ t} : Set _).toFinite.toFinset
  have choiceMem (t : Separation G) : t ∈ choices ↔ t ∈ T.family ∧ s ≤ t :=
    Set.Finite.mem_toFinset _
  obtain ⟨t, ht, minimum⟩ := choices.exists_min_image (EdgeTieBreaker.score f)
    ⟨s, (choiceMem s).mpr ⟨small, le_rfl⟩⟩
  obtain ⟨ht, le⟩ := (choiceMem t).mp ht
  have linked : EdgeTieBreaker.Linked T f t := fun u hu ge =>
    minimum u ((choiceMem u).mpr ⟨hu, le.trans ge⟩)
  have lower := EdgeTieBreaker.order_le_of_score_le (minimum s ((choiceMem s).mpr ⟨small, le_rfl⟩))
  let L : T.Location J ∅ h :=
    { members := {t}
      small := by
        rintro u (rfl : u = t)
        exact ⟨ht, empty_subset _, by simpa [Separation.order, Separation.boundary] using lower.trans_lt order⟩
      disjointSides := by
        intro u hu v hv ne
        exact (ne ((Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm)).elim
      covers := fun e he => ⟨t, rfl, le.2.2 (covers he)⟩ }
  let patch : L.members := ⟨t, rfl⟩
  refine ⟨L, patch, rfl, Location.isolates_of_linked T L f (by omega) (by simp) ?_,
    (fun _ => L.required_not_mem_core), by simpa using L.heartMarch_new_card_lt patch⟩
  rintro u (rfl : u = t)
  exact linked

end ImmersionAssembly.RobertsonSeymour.Tangle
