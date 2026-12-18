import MarkedMinorFreePorts
import RSVertexMenger

namespace ImmersionAssembly.RobertsonSeymour

open Finset

/-- A simple-graph separation described by its vertex shores. -/
structure VertexSeparation {V : Type*} [Fintype V] [DecidableEq V] (K : SimpleGraph V) where
  left : Finset V
  right : Finset V
  covers : left ∪ right = univ
  separated : ∀ a ∈ left \ right, ∀ b ∈ right \ left, ¬ K.Adj a b

/-- The nonempty, connected, pairwise adjacent branches of a complete minor. -/
structure CliqueModel {V : Type*} (K : SimpleGraph V) (n : ℕ) where
  branch : Fin n → Set V
  nonempty : ∀ i, (branch i).Nonempty
  connected : ∀ i (x y : branch i), (K.induce (branch i)).Reachable x y
  disjoint : Pairwise (fun i j => Disjoint (branch i) (branch j))
  adjacent : ∀ i j, i ≠ j → ∃ x ∈ branch i, ∃ y ∈ branch j, K.Adj x y

/-- The finite simple-graph form of Graph Minors XIII (5.4). A partition of
a terminal set can be routed into disjoint connected regions when no small
separation places it away from a branch of a sufficiently large clique. -/
def CliquePartitionRouting (V : Type*) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (K : SimpleGraph V) (n m : ℕ) (minor : CliqueModel K n) (W : Finset V),
    3 * W.card ≤ 2 * n →
    (∀ s : VertexSeparation K, W ⊆ s.left → ∀ i,
      Disjoint (↑s.left : Set V) (minor.branch i) → W.card ≤ (s.left ∩ s.right).card) →
    ∀ parts : Fin m → Set V, (∀ i, (parts i).Nonempty) → Pairwise (fun i j => Disjoint (parts i) (parts j)) →
      (⋃ i, parts i) = (W : Set V) →
      ∃ regions : Fin m → Set V,
        (∀ i, (W : Set V) ∩ regions i = parts i) ∧
        Pairwise (fun i j => Disjoint (regions i) (regions j)) ∧
        ∀ i (x y : regions i), (K.induce (regions i)).Reachable x y

variable {Q : Type*} {rank : ℕ} {G : MarkedHypergraph Q rank} {theta : ℕ}

/-- The graph of pairs of distinct vertices sharing a marked hyperedge. -/
abbrev markedSkeleton (G : MarkedHypergraph Q rank) : SimpleGraph (Fin G.vertices) :=
  (Separation.entire G).leftSkeletonAvoiding ∅

private theorem skeleton_adj {u v : Fin G.vertices} (ne : u ≠ v)
    (adj : G.Adjacent u v) : (markedSkeleton G).Adj u v := by
  obtain ⟨e, hu, hv⟩ := adj
  exact ⟨⟨ne, e, mem_univ _, hu, hv⟩, Set.notMem_empty _, Set.notMem_empty _⟩

/-- Each separation of the skeleton has a hypergraph separation with the
same shores and boundary. A hyperedge meeting an exclusive shore lies
entirely in that shore together with its boundary. -/
noncomputable def VertexSeparation.toMarked (s : VertexSeparation (markedSkeleton G)) : Separation G where
  leftVertices := s.left
  rightVertices := s.right
  leftEdges := by classical exact univ.filter (fun e => ∀ v ∈ G.ends e, v ∈ s.left)
  covers := s.covers
  leftClosed := by
    classical
    intro e he
    exact (mem_filter.mp he).2
  rightClosed := by
    classical
    intro e he v hv
    have noLeft : ¬ ∀ u ∈ G.ends e, u ∈ s.left := fun all => he (mem_filter.mpr ⟨mem_univ _, all⟩)
    push Not at noLeft
    obtain ⟨u, hu, uOff⟩ := noLeft
    by_contra vOff
    have uOn : u ∈ s.right := (mem_union.mp (s.covers ▸ mem_univ u)).resolve_left uOff
    have vOn : v ∈ s.left := (mem_union.mp (s.covers ▸ mem_univ v)).resolve_right vOff
    exact (s.separated v (mem_sdiff.mpr ⟨vOn, vOff⟩) u (mem_sdiff.mpr ⟨uOn, uOff⟩))
      (skeleton_adj (fun eq => vOff (eq ▸ uOn)) ⟨e, hv, hu⟩)

/-- A controlled clique model has no branch contained in a tangle small
side of order below the clique order. -/
def Tangle.ControlsClique (T : Tangle G theta) {n : ℕ} (model : CliqueModel (markedSkeleton G) n) : Prop :=
  ∀ s ∈ T.family, s.order < n → ∀ i, ¬ model.branch i ⊆ (↑s.leftVertices : Set _)

private theorem separation_order_ge_of_avoids_branch (T : Tangle G theta) {n : ℕ} (hn : n ≤ theta)
    (model : CliqueModel (markedSkeleton G) n) (controls : T.ControlsClique model)
    {W : Finset (Fin G.vertices)} (free : T.Free W) (size : W.card ≤ n)
    (s : VertexSeparation (markedSkeleton G)) (left : W ⊆ s.left) (i : Fin n)
    (away : Disjoint (↑s.left : Set _) (model.branch i)) : W.card ≤ (s.left ∩ s.right).card := by
  by_contra! small
  let sep := s.toMarked
  have lt : sep.order < n := small.trans_le size
  rcases T.orients sep (lt.trans_le hn) with forward | backward
  · exact (not_le_of_gt small) (free sep forward left)
  · have flipped : sep.flip.order < n := by simpa only [Separation.order_flip] using lt
    apply controls sep.flip backward flipped i
    intro v hv
    exact (sep.coversVertex v).resolve_left (fun hl => Set.disjoint_left.mp away hl hv)

/-- A set free in a tangle controlling a clique minor links by disjoint
paths to the union of any collection of at least as many model branches. -/
theorem Tangle.freePathsToCliqueBranches (T : Tangle G theta) {n : ℕ} (hn : n ≤ theta)
    (model : CliqueModel (markedSkeleton G) n) (controls : T.ControlsClique model)
    {W : Finset (Fin G.vertices)} (free : T.Free W) (chosen : Finset (Fin n)) (many : W.card ≤ chosen.card) :
    VertexMenger.HasDisjointPaths (markedSkeleton G) (↑W : Set _) (⋃ i ∈ chosen, model.branch i) W.card := by
  classical
  apply VertexMenger.exists_disjointPaths (markedSkeleton G) _ _ inferInstance
  intro S blocks
  by_contra! small
  have untouched : ∃ i ∈ chosen, Disjoint S (model.branch i) := by
    by_contra! all
    have meet (i : chosen) : ∃ a : S, a.val ∈ model.branch i.val := by
      obtain ⟨a, ha, hit⟩ := Set.not_disjoint_iff.mp (all i.val i.property)
      exact ⟨⟨a, ha⟩, hit⟩
    choose point hp using meet
    have inj : Function.Injective point := by
      intro a b same
      by_contra neq
      exact Set.disjoint_left.mp (model.disjoint (fun h => neq (Subtype.ext h)))
        (hp a) (same.symm ▸ hp b)
    have size := Nat.card_le_card_of_injective point inj
    have enough : chosen.card ≤ S.ncard := by
      simpa only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := ↥chosen), Fintype.card_coe] using size
    omega
  obtain ⟨i, hi, away⟩ := untouched
  let A := (Separation.entire G).leftSkeletonAvoiding S
  let reach : Finset (Fin G.vertices) := univ.filter (fun v => ∃ a ∈ W, a ∉ S ∧ A.Reachable a v)
  have hit {v : Fin G.vertices} : v ∈ reach ↔ ∃ a ∈ W, a ∉ S ∧ A.Reachable a v := by simp [reach]
  have off {v : Fin G.vertices} (h : v ∈ reach) : v ∉ S := by
    obtain ⟨a, _, ha, ⟨p⟩⟩ := hit.mp h
    exact (Separation.Walk_support_leftSkeletonAvoiding p (mem_univ _) ha v p.end_mem_support).2
  have avoids {v : Fin G.vertices} (vReach : v ∈ reach) (inBranch : v ∈ model.branch i) : False := by
    obtain ⟨a, hw, ha, ⟨p⟩⟩ := hit.mp vReach
    have le : A ≤ markedSkeleton G := (Separation.entire G).leftSkeletonAvoiding_le (Set.empty_subset S)
    have target : v ∈ ⋃ i ∈ chosen, model.branch i :=
      Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, inBranch⟩⟩
    let path : VertexMenger.PathFromTo (markedSkeleton G) (↑W : Set _) (⋃ i ∈ chosen, model.branch i) :=
      ⟨a, v, p.bypass.mapLe le, p.bypass_isPath.mapLe le, hw, target⟩
    obtain ⟨w, used, inS⟩ := blocks path
    have hp : w ∈ p.bypass.support := by
      simpa only [path, SimpleGraph.Walk.support_mapLe_eq_support] using used
    exact (Separation.Walk_support_leftSkeletonAvoiding p.bypass (mem_univ _) ha w hp).2 inS
  let sep : VertexSeparation (markedSkeleton G) :=
    { left := reach ∪ S.toFinset
      right := reachᶜ
      covers := by ext v; simp; tauto
      separated := by
        intro a ah b bh adj
        have ar : a ∈ reach := by simpa using (mem_sdiff.mp ah).2
        have bn : b ∉ reach ∧ b ∉ S := by
          simpa using (mem_sdiff.mp bh).2
        obtain ⟨w, hw, wo, p⟩ := hit.mp ar
        have step : A.Adj a b := ⟨adj.1, off ar, bn.2⟩
        exact bn.1 (hit.mpr ⟨w, hw, wo, p.trans step.reachable⟩) }
  have left : W ⊆ sep.left := by
    intro w hw
    by_cases h : w ∈ S
    · exact mem_union_right _ (Set.mem_toFinset.mpr h)
    · exact mem_union_left _ (hit.mpr ⟨w, hw, h, ⟨SimpleGraph.Walk.nil⟩⟩)
  have sepAway : Disjoint (↑sep.left : Set _) (model.branch i) := by
    apply Set.disjoint_left.mpr
    intro v hva hvb
    rcases mem_union.mp hva with path | inS
    · exact avoids path hvb
    · exact Set.disjoint_left.mp away (Set.mem_toFinset.mp inS) hvb
  have degree := separation_order_ge_of_avoids_branch T hn model controls free
    (many.trans ((card_le_univ chosen).trans_eq (Fintype.card_fin n))) sep left i sepAway
  have boundary : sep.left ∩ sep.right ⊆ S.toFinset := by
    intro v hv
    obtain ⟨ha, hb⟩ := mem_inter.mp hv
    exact (mem_union.mp ha).resolve_left (mem_compl.mp hb)
  have cut := (card_le_card boundary).trans_eq (Set.ncard_eq_toFinset_card' S).symm
  exact (not_le_of_gt small) (degree.trans cut)

/-- The no-small-separation premise of free-partition routing follows from
freedom of the prescribed vertices and control of the clique minor. -/
theorem freePartitionLinkage_of_cliqueRouting (routing : CliquePartitionRouting (Fin G.vertices))
    (T : Tangle G theta) {n : ℕ} (hn : n ≤ theta)
    (model : CliqueModel (markedSkeleton G) n) (controls : T.ControlsClique model) :
    FreePartitionLinkage T n := by
  intro m W parts free bound occupied separate cover
  have noSmall (s : VertexSeparation (markedSkeleton G)) (left : W ⊆ s.left) (i : Fin n)
      (away : Disjoint (↑s.left : Set _) (model.branch i)) : W.card ≤ (s.left ∩ s.right).card := by
    exact separation_order_ge_of_avoids_branch T hn model controls free (by omega) s left i away
  obtain ⟨regions, same, disjoint, connected⟩ := routing (markedSkeleton G) n m model W
    bound noSmall parts occupied separate cover
  refine ⟨regions, same, disjoint, ?_⟩
  intro i x y
  obtain ⟨path⟩ := connected i x y
  induction path with
  | nil => exact .refl
  | @cons a b _ step _ ih =>
    have edge : G.Adjacent a.val b.val := by
      obtain ⟨⟨_, e, _, hu, hv⟩, _, _⟩ := step
      exact ⟨e, hu, hv⟩
    exact ih.head edge

end ImmersionAssembly.RobertsonSeymour
