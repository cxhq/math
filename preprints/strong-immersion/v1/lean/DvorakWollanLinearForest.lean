import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.SetTheory.Cardinal.Finite

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] {G T : SimpleGraph V}

/-- The degree-one vertices of a finite graph. -/
noncomputable def leafVertices (G : SimpleGraph V) : Finset V := by
  classical
  exact univ.filter (fun v => Nat.card (G.neighborSet v) = 1)

@[simp] theorem mem_leafVertices {v : V} : v ∈ G.leafVertices ↔ Nat.card (G.neighborSet v) = 1 := by
  classical
  simp [leafVertices]

private theorem choose_max_leaf_tree (connected : G.Connected) :
    ∃ T ≤ G, T.IsTree ∧ ∀ U ≤ G, U.IsTree → U.leafVertices.card ≤ T.leafVertices.card := by
  classical
  let trees := (univ : Finset (SimpleGraph V)).filter (fun T => T ≤ G ∧ T.IsTree)
  obtain ⟨T, le, tree⟩ := connected.exists_isTree_le
  obtain ⟨S, hS, best⟩ := exists_max_image trees (fun U => U.leafVertices.card)
    ⟨T, mem_filter.mpr ⟨mem_univ _, le, tree⟩⟩
  exact ⟨S, (mem_filter.mp hS).2.1, (mem_filter.mp hS).2.2, fun U hU hTree =>
    best U (mem_filter.mpr ⟨mem_univ _, hU, hTree⟩)⟩

private theorem swap_tree (tree : T.IsTree) {u x v : V} (ux : T.Adj u x) (uv : u ≠ v)
    (xv : x ≠ v) (newEdge : ¬ T.Adj u v) (path : T.Walk x v)
    (avoids : s(u, x) ∉ path.edges) : ((T ⊔ edge u v).deleteEdges {s(u, x)}).IsTree := by
  classical
  let H := T ⊔ edge u v
  let U := H.deleteEdges {s(u, x)}
  have pair_ne : s(u, v) ≠ s(u, x) := by
    intro same
    rcases Sym2.eq_iff.mp same with ⟨_, eq⟩ | ⟨eq, _⟩
    · exact xv eq.symm
    · exact ux.ne eq
  have adj : U.Adj u v := deleteEdges_adj.mpr ⟨Or.inr ((adj_edge u v).mpr ⟨rfl, uv⟩), pair_ne⟩
  have walk : (T.deleteEdges {s(u, x)}).Reachable x v :=
    reachable_deleteEdges_iff_exists_walk.mpr ⟨path, avoids⟩
  have inU : T.deleteEdges {s(u, x)} ≤ U := by
    intro a b hab
    obtain ⟨h, notDeleted⟩ := deleteEdges_adj.mp hab
    exact deleteEdges_adj.mpr ⟨Or.inl h, notDeleted⟩
  have connected : H.Connected := tree.connected.mono le_sup_left
  have connected' := connected.preconnected.connected_deleteEdges_of_not_isBridge
    (e := s(u, x)) (isBridge_iff.not.mpr (not_not_intro (adj.reachable.trans (walk.mono inU).symm)))
  have edges : U.edgeFinset = (insert s(u, v) T.edgeFinset).erase s(u, x) := by
    ext e
    simp [U, H, edgeSet_deleteEdges, edgeSet_sup, edgeSet_edge_of_ne uv, or_comm]
    tauto
  have old := tree.card_edgeFinset
  have added : s(u, v) ∉ T.edgeFinset := by simpa using newEdge
  have removed : s(u, x) ∈ insert s(u, v) T.edgeFinset :=
    mem_insert_of_mem (by simpa using ux)
  refine isTree_iff_connected_and_card.mpr ⟨connected', ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, edges,
    card_erase_of_mem removed, card_insert_of_notMem added]
  omega

private theorem more_leaves_after_swap {u x v : V} (ux : T.Adj u x) (xv : x ≠ v)
    (du : Nat.card (T.neighborSet u) = 2) (dx : Nat.card (T.neighborSet x) = 2)
    (dv : Nat.card (T.neighborSet v) = 2) :
    T.leafVertices.card < ((T ⊔ edge u v).deleteEdges {s(u, x)}).leafVertices.card := by
  classical
  let U := (T ⊔ edge u v).deleteEdges {s(u, x)}
  have atX : U.neighborFinset x = (T.neighborFinset x).erase u := by
    ext y
    simp only [U, mem_neighborFinset, deleteEdges_adj, sup_adj, adj_edge, Sym2.eq_iff,
      Set.mem_singleton_iff, not_or, mem_erase]
    grind [ux.ne]
  have xLeaf : x ∈ U.leafVertices := by
    rw [mem_leafVertices, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
      ← card_neighborFinset_eq_degree, atX, card_erase_of_mem ((mem_neighborFinset T x u).mpr ux.symm)]
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at dx
    rw [card_neighborFinset_eq_degree, dx]
  have keeps (z : V) (leaf : z ∈ T.leafVertices) : z ∈ U.leafVertices := by
    rw [mem_leafVertices] at leaf ⊢
    have hu : z ≠ u := fun h => by rw [h, du] at leaf; contradiction
    have hx : z ≠ x := fun h => by rw [h, dx] at leaf; contradiction
    have hv : z ≠ v := fun h => by rw [h, dv] at leaf; contradiction
    have neighbor : U.neighborSet z = T.neighborSet z := by
      ext y
      simp only [U, mem_neighborSet, deleteEdges_adj, sup_adj, adj_edge, Sym2.eq_iff,
        Set.mem_singleton_iff, not_or]
      grind
    simpa only [neighbor] using leaf
  have subset : insert x T.leafVertices ⊆ U.leafVertices :=
    insert_subset_iff.mpr ⟨xLeaf, keeps⟩
  have absent : x ∉ T.leafVertices := fun h => by
    have eq := mem_leafVertices.mp h
    rw [dx] at eq
    contradiction
  have count := card_le_card subset
  rwa [card_insert_of_notMem absent, Nat.succ_le_iff] at count

private theorem exceptional_vertices_bound [Nontrivial V] (tree : T.IsTree) :
    (univ.filter (fun v => Nat.card (T.neighborSet v) ≠ 2)).card ≤ 2 * T.leafVertices.card := by
  classical
  let B := univ.filter (fun v => Nat.card (T.neighborSet v) ≠ 2)
  let L := T.leafVertices
  have cardDegree (v : V) : Nat.card (T.neighborSet v) = T.degree v := by
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  have pointwise (v : V) : 2 + (if v ∈ B then 1 else 0) ≤ T.degree v + (if v ∈ L then 2 else 0) := by
    have positive := tree.connected.preconnected.degree_pos_of_nontrivial v
    have memB : v ∈ B ↔ T.degree v ≠ 2 := by
      change v ∈ univ.filter (fun v => Nat.card (T.neighborSet v) ≠ 2) ↔ _
      rw [mem_filter, cardDegree, and_iff_right (mem_univ _)]
    have memL : v ∈ L ↔ T.degree v = 1 := by
      change v ∈ T.leafVertices ↔ _
      rw [mem_leafVertices, cardDegree]
    simp only [memB, memL]
    rcases lt_trichotomy (T.degree v) 2 with small | same | large
    · have eq : T.degree v = 1 := by omega
      simp [eq]
    · simp [same]
    · have ne2 : T.degree v ≠ 2 := ne_of_gt large
      have ne1 : T.degree v ≠ 1 := by omega
      simp [ne2, ne1]
      omega
  have total : (∑ v : V, (2 + if v ∈ B then 1 else 0)) ≤
      ∑ v : V, (T.degree v + if v ∈ L then 2 else 0) :=
    sum_le_sum (s := univ) (fun v _ => pointwise v)
  have weight (s : Finset V) (d : ℕ) : (∑ v : V, if v ∈ s then d else 0) = s.card * d := by
    rw [← sum_filter, filter_univ_mem, sum_const, Nat.nsmul_eq_mul]
  have two : (∑ _v : V, (2 : ℕ)) = 2 * Fintype.card V := by
    rw [sum_const, card_univ, Nat.nsmul_eq_mul, mul_comm]
  rw [sum_add_distrib, sum_add_distrib, two, weight, weight, sum_degrees_eq_twice_card_edges] at total
  have edges := tree.card_edgeFinset
  change B.card ≤ 2 * L.card
  omega

/-- A connected graph with bounded degree and bounded maximum spanning-tree
leaf count becomes a linear forest after deleting a bounded set. The bound
allows all tree vertices of degree different from two and their neighbors. -/
theorem forest_of_bounded_spanning_tree_leaves (G : SimpleGraph V) (conn : G.Connected) {t : ℕ}
    (maxDegree : ∀ v, Nat.card (G.neighborSet v) < t)
    (leaves : ∀ T ≤ G, T.IsTree → T.leafVertices.card < t) :
    ∃ X : Finset V, X.card ≤ (2 * t) * (t + 1) ∧ (G.induce (↑X : Set V)ᶜ).IsAcyclic ∧
      ∀ v, Nat.card ((G.induce (↑X : Set V)ᶜ).neighborSet v) ≤ 2 := by
  classical
  rcases subsingleton_or_nontrivial V with one | many
  · refine ⟨∅, by simp, ?_, ?_⟩
    · have bot : G = ⊥ := by ext a b; exact iff_of_false (fun h => h.ne (Subsingleton.elim _ _)) (by simp)
      simp [bot]
    · intro v
      letI : IsEmpty ((G.induce ((↑(∅ : Finset V) : Set V)ᶜ)).neighborSet v) :=
        ⟨fun y => y.property.ne (Subsingleton.elim _ _)⟩
      simp
  obtain ⟨T, le, tree, best⟩ := choose_max_leaf_tree conn
  let B := univ.filter (fun v => Nat.card (T.neighborSet v) ≠ 2)
  let X := B.biUnion (fun x => insert x (T.neighborFinset x))
  have smallB : B.card ≤ 2 * t := (exceptional_vertices_bound tree).trans
    (Nat.mul_le_mul_left 2 (leaves T le tree).le)
  have inX {x v : V} (h : x ∈ B) (touches : x = v ∨ T.Adj x v) : v ∈ X := by
    exact mem_biUnion.mpr ⟨x, h, mem_insert.mpr (touches.elim (fun h => Or.inl h.symm)
      (fun h => Or.inr ((mem_neighborFinset T x v).mpr h)))⟩
  have two {v : V} (good : v ∉ X) : Nat.card (T.neighborSet v) = 2 := by
    by_contra hb
    exact good (inX (mem_filter.mpr ⟨mem_univ v, hb⟩) (Or.inl rfl))
  have neighborTwo {u x : V} (good : u ∉ X) (ux : T.Adj u x) : Nat.card (T.neighborSet x) = 2 := by
    by_contra hb
    exact good (inX (mem_filter.mpr ⟨mem_univ x, hb⟩) (Or.inr ux.symm))
  have induced : G.induce (↑X : Set V)ᶜ ≤ T.induce (↑X : Set V)ᶜ := by
    rintro ⟨u, goodU⟩ ⟨v, goodV⟩ huvg
    change G.Adj u v at huvg
    by_contra notAdj
    change ¬ T.Adj u v at notAdj
    obtain ⟨walk, path⟩ := tree.connected.exists_isPath u v
    cases walk with
    | nil => exact huvg.ne rfl
    | @cons _ x _ ux tail =>
      have xv : x ≠ v := fun eq => notAdj (eq ▸ ux)
      have noEdge : s(u, x) ∉ tail.edges := (List.nodup_cons.mp path.isTrail.edges_nodup).1
      have newTree := swap_tree tree ux huvg.ne xv notAdj tail noEdge
      have leG : (T ⊔ edge u v).deleteEdges {s(u, x)} ≤ G :=
        (deleteEdges_le _).trans (sup_le le ((edge_le_iff G).mpr (Or.inr huvg)))
      exact (more_leaves_after_swap ux xv (two goodU) (neighborTwo goodU ux) (two goodV)).not_ge
        (best _ leG newTree)
  refine ⟨X, ?_, IsAcyclic.anti induced (tree.isAcyclic.induce _), ?_⟩
  · have card (v : V) : (insert v (T.neighborFinset v)).card ≤ t + 1 := by
      have d := Nat.card_le_card_of_injective
        (fun x : T.neighborSet v => (⟨x.val, le x.property⟩ : G.neighborSet v))
        (fun a b eq => Subtype.ext (congrArg (fun z : G.neighborSet v => z.val) eq))
      rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree] at d
      have d' := d.trans (maxDegree v).le
      exact (card_insert_le _ _).trans (by rw [card_neighborFinset_eq_degree]; omega)
    calc
      X.card ≤ ∑ v ∈ B, (insert v (T.neighborFinset v)).card := card_biUnion_le
      _ ≤ ∑ _v ∈ B, (t + 1) := sum_le_sum fun v _ => card v
      _ ≤ (2 * t) * (t + 1) := by rw [sum_const, nsmul_eq_mul]; exact Nat.mul_le_mul_right _ smallB
  · intro v
    let names (y : (G.induce (↑X : Set V)ᶜ).neighborSet v) : T.neighborSet v.val :=
      ⟨y.val.val, induced y.property⟩
    exact (Nat.card_le_card_of_injective names
      (fun a b eq => Subtype.ext (Subtype.ext (congrArg (fun z : T.neighborSet v.val => z.val) eq)))).trans
      (two v.property).le

end SimpleGraph
