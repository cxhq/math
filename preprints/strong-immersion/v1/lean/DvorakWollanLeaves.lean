import DvorakWollanSeparators
import MixedTerminalFlow

namespace ImmersionAssembly.FiniteGraph

open Multigraph Finset SimpleGraph

private theorem leaf_on_path_is_endpoint {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {u v z : V} (leaf : T.degree z = 1) (p : T.Walk u v)
    (path : p.IsPath) (on : z ∈ p.support) : z = u ∨ z = v := by
  induction p with
  | nil => simp_all
  | @cons u x v edge tail ih =>
    rcases (List.mem_cons.mp on) with rfl | inTail
    · exact Or.inl rfl
    · rcases ih ((Walk.cons_isPath_iff _ _).mp path).1 inTail with rfl | rfl
      · cases tail with
        | nil => exact Or.inr rfl
        | @cons x y v next rest =>
          have avoids : u ∉ (Walk.cons next rest).support := (Walk.cons_isPath_iff _ _).mp path |>.2
          have distinct : y ≠ u := fun h => avoids (h ▸ List.mem_cons_of_mem _ rest.start_mem_support)
          obtain ⟨neighbor, _, unique⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp leaf
          exact (distinct ((unique y next).trans (unique u edge.symm).symm)).elim
      · exact Or.inr rfl

private theorem walk_reaches_in_remaining {V E O : Type*} {G : Multigraph V E} {T : SimpleGraph O}
    {u v : O} (p : T.Walk u v) (site : O → V) (S : Set E)
    (steps : ∀ a b, T.Adj a b → a ∈ p.support → b ∈ p.support → G.Reaches S (site a) (site b)) :
    G.Reaches S (site u) (site v) := by
  induction p with
  | nil => exact Reaches.refl
  | @cons a b c edge tail ih =>
    exact (steps a b edge (Walk.start_mem_support _) (List.mem_cons_of_mem _ tail.start_mem_support)).trans
      (ih (fun x y h hx hy => steps x y h (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy)))

private theorem no_robust_terminal_fan (G : FiniteGraph) {t m : ℕ} (ht : 3 ≤ t)
    (abundant : t * (t - 1) ≤ m) (excluded : G.ExcludesClique t)
    (site : Fin t ↪ Fin G.vertices) (center : Fin G.vertices) (centerOut : center ∉ Set.range site)
    (robust : ∀ (Y : Finset (Fin t)) (K : Finset (Fin G.edges)),
      Y.card < t → K.card < m → ∃ i ∉ Y, G.graph.Reaches
        (G.graph.remaining (site '' (↑Y : Set _)) ↑K) center (site i)) : False := by
  classical
  have positive : 0 < t := Nat.lt_of_lt_of_le (by decide : 0 < 3) ht
  rcases G.graph.terminalFan_or_mixedSeparator (size := t * (t - 1)) (k := t - 1)
    site center centerOut with ⟨⟨fan⟩⟩ | ⟨Y, K, cost, separated⟩
  · exact excluded ⟨(fan.uniformOfFull rfl).clique centerOut⟩
  · have Ksmall : K.card < m := (show K.card < t * (t - 1) by omega).trans_le abundant
    have Ysmall : Y.card < t := by
      by_contra! h
      have lower := Nat.mul_le_mul_left (t - 1) h
      rw [Nat.mul_comm (t - 1) t] at lower
      omega
    obtain ⟨i, _, route⟩ := robust Y K Ysmall Ksmall
    apply separated i
    apply route.mono
    intro e he
    exact ⟨he.1, fun j hj eq => he.2 _ ⟨j, hj, rfl⟩ (Or.inl eq),
      fun j hj eq => he.2 _ ⟨j, hj, rfl⟩ (Or.inr eq)⟩

/-- Dvořák–Wollan's star obstruction (Lemma 8), in the spanning-tree form.
A tree with enough leaves gives a terminal fan of full quota and hence a
strong clique immersion in the original multigraph. -/
theorem terminal_tree_few_leaves (G : FiniteGraph) {t m : ℕ} (ht : 3 ≤ t)
    (abundant : t * (t - 1) ≤ m) (excluded : G.ExcludesClique t)
    (W : Finset (Fin G.vertices)) (T : SimpleGraph (↑W : Type)) [DecidableRel T.Adj]
    (tree : T.IsTree) (subset : T ≤ (G.terminalGraph W m).induce ↑W) :
    ((Finset.univ : Finset (↑W : Type)).filter (fun v => T.degree v = 1)).card < t := by
  classical
  let Leaf := {v : (↑W : Type) // T.degree v = 1}
  by_contra! hleaves
  have size : t ≤ Fintype.card Leaf := by simpa [Leaf, Fintype.card_subtype] using hleaves
  obtain ⟨names⟩ : Nonempty (Fin t ↪ Leaf) := Function.Embedding.nonempty_of_card_le (by simpa using size)
  let leaf : Fin t ↪ (↑W : Type) := names.trans (Function.Embedding.subtype (fun v => T.degree v = 1))
  let site : Fin t ↪ Fin G.vertices := leaf.trans (Function.Embedding.subtype (· ∈ W))
  have many : 3 ≤ Fintype.card (↑W : Type) := ht.trans
    ((by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective leaf leaf.injective) :
      t ≤ Fintype.card (↑W : Type))
  have interior : ∃ c : (↑W : Type), T.degree c ≠ 1 := by
    by_contra! all
    have sum : Fintype.card (↑W : Type) = 2 * T.edgeFinset.card := by
      simpa [all, Finset.sum_const, nsmul_eq_mul] using T.sum_degrees_eq_twice_card_edges
    have card : T.edgeFinset.card + 1 = Fintype.card (↑W : Type) := tree.card_edgeFinset
    omega
  obtain ⟨center, hc⟩ := interior
  have centerOut : center.val ∉ Set.range site := by
    rintro ⟨i, hi⟩
    have same : leaf i = center := Subtype.ext hi
    exact hc (same ▸ (names i).property)
  apply no_robust_terminal_fan G ht abundant excluded site center.val centerOut
  intro Y K Ysmall Ksmall
  obtain ⟨i, _, outside⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := Y) (t := (univ : Finset (Fin t))) (by simpa using Ysmall)
  obtain ⟨p, path⟩ := tree.connected.exists_isPath center (leaf i)
  have avoids (j : Fin t) (hj : j ∈ Y) : leaf j ∉ p.support := by
    intro mem
    rcases leaf_on_path_is_endpoint (names j).property p path mem with h | h
    · exact hc (h ▸ (names j).property)
    · exact outside (leaf.injective h ▸ hj)
  refine ⟨i, outside, ?_⟩
  apply walk_reaches_in_remaining p Subtype.val
  intro a₁ a₂ adjacent on₁ on₂
  have edge : (G.terminalGraph W m).Adj a₁.val a₂.val := subset adjacent
  apply (edge.2.2.2 K Ksmall).mono
  intro e he
  refine ⟨he.1, ?_⟩
  rintro z ⟨j, hj, rfl⟩
  apply he.2
  refine ⟨(leaf j).property, ?_⟩
  rintro (eq | eq)
  · exact avoids j hj ((Subtype.ext eq : leaf j = a₁).symm ▸ on₁)
  · exact avoids j hj ((Subtype.ext eq : leaf j = a₂).symm ▸ on₂)

/-- The same fan obstruction bounds the maximum degree of the auxiliary
graph, using the neighbors of one terminal as the fan's destinations. -/
theorem terminal_degree_lt (G : FiniteGraph) {t m : ℕ} (ht : 3 ≤ t)
    (abundant : t * (t - 1) ≤ m) (excluded : G.ExcludesClique t)
    (W : Finset (Fin G.vertices)) (center : ↑W) :
    Nat.card (((G.terminalGraph W m).induce ↑W).neighborSet center) < t := by
  classical
  let H := (G.terminalGraph W m).induce (↑W : Set _)
  by_contra! many
  have bound : Fintype.card (Fin t) ≤ Fintype.card ↑(H.neighborSet center) := by
    simpa only [← Nat.card_eq_fintype_card, Nat.card_fin] using many
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le bound
  let site : Fin t ↪ Fin G.vertices := (pick.trans (Function.Embedding.subtype (· ∈ H.neighborSet center))).trans
    (Function.Embedding.subtype (· ∈ W))
  have adjacent (j) : (G.terminalGraph W m).Adj center.val (site j) := (pick j).property
  have outside : center.val ∉ Set.range site := by
    rintro ⟨j, hj⟩
    exact (adjacent j).ne hj.symm
  apply no_robust_terminal_fan G ht abundant excluded site center.val outside
  intro Y K Ysmall Ksmall
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := Y) (t := (univ : Finset (Fin t))) (by simpa using Ysmall)
  refine ⟨i, hi, ((adjacent i).2.2.2 K Ksmall).mono ?_⟩
  intro e he
  refine ⟨he.1, ?_⟩
  rintro z ⟨j, hj, rfl⟩
  apply he.2
  refine ⟨(adjacent j).2.1, ?_⟩
  rintro (eq | eq)
  · exact outside ⟨j, eq⟩
  · exact hi (site.injective eq ▸ hj)

/-- Highly edge-connected terminals have a connected auxiliary graph.
Apply the terminal separation lemma with no deleted vertices. -/
theorem terminal_graph_connected (G : FiniteGraph) {t w m s : ℕ}
    (mixed : SmallTerminalSeparators t w s) (W : Finset (Fin G.vertices)) (nonempty : W.Nonempty)
    (excluded : G.ExcludesClique t)
    (linked : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → G.EdgeConnected w x y)
    (budget : terminalSeparationThreshold 0 m s ≤ w) : ((G.terminalGraph W m).induce ↑W).Connected := by
  classical
  let H := (G.terminalGraph W m).induce (↑W : Set _)
  have occupied : Nonempty (↑W : Type) := ⟨⟨nonempty.choose, nonempty.choose_spec⟩⟩
  letI := occupied
  refine ⟨?_⟩
  intro u v
  by_contra absent
  let X := W.filter fun x => ∃ hx : x ∈ W, H.Reachable u ⟨x, hx⟩
  let Y := W \ X
  have memX (x : ↑W) : x.val ∈ X ↔ H.Reachable u x := by simp [X, x.property]
  have uX : u.val ∈ X := (memX u).mpr Reachable.rfl
  have vY : v.val ∈ Y := Finset.mem_sdiff.mpr ⟨v.property, fun h => absent ((memX v).mp h)⟩
  have cover : W \ ∅ = X ∪ Y := by
    rw [Finset.sdiff_empty]
    exact (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
  have disjoint : Disjoint X Y := Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx
  have blocked (x) (hx : x ∈ X) (y) (hy : y ∈ Y) : ¬ (G.terminalGraph W m).Adj x y := by
    intro edge
    let a : ↑W := ⟨x, (Finset.mem_filter.mp hx).1⟩
    let b : ↑W := ⟨y, (Finset.mem_sdiff.mp hy).1⟩
    have ab : H.Adj a b := edge
    exact (Finset.mem_sdiff.mp hy).2 ((memX b).mpr (((memX a).mp hx).trans ab.reachable))
  obtain ⟨S, left, right, cut⟩ := G.terminal_separation mixed (empty_subset W) cover disjoint excluded linked
    blocked (by simpa only [Finset.card_empty] using budget)
  have different : u.val ≠ v.val := fun eq => absent (Subtype.ext eq ▸ Reachable.rfl)
  have lb := linked u.val u.property v.val v.property different S (left uX) (Set.disjoint_left.mp right vY)
  exact (not_lt_of_ge lb) (by simpa only [Finset.coe_empty] using cut)

end ImmersionAssembly.FiniteGraph
