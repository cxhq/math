import SiteWeakIndices
import PaddingPaths

namespace ImmersionAssembly.Multigraph.Layout.PathLike

open Finset

variable {V E : Type*} [Fintype E] {G : Multigraph V E} {A : Set V} {w h : ℕ}
  (L : PathLike (G.deleteSetPart A).graph w)

abbrev Added := {i : L.Band // L.Weak i} × Fin (2 * w)

theorem added_card : Nat.card L.Added = L.weakIndices.card * (2 * w) := by
  have eq : {i : L.Band // L.Weak i} ≃ (L.weakIndices : Type) :=
    Equiv.subtypeEquivRight (fun i => (L.mem_weakIndices i).symm)
  rw [Nat.card_prod, Nat.card_congr eq, Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_fin]

def splitSite (i : Fin L.count) : G.SplitVertex A := .inl (L.site i)

noncomputable def pathEnd (v : L.Added) (t : Bool) : G.SplitVertex A :=
  L.splitSite (if t then L.right v.1.val else L.left v.1.val)

/-- Split the deleted vertices into stubs, then put (2w) two-edge paths
between the two sites of each weak index. -/
noncomputable def paddedGraph := (G.splitOff A).addTwoEdgePaths L.pathEnd

noncomputable instance paddedEdgeFintype : Fintype (E ⊕ (L.Added × Bool)) :=
  Fintype.ofFinite _

def paddedSite (i : Fin L.count) : G.SplitVertex A ⊕ L.Added := .inl (L.splitSite i)

theorem paddedSite_injective : Function.Injective L.paddedSite :=
  fun _ _ he => L.site.injective (Sum.inl.inj (Sum.inl.inj he))

private noncomputable def precedingSplit (i : Fin L.count) : Set (G.SplitVertex A) := by
  classical
  exact {v | match v with
    | .inl u => u ∈ L.preceding i
    | .inr p => ∃ u : (G.deleteSetPart A).vertices,
        G.incidenceVertex (p.val.1, !p.val.2) = u.val ∧ u ∈ L.preceding i}

private noncomputable def precedingPadded (i : Fin L.count) : Set (G.SplitVertex A ⊕ L.Added) :=
  {v | match v with
    | .inl u => u ∈ L.precedingSplit i
    | .inr p => L.left p.1.val < i ∨ L.right p.1.val < i}

private theorem precedingPadded_site (i j : Fin L.count) :
    L.paddedSite j ∈ L.precedingPadded i ↔ j < i :=
  L.site_mem_prefix i j

private theorem padded_narrow (i : Fin L.count) :
    (L.paddedGraph.cut {L.paddedSite i} (L.precedingPadded i)).card < w := by
  classical
  let J := G.deleteSetPart A
  have oldEnd (e : E) (t : Bool) (out : G.incidenceVertex (e, t) ∉ A) :
      G.splitEnd A (e, t) = .inl ⟨G.incidenceVertex (e, t), out⟩ := dif_neg out
  have noCut (e : E) (t : Bool) (inA : G.incidenceVertex (e, t) ∈ A) :
      G.splitEnd A (e, t) ∈ L.precedingSplit i ↔ G.splitEnd A (e, !t) ∈ L.precedingSplit i := by
    have eq : G.splitEnd A (e, t) = .inr ⟨(e, t), inA⟩ := dif_pos inA
    rw [eq]
    change (∃ u : J.vertices, G.incidenceVertex (e, !t) = u.val ∧ u ∈ L.preceding i) ↔ _
    by_cases out : G.incidenceVertex (e, !t) ∈ A
    · have eq' : G.splitEnd A (e, !t) = .inr ⟨(e, !t), out⟩ := dif_pos out
      rw [eq']
      change (∃ u : J.vertices, G.incidenceVertex (e, !t) = u.val ∧ u ∈ L.preceding i) ↔
        ∃ u : J.vertices, G.incidenceVertex (e, !!t) = u.val ∧ u ∈ L.preceding i
      rw [Bool.not_not]
      exact iff_of_false (fun ⟨u, h, _⟩ => u.property (h ▸ out))
        (fun ⟨u, h, _⟩ => u.property (h ▸ inA))
    · rw [oldEnd e (!t) out]
      change (∃ u : J.vertices, G.incidenceVertex (e, !t) = u.val ∧ u ∈ L.preceding i) ↔
        (⟨G.incidenceVertex (e, !t), out⟩ : J.vertices) ∈ L.preceding i
      exact ⟨fun ⟨u, eq, hu⟩ => (Subtype.ext eq : (⟨_, out⟩ : J.vertices) = u) ▸ hu,
        fun hm => ⟨_, rfl, hm⟩⟩
  let target := J.graph.cut {L.site i} (L.preceding i)
  let source := L.paddedGraph.cut {L.paddedSite i} (L.precedingPadded i)
  let embed : J.edges ↪ E ⊕ (L.Added × Bool) :=
    ⟨fun e => .inl e.val, fun _ _ h => Subtype.ext (Sum.inl.inj h)⟩
  have sub : source ⊆ target.map embed := by
    intro e he
    obtain ⟨ht, hh, cross⟩ := L.paddedGraph.mem_cut.mp he
    cases e with
    | inl e =>
      have tailOut : G.tail e ∉ A := by
        intro h
        exact cross (noCut e true h)
      have headOut : G.head e ∉ A := by
        intro h
        exact cross (noCut e false h).symm
      let a : J.edges := ⟨e, tailOut, headOut⟩
      have tailEq : L.paddedGraph.tail (.inl e) = .inl (.inl (J.graph.tail a)) := congrArg Sum.inl (oldEnd e true tailOut)
      have headEq : L.paddedGraph.head (.inl e) = .inl (.inl (J.graph.head a)) := congrArg Sum.inl (oldEnd e false headOut)
      rw [tailEq] at ht cross
      rw [headEq] at hh cross
      have want : a ∈ target := J.graph.mem_cut.mpr
        ⟨fun h => ht (congrArg (fun z : J.vertices => Sum.inl (Sum.inl z)) h),
          fun h => hh (congrArg (fun z : J.vertices => Sum.inl (Sum.inl z)) h), cross⟩
      exact mem_map.mpr ⟨a, want, rfl⟩
    | inr et =>
      obtain ⟨p, t⟩ := et
      have different : (if t then L.right p.1.val else L.left p.1.val) ≠ i :=
        fun heq => ht (congrArg L.paddedSite heq)
      have cross' : ¬ ((if t then L.right p.1.val else L.left p.1.val) < i ↔
          L.left p.1.val < i ∨ L.right p.1.val < i) := by
        change ¬ (L.paddedSite (if t then L.right p.1.val else L.left p.1.val) ∈ L.precedingPadded i ↔
          L.left p.1.val < i ∨ L.right p.1.val < i) at cross
        rwa [L.precedingPadded_site] at cross
      have adj : (L.right p.1.val).val = (L.left p.1.val).val + 1 := rfl
      have ne : (if t then L.right p.1.val else L.left p.1.val).val ≠ i.val :=
        fun h => different (Fin.ext h)
      exfalso
      cases t <;> simp only [Bool.false_eq_true, if_false, if_true, Fin.lt_def] at cross' ne <;> omega
  have le := card_le_card sub
  rw [card_map] at le
  exact le.trans_lt (L.width i)

private theorem padded_capacity (i : L.Band) (U : Set (G.SplitVertex A ⊕ L.Added))
    (initial : ∀ j, L.paddedSite j ∈ U ↔ j ≤ L.left i) :
    2 * w ≤ (L.paddedGraph.cut ∅ U).card := by
  classical
  let J := G.deleteSetPart A
  let cut := L.paddedGraph.cut ∅ U
  by_cases weak : L.Weak i
  · let choose (k : Fin (2 * w)) : cut :=
      let p : L.Added := (⟨i, weak⟩, k)
      ⟨.inr (p, decide ((Sum.inr p : G.SplitVertex A ⊕ L.Added) ∈ U)), by
        have left := (initial (L.left i)).mpr le_rfl
        have right : L.paddedSite (L.right i) ∉ U := by
          intro hm
          have val : i.val + 1 ≤ i.val := (initial (L.right i)).mp hm
          omega
        change Sum.inr (p, _) ∈ L.paddedGraph.cut ∅ U
        rw [mem_cut]
        refine ⟨Set.notMem_empty _, Set.notMem_empty _, ?_⟩
        by_cases hp : (Sum.inr p : G.SplitVertex A ⊕ L.Added) ∈ U
        · rw [decide_eq_true hp]
          exact fun eq => right (eq.mpr hp)
        · rw [decide_eq_false hp]
          exact fun eq => hp (eq.mp left)⟩
    have inj : Function.Injective choose := fun _ _ he =>
      congrArg (fun e : L.Added × Bool => e.1.2) (Sum.inr.inj (congrArg Subtype.val he))
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective choose inj
  · let X : Set J.vertices := {z | (Sum.inl (Sum.inl z) : G.SplitVertex A ⊕ L.Added) ∈ U}
    have hX : L.IsInitial i X := initial
    have enough : 2 * w ≤ (J.graph.cut ∅ X).card :=
      Nat.le_of_not_gt (fun h => weak ⟨X, hX, h⟩)
    let mapEdge (e : (J.graph.cut ∅ X : Finset _)) : cut :=
      ⟨.inl e.val.val, by
        have ht : G.splitEnd A (e.val.val, true) = .inl (J.graph.tail e.val) := dif_neg e.val.property.1
        have hh : G.splitEnd A (e.val.val, false) = .inl (J.graph.head e.val) := dif_neg e.val.property.2
        have cross := (J.graph.mem_cut.mp e.property).2.2
        rw [mem_cut]
        refine ⟨Set.notMem_empty _, Set.notMem_empty _, ?_⟩
        change ¬ ((Sum.inl (G.splitEnd A (e.val.val, true)) : G.SplitVertex A ⊕ L.Added) ∈ U ↔
          (Sum.inl (G.splitEnd A (e.val.val, false)) : G.SplitVertex A ⊕ L.Added) ∈ U)
        rw [ht, hh]
        exact cross⟩
    have inj : Function.Injective mapEdge := fun _ _ he =>
      Subtype.ext (Subtype.ext (Sum.inl.inj (congrArg Subtype.val he)))
    exact enough.trans (by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective mapEdge inj)

/-- Lemma 5.4. Padding preserves all earlier/later separator witnesses
and supplies (2w) distinct edges across every weak cut. Its sites are
the padded original sites in the same order. -/
theorem padded_lineOfSites (threshold : 8 * w ≤ h) (positive : 0 < w) (many : 2 ≤ L.count)
    (high : ∀ v : (G.deleteSetPart A).vertices,
      v ∈ Set.range L.site ↔ h ≤ Nat.card {e // G.Incident e v.val}) :
    ∃ line : LineOfSites L.paddedGraph h w, ∃ count : line.bands + 1 = L.count,
      ∀ i, line.site i = L.paddedSite (Fin.cast count i) := by
  have count : L.count - 1 + 1 = L.count := by omega
  let equiv : Fin (L.count - 1 + 1) ≃ Fin L.count := finCongr count
  let x := equiv.toEmbedding.trans ⟨L.paddedSite, L.paddedSite_injective⟩
  have originalDegree (v : (G.deleteSetPart A).vertices) :
      Nat.card {e // (G.splitOff A).Incident e (.inl v)} = Nat.card {e // G.Incident e v.val} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun _ => split_incident))
  refine ⟨⟨L.count - 1, by omega, x, ?_, ?_, ?_⟩, count, fun _ => rfl⟩
  · rintro (v | a)
    · cases v with
      | inl v =>
        have ranges : Sum.inl (Sum.inl v) ∈ Set.range x ↔ v ∈ Set.range L.site := by
          constructor
          · rintro ⟨i, eq⟩
            exact ⟨equiv i, Sum.inl.inj (Sum.inl.inj eq)⟩
          · rintro ⟨i, rfl⟩
            exact ⟨equiv.symm i, congrArg L.paddedSite (equiv.apply_symm_apply i)⟩
        by_cases hs : v ∈ Set.range L.site
        · have enough := ((high v).mp hs).trans_eq (originalDegree v).symm
          exact iff_of_true (ranges.mpr hs) (enough.trans ((G.splitOff A).addTwoEdgePaths_keptDegree _ _))
        · have eq := (G.splitOff A).addTwoEdgePaths_degree_eq L.pathEnd (.inl v) (by
            intro k t he
            exact hs ⟨_, Sum.inl.inj he⟩)
          exact iff_of_false (fun hm => hs (ranges.mp hm)) (by
            unfold paddedGraph
            rw [eq, originalDegree]
            exact fun hm => hs ((high v).mpr hm))
      | inr p =>
        have eq := (G.splitOff A).addTwoEdgePaths_degree_eq L.pathEnd (.inr p) (by
          intro k t he
          exact Sum.inl_ne_inr he)
        have degree := G.split_stub_degree p
        exact iff_of_false (by rintro ⟨i, hi⟩; exact Sum.inl_ne_inr (Sum.inl.inj hi))
          (by unfold paddedGraph; rw [eq, degree]; omega)
    · have degree := (G.splitOff A).addTwoEdgePaths_addedDegree L.pathEnd a
      exact iff_of_false (by rintro ⟨i, hi⟩; exact Sum.inl_ne_inr hi)
        (by unfold paddedGraph; rw [degree]; omega)
  · intro i _ _
    exact ⟨L.precedingPadded (equiv i), fun j => (L.precedingPadded_site (equiv i) (equiv j)), L.padded_narrow _⟩
  · intro i U initial
    apply L.padded_capacity i U
    intro j
    have yes := initial (equiv.symm j)
    have eq : x (equiv.symm j) = L.paddedSite j := congrArg L.paddedSite (equiv.apply_symm_apply j)
    rw [eq] at yes
    exact yes

end ImmersionAssembly.Multigraph.Layout.PathLike
