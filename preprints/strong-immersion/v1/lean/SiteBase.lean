import SiteLineComparison
import SitePadding
import SectionThree

namespace ImmersionAssembly.FiniteGraph

open Multigraph Multigraph.Layout Finset

universe u

noncomputable section

private theorem unmarked_of_high {G : Decorated (Q : Type u) (h - 1)} (positive : 0 < h)
    {v : Fin G.carrier.vertices} (high : h ≤ G.carrier.degree v) : G.decoration.order v = none := by
  cases he : G.decoration.order v with
  | none => rfl
  | some es =>
    have size := marked_length_eq_degree G.decoration he
    have bound := G.bound v es he
    omega

private theorem fixed_subsequence {T : Type*} [Finite T] (sequence : ℕ → T) :
    ∃ pick : ℕ ↪o ℕ, ∀ i, sequence (pick i) = sequence (pick 0) := by
  let rel : EqualityTag T → EqualityTag T → Prop := (· ≤ ·)
  have wqo : WellQuasiOrdered rel := Finite.wellQuasiOrdered _
  obtain ⟨pick, mono⟩ := wqo.exists_monotone_subseq fun i => ⟨sequence i⟩
  exact ⟨pick, fun i => (mono 0 i (Nat.zero_le i)).symm⟩

private def namesOf (X : Finset V) {k : ℕ} (size : X.card = k) : ↥(X : Set V) ≃ Fin k :=
  (finiteNames ↥(X : Set V)).trans (finCongr (by simpa using size))

private theorem restore_named {Q : Type u} [Preorder Q] {h k : ℕ}
    {G H : Decorated Q (h - 1)} {X : Set (Fin G.carrier.vertices)}
    {Y : Set (Fin H.carrier.vertices)} (names : X ≃ Fin k) (names' : Y ≃ Fin k)
    (positive : 0 < h) (high : ∀ x ∈ X, h ≤ G.carrier.degree x)
    (high' : ∀ y ∈ Y, h ≤ H.carrier.degree y)
    (labels : ∀ i, G.decoration.label (names.symm i).val ≤ H.decoration.label (names'.symm i).val)
    (c : OrderedImmersion (G.decoration.splitDecoration names.toEmbedding)
      (H.decoration.splitDecoration names'.toEmbedding)) :
    G ≤ H := by
  let matchNames := names.trans names'.symm
  obtain ⟨f, _⟩ := G.carrier.graph.restore_splitOff G.carrier.loopless
    (fun x hx => unmarked_of_high positive (high x hx))
    (fun y hy => unmarked_of_high positive (high' y hy)) matchNames
    (fun x => (names'.apply_symm_apply (names x)).symm) (fun x => by
      simpa only [Equiv.symm_apply_apply, matchNames, Equiv.trans_apply] using labels (names x)) c
  exact ⟨f⟩

private def splitNumbered {Q : Type u} {h k : ℕ} (G : Decorated Q (h - 1))
    {X : Set (Fin G.carrier.vertices)} (names : X ≃ Fin k) :
    Decorated (Q ⊕ EqualityTag (Fin k)) (h - 1) :=
  (G.carrier.graph.splitOff X).numberedDecoration (G.carrier.graph.splitOff_loopless G.carrier.loopless)
    (G.decoration.splitDecoration names.toEmbedding)
    (G.decoration.splitDecoration_bounded _ G.bound)

private theorem compare_few_high {Q : Type u} [Preorder Q]
    (hQ : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop)) {h a : ℕ} (positive : 1 < h)
    (sequence : ℕ → Decorated Q (h - 1))
    (few : ∀ i, ((sequence i).carrier.highVertices h).card ≤ a) :
    ∃ i j, i < j ∧ sequence i ≤ sequence j := by
  let X (i : ℕ) := (sequence i).carrier.highVertices h
  let size (i : ℕ) : Fin (a + 1) := ⟨(X i).card, Nat.lt_succ_of_le (few i)⟩
  obtain ⟨pick, fixed⟩ := fixed_subsequence size
  let k := (X (pick 0)).card
  let names (i : ℕ) := namesOf (X (pick i))
    (show (X (pick i)).card = k from congrArg Fin.val (fixed i))
  let namedLabels (i : ℕ) (n : Fin k) := (sequence (pick i)).decoration.label ((names i).symm n).val
  obtain ⟨thin, monotone⟩ := (WellQuasiOrdered.pi (fun _ : Fin k => hQ)).exists_monotone_subseq namedLabels
  let value (i : ℕ) := splitNumbered (sequence (pick (thin i))) (names (thin i))
  have bound (i : ℕ) (v : Fin (value i).carrier.vertices) : (value i).carrier.degree v < h := by
    let g := (sequence (pick (thin i))).carrier
    let S : Set (Fin g.vertices) := X (pick (thin i))
    let J := g.graph.splitOff S
    let iso := J.numberedRenaming (g.graph.splitOff_loopless g.loopless)
    obtain ⟨u, eq⟩ := iso.vertex.surjective v
    change (J.numberedGraph (g.graph.splitOff_loopless g.loopless)).degree v < h
    rw [degree_eq_card, ← eq, iso.degree_card]
    cases u with
    | inl z =>
      rw [g.graph.split_kept_degree, ← g.degree_eq_card]
      exact Nat.lt_of_not_ge (fun ge => z.property (mem_highVertices.mpr ge))
    | inr p => rw [g.graph.split_stub_degree]; exact positive
  let f (i : ℕ) : {G : Decorated (Q ⊕ EqualityTag (Fin k)) (h - 1) //
      G.carrier ∈ {G | ∀ v, G.degree v < h}} := ⟨value i, bound i⟩
  obtain ⟨i, j, earlier, ⟨c⟩⟩ := ordered_bounded_degree_below_threshold h _
    (wqo_sum hQ (Finite.wellQuasiOrdered _)) _ f
  refine ⟨pick (thin i), pick (thin j), pick.strictMono (thin.strictMono earlier), ?_⟩
  have c' := Renaming.unnumberComparison
    (hm := (sequence (pick (thin i))).decoration.splitDecoration_bounded _ (sequence (pick (thin i))).bound)
    (hm' := (sequence (pick (thin j))).decoration.splitDecoration_bounded _ (sequence (pick (thin j))).bound) c
  exact restore_named (names (thin i)) (names (thin j)) (by omega)
    (fun _ hx => mem_highVertices.mp hx) (fun _ hx => mem_highVertices.mp hx)
    (monotone i j earlier.le) c'

private structure BaseLayout (G : FiniteGraph) (h a w p : ℕ) where
  deleted : Finset (Fin G.vertices)
  inside : deleted ⊆ G.highVertices h
  budget : deleted.card ≤ a
  path : PathLike (G.graph.deleteSetPart (deleted : Set _)).graph w
  sites : Set.range path.site = {v | v.val ∈ G.highVertices h}
  weakBudget : path.weakIndices.card ≤ 2 * a * p + 1

private theorem BaseLayout.choose {t h a w p : ℕ} (structural : PathLikeDecompositions t a w p)
    (threshold : 8 * w ≤ h) {G : FiniteGraph} (member : G ∈ highClass t h h) :
    Nonempty (BaseLayout G h a w p) := by
  let W := G.highVertices h
  have linked (x : Fin G.vertices) (hx : x ∈ W) (y : Fin G.vertices) (hy : y ∈ W) :
      G.EdgeConnected h x y :=
    member.2.2 x y (mem_highVertices.mp hx) (mem_highVertices.mp hy)
  obtain ⟨A, inside, size, L, sites, footprint, count, near⟩ :=
    structural G W member.2.1 (fun x hx y hy _ S hxs hys =>
      (show w ≤ h by omega).trans (linked x hx y hy S hxs hys))
  refine ⟨⟨A, inside, size, L, sites, weak_indices_bound A L threshold size footprint count near ?_⟩⟩
  intro i
  apply linked
  · have h : L.site (L.right i) ∈ Set.range L.site := Set.mem_range_self _
    rwa [sites] at h
  · have h : L.site (L.left i) ∈ Set.range L.site := Set.mem_range_self _
    rwa [sites] at h

private theorem BaseLayout.high_count {G : FiniteGraph} {h a w p : ℕ} (L : BaseLayout G h a w p) :
    (G.highVertices h).card = L.path.count + L.deleted.card := by
  classical
  let J := G.graph.deleteSetPart (L.deleted : Set _)
  let rest := G.highVertices h \ L.deleted
  have hr : rest.card + L.deleted.card = (G.highVertices h).card := card_sdiff_add_card_eq_card L.inside
  let x (i : Fin L.path.count) : rest := ⟨(L.path.site i).val, by
    have site := Set.mem_range_self (f := L.path.site) i
    rw [L.sites] at site
    exact mem_sdiff.mpr ⟨site, (L.path.site i).property⟩⟩
  have inj : Function.Injective x := fun _ _ he =>
    L.path.site.injective (Subtype.ext (congrArg (fun z : rest => z.val) he))
  have surj : Function.Surjective x := by
    rintro ⟨v, hv⟩
    let u : J.vertices := ⟨v, (mem_sdiff.mp hv).2⟩
    have hu : u ∈ Set.range L.path.site := L.sites.symm ▸ (show u.val ∈ G.highVertices h from (mem_sdiff.mp hv).1)
    obtain ⟨i, hi⟩ := hu
    exact ⟨i, Subtype.ext (congrArg (fun z : J.vertices => z.val) hi)⟩
  have same := Fintype.card_congr (Equiv.ofBijective x ⟨inj, surj⟩)
  rw [Fintype.card_fin, Fintype.card_coe] at same
  exact hr.symm.trans (congrArg (· + L.deleted.card) same.symm)

private theorem compare_padded {Q : Type u} [Preorder Q]
    (hQ : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop)) {h a w p : ℕ}
    (positive : 0 < w) (threshold : 8 * w ≤ h)
    (sequence : ℕ → Decorated Q (h - 1))
    (layout : ∀ i, BaseLayout (sequence i).carrier h a w p)
    (many : ∀ i, 2 ≤ (layout i).path.count) :
    ∃ i j, i < j ∧ sequence i ≤ sequence j := by
  let sizes (i : ℕ) : Fin (a + 1) × Fin (2 * a * p + 2) :=
    (⟨(layout i).deleted.card, Nat.lt_succ_of_le (layout i).budget⟩,
      ⟨(layout i).path.weakIndices.card, Nat.lt_succ_of_le (layout i).weakBudget⟩)
  obtain ⟨pick, fixed⟩ := fixed_subsequence sizes
  let k := (layout (pick 0)).deleted.card
  let name (i : ℕ) := namesOf (layout (pick i)).deleted
    (show (layout (pick i)).deleted.card = k from congrArg (fun c => c.1.val) (fixed i))
  let labels (i : ℕ) (n : Fin k) :=
    (sequence (pick i)).decoration.label ((name i).symm n).val
  obtain ⟨thin, monotone⟩ := (WellQuasiOrdered.pi (fun _ : Fin k => hQ)).exists_monotone_subseq labels
  let selected (i : ℕ) := pick (thin i)
  let split (i : ℕ) := (sequence (selected i)).decoration.splitDecoration (name (thin i)).toEmbedding
  have high (i : ℕ) (j : Fin (layout (selected i)).path.count) :
      h ≤ (sequence (selected i)).carrier.degree ((layout (selected i)).path.site j).val := by
    have hs := Set.mem_range_self (f := (layout (selected i)).path.site) j
    rw [(layout (selected i)).sites] at hs
    exact mem_highVertices.mp hs
  have endsUnmarked (i : ℕ) (k : (layout (selected i)).path.Added) (t : Bool) :
      (split i).order ((layout (selected i)).path.pathEnd k t) = none :=
    unmarked_of_high (by omega) (high i _)
  let padded (i : ℕ) := (split i).addTwoEdgePaths (endsUnmarked i)
  let loopless (i : ℕ) := ((sequence (selected i)).carrier.graph.splitOff _).addTwoEdgePaths_loopless
    (layout (selected i)).path.pathEnd ((sequence (selected i)).carrier.graph.splitOff_loopless (sequence (selected i)).carrier.loopless)
  have bound (i : ℕ) : (padded i).BoundedMarks (h - 1) :=
    (split i).addTwoEdgePaths_bounded
      ((sequence (selected i)).decoration.splitDecoration_bounded _ (sequence (selected i)).bound) _
  let numbered (i : ℕ) := (layout (selected i)).path.paddedGraph.numberedDecoration
    (loopless i) (padded i) (bound i)
  have isLine (i : ℕ) : (numbered i).carrier ∈ lineOfSitesClass h w := by
    let G := (sequence (selected i)).carrier
    let L := layout (selected i)
    let J := L.path.paddedGraph
    obtain ⟨physical, _, _⟩ := L.path.padded_lineOfSites threshold positive (many (selected i)) (fun v => by
      rw [← G.degree_eq_card, ← mem_highVertices, L.sites]
      rfl)
    exact (J.numberedRenaming (loopless i)).lineOfSites ⟨physical⟩
  let seq (i : ℕ) : {G : Decorated ((Q ⊕ EqualityTag (Fin k)) ⊕ EqualityTag PUnit.{1}) (h - 1) //
      G.carrier ∈ lineOfSitesClass h w} := ⟨numbered i, isLine i⟩
  have nameWQO : WellQuasiOrdered ((· ≤ ·) : EqualityTag (Fin k) → EqualityTag (Fin k) → Prop) :=
    Finite.wellQuasiOrdered _
  obtain ⟨i, j, earlier, ⟨c⟩⟩ := ordered_lineOfSites positive threshold _
    (wqo_sum (wqo_sum hQ nameWQO) (Finite.wellQuasiOrdered _)) seq
  have sameWeak : (layout (selected i)).path.weakIndices.card = (layout (selected j)).path.weakIndices.card :=
    congrArg (fun c => c.2.val) ((fixed (thin i)).trans (fixed (thin j)).symm)
  have sameAdded : Nat.card (layout (selected i)).path.Added = Nat.card (layout (selected j)).path.Added := by
    rw [(layout (selected i)).path.added_card, (layout (selected j)).path.added_card, sameWeak]
  let c' : OrderedImmersion (padded i) (padded j) :=
    Renaming.unnumberComparison (hm := bound i) (hm' := bound j) c
  obtain ⟨comparison⟩ := removeTwoEdgePaths (endsUnmarked i) (endsUnmarked j) sameAdded c'
  refine ⟨selected i, selected j, pick.strictMono (thin.strictMono earlier), ?_⟩
  exact restore_named (name (thin i)) (name (thin j)) (by omega)
    (fun _ hx => mem_highVertices.mp ((layout (selected i)).inside hx))
    (fun _ hx => mem_highVertices.mp ((layout (selected j)).inside hx))
    (monotone i j earlier.le) comparison

/-- Proposition 2.3. Apply the structural theorem, then split off all high
vertices in the small case and pad the weak indices in the other case. -/
theorem high_connectivity_base_via_sites {t : ℕ} (ht : 3 ≤ t) :
    ∃ a w p : ℕ, 1 ≤ a ∧ 1 ≤ w ∧ 1 ≤ p ∧ PathLikeDecompositions t a w p ∧
      ∀ h, 8 * w ≤ h → OrderedWQOAt.{u} (h - 1) (highClass t h h) := by
  obtain ⟨a, w, p, ha, hw, hp, structural⟩ := dvorak_wollan_path_like ht
  refine ⟨a, w, p, ha, hw, hp, structural, fun h threshold Q _ hQ sequence => ?_⟩
  let L (i : ℕ) := (BaseLayout.choose structural threshold (sequence i).property).some
  obtain ⟨pick, few | many⟩ := Nat.exists_subseq_of_forall_mem_union
    (s := {i : ℕ | (L i).path.count ≤ 1}) (t := {i : ℕ | 2 ≤ (L i).path.count}) id
    (fun i => by
      change (L i).path.count ≤ 1 ∨ 2 ≤ (L i).path.count
      omega)
  · have small (i : ℕ) : ((sequence (pick i)).val.carrier.highVertices h).card ≤ a + 1 := by
      rw [(L (pick i)).high_count]
      have size := (L (pick i)).budget
      have bound : (L (pick i)).path.count ≤ 1 := few i
      omega
    obtain ⟨i, j, earlier, comp⟩ := compare_few_high hQ (by omega) (fun i => (sequence (pick i)).val) small
    exact ⟨pick i, pick j, pick.strictMono earlier, comp⟩
  · obtain ⟨i, j, earlier, comp⟩ := compare_padded hQ hw threshold
      (fun i => (sequence (pick i)).val) (fun i => L (pick i)) many
    exact ⟨pick i, pick j, pick.strictMono earlier, comp⟩

end
end ImmersionAssembly.FiniteGraph
