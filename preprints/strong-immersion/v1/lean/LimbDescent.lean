import SingleCutGluing
import PlantedWQO

namespace ImmersionAssembly.FiniteGraph

open Multigraph

universe u

variable {Q : Type u} [Preorder Q] {t h k m : ℕ}

private def tag (G : Decorated Q m) : Decorated (Q ⊕ PUnit.{u + 1}) m :=
  ⟨G.carrier, { G.decoration with label := fun v => .inl (G.decoration.label v) }, G.bound⟩

private theorem tag_reflects {G H : Decorated Q m} (f : OrderedImmersion (tag G).decoration (tag H).decoration) :
    G ≤ H :=
  ⟨⟨f.toImmersion, fun x => Sum.inl_le_inl_iff.mp (f.labels x), f.orders⟩⟩

private structure TightCut (G : FiniteGraph) (h k : ℕ) where
  shore : Set (Fin G.vertices)
  inside : Fin G.vertices
  outside : Fin G.vertices
  in_shore : inside ∈ shore
  out_shore : outside ∉ shore
  high_inside : h ≤ G.degree inside
  high_outside : h ≤ G.degree outside
  size : (G.graph.cut ∅ shore).card = k

private theorem exists_tightCut {G : FiniteGraph} (mem : G ∈ highClass t h k)
    (miss : G ∉ highClass t h (k + 1)) : Nonempty (TightCut G h k) := by
  classical
  have fail : ¬ ∀ u v, h ≤ G.degree u → h ≤ G.degree v → G.EdgeConnected (k + 1) u v :=
    fun ht => miss ⟨mem.1, mem.2.1, ht⟩
  unfold EdgeConnected at fail
  push Not at fail
  obtain ⟨u, v, hu, hv, S, hs, ht, small⟩ := fail
  have bound := mem.2.2 u v hu hv S hs ht
  exact ⟨⟨S, u, v, hs, ht, hu, hv, by omega⟩⟩

private noncomputable def TightCut.order {G : FiniteGraph} (Y : TightCut G h k) :
    G.graph.BoundaryOrder Y.shore k :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, Y.size])).symm

private noncomputable def cutSide (G : Decorated Q m) (mem : G.carrier ∈ highClass t h k)
    (hm : k ≤ m) (hk : k < h) {S : Set (Fin G.carrier.vertices)}
    (order : G.carrier.graph.BoundaryOrder S k)
    (u : S) (v : Fin G.carrier.vertices) (hv : v ∉ S)
    (huHigh : h ≤ G.carrier.degree u.val) (hvHigh : h ≤ G.carrier.degree v) :
    Planted (Q ⊕ PUnit.{u + 1}) m t h k := by
  have size : (G.carrier.graph.cut ∅ S).card = k := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using (Fintype.card_congr order).symm
  have immersion := G.carrier.graph.planted_immerses_of_minimum_cut G.carrier.loopless hv u.property
    (fun T ht hs => by rw [size]; exact mem.2.2 v u.val hvHigh huHigh T ht hs)
  exact Planted.ofCut (G := tag G) mem order (.inr PUnit.unit) hm hk hv
    (fun w _ hw => mem.2.2 v w hvHigh hw) immersion

private theorem cutSide_comparison {G H : Decorated Q m}
    (memG : G.carrier ∈ highClass t h k) (memH : H.carrier ∈ highClass t h k)
    (hm : k ≤ m) (hk : k < h)
    {S : Set (Fin G.carrier.vertices)} {T : Set (Fin H.carrier.vertices)}
    (order : G.carrier.graph.BoundaryOrder S k) (order' : H.carrier.graph.BoundaryOrder T k)
    (u : S) (v : Fin G.carrier.vertices) (hv : v ∉ S)
    (huHigh : h ≤ G.carrier.degree u.val) (hvHigh : h ≤ G.carrier.degree v)
    (u' : T) (v' : Fin H.carrier.vertices) (hv' : v' ∉ T)
    (huHigh' : h ≤ H.carrier.degree u'.val) (hvHigh' : h ≤ H.carrier.degree v')
    (le : cutSide G memG hm hk order u v hv huHigh hvHigh ≤
      cutSide H memH hm hk order' u' v' hv' huHigh' hvHigh') :
    ∃ f : OrderedImmersion (order.decoration (tag G).decoration (.inr PUnit.unit))
        (order'.decoration (tag H).decoration (.inr PUnit.unit)), f.vertex none = none := by
  obtain ⟨cmp, root⟩ := le
  let f := Renaming.unnumberComparison
    (hl := G.carrier.graph.planted_loopless G.carrier.loopless S)
    (hl' := H.carrier.graph.planted_loopless H.carrier.loopless T)
    (d := order.decoration (tag G).decoration (.inr PUnit.unit))
    (d' := order'.decoration (tag H).decoration (.inr PUnit.unit))
    (hm := order.decoration_bounded _ _ G.bound hm)
    (hm' := order'.decoration_bounded _ _ H.bound hm) cmp
  refine ⟨f, ?_⟩
  simp only [f, Renaming.unnumberComparison_vertex]
  exact (congrArg (fun z => ((H.carrier.graph.planted T).numberedRenaming
    (H.carrier.graph.planted_loopless H.carrier.loopless T)).vertex.symm z) root).trans
      (Equiv.symm_apply_apply _ none)

/-- Proposition 2.4, with the printed remark allowing every mark bound
`m ≥ k`. Compare the two planted sides of a tight cut and glue them. -/
theorem ordered_connectivity_descent_at (_positive : 1 ≤ k) (hk : k < h) (hm : k ≤ m)
    (next : OrderedWQOAt.{u} m (highClass t h (k + 1))) :
    OrderedWQOAt.{u} m (highClass t h k) := by
  classical
  intro Q _ hQ sequence
  let good : Set {G : Decorated Q m // G.carrier ∈ highClass t h k} :=
    {G | G.val.carrier ∈ highClass t h (k + 1)}
  obtain ⟨sub, yes | no⟩ := Nat.exists_subseq_of_forall_mem_union sequence
    (fun n => show sequence n ∈ good ∪ goodᶜ by simp)
  · obtain ⟨i, j, hij, cmp⟩ := next Q hQ (fun n => ⟨(sequence (sub n)).val, yes n⟩)
    exact ⟨sub i, sub j, sub.strictMono hij, cmp⟩
  · let G (i : ℕ) := (sequence (sub i)).val
    let mem (i : ℕ) := (sequence (sub i)).property
    let Y (i : ℕ) := (exists_tightCut (mem i) (no i)).some
    let inner (i : ℕ) := cutSide (G i) (mem i) hm hk (Y i).order
      ⟨(Y i).inside, (Y i).in_shore⟩ (Y i).outside (Y i).out_shore
      (Y i).high_inside (Y i).high_outside
    let outer (i : ℕ) := cutSide (G i) (mem i) hm hk (Y i).order.complement
      ⟨(Y i).outside, (Y i).out_shore⟩ (Y i).inside (fun hn => hn (Y i).in_shore)
      (Y i).high_outside (Y i).high_inside
    have q := wqo_sum hQ (Finite.wellQuasiOrdered ((· ≤ ·) : PUnit.{u + 1} → PUnit.{u + 1} → Prop))
    have rooted := Planted.wqo_planted hm hk next q
    obtain ⟨i, j, hij, hi, ho⟩ := rooted.prod rooted (fun i => (inner i, outer i))
    obtain ⟨cmpI, rootI⟩ := cutSide_comparison (mem i) (mem j) hm hk (Y i).order (Y j).order
      ⟨(Y i).inside, (Y i).in_shore⟩ (Y i).outside (Y i).out_shore
      (Y i).high_inside (Y i).high_outside
      ⟨(Y j).inside, (Y j).in_shore⟩ (Y j).outside (Y j).out_shore
      (Y j).high_inside (Y j).high_outside hi
    obtain ⟨cmpO, rootO⟩ := cutSide_comparison (mem i) (mem j) hm hk (Y i).order.complement (Y j).order.complement
      ⟨(Y i).outside, (Y i).out_shore⟩ (Y i).inside (fun hn => hn (Y i).in_shore)
      (Y i).high_outside (Y i).high_inside
      ⟨(Y j).outside, (Y j).out_shore⟩ (Y j).inside (fun hn => hn (Y j).in_shore)
      (Y j).high_outside (Y j).high_inside ho
    obtain ⟨cmp⟩ := CutFamily.glue_single (G i).carrier.loopless (G j).carrier.loopless
      (tag (G i)).decoration (tag (G j)).decoration (.inr PUnit.unit)
      (Y i).order (Y j).order cmpO rootO cmpI rootI
    exact ⟨sub i, sub j, sub.strictMono hij, tag_reflects cmp⟩

end ImmersionAssembly.FiniteGraph
