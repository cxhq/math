import LimbTorso
import OrderedWQOSlices
import MinimalBadSequence
import EqualityLabels

namespace ImmersionAssembly

namespace FiniteGraph.Planted

open Multigraph

universe u

variable {Q : Type u} [Preorder Q] {m t h k : ℕ}

private structure SelectedFamily (P : Planted Q m t h k) where
  family : P.LimbFamily
  largest : ∀ L : P.LimbFamily, L.covered.card ≤ family.covered.card
  center : ∀ i : family.Index, i.val.val
  data : ∀ i : family.Index, P.LimbData i.val.val (center i)

private noncomputable def selectFamily (P : Planted Q m t h k) (hm : k ≤ m) (hk : k < h) :
    SelectedFamily P := by
  let family := (LimbFamily.exists_largest P).choose
  have largest := (LimbFamily.exists_largest P).choose_spec
  have choices (i : family.Index) : ∃ x : i.val.val, Nonempty (P.LimbData i.val.val x) := by
    obtain ⟨g, hg, high⟩ := i.val.property.high
    obtain ⟨data, _, _⟩ := P.limb i.val.property ⟨g, hg⟩ high hm hk
    exact ⟨⟨g, hg⟩, ⟨data⟩⟩
  exact ⟨family, largest, fun i => (choices i).choose, fun i => (choices i).choose_spec.some⟩

private noncomputable def rootTag (P : Planted Q m t h k) (x : Fin P.carrier.vertices) : Q ⊕ Q := by
  classical
  exact if x = P.root then .inr (P.decoration.label x) else .inl (P.decoration.label x)

private theorem rootTag_le {P P' : Planted Q m t h k} {x : Fin P.carrier.vertices} {y : Fin P'.carrier.vertices}
    (le : rootTag P x ≤ rootTag P' y) :
    P.decoration.label x ≤ P'.decoration.label y ∧ (x = P.root ↔ y = P'.root) := by
  classical
  by_cases hx : x = P.root <;> by_cases hy : y = P'.root <;> simp_all [rootTag]

/-- Proposition 4.4. The children of a minimal bad sequence label the
ports of its torsos, and torso comparisons glue with the chosen children. -/
theorem wqo_planted (hm : k ≤ m) (hk : k < h)
    (next : OrderedWQOAt.{u} m (highClass t h (k + 1)))
    (hQ : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop)) :
    WellQuasiOrdered ((· ≤ ·) : Planted Q m t h k → Planted Q m t h k → Prop) := by
  classical
  let plan (P : Planted Q m t h k) := selectFamily P hm hk
  let child (P : Planted Q m t h k) (i : (plan P).family.Index) :=
    ((plan P).data i).child i.val.property hm hk
  let children (P : Planted Q m t h k) := Finset.univ.image (child P)
  apply wqo_by_finite_child_assembly (fun P => P.carrier.vertices) children
  · intro P C hC
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    exact ((plan P).data i).child_smaller i.val.property hm hk
  · intro P C hC
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    exact ((plan P).data i).child_le i.val.property hm hk
  · intro f wqoChild
    let A (i : ℕ) := (plan (f i)).family.cutFamily (fun c => ((plan (f i)).data c).order)
    let leaf (i : ℕ) (c : (plan (f i)).family.Index) : ChildSet children f :=
      ⟨child (f i) c, ⟨i, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩⟩
    let label (i : ℕ) : (A i).Vertex → (Q ⊕ Q) ⊕ ChildSet children f
      | .inl x => .inl (rootTag (f i) x.val)
      | .inr c => .inr (leaf i c)
    let loopless (i : ℕ) := (f i).carrier.graph.torso_loopless (A i).project
    let d (i : ℕ) := (A i).decoration (f i).decoration (label i)
    let bound (i : ℕ) := (A i).decoration_bounded (f i).decoration (label i) (f i).bound hm
    let seq (i : ℕ) : {G : Decorated ((Q ⊕ Q) ⊕ ChildSet children f) m //
        G.carrier ∈ highClass t h (k + 1)} :=
      ⟨(A i).graph.numberedDecoration (loopless i) (d i) (bound i),
        (plan (f i)).family.torso (plan (f i)).largest hk _⟩
    obtain ⟨i, j, hij, fits⟩ := next _ (wqo_sum (wqo_sum hQ hQ) wqoChild) seq
    let cmp : OrderedImmersion (d i) (d j) := Renaming.unnumberComparison
      (hl := loopless i) (hl' := loopless j) (hm := bound i) (hm' := bound j) fits.some
    have portHit (c : (plan (f i)).family.Index) :
        ∃ c' : (plan (f j)).family.Index, cmp.vertex (.inr c) = .inr c' := by
      have le := cmp.labels (.inr c)
      change label i (.inr c) ≤ label j (cmp.vertex (.inr c)) at le
      cases eq : cmp.vertex (.inr c) with
      | inl x => rw [eq] at le; exact (Sum.not_inr_le_inl le).elim
      | inr c' => exact ⟨c', rfl⟩
    have outsideHit (x : (A i).Outside) : ∃ y : (A j).Outside, cmp.vertex (.inl x) = .inl y := by
      have le := cmp.labels (.inl x)
      change label i (.inl x) ≤ label j (cmp.vertex (.inl x)) at le
      cases eq : cmp.vertex (.inl x) with
      | inl y => exact ⟨y, rfl⟩
      | inr c => rw [eq] at le; exact (Sum.not_inl_le_inr le).elim
    choose place ports using portHit
    choose retain outside using outsideHit
    have labels (x : (A i).Outside) :
        (f i).decoration.label x.val ≤ (f j).decoration.label (retain x).val ∧
          (x.val = (f i).root ↔ (retain x).val = (f j).root) := by
      have le := cmp.labels (.inl x)
      change label i (.inl x) ≤ label j (cmp.vertex (.inl x)) at le
      rw [outside] at le
      exact rootTag_le (Sum.inl_le_inl_iff.mp le)
    have kids (c : (plan (f i)).family.Index) :
        ∃ g : OrderedImmersion (((A i).fiberOrder c).decoration (f i).decoration
            ((f i).decoration.label (f i).root))
          (((A j).fiberOrder (place c)).decoration (f j).decoration ((f j).decoration.label (f j).root)),
          g.vertex none = none := by
      have le := cmp.labels (.inr c)
      change label i (.inr c) ≤ label j (cmp.vertex (.inr c)) at le
      rw [ports] at le
      have childLe : leaf i c ≤ leaf j (place c) := Sum.inr_le_inr_iff.mp le
      obtain ⟨p, hp⟩ : child (f i) c ≤ child (f j) (place c) := childLe
      apply BoundaryOrder.reindex_comparison ((A i).fiber_eq c).symm
        ((A j).fiber_eq (place c)).symm
      let g := Renaming.unnumberComparison
        (hl := (f i).carrier.graph.planted_loopless (f i).carrier.loopless c.val.val)
        (hl' := (f j).carrier.graph.planted_loopless (f j).carrier.loopless (place c).val.val)
        (d := ((plan (f i)).data c).order.decoration (f i).decoration ((f i).decoration.label (f i).root))
        (d' := ((plan (f j)).data (place c)).order.decoration (f j).decoration ((f j).decoration.label (f j).root))
        (hm := ((plan (f i)).data c).order.decoration_bounded _ _ (f i).bound hm)
        (hm' := ((plan (f j)).data (place c)).order.decoration_bounded _ _ (f j).bound hm) p
      refine ⟨g, ?_⟩
      simp only [g, Renaming.unnumberComparison_vertex]
      exact (congrArg (fun z => (((f j).carrier.graph.planted (place c).val.val).numberedRenaming
        ((f j).carrier.graph.planted_loopless (f j).carrier.loopless (place c).val.val)).vertex.symm z) hp).trans
          (Equiv.symm_apply_apply _ none)
    choose localCmp rooted using kids
    let grounding (c : (plan (f j)).family.Index) (_ : ∀ s, place s ≠ c) :
        (f j).carrier.graph.TorsoGrounding (A j).project (.inr c) :=
      (((plan (f j)).data c).segments.reindex ((A j).fiber_eq c).symm
        ((plan (f j)).center c)).grounding
    obtain ⟨g, gOutside, _⟩ := (A i).glue (A j) (f i).carrier.loopless (f j).carrier.loopless
      (f i).decoration (f j).decoration (label i) (label j) cmp place retain ports outside
      (fun x => (labels x).1) (fun _ => (f i).decoration.label (f i).root)
      (fun _ => (f j).decoration.label (f j).root) localCmp rooted grounding
    let r : (A i).Outside := ⟨(f i).root, fun c => c.val.property.avoids_root⟩
    exact ⟨i, j, hij, g, (gOutside r).trans ((labels r).2.mp rfl)⟩

end FiniteGraph.Planted
end ImmersionAssembly
