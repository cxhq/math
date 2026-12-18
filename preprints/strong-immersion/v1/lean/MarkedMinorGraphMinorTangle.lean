import MarkedMinorGraphMinor
import RSSeparations
import GraphMinor.GM10.Defs
import RSLocationLinkage
import GraphMinor.GM18.Defs
import RSRealWeights
import GraphMinor.GM20.Defs

namespace ImmersionAssembly.RobertsonSeymour

open GraphMinor

variable {Q A B : Type*} {rank : ℕ} {G : MarkedHypergraph Q rank}
variable (vertices : Fin G.vertices ↪ A) (edges : Fin G.edges ↪ B)

private def exportSide (vset : Finset (Fin G.vertices)) (eset : Finset (Fin G.edges)) :
    Hypergraph A B where
  vertexSet := vertices '' (vset : Set _)
  edgeSet := edges '' (eset : Set _)
  Inc e v := (G.exportHypergraph vertices edges).Inc e v ∧
    e ∈ edges '' (eset : Set _) ∧ v ∈ vertices '' (vset : Set _)
  vertex_mem_of_inc := by intro e v h; exact h.2.2
  edge_mem_of_inc := by intro e v h; exact h.2.1
  vertexSet_finite := vset.finite_toSet.image _
  edgeSet_finite := eset.finite_toSet.image _

private theorem exportSide_le (vset : Finset (Fin G.vertices)) (eset : Finset (Fin G.edges))
    (closed : ∀ e ∈ eset, ∀ v ∈ G.ends e, v ∈ vset) :
    exportSide vertices edges vset eset ≤ G.exportHypergraph vertices edges where
  vertexSet_subset := Set.image_subset_range _ _
  edgeSet_subset := Set.image_subset_range _ _
  ends_eq e he := by
    ext v
    constructor
    · rintro ⟨i, j, hi, hj, hjEnd⟩
      have keep := he
      obtain ⟨k, hk, same⟩ := he
      have iEq : i = k := edges.injective (hi.trans same.symm)
      exact ⟨⟨i, j, hi, hj, hjEnd⟩, keep, ⟨j, closed i (iEq.symm ▸ hk) j hjEnd, hj⟩⟩
    · exact And.left

private theorem exportSide_le_of_subsets {U W : Finset (Fin G.vertices)}
    {E F : Finset (Fin G.edges)} (subV : U ⊆ W) (subE : E ⊆ F)
    (closed : ∀ e ∈ E, ∀ v ∈ G.ends e, v ∈ U) :
    exportSide vertices edges U E ≤ exportSide vertices edges W F := by
  have part := exportSide_le vertices edges U E closed
  refine ⟨Set.image_mono subV, Set.image_mono subE, ?_⟩
  intro e he
  ext v
  constructor
  · intro inc
    have inEnds : v ∈ (G.exportHypergraph vertices edges).ends e := inc.1
    rwa [part.ends_eq e he] at inEnds
  · intro inc
    exact ⟨inc.1, Set.image_mono subE inc.2.1, Set.image_mono subV inc.2.2⟩

namespace Separation

def exportSeparation (s : Separation G) : Hypergraph A B × Hypergraph A B :=
  (exportSide vertices edges s.leftVertices s.leftEdges,
    exportSide vertices edges s.rightVertices s.rightEdges)

theorem export_flip (s : Separation G) :
    s.flip.exportSeparation vertices edges = ((s.exportSeparation vertices edges).2, (s.exportSeparation vertices edges).1) := by
  have same : s.flip.rightEdges = s.leftEdges := by
    ext e
    simp [Separation.flip]
  change (_, exportSide vertices edges s.leftVertices s.flip.rightEdges) = _
  rw [same]
  rfl

theorem export_isSeparation (s : Separation G) :
    (G.exportHypergraph vertices edges).IsSeparation
      (s.exportSeparation vertices edges).1 (s.exportSeparation vertices edges).2 := by
  refine ⟨exportSide_le _ _ _ _ s.leftClosed,
    exportSide_le _ _ _ _ (fun e he => s.rightClosed e (mem_rightEdges.mp he)), ?_, ?_⟩
  · apply GraphMinor.Hypergraph.ext
    · change vertices '' (s.leftVertices : Set _) ∪ vertices '' (s.rightVertices : Set _) = _
      rw [← Set.image_union]
      rw [← Finset.coe_union]
      rw [s.covers, Finset.coe_univ, Set.image_univ]
      rfl
    · change edges '' (s.leftEdges : Set _) ∪ edges '' (s.rightEdges : Set _) = _
      rw [← Set.image_union]
      have union : s.leftEdges ∪ s.rightEdges = Finset.univ := by
        ext e
        simp only [Finset.mem_union, mem_rightEdges, Finset.mem_univ, iff_true]
        exact em _
      rw [← Finset.coe_union]
      rw [union, Finset.coe_univ, Set.image_univ]
      rfl
    · funext e v
      apply propext
      refine ⟨fun h => h.elim And.left And.left, ?_⟩
      rintro ⟨i, j, hi, hj, hjEnd⟩
      by_cases left : i ∈ s.leftEdges
      · exact Or.inl ⟨⟨i, j, hi, hj, hjEnd⟩, ⟨i, left, hi⟩, ⟨j, s.leftClosed i left j hjEnd, hj⟩⟩
      · exact Or.inr ⟨⟨i, j, hi, hj, hjEnd⟩, ⟨i, mem_rightEdges.mpr left, hi⟩,
          ⟨j, s.rightClosed i left j hjEnd, hj⟩⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro e ⟨⟨i, hi, ei⟩, ⟨j, hj, ej⟩⟩
    have same := edges.injective (ei.trans ej.symm)
    exact mem_rightEdges.mp hj (same ▸ hi)

theorem export_order (s : Separation G) :
    GraphMinor.Hypergraph.separationOrder (s.exportSeparation vertices edges).1 (s.exportSeparation vertices edges).2 = s.order := by
  change (vertices '' (s.leftVertices : Set _) ∩ vertices '' (s.rightVertices : Set _)).ncard = _
  rw [← Set.image_inter vertices.injective, Set.ncard_image_of_injective _ vertices.injective]
  rw [← Finset.coe_inter, Set.ncard_coe_finset]
  rfl

noncomputable def importSep (P R : Hypergraph A B)
    (sep : (G.exportHypergraph vertices edges).IsSeparation P R) : Separation G := by
  classical
  have coveredV : P.vertexSet ∪ R.vertexSet = Set.range vertices :=
    show (P ∪ R).vertexSet = (G.exportHypergraph vertices edges).vertexSet from
      congrArg GraphMinor.Hypergraph.vertexSet sep.union_eq
  have coveredE : P.edgeSet ∪ R.edgeSet = Set.range edges :=
    show (P ∪ R).edgeSet = (G.exportHypergraph vertices edges).edgeSet from
      congrArg GraphMinor.Hypergraph.edgeSet sep.union_eq
  refine {
    leftVertices := (Set.toFinite (vertices ⁻¹' P.vertexSet)).toFinset
    rightVertices := (Set.toFinite (vertices ⁻¹' R.vertexSet)).toFinset
    leftEdges := (Set.toFinite (edges ⁻¹' P.edgeSet)).toFinset
    covers := ?_
    leftClosed := ?_
    rightClosed := ?_ }
  · ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, Set.Finite.mem_toFinset, Set.mem_preimage]
    exact show vertices v ∈ P.vertexSet ∪ R.vertexSet from coveredV.symm ▸ Set.mem_range_self v
  · intro e he v hv
    rw [Set.Finite.mem_toFinset] at he ⊢
    have incident : vertices v ∈ (G.exportHypergraph vertices edges).ends (edges e) := ⟨e, v, rfl, rfl, hv⟩
    rw [sep.left_le.ends_eq _ he] at incident
    exact P.vertex_mem_of_inc incident
  · intro e he v hv
    rw [Set.Finite.mem_toFinset] at he ⊢
    have covered : edges e ∈ P.edgeSet ∨ edges e ∈ R.edgeSet :=
      show edges e ∈ P.edgeSet ∪ R.edgeSet from coveredE.symm ▸ Set.mem_range_self e
    have onRight : edges e ∈ R.edgeSet := covered.resolve_left he
    have incident : vertices v ∈ (G.exportHypergraph vertices edges).ends (edges e) := ⟨e, v, rfl, rfl, hv⟩
    rw [sep.right_le.ends_eq _ onRight] at incident
    exact R.vertex_mem_of_inc incident

theorem export_import (P R : Hypergraph A B)
    (sep : (G.exportHypergraph vertices edges).IsSeparation P R) :
    (importSep vertices edges P R sep).exportSeparation vertices edges = (P, R) := by
  classical
  let s := importSep vertices edges P R sep
  have leftV : vertices '' (s.leftVertices : Set _) = P.vertexSet := by
    change vertices '' ((↑((Set.toFinite (vertices ⁻¹' P.vertexSet)).toFinset) : Set _)) = _
    rw [Set.Finite.coe_toFinset, Set.image_preimage_eq_of_subset sep.left_le.vertexSet_subset]
  have rightV : vertices '' (s.rightVertices : Set _) = R.vertexSet := by
    change vertices '' ((↑((Set.toFinite (vertices ⁻¹' R.vertexSet)).toFinset) : Set _)) = _
    rw [Set.Finite.coe_toFinset, Set.image_preimage_eq_of_subset sep.right_le.vertexSet_subset]
  have leftE : edges '' (s.leftEdges : Set _) = P.edgeSet := by
    change edges '' ((↑((Set.toFinite (edges ⁻¹' P.edgeSet)).toFinset) : Set _)) = _
    rw [Set.Finite.coe_toFinset, Set.image_preimage_eq_of_subset sep.left_le.edgeSet_subset]
  have rightE : edges '' (s.rightEdges : Set _) = R.edgeSet := by
    have right : (s.rightEdges : Set (Fin G.edges)) = edges ⁻¹' R.edgeSet := by
      ext e
      change e ∈ s.rightEdges ↔ edges e ∈ R.edgeSet
      rw [mem_rightEdges]
      change e ∉ (Set.toFinite (edges ⁻¹' P.edgeSet)).toFinset ↔ _
      rw [Set.Finite.mem_toFinset]
      change edges e ∉ P.edgeSet ↔ edges e ∈ R.edgeSet
      have coveredE : P.edgeSet ∪ R.edgeSet = Set.range edges :=
        show (P ∪ R).edgeSet = (G.exportHypergraph vertices edges).edgeSet from
          congrArg GraphMinor.Hypergraph.edgeSet sep.union_eq
      have covered : edges e ∈ P.edgeSet ∨ edges e ∈ R.edgeSet :=
        show edges e ∈ P.edgeSet ∪ R.edgeSet from coveredE.symm ▸ Set.mem_range_self e
      refine ⟨covered.resolve_left, ?_⟩
      exact fun hr hl => Set.eq_empty_iff_forall_notMem.mp sep.edgeSet_inter_eq _ ⟨hl, hr⟩
    rw [right, Set.image_preimage_eq_of_subset sep.right_le.edgeSet_subset]
  have sameSide (H : Hypergraph A B) (vset : Finset (Fin G.vertices)) (eset : Finset (Fin G.edges))
      (leG : H ≤ G.exportHypergraph vertices edges) (sameV : vertices '' (vset : Set _) = H.vertexSet)
      (sameE : edges '' (eset : Set _) = H.edgeSet) :
      exportSide vertices edges vset eset = H := by
    refine GraphMinor.Hypergraph.ext (x := exportSide vertices edges vset eset) (y := H) sameV sameE ?_
    funext e v
    apply propext
    change ((G.exportHypergraph vertices edges).Inc e v ∧
      e ∈ edges '' (eset : Set _) ∧ v ∈ vertices '' (vset : Set _)) ↔ H.Inc e v
    rw [sameE, sameV]
    constructor
    · rintro ⟨inc, he, _⟩
      have ends := leG.ends_eq e he
      exact (show v ∈ H.ends e from ends ▸ inc)
    · intro inc
      have he := H.edge_mem_of_inc inc
      have ends := leG.ends_eq e he
      exact ⟨(show v ∈ (G.exportHypergraph vertices edges).ends e from ends.symm ▸ inc),
        he, H.vertex_mem_of_inc inc⟩
  exact Prod.ext (sameSide P _ _ sep.left_le leftV leftE)
    (sameSide R _ _ sep.right_le rightV rightE)

theorem exportSeparation_injective : Function.Injective (exportSeparation vertices edges) := by
  intro s t same
  apply Separation.ext
  · have eq : vertices '' (s.leftVertices : Set _) = vertices '' (t.leftVertices : Set _) :=
      congrArg (fun p : Hypergraph A B × Hypergraph A B => p.1.vertexSet) same
    exact Finset.coe_injective ((Set.image_injective.mpr vertices.injective) eq)
  · have eq : vertices '' (s.rightVertices : Set _) = vertices '' (t.rightVertices : Set _) :=
      congrArg (fun p : Hypergraph A B × Hypergraph A B => p.2.vertexSet) same
    exact Finset.coe_injective ((Set.image_injective.mpr vertices.injective) eq)
  · have eq : edges '' (s.leftEdges : Set _) = edges '' (t.leftEdges : Set _) :=
      congrArg (fun p : Hypergraph A B × Hypergraph A B => p.1.edgeSet) same
    exact Finset.coe_injective ((Set.image_injective.mpr edges.injective) eq)

theorem import_export (s : Separation G) :
    importSep vertices edges (s.exportSeparation vertices edges).1 (s.exportSeparation vertices edges).2
      (s.export_isSeparation vertices edges) = s :=
  exportSeparation_injective vertices edges
    (export_import vertices edges _ _ (s.export_isSeparation vertices edges))

theorem export_left_le {s t : Separation G} (le : s ≤ t) :
    (s.exportSeparation vertices edges).1 ≤ (t.exportSeparation vertices edges).1 :=
  exportSide_le_of_subsets vertices edges le.1 le.2.2 s.leftClosed

theorem export_right_le {s t : Separation G} (le : s ≤ t) :
    (t.exportSeparation vertices edges).2 ≤ (s.exportSeparation vertices edges).2 :=
  exportSide_le_of_subsets vertices edges le.2.1
    (fun _ he => mem_rightEdges.mpr (fun bad => mem_rightEdges.mp he (le.2.2 bad)))
    (fun e he => t.rightClosed e (mem_rightEdges.mp he))

end Separation

namespace Tangle

variable {theta : ℕ} (T : Tangle G theta)

def exportFamily : Set (Hypergraph A B × Hypergraph A B) :=
  (Separation.exportSeparation vertices edges) '' T.family

/-- Every native tangle of positive order is a tangle on the exported
hypergraph in the actual Graph Minors X model. -/
theorem exportTangle (positive : 1 ≤ theta) :
    GM10.IsTangle (G.exportHypergraph vertices edges) theta (T.exportFamily vertices edges) := by
  refine ⟨positive, ?_, ?_, ?_, ?_, ?_⟩
  · rintro P R ⟨s, hs, equal⟩
    have left : (s.exportSeparation vertices edges).1 = P := congrArg Prod.fst equal
    have right : (s.exportSeparation vertices edges).2 = R := congrArg Prod.snd equal
    rw [← left, ← right]
    exact s.export_isSeparation vertices edges
  · rintro P R ⟨s, hs, equal⟩
    have left : (s.exportSeparation vertices edges).1 = P := congrArg Prod.fst equal
    have right : (s.exportSeparation vertices edges).2 = R := congrArg Prod.snd equal
    rw [← left, ← right, Separation.export_order]
    exact T.bounded s hs
  · intro P R sep order
    let s := Separation.importSep vertices edges P R sep
    have equal : s.exportSeparation vertices edges = (P, R) := Separation.export_import vertices edges P R sep
    have low : s.order < theta := by
      rw [← s.export_order vertices edges, equal]
      exact order
    rcases T.orients s low with hs | hf
    · exact Or.inl ⟨s, hs, equal⟩
    · exact Or.inr ⟨s.flip, hf, by rw [Separation.export_flip, equal]⟩
  · rintro _ _ _ _ _ _ ⟨s, hs, equalS⟩ ⟨p, hp, equalP⟩ ⟨q, hq, equalQ⟩ all
    cases equalS
    cases equalP
    cases equalQ
    have eqL := congrArg GraphMinor.Hypergraph.vertexSet all
    have eqE := congrArg GraphMinor.Hypergraph.edgeSet all
    apply (T.noThreeCover s hs p hp q hq).elim
    · intro diff
      apply diff
      ext v
      simp only [Finset.mem_univ, iff_true, Finset.mem_union]
      have hit : vertices v ∈ (G.exportHypergraph vertices edges).vertexSet := Set.mem_range_self _
      rw [← eqL] at hit
      rcases hit with (⟨u, hu, eq⟩ | ⟨u, hu, eq⟩) | ⟨u, hu, eq⟩
      · exact Or.inl (Or.inl (vertices.injective eq ▸ hu))
      · exact Or.inl (Or.inr (vertices.injective eq ▸ hu))
      · exact Or.inr (vertices.injective eq ▸ hu)
    · intro diff
      apply diff
      ext e
      simp only [Finset.mem_univ, iff_true, Finset.mem_union]
      have hit : edges e ∈ (G.exportHypergraph vertices edges).edgeSet := Set.mem_range_self _
      rw [← eqE] at hit
      rcases hit with (⟨f, hf, eq⟩ | ⟨f, hf, eq⟩) | ⟨f, hf, eq⟩
      · exact Or.inl (Or.inl (edges.injective eq ▸ hf))
      · exact Or.inl (Or.inr (edges.injective eq ▸ hf))
      · exact Or.inr (edges.injective eq ▸ hf)
  · rintro P R ⟨s, hs, eq⟩ equal
    apply T.proper s hs
    have vEq : vertices '' (s.leftVertices : Set _) = Set.range vertices :=
      (congrArg (fun p : Hypergraph A B × Hypergraph A B => p.1.vertexSet) eq).trans equal
    ext v
    simp only [Finset.mem_univ, iff_true]
    have present : vertices v ∈ vertices '' (s.leftVertices : Set _) :=
      vEq.symm ▸ Set.mem_range_self v
    obtain ⟨w, hw, same⟩ := present
    exact vertices.injective same ▸ hw

/-- Every upstream tangle on the exported graph determines a native tangle
with precisely the same separations. -/
def importTangle {external : Set (Hypergraph A B × Hypergraph A B)}
    (tangle : GM10.IsTangle (G.exportHypergraph vertices edges) theta external) : Tangle G theta where
  family := (Separation.exportSeparation vertices edges) ⁻¹' external
  bounded s hs := by
    rw [← s.export_order vertices edges]
    exact tangle.order_lt hs
  orients s low := by
    have order : GraphMinor.Hypergraph.separationOrder
        (s.exportSeparation vertices edges).1 (s.exportSeparation vertices edges).2 < theta :=
      (s.export_order vertices edges).symm ▸ low
    rcases tangle.axiom1 (s.export_isSeparation vertices edges) order with yes | no
    · exact Or.inl yes
    · right
      change s.flip.exportSeparation vertices edges ∈ external
      rwa [Separation.export_flip]
  noThreeCover a ha b hb c hc := by
    by_contra! h
    apply tangle.axiom2 ha hb hc
    have vEq : (vertices '' (a.leftVertices : Set _)) ∪ vertices '' (b.leftVertices : Set _) ∪
        vertices '' (c.leftVertices : Set _) = Set.range vertices := by
      rw [← Set.image_union, ← Set.image_union, ← Finset.coe_union, ← Finset.coe_union,
        h.1, Finset.coe_univ, Set.image_univ]
    have eEq : (edges '' (a.leftEdges : Set _)) ∪ edges '' (b.leftEdges : Set _) ∪
        edges '' (c.leftEdges : Set _) = Set.range edges := by
      rw [← Set.image_union, ← Set.image_union, ← Finset.coe_union, ← Finset.coe_union,
        h.2, Finset.coe_univ, Set.image_univ]
    refine GraphMinor.Hypergraph.ext vEq eEq ?_
    funext e v
    apply propext
    refine ⟨fun f => f.elim (fun f => f.elim And.left And.left) And.left, ?_⟩
    rintro ⟨e, v, rfl, rfl, inc⟩
    have included : e ∈ a.leftEdges ∪ b.leftEdges ∪ c.leftEdges := h.2.symm ▸ Finset.mem_univ e
    rcases Finset.mem_union.mp included with early | last
    · rcases Finset.mem_union.mp early with first | second
      · exact Or.inl (Or.inl ⟨⟨e, v, rfl, rfl, inc⟩, ⟨e, first, rfl⟩, ⟨v, a.leftClosed e first v inc, rfl⟩⟩)
      · exact Or.inl (Or.inr ⟨⟨e, v, rfl, rfl, inc⟩, ⟨e, second, rfl⟩, ⟨v, b.leftClosed e second v inc, rfl⟩⟩)
    · exact Or.inr ⟨⟨e, v, rfl, rfl, inc⟩, ⟨e, last, rfl⟩, ⟨v, c.leftClosed e last v inc, rfl⟩⟩
  proper s hs equal := by
    apply tangle.axiom3 hs
    change vertices '' (s.leftVertices : Set _) = Set.range vertices
    rw [equal, Finset.coe_univ, Set.image_univ]

theorem export_importTangle {external : Set (Hypergraph A B × Hypergraph A B)}
    (tangle : GM10.IsTangle (G.exportHypergraph vertices edges) theta external) :
    (importTangle vertices edges tangle).exportFamily vertices edges = external := by
  ext ⟨P, R⟩
  constructor
  · rintro ⟨s, hs, equal⟩
    exact equal ▸ hs
  · intro hm
    let s := Separation.importSep vertices edges P R (tangle.isSeparation hm)
    have eq : s.exportSeparation vertices edges = (P, R) := Separation.export_import vertices edges _ _ _
    refine ⟨s, ?_, eq⟩
    change s.exportSeparation vertices edges ∈ external
    rwa [eq]

end Tangle

namespace Tangle.Location

open GraphMinor.GM18

variable {theta : ℕ} {T : Tangle G theta} {J : Finset (Fin G.edges)}
variable {X : Finset (Fin G.vertices)} {h : ℕ} (L : T.Location J X h)

/-- Export a location's part using its native boundary order as the root
march. The ambient graph is rootless. -/
def rootedPiece (s : L.members) : RootedHypergraph A B where
  toHypergraph := (s.val.exportSeparation vertices edges).1
  roots := (boundaryOrder s.val X).map vertices
  roots_nodup := (boundaryOrder_nodup s.val X).map vertices.injective
  roots_subset x hx := by
    obtain ⟨v, hv, eq⟩ := List.mem_map.mp hx
    have inBoundary := List.mem_toFinset.mpr hv
    rw [boundaryOrder_toFinset s.val (L.small s.val s.property).2.1] at inBoundary
    exact ⟨v, (Finset.mem_inter.mp inBoundary).1, eq⟩

theorem rootedPiece_rootSet (s : L.members) :
    (L.rootedPiece vertices edges s).rootSet = vertices '' (s.val.boundary : Set _) := by
  ext x
  change x ∈ (boundaryOrder s.val X).map vertices ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨v, hv, eq⟩
    have hit := List.mem_toFinset.mpr hv
    rw [boundaryOrder_toFinset s.val (L.small s.val s.property).2.1] at hit
    exact ⟨v, hit, eq⟩
  · rintro ⟨v, hv, eq⟩
    refine ⟨v, List.mem_toFinset.mp ?_, eq⟩
    rw [boundaryOrder_toFinset s.val (L.small s.val s.property).2.1]
    exact hv

theorem complementedPiece (s : L.members) :
    IsComplemented (G.exportHypergraph vertices edges).toRooted (L.rootedPiece vertices edges s) := by
  refine ⟨(s.val.export_isSeparation vertices edges).left_le, ?_, ?_⟩
  · intro _ _ he
    change _ ∈ ([] : List A) at he
    exact (List.not_mem_nil he).elim
  · intro x e hx he incident
    rw [L.rootedPiece_rootSet vertices edges s]
    change x ∈ vertices '' (s.val.leftVertices : Set _) at hx
    obtain ⟨v, hv, sameV⟩ := hx
    obtain ⟨f, w, sameE, sameW, inE⟩ := incident
    have notLeft : f ∉ s.val.leftEdges := fun bad => he.2 ⟨f, bad, sameE⟩
    have same := vertices.injective (sameW.trans sameV.symm)
    exact ⟨v, Finset.mem_inter.mpr ⟨hv, same ▸ s.val.rightClosed f notLeft w inE⟩, sameV⟩

private theorem complement_vertexSet_eq_right (s : L.members) :
    (((G.exportHypergraph vertices edges).vertexSet \ (L.rootedPiece vertices edges s).vertexSet) ∪
      (L.rootedPiece vertices edges s).rootSet) = (s.val.exportSeparation vertices edges).2.vertexSet := by
  rw [L.rootedPiece_rootSet vertices edges s]
  ext x
  change ((x ∈ Set.range vertices ∧ x ∉ vertices '' (s.val.leftVertices : Set _)) ∨
    x ∈ vertices '' (s.val.boundary : Set _)) ↔ x ∈ vertices '' (s.val.rightVertices : Set _)
  constructor
  · rintro (⟨⟨v, eq⟩, left⟩ | ⟨v, both, eq⟩)
    · exact ⟨v, (s.val.coversVertex v).resolve_left (fun hv => left ⟨v, hv, eq⟩), eq⟩
    · exact ⟨v, (Finset.mem_inter.mp both).2, eq⟩
  · rintro ⟨v, hv, eq⟩
    by_cases inLeft : v ∈ s.val.leftVertices
    · exact Or.inr ⟨v, Finset.mem_inter.mpr ⟨inLeft, hv⟩, eq⟩
    · exact Or.inl ⟨⟨v, eq⟩, fun ⟨w, hw, other⟩ => inLeft (vertices.injective (other.trans eq.symm) ▸ hw)⟩

private theorem complement_edgeSet_eq_right (s : L.members) :
    ((G.exportHypergraph vertices edges).edgeSet \ (L.rootedPiece vertices edges s).edgeSet) =
      (s.val.exportSeparation vertices edges).2.edgeSet := by
  ext x
  change (x ∈ Set.range edges ∧ x ∉ edges '' (s.val.leftEdges : Set _)) ↔
    x ∈ edges '' (s.val.rightEdges : Set _)
  constructor
  · rintro ⟨⟨e, eq⟩, notLeft⟩
    exact ⟨e, Separation.mem_rightEdges.mpr (fun he => notLeft ⟨e, he, eq⟩), eq⟩
  · rintro ⟨e, he, eq⟩
    refine ⟨⟨e, eq⟩, fun ⟨f, hf, other⟩ => ?_⟩
    exact Separation.mem_rightEdges.mp he (edges.injective (other.trans eq.symm) ▸ hf)

theorem complement_eq_right (s : L.members) :
    (complement (G.exportHypergraph vertices edges).toRooted (L.rootedPiece vertices edges s)
      (L.complementedPiece vertices edges s)).toHypergraph = (s.val.exportSeparation vertices edges).2 := by
  refine GraphMinor.Hypergraph.ext (L.complement_vertexSet_eq_right vertices edges s)
    (L.complement_edgeSet_eq_right vertices edges s) ?_
  funext e v
  apply propext
  have right := L.complement_edgeSet_eq_right vertices edges s
  change (e ∈ (G.exportHypergraph vertices edges).edgeSet \ (L.rootedPiece vertices edges s).edgeSet ∧
    (G.exportHypergraph vertices edges).Inc e v) ↔ _
  rw [right]
  constructor
  · rintro ⟨he, inc⟩
    have eq := (s.val.export_isSeparation vertices edges).right_le.ends_eq e he
    exact (show v ∈ (s.val.exportSeparation vertices edges).2.ends e from eq ▸ inc)
  · intro inc
    exact ⟨inc.2.1, inc.1⟩

theorem complementHypergraph_eq_right (s : L.members) :
    complementHypergraph (G.exportHypergraph vertices edges).toRooted (L.rootedPiece vertices edges s) =
      (s.val.exportSeparation vertices edges).2 := by
  let R := complement (G.exportHypergraph vertices edges).toRooted (L.rootedPiece vertices edges s)
    (L.complementedPiece vertices edges s)
  have same := L.complement_eq_right vertices edges s
  rw [← same]
  refine GraphMinor.Hypergraph.ext ?_ rfl ?_
  · change _ ∪ ((G.exportHypergraph vertices edges).vertexSet ∩ (L.rootedPiece vertices edges s).rootSet) =
      _ ∪ (L.rootedPiece vertices edges s).rootSet
    congr 1
    exact Set.inter_eq_right.mpr (fun x hx =>
      (L.complementedPiece vertices edges s).le.vertexSet_subset
        ((L.rootedPiece vertices edges s).roots_subset x hx))
  · funext e v
    apply propext
    refine ⟨fun h => ⟨h.1, h.2.1⟩, ?_⟩
    intro inc
    have inVerts : v ∈ R.vertexSet := R.vertex_mem_of_inc inc
    have subset : (L.rootedPiece vertices edges s).rootSet ⊆ (G.exportHypergraph vertices edges).vertexSet :=
      fun x hx => (L.complementedPiece vertices edges s).le.vertexSet_subset
        ((L.rootedPiece vertices edges s).roots_subset x hx)
    refine ⟨inc.1, inc.2, ?_⟩
    change v ∈ (_ \ _) ∪
      ((G.exportHypergraph vertices edges).vertexSet ∩ (L.rootedPiece vertices edges s).rootSet)
    rwa [Set.inter_eq_right.mpr subset]

def exportRootedLocation : Set (RootedHypergraph A B) :=
  Set.range (L.rootedPiece vertices edges)

theorem isRootedLocation :
    IsRootedLocation (G.exportHypergraph vertices edges).toRooted
      (L.exportRootedLocation vertices edges) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact L.complementedPiece vertices edges s
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ diff
    rw [L.complement_eq_right vertices edges t]
    have le := L.disjointSides s.val s.property t.val t.property (fun equal =>
      diff (congrArg (L.rootedPiece vertices edges) (Subtype.ext equal)))
    have into := Separation.export_left_le vertices edges le
    rw [Separation.export_flip] at into
    exact into

theorem rootedLocationToLocation_eq :
    rootedLocationToLocation (G.exportHypergraph vertices edges).toRooted
      (L.exportRootedLocation vertices edges) = Separation.exportSeparation vertices edges '' L.members := by
  ext p
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, eq⟩
    change (_, complementHypergraph (G.exportHypergraph vertices edges).toRooted
      (L.rootedPiece vertices edges s)) = p at eq
    rw [L.complementHypergraph_eq_right vertices edges s] at eq
    exact ⟨s.val, s.property, eq⟩
  · rintro ⟨s, hs, rfl⟩
    refine ⟨L.rootedPiece vertices edges ⟨s, hs⟩, ⟨⟨s, hs⟩, rfl⟩, ?_⟩
    change (_, complementHypergraph (G.exportHypergraph vertices edges).toRooted
      (L.rootedPiece vertices edges ⟨s, hs⟩)) = _
    rw [L.complementHypergraph_eq_right vertices edges ⟨s, hs⟩]
    rfl

/-- Transport a native isolation proof to the actual rooted location when
the upstream score has the same order on separations. -/
theorem exportIsolates {Λ : Type*} [LE Λ] {k : ℕ} (f : Fin G.edges)
    (lam : Hypergraph A B × Hypergraph A B → Λ)
    (compares : ∀ s t : Separation G,
      lam (s.exportSeparation vertices edges) ≤ lam (t.exportSeparation vertices edges) ↔
        EdgeTieBreaker.score f s ≤ EdgeTieBreaker.score f t)
    (isolates : L.Isolates T f k) :
    GraphMinor.GM18.Isolates (G.exportHypergraph vertices edges) lam k (T.exportFamily vertices edges)
      (rootedLocationToLocation (G.exportHypergraph vertices edges).toRooted
        (L.exportRootedLocation vertices edges)) := by
  rw [L.rootedLocationToLocation_eq vertices edges]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨s, _, rfl⟩
    exact s.export_isSeparation vertices edges
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ distinct
    have le := L.disjointSides s hs t ht (fun h => distinct (congrArg (Separation.exportSeparation vertices edges) h))
    have left := Separation.export_left_le vertices edges le
    rwa [Separation.export_flip] at left
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, (L.small s hs).1, rfl⟩
  · have upper : locationOrder (Separation.exportSeparation vertices edges '' L.members) ≤ k - 1 := by
      apply csSup_le'
      rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      change GraphMinor.Hypergraph.separationOrder
        (s.exportSeparation vertices edges).1 (s.exportSeparation vertices edges).2 ≤ k - 1
      rw [Separation.export_order]
      exact Nat.le_sub_one_of_lt (isolates.2.1 s hs)
    exact upper.trans_lt (Nat.sub_lt isolates.1 Nat.zero_lt_one)
  · rintro C D ⟨s, hs, eq⟩
    cases eq
    change GraphMinor.Hypergraph.separationOrder
      (s.exportSeparation vertices edges).1 (s.exportSeparation vertices edges).2 < k
    rw [Separation.export_order]
    exact isolates.2.1 s hs
  · rintro C D ⟨s, hs, eq⟩ theta' external upstream larger reversed A' B' distinction
    cases eq
    obtain ⟨d, hd, eq⟩ := distinction.1.1
    cases eq
    let T' := Tangle.importTangle vertices edges upstream
    have revNative : s.flip ∈ T'.family := by
      change s.flip.exportSeparation vertices edges ∈ external
      rwa [Separation.export_flip]
    have dRevNative : d.flip ∈ T'.family := by
      change d.flip.exportSeparation vertices edges ∈ external
      rw [Separation.export_flip]
      exact distinction.1.2
    have dDistinction : T.IsDistinction T' f d := by
      refine ⟨hd, dRevNative, fun q hq hq' => (compares d q).1 (distinction.2 ?_)⟩
      refine ⟨⟨q, hq, rfl⟩, ?_⟩
      change q.flip.exportSeparation vertices edges ∈ external at hq'
      rwa [Separation.export_flip] at hq'
    have lower := isolates.2.2 s hs T' larger revNative d dDistinction
    exact ⟨Separation.export_left_le vertices edges lower, Separation.export_right_le vertices edges lower⟩

end Tangle.Location

namespace EdgeTieBreaker

open Finset GraphMinor.GM20

private abbrev elementMap : Element G ↪ (A ⊕ B) := vertices.sumMap edges

private theorem zSet_exportSide (V : Finset (Fin G.vertices)) (E : Finset (Fin G.edges)) :
    zSet (exportSide vertices edges V E) = elementMap vertices edges '' (V.disjSum E : Set _) := by
  ext x
  constructor
  · rintro (⟨v, ⟨i, hi, rfl⟩, rfl⟩ | ⟨e, ⟨i, hi, rfl⟩, rfl⟩)
    · exact ⟨.inl i, Finset.inl_mem_disjSum.mpr hi, rfl⟩
    · exact ⟨.inr i, Finset.inr_mem_disjSum.mpr hi, rfl⟩
  · rintro ⟨(i | i), hi, rfl⟩
    · exact Or.inl ⟨vertices i, ⟨i, Finset.inl_mem_disjSum.mp hi, rfl⟩, rfl⟩
    · exact Or.inr ⟨edges i, ⟨i, Finset.inr_mem_disjSum.mp hi, rfl⟩, rfl⟩

private theorem zSet_exportGraph :
    zSet (G.exportHypergraph vertices edges) = Set.range (elementMap vertices edges) := by
  ext x
  constructor
  · rintro (⟨v, ⟨i, rfl⟩, rfl⟩ | ⟨e, ⟨i, rfl⟩, rfl⟩)
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr i, rfl⟩
  · rintro ⟨(i | i), rfl⟩
    · exact Or.inl ⟨vertices i, Set.mem_range_self _, rfl⟩
    · exact Or.inr ⟨edges i, Set.mem_range_self _, rfl⟩

private noncomputable def extendWeight (w : Element G → ℝ) (x : A ⊕ B) : ℝ := by
  classical
  exact if h : x ∈ Set.range (elementMap vertices edges) then w h.choose else 0

private theorem extendWeight_apply (w : Element G → ℝ) (i : Element G) :
    extendWeight vertices edges w ((elementMap vertices edges) i) = w i := by
  classical
  let present : (elementMap vertices edges) i ∈ Set.range (elementMap vertices edges) := Set.mem_range_self _
  change (if h : (elementMap vertices edges) i ∈ Set.range (elementMap vertices edges)
    then w h.choose else 0) = w i
  rw [dite_eq_left present, (elementMap vertices edges).injective present.choose_spec]

private theorem weight_exported (w : Element G → ℝ) (S : Finset (Element G)) :
    GM20.weight (G.exportHypergraph vertices edges) (extendWeight vertices edges w)
      ((elementMap vertices edges) '' (S : Set _)) = ∑ x ∈ S, w x := by
  have sub : (elementMap vertices edges) '' (S : Set _) ⊆ zSet (G.exportHypergraph vertices edges) := by
    rw [zSet_exportGraph]
    exact Set.image_subset_range _ _
  rw [GM20.weight, Set.inter_eq_left.mpr sub, ← Finset.coe_map, finsum_mem_coe_finset, Finset.sum_map]
  exact sum_congr rfl fun x _ => extendWeight_apply vertices edges w x

private theorem overlap_eq_boundary (s : Separation G) :
    left s ∩ right s = s.boundary.map Function.Embedding.inl := by
  ext (v | e) <;> simp [left, right, Separation.boundary]

private theorem edgeBasedTriple_eq (w : Element G → ℝ) (s : Separation G) :
    edgeBasedTriple (G.exportHypergraph vertices edges) (extendWeight vertices edges w)
      (s.exportSeparation vertices edges).1 (s.exportSeparation vertices edges).2 =
    toLex ((s.order : ℝ), toLex
      (∑ x ∈ univ \ left s, w x, ∑ x ∈ left s ∩ right s, w x)) := by
  have outside : zSet (G.exportHypergraph vertices edges) \ zSet (s.exportSeparation vertices edges).1 =
      (elementMap vertices edges) '' ((↑(univ \ left s) : Set (Element G))) := by
    change zSet (G.exportHypergraph vertices edges) \ zSet (exportSide vertices edges s.leftVertices s.leftEdges) = _
    rw [zSet_exportGraph, zSet_exportSide, Finset.coe_sdiff, Finset.coe_univ,
      Set.image_sdiff (elementMap vertices edges).injective, Set.image_univ]
    rfl
  have inside : Sum.inl '' ((s.exportSeparation vertices edges).1 ∩ (s.exportSeparation vertices edges).2).vertexSet =
      (elementMap vertices edges) '' ((↑(left s ∩ right s) : Set (Element G))) := by
    change Sum.inl '' ((vertices '' (s.leftVertices : Set _)) ∩ vertices '' (s.rightVertices : Set _)) = _
    rw [← Set.image_inter vertices.injective, ← Finset.coe_inter, overlap_eq_boundary, Finset.coe_map,
      Set.image_image, Set.image_image]
    rfl
  unfold edgeBasedTriple
  rw [Separation.export_order, outside, inside, weight_exported, weight_exported]

private theorem edgeBasedLam_eq (w : Element G → ℝ) (f : Fin G.edges) (s : Separation G) :
    edgeBasedLam (G.exportHypergraph vertices edges) (edges f) (extendWeight vertices edges w)
      (s.exportSeparation vertices edges) = realScore w f s := by
  classical
  have membership : edges f ∈ (s.exportSeparation vertices edges).1.edgeSet ↔ f ∈ s.leftEdges := by
    change edges f ∈ edges '' (s.leftEdges : Set _) ↔ _
    exact ⟨fun ⟨i, hi, eq⟩ => edges.injective eq ▸ hi, fun hf => ⟨f, hf, rfl⟩⟩
  unfold edgeBasedLam
  rw [if_congr membership rfl rfl]
  by_cases hf : f ∈ s.leftEdges
  · rw [ite_eq_left hf, edgeBasedTriple_eq]
    simp [realScore, markedSide, hf]
  · rw [ite_eq_right hf]
    change edgeBasedTriple (G.exportHypergraph vertices edges) (extendWeight vertices edges w)
      ((s.exportSeparation vertices edges).2, (s.exportSeparation vertices edges).1).1
      ((s.exportSeparation vertices edges).2, (s.exportSeparation vertices edges).1).2 = _
    rw [← Separation.export_flip, edgeBasedTriple_eq, Separation.order_flip]
    have leftFlip : left s.flip = right s := rfl
    have rightFlip : right s.flip = left s := by
      rw [← show left s.flip.flip = right s.flip from rfl, Separation.flip_flip]
    rw [leftFlip, rightFlip, Finset.inter_comm (right s) (left s)]
    simp [realScore, markedSide, hf]

/-- Choose an actual Graph Minors XX edge-based tie-breaker on the
exported graph having the same order as the native one. -/
theorem exists_exported_edgeBased (f : Fin G.edges) :
    ∃ lam : Hypergraph A B × Hypergraph A B → ℝ ×ₗ (ℝ ×ₗ ℝ),
      GM20.IsEdgeBased (G.exportHypergraph vertices edges) lam ∧
      ∀ s t : Separation G,
        lam (s.exportSeparation vertices edges) ≤ lam (t.exportSeparation vertices edges) ↔
          EdgeTieBreaker.score f s ≤ EdgeTieBreaker.score f t := by
  obtain ⟨w, positive, independent, compares⟩ := exists_independent_real_score G
  let lam := edgeBasedLam (G.exportHypergraph vertices edges) (edges f) (extendWeight vertices edges w)
  refine ⟨lam, ⟨edges f, extendWeight vertices edges w, Set.mem_range_self _, ⟨?_, ?_⟩, fun _ _ _ => rfl⟩, ?_⟩
  · intro x hx
    rw [zSet_exportGraph] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [extendWeight_apply]
    exact positive i
  · have eq := zSet_exportGraph vertices edges
    let e := (Equiv.ofInjective (elementMap vertices edges) (elementMap vertices edges).injective).trans
      (Equiv.subtypeEquivProp (congrArg (fun s : Set (A ⊕ B) => fun x => x ∈ s) eq.symm))
    have onImage (i : zSet (G.exportHypergraph vertices edges)) :
        (elementMap vertices edges) (e.symm i) = i.val := by
      have same := congrArg Subtype.val (e.apply_symm_apply i)
      exact same
    have hw := independent.comp e.symm e.symm.injective
    change LinearIndependent ℚ (extendWeight vertices edges w ∘
      (Subtype.val : zSet (G.exportHypergraph vertices edges) → A ⊕ B))
    suffices (extendWeight vertices edges w ∘ Subtype.val : zSet (G.exportHypergraph vertices edges) → ℝ) =
        w ∘ e.symm by rw [this]; exact hw
    funext x
    change extendWeight vertices edges w x.val = w (e.symm x)
    rw [← onImage x, extendWeight_apply]
  · intro s t
    change edgeBasedLam _ _ _ (s.exportSeparation vertices edges) ≤
      edgeBasedLam _ _ _ (t.exportSeparation vertices edges) ↔ _
    rw [edgeBasedLam_eq, edgeBasedLam_eq]
    exact compares f s t

end EdgeTieBreaker

end ImmersionAssembly.RobertsonSeymour
