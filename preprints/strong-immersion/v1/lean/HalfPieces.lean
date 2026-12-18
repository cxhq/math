import SitePieceDefinitions
import CutStubRestoration

namespace ImmersionAssembly.Multigraph

open FiniteGraph

noncomputable section

variable {V E Q T : Type*} [Finite V] [Finite E]
  (G : Multigraph V E) (S : Set V) (x : S)

abbrev cutSplit := (G.planted S).splitOff {none}

def retainedSite : (G.planted S).SplitVertex {none} := .inl ⟨some x, Option.some_ne_none _⟩

def retainedSiteName (side : Bool) : ({G.retainedSite S x} : Set ((G.planted S).SplitVertex {none})) ↪ Bool :=
  ⟨fun _ => side, fun a b _ => Subtype.ext (a.property.trans b.property.symm)⟩

/-- Split the cut root with individual cut-edge tags, then split the one
retained site with its side name. -/
def halfPieceDecoration (a : (G.planted S).Decoration Q) (tag : G.PlantEdge S → T) (side : Bool) :
    ((G.cutSplit S).splitOff {G.retainedSite S x}).Decoration ((Q ⊕ EqualityTag T) ⊕ EqualityTag Bool) :=
  (a.splitDecorationBy (fun p => tag p.val.1)).splitDecoration (G.retainedSiteName S x side)

omit [Finite V] [Finite E] in
theorem halfPieceBounded (a : (G.planted S).Decoration Q) (tag : G.PlantEdge S → T) (side : Bool)
    {D : ℕ} (bound : a.BoundedMarks D) : (G.halfPieceDecoration S x a tag side).BoundedMarks D :=
  (a.splitDecorationBy _).splitDecoration_bounded _ (a.splitDecorationBy_bounded _ bound)

omit [Finite V] [Finite E] in
theorem halfPieceLoopless (hl : (G.planted S).Loopless) :
    ((G.cutSplit S).splitOff {G.retainedSite S x}).Loopless :=
  splitOff_loopless (splitOff_loopless hl)

/-- Both kinds of stubs have degree one. Every retained non-site vertex
keeps its degree from the band, including all its cut incidences. -/
def numberedHalfPiece (a : (G.planted S).Decoration Q) (tag : G.PlantEdge S → T)
    (side : Bool) {D low : ℕ} (bound : a.BoundedMarks D) (hl : (G.planted S).Loopless)
    (wire : 1 ≤ low) (degree : ∀ y : S, y ≠ x → Nat.card {e // G.Incident e y.val} ≤ low) :
    {g : Decorated ((Q ⊕ EqualityTag T) ⊕ EqualityTag Bool) D // g.carrier ∈ boundedDegree low} := by
  let piece := (G.cutSplit S).splitOff {G.retainedSite S x}
  let loopless := G.halfPieceLoopless S x hl
  letI : Finite (G.PlantEdge S) :=
    inferInstanceAs (Finite {e : E // G.tail e ∈ S ∨ G.head e ∈ S})
  let names := piece.numberedRenaming loopless
  refine ⟨piece.numberedDecoration loopless (G.halfPieceDecoration S x a tag side)
    (G.halfPieceBounded S x a tag side bound), fun v => ?_⟩
  change (piece.numberedGraph loopless).degree v ≤ low
  obtain ⟨v', eq⟩ := names.vertex.surjective v
  rw [degree_eq_card, ← eq, names.degree_card]
  cases v' with
  | inr stub =>
    change Nat.card {e // ((G.cutSplit S).splitOff {G.retainedSite S x}).Incident e (.inr stub)} ≤ low
    rw [split_stub_degree]
    exact wire
  | inl v =>
    change Nat.card {e // ((G.cutSplit S).splitOff {G.retainedSite S x}).Incident e (.inl v)} ≤ low
    rw [split_kept_degree]
    obtain ⟨v, away⟩ := v
    cases v with
    | inr stub =>
      change Nat.card {e // ((G.planted S).splitOff {none}).Incident e (.inr stub)} ≤ low
      rw [split_stub_degree]
      exact wire
    | inl u =>
      obtain ⟨u, retained⟩ := u
      cases u with
      | none => exact (retained rfl).elim
      | some y =>
        change Nat.card {e // ((G.planted S).splitOff {none}).Incident e (.inl ⟨some y, retained⟩)} ≤ low
        rw [split_kept_degree, planted_shore_degree]
        exact degree y (fun h => away (by cases h; rfl))

variable {G S x} {W F : Type*} [Preorder Q] {H : Multigraph W F} {U : Set W} {y : U}
  {a : (G.planted S).Decoration Q} {b : (H.planted U).Decoration Q}
  {tag : G.PlantEdge S → T} {tag' : H.PlantEdge U → T} {side : Bool}

omit [Finite V] [Finite E] in
/-- A comparison of the two kinds of stubs gives the rooted comparison of
the retained shores. Cut edges have prescribed terminal tags, with the
rest of each route inside the shore. -/
theorem restoreHalfPiece (hl : (G.planted S).Loopless)
    (rootA : a.order none = none) (rootB : b.order none = none)
    (siteA : a.order (some x) = none) (siteB : b.order (some y) = none)
    (rootLabel : a.label none ≤ b.label none) (siteLabel : a.label (some x) ≤ b.label (some y))
    (comparison : OrderedImmersion (G.halfPieceDecoration S x a tag side)
      (H.halfPieceDecoration U y b tag' side)) :
    Nonempty (CutTerminalComparison a b none none tag tag') := by
  let u := G.retainedSite S x
  let v := H.retainedSite U y
  let names : ({u} : Set ((G.planted S).SplitVertex {none})) ≃
      ({v} : Set ((H.planted U).SplitVertex {none})) :=
    ⟨fun _ => ⟨v, rfl⟩, fun _ => ⟨u, rfl⟩,
      fun z => Subtype.ext z.property.symm, fun z => Subtype.ext z.property.symm⟩
  let da := a.splitDecorationBy (X := {none}) (fun p => tag p.val.1)
  let db := b.splitDecorationBy (X := {none}) (fun p => tag' p.val.1)
  have ha : da.order u = none := siteA
  have hb : db.order v = none := siteB
  have label : da.label u ≤ db.label v := Sum.inl_le_inl_iff.mpr siteLabel
  obtain ⟨c, _⟩ := restore_splitOff (splitOff_loopless hl)
    (fun z hz => (Set.mem_singleton_iff.mp hz).symm ▸ ha)
    (fun z hz => (Set.mem_singleton_iff.mp hz).symm ▸ hb) names
    (fun _ => rfl) (fun z => z.property.symm ▸ label) comparison
  exact restore_cutStubs hl rootA rootB tag tag' rootLabel c

end
end ImmersionAssembly.Multigraph
