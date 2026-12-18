import StubSplitting
import LayoutRunProfiles
import NumberedConsolidation
import BoundedDegree

namespace ImmersionAssembly.Multigraph.Layout.Parts

noncomputable section

variable {V E Q : Type*} [Finite V] [Fintype E] {n : ℕ} (L : Parts V n) (G : Multigraph V E) (i : Fin n)

/-- The two sites whose incidences become stubs of the band piece. -/
def bandSites : Set (L.bandVertices G i) := {L.bandLeftSite G i, L.bandRightSite G i}

def bandSiteNames : L.bandSites G i ≃ Bool := by
  classical
  let name (v : L.bandSites G i) := decide (v.val = L.bandRightSite G i)
  let find (right : Bool) : L.bandSites G i :=
    if right then ⟨L.bandRightSite G i, Or.inr rfl⟩ else ⟨L.bandLeftSite G i, Or.inl rfl⟩
  refine ⟨name, find, ?_, ?_⟩
  · intro v
    rcases v.property with left | right
    · have h : v.val ≠ L.bandRightSite G i := left.trans_ne (L.bandSites_distinct G i)
      change find (name v) = v
      rw [show name v = false from decide_eq_false h]
      exact Subtype.ext left.symm
    · change v.val = L.bandRightSite G i at right
      rw [show name v = true from decide_eq_true right]
      exact Subtype.ext right.symm
  · intro b
    cases b <;> simp [name, find, L.bandSites_distinct G i]

omit [Finite V] [Fintype E] in
@[simp] theorem bandSiteNames_symm_false :
    ((L.bandSiteNames G i).symm false).val = L.bandLeftSite G i := rfl

omit [Finite V] [Fintype E] in
@[simp] theorem bandSiteNames_symm_true :
    ((L.bandSiteNames G i).symm true).val = L.bandRightSite G i := rfl

variable {L G i}

/-- Number the band piece after splitting its two named sites. -/
def numberedBandPiece (hl : G.Loopless) (d : (L.bandGraph G i).Decoration Q) {D low : ℕ}
    (bound : d.BoundedMarks D) (wire : 1 ≤ low)
    (degree : ∀ v ∉ Set.range L.site, Nat.card {e // G.Incident e v} ≤ low) :
    {g : FiniteGraph.Decorated (Q ⊕ EqualityTag Bool) D // g.carrier ∈ FiniteGraph.boundedDegree low} := by
  let sites := L.bandSites G i
  let B := L.bandGraph G i
  let piece := B.splitOff sites
  let loopless := B.splitOff_loopless (X := sites) (L.bandGraph_loopless G i hl)
  let dec := d.splitDecoration (L.bandSiteNames G i).toEmbedding
  let numbered := piece.numberedDecoration loopless dec (d.splitDecoration_bounded _ bound)
  refine ⟨numbered, fun v => ?_⟩
  let names := piece.numberedRenaming loopless
  change (piece.numberedGraph loopless).degree v ≤ low
  obtain ⟨x, eq⟩ := names.vertex.surjective v
  rw [FiniteGraph.degree_eq_card, ← eq, names.degree_card]
  cases x with
  | inl v =>
    rw [B.split_kept_degree]
    exact L.band_degree_away G i wire degree v.val (fun he => v.property (Or.inl he))
      (fun he => v.property (Or.inr he))
  | inr p =>
    change Nat.card {e // (B.splitOff sites).Incident e (.inr p)} ≤ low
    rw [B.split_stub_degree]
    exact wire

variable (L G i)

/-- Cut a band into a half by giving every cut incidence a separate stub
labelled by its cut-edge colour, or by the ordinary tag. -/
def cutStubDecoration {S : Set (L.bandVertices G i)}
    (d : (L.bandGraph G i).Decoration Q) (root : Q) {T : Type*}
    (tag : L.BandEdge G i → T) :
    (((L.bandGraph G i).planted S).splitOff {none}).Decoration (Q ⊕ EqualityTag T) :=
  (d.plantWithRoot S root).splitDecorationBy (fun p => tag p.val.1.val)

omit [Finite V] [Fintype E] in
theorem cutStub_keptDegree (S : Set (L.bandVertices G i)) (x : S) :
    Nat.card {e // (((L.bandGraph G i).planted S).splitOff {none}).Incident e
      (.inl ⟨some x, Option.some_ne_none _⟩)} =
      Nat.card {e // (L.bandGraph G i).Incident e x.val} := by
  rw [split_kept_degree, planted_shore_degree]

end
end ImmersionAssembly.Multigraph.Layout.Parts
