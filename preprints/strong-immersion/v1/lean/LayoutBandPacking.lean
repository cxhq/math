import LayoutBandCut

namespace ImmersionAssembly.Multigraph.Layout.Parts

variable {V E : Type*} {n : ℕ} (L : Parts V n) (G : Multigraph V E) (i : Fin n)

/-- A crossing path certificate in the actual induced band. -/
structure BandCrossing where
  left : L.bandVertices G i
  right : L.bandVertices G i
  left_mem : left ∈ L.leftBoundary G i
  right_mem : right ∈ L.rightBoundary G i
  edges : Set (L.BandEdge G i)
  reaches : (L.bandGraph G i).Reaches edges left right

/-- The selected band's actual edge set, embedded in the subdivided layout. -/
def BandCrossing.segmentEdges (p : L.BandCrossing G i) : Set (L.Segment G) :=
  toSegment L G i '' p.edges

/-- Every crossing certificate of an induced band gives its walk in the layout. -/
theorem BandCrossing.segment_reaches (p : L.BandCrossing G i) :
    (L.wiredGraph G).Reaches (p.segmentEdges L G i) p.left.val p.right.val :=
  p.reaches.substitute Subtype.val (fun e he =>
    .single (e := toSegment L G i e) ⟨e, he, rfl⟩ (Or.inl ⟨rfl, rfl⟩))

/-- Pairwise edge-disjoint crossing paths on the original band identities. -/
structure BandPacking (I : Type*) where
  path : I → L.BandCrossing G i
  disjoint : Pairwise fun a b => Disjoint (path a).edges (path b).edges

def IsWire (v : L.bandVertices G i) : Prop :=
  ∃ w : L.Wire G, v.val = Sum.inr w

def BandPacking.CoversWires {I : Type*} (p : L.BandPacking G i I) : Prop :=
  (∀ v ∈ L.leftBoundary G i, L.IsWire G i v → ∃ j, (p.path j).left = v) ∧
  (∀ v ∈ L.rightBoundary G i, L.IsWire G i v → ∃ j, (p.path j).right = v)

end ImmersionAssembly.Multigraph.Layout.Parts
