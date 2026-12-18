import LayoutRunComparison

namespace ImmersionAssembly.FiniteGraph

open Multigraph Multigraph.Layout

universe u

/-- An actual nonempty run of a numbered decorated graph. The labels of its
bands can include finite boundary roles and wire numbers. -/
structure DecoratedRun (Q : Type u) (D d b : ℕ) where
  graph : FiniteGraph
  bands : ℕ
  length : ℕ
  positive : 0 < length
  layout : Parts (Fin graph.vertices) bands
  locate : Fin length ↪ Fin bands
  packing : Parts.PaintedRun (L := layout) (G := graph.graph) (b := b) locate
  decoration : (layout.wiredGraph graph.graph).Decoration Q
  bounded : decoration.BoundedMarks D
  wire : 1 ≤ d
  degree : ∀ v ∉ Set.range layout.site, Nat.card {e : Fin graph.edges // graph.graph.Incident e v} ≤ d
  label : ∀ i, layout.bandVertices graph.graph (locate i) → Q
  root : Q

namespace DecoratedRun

noncomputable section

variable {Q : Type u} {D d b : ℕ} (r : DecoratedRun Q D d b)

abbrev bandGraph (i : Fin r.length) := r.layout.bandGraph r.graph.graph (r.locate i)

abbrev fullDecoration (i : Fin r.length) :=
  r.layout.bandDecoration r.graph.graph (r.locate i) r.decoration (r.label i)

abbrev leftDecoration (i : Fin r.length) :=
  (r.fullDecoration i).plantWithRoot (r.packing.band i).shore r.root

abbrev rightDecoration (i : Fin r.length) :=
  (r.fullDecoration i).plantWithRoot (r.packing.band i).shoreᶜ r.root

abbrev cutTag (i : Fin r.length) (e : r.layout.BandEdge r.graph.graph (r.locate i)) :=
  (r.packing.band i).cutPaint (r.packing.paint i) e

/-- The full band with physical labels carried through numbering. -/
def fullBand (i : Fin r.length) : Decorated Q D :=
  r.layout.numberedBand r.graph.graph (r.locate i) r.graph.loopless (r.fullDecoration i)
    (r.layout.bandDecoration_bounded r.graph.graph (r.locate i) r.decoration (r.label i) r.bounded)

variable [Preorder Q] {r} {s : DecoratedRun Q D d b} {i : Fin r.length} {j : Fin s.length}

/-- Interpret a full-band comparison with the physical vertex and edge names. -/
def physicalFull (cmp : r.fullBand i ≤ s.fullBand j) : OrderedImmersion (r.fullDecoration i) (s.fullDecoration j) := by
  let rLoopless := r.layout.bandGraph_loopless r.graph.graph (r.locate i) r.graph.loopless
  let sLoopless := s.layout.bandGraph_loopless s.graph.graph (s.locate j) s.graph.loopless
  exact ((r.bandGraph i).numberedRenaming rLoopless).transportComparison
    ((s.bandGraph j).numberedRenaming sLoopless) rLoopless sLoopless cmp.some

end
end DecoratedRun
end ImmersionAssembly.FiniteGraph
