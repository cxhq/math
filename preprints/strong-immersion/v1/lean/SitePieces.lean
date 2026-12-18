import ColouredSiteLine

namespace ImmersionAssembly.FiniteGraph.ColouredSiteLine

open Multigraph Multigraph.Layout Parts

universe u

variable {Q : Type u} [Preorder Q] {h w : ℕ} (a b : ColouredSiteLine Q h w)
  (i : Fin a.bands) (j : Fin b.bands)

/-- The left comparison of Section 6.4 in the cut-root representation.
The retained vertices preserve marks and raise labels, whose boundary roles
and wire colours are compared by equality in `fullDecoration` (H1). The root
is fixed, so an internal route stays in the retained shore. A route to the
root ends with a cut edge with matching tag, read at its physical far
endpoint (H2). The ordered comparison carries route disjointness, branch
contacts, and orders (H3). -/
abbrev LeftComparison :=
  CutTerminalComparison (a.run.leftDecoration i) (b.run.leftDecoration j) none none
    (fun e => a.run.cutTag i e.val) (fun e => b.run.cutTag j e.val)

/-- The right comparison of Section 6.4, with the complementary retained
shores. Read the cut route from its physical far endpoint towards the
retained endpoint, so its tagged cut edge comes first. -/
abbrev RightComparison :=
  CutTerminalComparison (a.run.rightDecoration i) (b.run.rightDecoration j) none none
    (fun e => a.run.cutTag i e.val) (fun e => b.run.cutTag j e.val)

variable {a b i j}

/-- Lemma 6.5. Restore each half piece using its site's label inequality and
the band piece using both inequalities. The restored band decoration
preserves sites, bags, and wires of the same boundary and colour by its labels. -/
theorem comparePieces :
    (a.graph.decoration.label (a.layout.site (leftSite i)) ≤
        b.graph.decoration.label (b.layout.site (leftSite j)) →
      a.halfPiece i false ≤ b.halfPiece j false → Nonempty (a.LeftComparison b i j)) ∧
    (a.graph.decoration.label (a.layout.site (rightSite i)) ≤
        b.graph.decoration.label (b.layout.site (rightSite j)) →
      a.halfPiece i true ≤ b.halfPiece j true → Nonempty (a.RightComparison b i j)) ∧
    (a.graph.decoration.label (a.layout.site (leftSite i)) ≤
        b.graph.decoration.label (b.layout.site (leftSite j)) →
      a.graph.decoration.label (a.layout.site (rightSite i)) ≤
        b.graph.decoration.label (b.layout.site (rightSite j)) →
      a.fullPiece i ≤ b.fullPiece j →
      Nonempty (OrderedImmersion (a.run.fullDecoration i) (b.run.fullDecoration j))) :=
  ⟨compareHalf false, compareHalf true,
    fun left right fits => ⟨DecoratedRun.physicalFull (restoreBand left right fits)⟩⟩

end ImmersionAssembly.FiniteGraph.ColouredSiteLine
