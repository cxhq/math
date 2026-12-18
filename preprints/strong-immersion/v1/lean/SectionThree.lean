import OrderedWQOSlices
import RSCollapseWQO
import MinimalBadSequence
import GraphDegree
import WeightedPaths
import LoopRoutes

namespace ImmersionAssembly.Multigraph

/-- Lemma 2.1 combines the composition of strong immersions (with loops)
and the preservation of all ordered decorations under composition. -/
theorem composition {V E W F X I Q : Type*} [Preorder Q]
    {G : Multigraph V E} {H : Multigraph W F} {K : Multigraph X I} :
    (G.StrongImmersionWithLoops H → H.StrongImmersionWithLoops K → G.StrongImmersionWithLoops K) ∧
      (∀ (_ : H.Loopless) (a : G.Decoration Q) (b : H.Decoration Q) (c : K.Decoration Q),
        OrderedImmersion a b → OrderedImmersion b c → Nonempty (OrderedImmersion a c)) :=
  ⟨fun first second => ⟨first.some.trans second.some⟩, fun hl _ _ _ f g => ⟨f.trans g hl⟩⟩

end ImmersionAssembly.Multigraph

namespace ImmersionAssembly.FiniteGraph

universe u

/-- Lemma 3.4, at any threshold and with any bound on the marks. -/
theorem ordered_bounded_degree_below_threshold (h : ℕ) :
    OrderedWQO.{u} {G | ∀ v, G.degree v < h} := by
  let marked := MarkedHypergraph.markedTransposeWQO_of_collapseWQO MarkedHypergraph.collapseWQO.{u}
  apply (Decorated.ordered_bounded_degree_of_marked_transposes marked (h - 1)).mono
  intro G low v
  have bound := low v
  show G.degree v ≤ h - 1
  omega

end ImmersionAssembly.FiniteGraph
