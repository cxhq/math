import LoopRoutes

namespace ImmersionAssembly

open Multigraph

/-- A numbered finite undirected multigraph, with parallel edges and loops. -/
structure FiniteMultigraph where
  vertices : ℕ
  edges : ℕ
  graph : Multigraph (Fin vertices) (Fin edges)

namespace FiniteMultigraph

instance : Preorder FiniteMultigraph where
  le G H := G.graph.StrongImmersionWithLoops H.graph
  le_refl G := ⟨TrailImmersion.refl G.graph⟩
  le_trans _ _ _ h h' := ⟨h.some.trans h'.some⟩

end FiniteMultigraph
end ImmersionAssembly
