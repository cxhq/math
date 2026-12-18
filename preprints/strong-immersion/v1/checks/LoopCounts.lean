import LoopCounts

open ImmersionAssembly

example (fixed : ∀ t ≥ 3, FiniteGraph.OrderedWQO.{0} {G | G.ExcludesClique t}) :
    WellQuasiOrdered ((· ≤ ·) : FiniteMultigraph → FiniteMultigraph → Prop) :=
  ImmersionAssembly.FiniteMultigraph.wqo_of_loop_counts fixed

#print axioms ImmersionAssembly.FiniteMultigraph.wqo_of_loop_counts
