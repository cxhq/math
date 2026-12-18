import PrintedTopLevel

open ImmersionAssembly.FiniteGraph

universe u

example {t : ℕ} (ht : 3 ≤ t) : OrderedWQO.{u} {G | G.ExcludesClique t} :=
  ImmersionAssembly.FiniteGraph.ordered_fixed_clique ht

#print axioms ImmersionAssembly.FiniteGraph.ordered_fixed_clique
