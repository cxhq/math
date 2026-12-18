import PrintedTopLevel

open ImmersionAssembly

example : WellQuasiOrdered ((· ≤ ·) : FiniteMultigraph → FiniteMultigraph → Prop) :=
  ImmersionAssembly.FiniteMultigraph.wqo

#print axioms ImmersionAssembly.FiniteMultigraph.wqo
