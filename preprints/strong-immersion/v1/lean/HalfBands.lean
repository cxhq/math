import CutStubRestoration

namespace ImmersionAssembly.FiniteGraph

open Multigraph

universe u

/-- A decorated half-band records its artificial boundary vertex and the
tags of its cut edges. A tag on any other edge is immaterial. -/
structure HalfBand (Q T : Type*) (D : ℕ) where
  carrier : Decorated Q D
  artificial : Fin carrier.carrier.vertices
  cutTag : Fin carrier.carrier.edges → T

namespace HalfBand

variable {Q T : Type u} [Preorder Q] {D : ℕ}

instance : Preorder (HalfBand Q T D) where
  le a b := Nonempty (CutTerminalComparison a.carrier.decoration b.carrier.decoration
    a.artificial b.artificial a.cutTag b.cutTag)
  le_refl a := ⟨CutTerminalComparison.refl _ a.carrier.carrier.loopless a.artificial a.cutTag⟩
  le_trans _ b _ f g := ⟨f.some.trans g.some b.carrier.carrier.loopless⟩

end HalfBand
end ImmersionAssembly.FiniteGraph
