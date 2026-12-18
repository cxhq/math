import Descent
import GraphParts
import Mathlib.Data.Fin.SuccPred

namespace ImmersionAssembly.Multigraph

variable {V E : Type*} (G : Multigraph V E) (c : V) {q : ℕ} (site : Fin q ↪ V)

/-- A family of edge-disjoint paths from a center to specified terminals.
Each path avoids all other terminals, and each terminal receives at most
`capacity` paths. Terminals unused by the family are allowed. -/
structure TerminalFan (size capacity : ℕ) where
  endpoint : Fin size → Fin q
  routes : ∀ i, G.Route (insert c (Set.range site)) c (site (endpoint i))
  disjoint : Pairwise (fun i j => Disjoint (routes i).edges (routes j).edges)
  capacity_le : ∀ j, (Finset.univ.filter (fun i => endpoint i = j)).card ≤ capacity

/-- A fan with the same prescribed number of paths to each terminal. -/
structure UniformTerminalFan (size : ℕ) where
  routes : ∀ i : Fin q × Fin size, G.Route (insert c (Set.range site)) c (site i.1)
  disjoint : Pairwise (fun i j => Disjoint (routes i).edges (routes j).edges)

namespace UniformTerminalFan

variable {G c site} {size : ℕ} (F : G.UniformTerminalFan c site size)

/-- Discard excess paths at each terminal. -/
def restrict {k : ℕ} (bound : k ≤ size) : G.UniformTerminalFan c site k where
  routes i := F.routes (i.1, Fin.castLE bound i.2)
  disjoint := fun _ _ h => F.disjoint (fun he =>
    h (Prod.ext (congrArg (fun x : Fin q × Fin size => x.1) he)
      (Fin.ext (congrArg (fun x : Fin q × Fin size => x.2.val) he))))

private noncomputable def port (i : Fin q) : {v : Fin q // v ≠ i} ≃ Fin (q - 1) := by
  classical
  apply Fintype.equivFinOfCardEq
  have size := Fintype.card_subtype_compl (p := fun v : Fin q => v = i)
  simpa only [Fintype.card_fin, Fintype.card_unique] using size

private noncomputable def arm : {p : Fin q × Fin q // p.1 ≠ p.2} ↪ Fin q × Fin (q - 1) where
  toFun e := (e.val.1, port e.val.1 ⟨e.val.2, e.property.symm⟩)
  inj' := by
    rintro ⟨⟨u, v⟩, uv⟩ ⟨⟨w, z⟩, wz⟩ he
    change (u, port u ⟨v, uv.symm⟩) = (w, port w ⟨z, wz.symm⟩) at he
    have same := congrArg Prod.fst he
    change u = w at same
    subst w
    exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val ((port u).injective (congrArg Prod.snd he))))

private noncomputable def leftArm (e : {p : Fin q × Fin q // p.1 < p.2}) : Fin q × Fin (q - 1) :=
  arm ⟨e.val, e.property.ne⟩

private noncomputable def rightArm (e : {p : Fin q × Fin q // p.1 < p.2}) : Fin q × Fin (q - 1) :=
  arm ⟨(e.val.2, e.val.1), e.property.ne.symm⟩

private theorem leftArm_injective : Function.Injective (leftArm (q := q)) :=
  fun _ _ eq => Subtype.ext (congrArg (fun x : {p : Fin q × Fin q // p.1 ≠ p.2} => x.val) (arm.injective eq))

private theorem rightArm_injective : Function.Injective (rightArm (q := q)) := by
  intro e f eq
  have swapped := congrArg Subtype.val (arm.injective eq)
  exact Subtype.ext (Prod.ext (congrArg Prod.snd swapped) (congrArg Prod.fst swapped))

private theorem leftArm_ne_rightArm (e f : {p : Fin q × Fin q // p.1 < p.2}) :
    leftArm e ≠ rightArm f := by
  intro eq
  have swapped := congrArg Subtype.val (arm.injective eq)
  have same : e.val.1 = f.val.2 := congrArg Prod.fst swapped
  have other : e.val.2 = f.val.1 := congrArg Prod.snd swapped
  exact e.property.asymm (same.symm ▸ other.symm ▸ f.property)

/-- Use the two distinct arms assigned to each clique edge, meeting at the
center. All terminals remain branch vertices of the final immersion. -/
noncomputable def clique (F : G.UniformTerminalFan c site (q - 1))
    (outside : c ∉ Set.range site) : (complete (Fin q)).Immersion G := by
  let route (e : {p : Fin q × Fin q // p.1 < p.2}) :
      G.Route (Set.range site) (site e.val.1) (site e.val.2) := by
    let a := F.routes (leftArm e)
    let b := F.routes (rightArm e)
    refine ⟨site.injective.ne e.property.ne, a.edges ∪ b.edges, a.last, b.last,
      Or.inl a.last_mem, Or.inr b.last_mem, a.last_inc, b.last_inc,
      (a.reaches.symm.mono Set.subset_union_left).trans (b.reaches.mono Set.subset_union_right), ?_⟩
    intro f v use branch incident
    rcases use with left | right
    · rcases a.contacts left (Set.mem_insert_of_mem _ branch) incident with first | last
      · exact (outside (first.1 ▸ branch)).elim
      · exact Or.inl last
    · rcases b.contacts right (Set.mem_insert_of_mem _ branch) incident with first | last
      · exact (outside (first.1 ▸ branch)).elim
      · exact Or.inr last
  refine ⟨site, route, ?_⟩
  intro e f different
  rw [Set.disjoint_left]
  intro a ae af
  rcases ae with lhs | lhs <;> rcases af with rhs | rhs
  · exact Set.disjoint_left.mp (F.disjoint (leftArm_injective.ne different)) lhs rhs
  · exact Set.disjoint_left.mp (F.disjoint (leftArm_ne_rightArm e f)) lhs rhs
  · exact Set.disjoint_left.mp (F.disjoint (leftArm_ne_rightArm f e).symm) lhs rhs
  · exact Set.disjoint_left.mp (F.disjoint (rightArm_injective.ne different)) lhs rhs

end UniformTerminalFan

namespace TerminalFan

variable {G c site} {size k : ℕ} (F : G.TerminalFan c site size k)

/-- If the sum of all terminal capacities is attained, each individual
terminal receives its full quota. -/
noncomputable def uniformOfFull (full : size = q * k) : G.UniformTerminalFan c site k := by
  classical
  let fiber (j : Fin q) := {i : Fin size // F.endpoint i = j}
  let names : (Fin size) ≃ Σ j : Fin q, fiber j :=
    { toFun := fun i => ⟨F.endpoint i, ⟨i, rfl⟩⟩
      invFun := fun p => p.2.val
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨j, i, hi⟩
        subst j
        rfl }
  have total : ∑ j : Fin q, Fintype.card (fiber j) = q * k := by
    rw [← Fintype.card_sigma, ← Fintype.card_congr names, Fintype.card_fin, full]
  have bound (j : Fin q) : Fintype.card (fiber j) ≤ k := by
    rw [Fintype.card_subtype]
    exact F.capacity_le j
  have exactQuota (j : Fin q) : Fintype.card (fiber j) = k := by
    by_contra unequal
    have strict := Finset.sum_lt_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin q))) => bound j)
      ⟨j, Finset.mem_univ _, lt_of_le_of_ne (bound j) unequal⟩
    rw [total, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at strict
    exact (lt_irrefl _ strict)
  let number (j : Fin q) : fiber j ≃ Fin k := Fintype.equivFinOfCardEq (exactQuota j)
  let pick (i : Fin q × Fin k) := ((number i.1).symm i.2).val
  have endpoint (i : Fin q × Fin k) : F.endpoint (pick i) = i.1 := ((number i.1).symm i.2).property
  have inj : Function.Injective pick := by
    rintro ⟨a, i⟩ ⟨b, j⟩ eq
    have same := (endpoint (a, i)).symm.trans ((congrArg F.endpoint eq).trans (endpoint (b, j)))
    change a = b at same
    subst b
    exact Prod.ext rfl ((number a).symm.injective (Subtype.ext eq))
  refine ⟨fun i => (F.routes (pick i)).copy rfl (congrArg site (endpoint i)), ?_⟩
  intro i j hij
  rw [Route.copy_edges, Route.copy_edges]
  exact F.disjoint (inj.ne hij)

end TerminalFan
end ImmersionAssembly.Multigraph

namespace ImmersionAssembly.FiniteGraph

open Multigraph

/-- The clique case of the multistar extraction used by Dvořák–Klimošová.
The uniform fan uses terminals from the input fan. -/
def CliqueMultistarExtraction (t k magnitude : ℕ) : Prop :=
  ∀ (G : FiniteGraph) (q : ℕ) (site : Fin q ↪ Fin G.vertices) (c : Fin G.vertices),
    c ∉ Set.range site → (∀ i, G.EdgeConnected k c (site i)) →
      Nonempty (G.graph.TerminalFan c site magnitude k) →
      ∃ ray : Fin t ↪ Fin q, Nonempty (G.graph.UniformTerminalFan c (ray.trans site) k)

end ImmersionAssembly.FiniteGraph
