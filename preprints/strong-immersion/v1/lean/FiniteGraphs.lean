import Multigraph

namespace ImmersionAssembly

open Multigraph

namespace Multigraph

variable {V E W F : Type*}

def complete (W : Type*) [LT W] : Multigraph W {p : W × W // p.1 < p.2} :=
  ⟨Subtype.val⟩

namespace complete

variable [LinearOrder W]

/-- Orient the unique edge of a clique between two distinct vertices. -/
def edge (u v : W) (hne : u ≠ v) : {p : W × W // p.1 < p.2} :=
  if h : u < v then ⟨(u, v), h⟩ else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt h) hne.symm⟩

theorem joins_edge (u v : W) (hne : u ≠ v) :
    (complete W).Joins (edge u v hne) u v := by
  by_cases h : u < v
  · exact Or.inl (by simp [edge, h, complete, tail, head])
  · exact Or.inr (by simp [edge, h, complete, tail, head])

theorem loopless : (complete W).Loopless := fun e => ne_of_lt e.property

end complete

namespace Route

variable {G : Multigraph V E} {B : Set V} {u z v : V} {e f : E}

/-- A route through one private vertex, as in the clique construction. -/
def two (he : G.Joins e u z) (hf : G.Joins f z v) (hz : z ∉ B) (hne : u ≠ v) :
    G.Route B u v where
  distinct := hne
  edges := {e, f}
  first := e
  last := f
  first_mem := Set.mem_insert e _
  last_mem := Set.mem_insert_of_mem _ rfl
  first_inc := he.left
  last_inc := hf.right
  reaches := (Reaches.single (Set.mem_insert _ _) he).trans
    (Reaches.single (Set.mem_insert_of_mem _ rfl) hf)
  contacts := by
    intro a x ha hx hi
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · have hxu : x = u := (he.incident_iff.mp hi).resolve_right (fun h => hz (h ▸ hx))
      exact Or.inl ⟨hxu, rfl⟩
    · obtain rfl := Set.mem_singleton_iff.mp ha
      have hxv : x = v := (hf.incident_iff.mp hi).resolve_left (fun h => hz (h ▸ hx))
      exact Or.inr ⟨hxv, rfl⟩

end Route

/-- Each source edge uses its own private vertex of a clique. -/
def immerseInComplete [LinearOrder W] (G : Multigraph V E) (hl : G.Loopless) (i : V ⊕ E ↪ W) :
    G.Immersion (complete W) := by
  let φ : V ↪ W := (Function.Embedding.inl : V ↪ V ⊕ E).trans i
  have hne (v : V) (e : E) : φ v ≠ i (Sum.inr e) := fun h =>
    Sum.inl_ne_inr (i.injective h)
  let a (e : E) := complete.edge (φ (G.tail e)) (i (Sum.inr e)) (hne _ _)
  let b (e : E) := complete.edge (i (Sum.inr e)) (φ (G.head e)) (hne _ _).symm
  have ha (e : E) : (complete W).Joins (a e) (φ (G.tail e)) (i (Sum.inr e)) :=
    complete.joins_edge _ _ _
  have hb (e : E) : (complete W).Joins (b e) (i (Sum.inr e)) (φ (G.head e)) :=
    complete.joins_edge _ _ _
  have privateVertex (e : E) : i (Sum.inr e) ∉ Set.range φ := by
    rintro ⟨v, h⟩
    exact hne v e h
  refine ⟨φ, fun e => Route.two (ha e) (hb e) (privateVertex e) (φ.injective.ne (hl e)), ?_⟩
  intro e f hef
  rw [Set.disjoint_left]
  intro c hce hcf
  have incident (e : E) {c : _} (hc : c ∈ ({a e, b e} : Set _)) :
      (complete W).Incident c (i (Sum.inr e)) := by
    rcases Set.mem_insert_iff.mp hc with rfl | hc
    · exact (ha e).right
    · obtain rfl := Set.mem_singleton_iff.mp hc
      exact (hb e).left
  have hf := incident f hcf
  change c ∈ ({a e, b e} : Set _) at hce
  rcases Set.mem_insert_iff.mp hce with rfl | hce
  · rcases (ha e).incident_iff.mp hf with h | h
    · exact hne _ _ h.symm
    · exact hef (Sum.inr.inj (i.injective h.symm))
  · obtain rfl := Set.mem_singleton_iff.mp hce
    rcases (hb e).incident_iff.mp hf with h | h
    · exact hef (Sum.inr.inj (i.injective h.symm))
    · exact hne _ _ h.symm

end Multigraph

/-- A numbered finite loopless multigraph. Every finite loopless multigraph
has this form after numbering its vertices and edges. -/
structure FiniteGraph where
  vertices : ℕ
  edges : ℕ
  graph : Multigraph (Fin vertices) (Fin edges)
  loopless : graph.Loopless

namespace FiniteGraph

instance : Preorder FiniteGraph where
  le G H := G.graph.StrongImmersion H.graph
  le_refl G := ⟨Multigraph.Immersion.refl G.graph G.loopless⟩
  le_trans _ H _ f g := StrongImmersion.trans f g H.loopless

/-- The excluded class for the simple clique of order `t`. -/
def ExcludesClique (t : ℕ) (G : FiniteGraph) : Prop :=
  ¬ (complete (Fin t)).StrongImmersion G.graph

theorem immerseInClique (G : FiniteGraph) {t : ℕ} (ht : G.vertices + G.edges ≤ t) :
    G.graph.StrongImmersion (complete (Fin t)) := by
  classical
  have hc : Fintype.card (Fin G.vertices ⊕ Fin G.edges) ≤ Fintype.card (Fin t) := by
    simpa using ht
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨G.graph.immerseInComplete G.loopless i⟩

/-- The loopless part of Theorem 1.1 follows from the fixed-clique assertion.
The exclusion order is fixed using the first term of a putative bad sequence. -/
theorem wqo_of_fixed_clique
    (fixed : ∀ t ≥ 3, WellQuasiOrdered (fun G H : {G // ExcludesClique t G} =>
      G.val ≤ H.val)) :
    WellQuasiOrdered ((· ≤ ·) : FiniteGraph → FiniteGraph → Prop) := by
  classical
  intro sequence
  by_contra! bad
  let t := max 3 ((sequence 0).vertices + (sequence 0).edges)
  have first := (sequence 0).immerseInClique (le_max_right 3 _)
  have excludes (i : ℕ) : ExcludesClique t (sequence (i + 1)) := by
    intro hc
    exact bad 0 (i + 1) (by omega) (StrongImmersion.trans first hc complete.loopless)
  obtain ⟨i, j, hij, hle⟩ := fixed t (le_max_left 3 _)
    (fun i => ⟨sequence (i + 1), excludes i⟩)
  exact bad (i + 1) (j + 1) (by omega) hle

end FiniteGraph
end ImmersionAssembly
