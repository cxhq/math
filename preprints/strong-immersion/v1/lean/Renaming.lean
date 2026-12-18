import DecoratedGraphs

namespace ImmersionAssembly.Multigraph

variable {V E W F : Type*} {G : Multigraph V E} {H : Multigraph W F}

/-- Change vertex and edge names while keeping the chosen orientation of
each edge. The orientations have no effect on the immersion relation. -/
structure Renaming (G : Multigraph V E) (H : Multigraph W F) where
  vertex : V ≃ W
  edge : E ≃ F
  tail : ∀ e, H.tail (edge e) = vertex (G.tail e)
  head : ∀ e, H.head (edge e) = vertex (G.head e)

namespace Renaming

variable (f : G.Renaming H)

def symm : H.Renaming G where
  vertex := f.vertex.symm
  edge := f.edge.symm
  tail e := by
    apply f.vertex.injective
    rw [Equiv.apply_symm_apply, ← f.tail, Equiv.apply_symm_apply]
  head e := by
    apply f.vertex.injective
    rw [Equiv.apply_symm_apply, ← f.head, Equiv.apply_symm_apply]

theorem incident_iff {e : E} {x : V} :
    H.Incident (f.edge e) (f.vertex x) ↔ G.Incident e x := by
  simp only [Incident, f.tail, f.head, Equiv.apply_eq_iff_eq]

theorem loopless (f : G.Renaming H) (hG : G.Loopless) : H.Loopless := by
  intro e he
  apply hG (f.edge.symm e)
  apply f.vertex.injective
  simpa only [← f.tail, ← f.head, Equiv.apply_symm_apply] using he

theorem reaches {u v : V} (h : G.Reaches Set.univ u v) :
    H.Reaches Set.univ (f.vertex u) (f.vertex v) := by
  apply h.substitute f.vertex
  intro e _
  exact Reaches.single (Set.mem_univ (f.edge e)) (Or.inl ⟨f.tail e, f.head e⟩)

def immersion (hG : G.Loopless) : G.Immersion H where
  vertex := f.vertex.toEmbedding
  route e := Route.single (e := f.edge e) (Or.inl ⟨f.tail e, f.head e⟩)
    (f.vertex.injective.ne (hG e))
  disjoint := fun _ _ h => Set.disjoint_singleton.mpr (f.edge.injective.ne h)

@[simp] theorem immersion_endEdge (hG : G.Loopless) (e : E) (v : V) :
    (f.immersion hG).endEdge e v = f.edge e := by
  classical
  unfold Immersion.endEdge
  split <;> rfl

variable {Q : Type*}

def decoration (d : G.Decoration Q) : H.Decoration Q where
  label w := d.label (f.vertex.symm w)
  order w := (d.order (f.vertex.symm w)).map (List.map f.edge)
  valid w es he := by
    cases hw : d.order (f.vertex.symm w) with
    | none => simp [hw] at he
    | some old =>
      simp only [hw, Option.map_some, Option.some.injEq] at he
      subst es
      obtain ⟨hd, hm⟩ := d.valid _ _ hw
      refine ⟨hd.map f.edge.injective, ?_⟩
      intro e
      constructor
      · intro he
        obtain ⟨a, ma, rfl⟩ := List.mem_map.mp he
        have incident := f.incident_iff.mpr ((hm a).mp ma)
        simpa only [Equiv.apply_symm_apply] using incident
      · intro he
        refine List.mem_map.mpr ⟨f.edge.symm e, (hm _).mpr ?_, f.edge.apply_symm_apply e⟩
        apply f.incident_iff.mp
        simpa only [Equiv.apply_symm_apply] using he

theorem boundedMarks {D : ℕ} {d : G.Decoration Q} (h : d.BoundedMarks D) :
    (f.decoration d).BoundedMarks D := by
  intro w es he
  cases hw : d.order (f.vertex.symm w) with
  | none => simp [decoration, hw] at he
  | some old =>
    simp only [decoration, hw, Option.map_some, Option.some.injEq] at he
    subst es
    simpa using h _ _ hw

noncomputable def ordered [Preorder Q] (hG : G.Loopless) (d : G.Decoration Q) :
    OrderedImmersion d (f.decoration d) where
  toImmersion := f.immersion hG
  labels := fun v => by simp [decoration, immersion]
  orders v := by
    change (d.order v).map _ = (d.order (f.vertex.symm (f.vertex v))).map (List.map f.edge)
    simp only [f.immersion_endEdge, Equiv.symm_apply_apply]

noncomputable def orderedSymm [Preorder Q] (hG : G.Loopless) (d : G.Decoration Q) :
    OrderedImmersion (f.decoration d) d where
  toImmersion := f.symm.immersion (f.loopless hG)
  labels := fun _ => le_rfl
  orders w := by
    change ((d.order (f.vertex.symm w)).map (List.map f.edge)).map
      (List.map (fun e => (f.symm.immersion (f.loopless hG)).endEdge e w)) = d.order (f.vertex.symm w)
    simp [Option.map_map, List.map_map, Function.comp_def, symm]

end Renaming

noncomputable def finiteNames (A : Type*) [Finite A] : A ≃ Fin (Nat.card A) := by
  letI := Fintype.ofFinite A
  exact Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm

def renamed (G : Multigraph V E) (vertices : V ≃ W) (edges : E ≃ F) : Multigraph W F :=
  ⟨fun e => (vertices (G.tail (edges.symm e)), vertices (G.head (edges.symm e)))⟩

def renameEquiv (G : Multigraph V E) (vertices : V ≃ W) (edges : E ≃ F) :
    G.Renaming (G.renamed vertices edges) where
  vertex := vertices
  edge := edges
  tail := fun e => by simp [renamed, tail]
  head := fun e => by simp [renamed, head]

noncomputable def numberedGraph (G : Multigraph V E) [Finite V] [Finite E]
    (hG : G.Loopless) : FiniteGraph where
  vertices := Nat.card V
  edges := Nat.card E
  graph := G.renamed (finiteNames V) (finiteNames E)
  loopless := (G.renameEquiv (finiteNames V) (finiteNames E)).loopless hG

noncomputable def numberedRenaming (G : Multigraph V E) [Finite V] [Finite E]
    (hG : G.Loopless) : G.Renaming (G.numberedGraph hG).graph :=
  G.renameEquiv (finiteNames V) (finiteNames E)

end ImmersionAssembly.Multigraph
