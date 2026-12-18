import DecoratedGraphs

namespace ImmersionAssembly.Multigraph

variable {V E W F Q : Type*} {G : Multigraph V E} {H : Multigraph W F}

/-- Marked collapse data on the transpose incidence hypergraphs.
A source edge is a vertex of the transpose, represented by a connected
set of host edges in the line graph. At each source vertex every host
incidence is assigned by the bijection supplied by the markings. -/
structure TransposeCollapse (G : Multigraph V E) (H : Multigraph W F) where
  vertex : V ↪ W
  cluster : E → Set F
  disjoint : Pairwise (fun e f => Disjoint (cluster e) (cluster f))
  connected : ∀ (e : E) (f g : cluster e),
    Relation.ReflTransGen (fun a b : cluster e =>
      ∃ x, H.Incident a.val x ∧ H.Incident b.val x) f g
  port : ∀ v, {e : E // G.Incident e v} ≃ {f : F // H.Incident f (vertex v)}
  assigned : ∀ v (e : {e : E // G.Incident e v}), (port v e).val ∈ cluster e.val

namespace TransposeCollapse

variable (c : G.TransposeCollapse H)

theorem reaches {e : E} (f g : c.cluster e) {x y : W}
    (hx : H.Incident f.val x) (hy : H.Incident g.val y) : H.Reaches (c.cluster e) x y := by
  have within (a : c.cluster e) {u v : W} (hu : H.Incident a.val u)
      (hv : H.Incident a.val v) : H.Reaches (c.cluster e) u v := by
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact (hu.symm.trans hv) ▸ Reaches.refl
    · exact Reaches.single a.property (Or.inl ⟨hu, hv⟩)
    · exact Reaches.single a.property (Or.inr ⟨hv, hu⟩)
    · exact (hu.symm.trans hv) ▸ Reaches.refl
  have allEnds (a : c.cluster e) (walk : Relation.ReflTransGen
      (fun a b : c.cluster e => ∃ z, H.Incident a.val z ∧ H.Incident b.val z) f a) :
      ∀ z, H.Incident a.val z → H.Reaches (c.cluster e) x z := by
    induction walk with
    | refl => exact fun _ => within f hx
    | tail _ step ih =>
      obtain ⟨z, ha, hb⟩ := step
      exact fun _ h => (ih z ha).trans (within _ hb h)
  exact allEnds g (c.connected e f g) y hy

/-- All host incidences are accounted for. A contact with a branch vertex
must be the unique edge assigned by the collapse at the source incidence. -/
theorem contact {e : E} {v : V} {f : F}
    (hf : f ∈ c.cluster e) (hv : H.Incident f (c.vertex v)) :
    ∃ h : G.Incident e v, (c.port v ⟨e, h⟩).val = f := by
  let source := (c.port v).symm ⟨f, hv⟩
  have port_eq : c.port v source = ⟨f, hv⟩ := Equiv.apply_symm_apply _ _
  have mem : f ∈ c.cluster source.val := by simpa only [port_eq] using c.assigned v source
  have eq : source.val = e :=
    by_contra (fun hn => Set.disjoint_left.mp (c.disjoint hn) mem hf)
  refine ⟨eq ▸ source.property, ?_⟩
  have src : (⟨e, eq ▸ source.property⟩ : {e // G.Incident e v}) = source :=
    Subtype.ext eq.symm
  exact congrArg Subtype.val (src ▸ port_eq)

/-- The graph-level reduction used in the proof of Lemma 3.1. -/
def immersion (hG : G.Loopless) : G.Immersion H where
  vertex := c.vertex
  route e :=
    let a := c.port (G.tail e) ⟨e, Or.inl rfl⟩
    let b := c.port (G.head e) ⟨e, Or.inr rfl⟩
    let ma : a.val ∈ c.cluster e := c.assigned (G.tail e) ⟨e, Or.inl rfl⟩
    let mb : b.val ∈ c.cluster e := c.assigned (G.head e) ⟨e, Or.inr rfl⟩
    { distinct := c.vertex.injective.ne (hG e)
      edges := c.cluster e
      first := a.val
      last := b.val
      first_mem := ma
      last_mem := mb
      first_inc := a.property
      last_inc := b.property
      reaches := c.reaches (e := e) ⟨a.val, ma⟩ ⟨b.val, mb⟩ a.property b.property
      contacts := by
        rintro f _ hf ⟨x, rfl⟩ hx
        obtain ⟨hi, hp⟩ := c.contact hf hx
        rcases hi with h | h
        · subst x
          exact Or.inl ⟨rfl, hp.symm⟩
        · subst x
          exact Or.inr ⟨rfl, hp.symm⟩ }
  disjoint := c.disjoint

theorem immersion_endEdge (hG : G.Loopless) {v : V} {e : E} (he : G.Incident e v) :
    (c.immersion hG).endEdge e v = (c.port v ⟨e, he⟩).val := by
  classical
  by_cases h : G.tail e = v
  · subst v
    unfold Immersion.endEdge
    exact if_pos rfl
  · obtain rfl := he.resolve_left h
    unfold Immersion.endEdge
    exact if_neg h

variable [Preorder Q] {a : G.Decoration Q} {b : H.Decoration Q}

/-- Transport labels, marks and ordered incidences through the transpose
reduction. The alignment relation is positional and retains parallel edges. -/
noncomputable def ordered (hG : G.Loopless)
    (label : ∀ v, a.label v ≤ b.label (c.vertex v))
    (align : ∀ v, Option.Rel
      (List.Forall₂ (fun e f => ∃ he : G.Incident e v, (c.port v ⟨e, he⟩).val = f))
      (a.order v) (b.order (c.vertex v))) : OrderedImmersion a b where
  toImmersion := c.immersion hG
  labels := label
  orders v := by
    have map_eq (xs : List E) (ys : List F)
        (h : List.Forall₂ (fun e f => ∃ he : G.Incident e v, (c.port v ⟨e, he⟩).val = f) xs ys) :
        xs.map (fun e => (c.immersion hG).endEdge e v) = ys := by
      induction h with
      | nil => rfl
      | cons h _ ih =>
        obtain ⟨he, h⟩ := h
        simp only [List.map_cons, c.immersion_endEdge hG he, h, ih]
    change (a.order v).map _ = b.order (c.vertex v)
    have related := align v
    generalize a.order v = left at related ⊢
    generalize b.order (c.vertex v) = right at related ⊢
    cases related with
    | none => rfl
    | some h => exact congrArg some (map_eq _ _ h)

end TransposeCollapse
end ImmersionAssembly.Multigraph
