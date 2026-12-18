import GraphParts

namespace ImmersionAssembly.Multigraph

variable {V E : Type*} {G : Multigraph V E}

/-- Consolidate the complement of `S` to a new root, retaining the identities
of every edge with an end in `S`. -/
noncomputable def plantVertex (S : Set V) (x : V) : Option S := by
  classical
  exact if hx : x ∈ S then some ⟨x, hx⟩ else none

def PlantEdge (G : Multigraph V E) (S : Set V) :=
  {e : E // G.tail e ∈ S ∨ G.head e ∈ S}

noncomputable def planted (G : Multigraph V E) (S : Set V) :
    Multigraph (Option S) (G.PlantEdge S) :=
  ⟨fun e => (plantVertex S (G.tail e.val), plantVertex S (G.head e.val))⟩

/-- Identify the new root with a vertex outside the retained shore. -/
def plantEmbedding {S : Set V} {r : V} (hr : r ∉ S) : Option S ↪ V where
  toFun := Option.elim' r Subtype.val
  inj' := by
    intro x y he
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y =>
        change r = y.val at he
        exact (hr (he.symm ▸ y.property)).elim
    | some x =>
      cases y with
      | none =>
        change x.val = r at he
        exact (hr (he ▸ x.property)).elim
      | some y => exact congrArg some (Subtype.ext he)

theorem plantEmbedding_range {S : Set V} {r : V} (hr : r ∉ S) :
    Set.range (plantEmbedding hr) = insert r S := by
  ext x
  constructor
  · rintro ⟨_|⟨v, hv⟩, rfl⟩
    · exact Set.mem_insert r S
    · exact Set.mem_insert_of_mem _ hv
  · intro hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ⟨none, rfl⟩
    · exact ⟨some ⟨x, hx⟩, rfl⟩

theorem plantEmbedding_apply_of_mem {S : Set V} {r x : V} (hr : r ∉ S) (hx : x ∈ S) :
    plantEmbedding hr (plantVertex S x) = x := by
  classical
  unfold plantVertex
  rw [dif_pos hx]
  rfl

theorem plantEmbedding_apply_of_notMem {S : Set V} {r x : V} (hr : r ∉ S) (hx : x ∉ S) :
    plantEmbedding hr (plantVertex S x) = r := by
  classical
  unfold plantVertex
  rw [dif_neg hx]
  rfl

/-- A grounding specifies the disjoint routes from the shore endpoints of
cut edges to the common exterior vertex. The shore vertices and the common
exterior vertex are the branch vertices for these routes. -/
structure CutGrounding (G : Multigraph V E) {S : Set V} {r : V} (hr : r ∉ S) where
  route : ∀ e : G.PlantEdge S, ¬ (G.tail e.val ∈ S ∧ G.head e.val ∈ S) →
    G.Route (Set.range (plantEmbedding hr))
      (plantEmbedding hr ((G.planted S).tail e)) (plantEmbedding hr ((G.planted S).head e))
  disjoint : ∀ e f (he : ¬ (G.tail e.val ∈ S ∧ G.head e.val ∈ S))
      (hf : ¬ (G.tail f.val ∈ S ∧ G.head f.val ∈ S)), e ≠ f →
    Disjoint (route e he).edges (route f hf).edges

namespace CutGrounding

variable {S : Set V} {r : V} {hr : r ∉ S} (ground : G.CutGrounding hr)

/-- No edge internal to the retained shore can be used by a grounding route.
Both its ends would have to be the single shore endpoint of the route. -/
theorem avoids_internal (hG : G.Loopless) (e : G.PlantEdge S)
    (he : ¬ (G.tail e.val ∈ S ∧ G.head e.val ∈ S))
    {f : E} (hf : f ∈ (ground.route e he).edges) (ht : G.tail f ∈ S) (hh : G.head f ∈ S) :
    False := by
  have branch {x : V} (hx : x ∈ S) : x ∈ Set.range (plantEmbedding hr) :=
    ⟨some ⟨x, hx⟩, rfl⟩
  have contact {x : V} (hx : x ∈ S) (hi : G.Incident f x) :
      x = plantEmbedding hr ((G.planted S).tail e) ∨ x = plantEmbedding hr ((G.planted S).head e) :=
    ((ground.route e he).contacts hf (branch hx) hi).imp And.left And.left
  have ct := contact ht (Or.inl rfl)
  have ch := contact hh (Or.inr rfl)
  rcases e.property with hin | hin
  · have hr' : plantEmbedding hr ((G.planted S).head e) = r :=
      plantEmbedding_apply_of_notMem hr (fun h => he ⟨hin, h⟩)
    rw [hr'] at ct ch
    exact hG f ((ct.resolve_right (fun h => hr (h ▸ ht))).trans
      (ch.resolve_right (fun h => hr (h ▸ hh))).symm)
  · have hr' : plantEmbedding hr ((G.planted S).tail e) = r :=
      plantEmbedding_apply_of_notMem hr (fun h => he ⟨h, hin⟩)
    rw [hr'] at ct ch
    exact hG f ((ct.resolve_left (fun h => hr (h ▸ ht))).trans
      (ch.resolve_left (fun h => hr (h ▸ hh))).symm)

/-- The retained side with its planted root strongly immerses in the original
graph via the grounding. This is the single-cut construction of Lemma 4.2. -/
noncomputable def immersion (hG : G.Loopless) : (G.planted S).Immersion G := by
  classical
  let route (e : G.PlantEdge S) :
      G.Route (Set.range (plantEmbedding hr))
        (plantEmbedding hr ((G.planted S).tail e)) (plantEmbedding hr ((G.planted S).head e)) :=
    if hi : G.tail e.val ∈ S ∧ G.head e.val ∈ S then
      (Route.single (e := e.val) (Or.inl ⟨rfl, rfl⟩) (hG e.val)).copy
        (plantEmbedding_apply_of_mem hr hi.1).symm (plantEmbedding_apply_of_mem hr hi.2).symm
    else ground.route e hi
  have internal_edges (e : G.PlantEdge S) (hi : G.tail e.val ∈ S ∧ G.head e.val ∈ S) :
      (route e).edges = {e.val} := by
    dsimp only [route]
    rw [dif_pos hi, Route.copy_edges]
    rfl
  have external_edges (e : G.PlantEdge S) (hi : ¬ (G.tail e.val ∈ S ∧ G.head e.val ∈ S)) :
      (route e).edges = (ground.route e hi).edges := by
    dsimp only [route]
    rw [dif_neg hi]
  refine ⟨plantEmbedding hr, route, ?_⟩
  intro e f hef
  by_cases he : G.tail e.val ∈ S ∧ G.head e.val ∈ S <;>
    by_cases hf : G.tail f.val ∈ S ∧ G.head f.val ∈ S
  · rw [internal_edges e he, internal_edges f hf, Set.disjoint_singleton]
    exact fun h => hef (Subtype.ext h)
  · rw [internal_edges e he, external_edges f hf, Set.disjoint_singleton_left]
    exact fun h => ground.avoids_internal hG f hf h he.1 he.2
  · rw [external_edges e he, internal_edges f hf, Set.disjoint_singleton_right]
    exact fun h => ground.avoids_internal hG e he h hf.1 hf.2
  · rw [external_edges e he, external_edges f hf]
    exact ground.disjoint e f he hf hef

end CutGrounding
end ImmersionAssembly.Multigraph
