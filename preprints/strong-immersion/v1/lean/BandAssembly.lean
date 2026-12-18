import Multigraph

namespace ImmersionAssembly.Multigraph

variable {V E W F : Type*} {G : Multigraph V E} {H : Multigraph W F}

/-- The continuation between the two prescribed outer cut edges of a skipped
band. The middle may be empty when its endpoints coincide. -/
structure BandBridge (H : Multigraph W F) (B : Set W) (u v : W) where
  entry : F
  exit : F
  left : W
  right : W
  middle : Set F
  enters : H.Joins entry u left
  exits : H.Joins exit right v
  left_avoids : left ∉ B
  right_avoids : right ∉ B
  connects : H.Reaches middle left right
  avoids : ∀ ⦃e x⦄, e ∈ middle → x ∈ B → ¬ H.Incident e x

namespace BandBridge

variable {B : Set W} {u v : W}

/-- Join the prescribed outer edges to the middle continuation. The two
prescribed edges remain the first and last edges after path extraction. -/
def route (c : H.BandBridge B u v) (hne : u ≠ v) : H.Route B u v where
  distinct := hne
  edges := {c.entry} ∪ c.middle ∪ {c.exit}
  first := c.entry
  last := c.exit
  first_mem := Or.inl (Or.inl rfl)
  last_mem := Or.inr rfl
  first_inc := c.enters.left
  last_inc := c.exits.right
  reaches := by
    let used : Set F := {c.entry} ∪ c.middle ∪ {c.exit}
    have start : H.Reaches used u c.left := Reaches.single (Or.inl (Or.inl rfl)) c.enters
    have finish : H.Reaches used c.right v := Reaches.single (Or.inr rfl) c.exits
    exact start.trans ((c.connects.mono (T := used) (fun _ hm => Or.inl (Or.inr hm))).trans finish)
  contacts := by
    intro e x he hx hi
    rcases he with (he | he) | he
    · obtain rfl := Set.mem_singleton_iff.mp he
      exact Or.inl ⟨(c.enters.incident_iff.mp hi).resolve_right (fun h => c.left_avoids (h ▸ hx)), rfl⟩
    · exact (c.avoids he hx hi).elim
    · obtain rfl := Set.mem_singleton_iff.mp he
      exact Or.inr ⟨(c.exits.incident_iff.mp hi).resolve_left (fun h => c.right_avoids (h ▸ hx)), rfl⟩

end BandBridge

/-- A route for an edge internal to a half-band avoids all host cut edges.
In the consolidated host half-band those edges are exactly the edges at
the image of the artificial vertex. -/
theorem Immersion.internal_route_avoids_cut (f : G.Immersion H) {e : E} {artificial : V}
    (inside : ¬ G.Incident e artificial) :
    Disjoint (f.route e).edges {a | H.Incident a (f.vertex artificial)} := by
  rw [Set.disjoint_left]
  exact fun _ used cutEdge => inside (f.incident_of_contact used cutEdge)

/-- Assemble the routes in a skipped host interval from Lemma 5.6. Routes
retained in the two outer halves use their own regions. A crossing route
uses one edge from each outer cut and its own middle continuation. -/
noncomputable def joinBand
    (hG : G.Loopless) (φ : V ↪ W) (crossing : Set E)
    (kept : ∀ e, e ∉ crossing → H.Route (Set.range φ) (φ (G.tail e)) (φ (G.head e)))
    (bridge : ∀ e, e ∈ crossing → H.BandBridge (Set.range φ) (φ (G.tail e)) (φ (G.head e)))
    (keepEdges leftCut middle rightCut : Set F)
    (kept_inside : ∀ e h, (kept e h).edges ⊆ keepEdges)
    (entry_inside : ∀ e h, (bridge e h).entry ∈ leftCut)
    (middle_inside : ∀ e h, (bridge e h).middle ⊆ middle)
    (exit_inside : ∀ e h, (bridge e h).exit ∈ rightCut)
    (keep_separate : Disjoint keepEdges (leftCut ∪ middle ∪ rightCut))
    (left_separate : Disjoint leftCut (middle ∪ rightCut))
    (middle_separate : Disjoint middle rightCut)
    (kept_disjoint : ∀ e f (he : e ∉ crossing) (hf : f ∉ crossing), e ≠ f →
      Disjoint (kept e he).edges (kept f hf).edges)
    (entry_distinct : ∀ e f (he : e ∈ crossing) (hf : f ∈ crossing), e ≠ f →
      (bridge e he).entry ≠ (bridge f hf).entry)
    (exit_distinct : ∀ e f (he : e ∈ crossing) (hf : f ∈ crossing), e ≠ f →
      (bridge e he).exit ≠ (bridge f hf).exit)
    (middle_disjoint : ∀ e f (he : e ∈ crossing) (hf : f ∈ crossing), e ≠ f →
      Disjoint (bridge e he).middle (bridge f hf).middle) : G.Immersion H := by
  classical
  refine ⟨φ, fun e => if he : e ∈ crossing then (bridge e he).route (φ.injective.ne (hG e))
    else kept e he, ?_⟩
  have bridge_inside (e : E) (he : e ∈ crossing) :
      ({(bridge e he).entry} ∪ (bridge e he).middle ∪ {(bridge e he).exit} : Set F) ⊆
        leftCut ∪ middle ∪ rightCut := by
    rintro a ((ha | ha) | ha)
    · exact Or.inl (Or.inl ((Set.mem_singleton_iff.mp ha).symm ▸ entry_inside e he))
    · exact Or.inl (Or.inr (middle_inside e he ha))
    · exact Or.inr ((Set.mem_singleton_iff.mp ha).symm ▸ exit_inside e he)
  intro e f hef
  by_cases he : e ∈ crossing <;> by_cases hf : f ∈ crossing
  · rw [dif_pos he, dif_pos hf]
    change Disjoint ({(bridge e he).entry} ∪ (bridge e he).middle ∪ {(bridge e he).exit})
      ({(bridge f hf).entry} ∪ (bridge f hf).middle ∪ {(bridge f hf).exit})
    have entry (e : E) (he : e ∈ crossing) : ({(bridge e he).entry} : Set F) ⊆ leftCut :=
      Set.singleton_subset_iff.mpr (entry_inside e he)
    have exit (e : E) (he : e ∈ crossing) : ({(bridge e he).exit} : Set F) ⊆ rightCut :=
      Set.singleton_subset_iff.mpr (exit_inside e he)
    simp only [Set.disjoint_union_left, Set.disjoint_union_right]
    and_intros
    · exact Set.disjoint_singleton.mpr (entry_distinct e f he hf hef)
    · exact (left_separate.mono (entry f hf) (fun _ h => Or.inl (middle_inside e he h))).symm
    · exact (left_separate.mono (entry f hf) (fun _ h => Or.inr (exit e he h))).symm
    · exact left_separate.mono (entry e he) (fun _ h => Or.inl (middle_inside f hf h))
    · exact middle_disjoint e f he hf hef
    · exact (middle_separate.mono (middle_inside f hf) (exit e he)).symm
    · exact left_separate.mono (entry e he) (fun _ h => Or.inr (exit f hf h))
    · exact middle_separate.mono (middle_inside e he) (exit f hf)
    · exact Set.disjoint_singleton.mpr (exit_distinct e f he hf hef)
  · rw [dif_pos he, dif_neg hf]
    exact (keep_separate.mono (kept_inside f hf) (bridge_inside e he)).symm
  · rw [dif_neg he, dif_pos hf]
    exact keep_separate.mono (kept_inside e he) (bridge_inside f hf)
  · rw [dif_neg he, dif_neg hf]
    exact kept_disjoint e f he hf hef

end ImmersionAssembly.Multigraph
