import ConsolidationExpansion

namespace ImmersionAssembly.Multigraph

variable {V E W F Q Q' : Type*} {G : Multigraph V E} {H : Multigraph W F}

/-- Restrict an incidence list to the edges named by the embedding. -/
noncomputable def restrictIncidences (edge : F ↪ E) (es : List E) : List F := by
  classical
  exact es.filterMap (fun e => if h : e ∈ Set.range edge then some h.choose else none)

@[simp] theorem mem_restrictIncidences (edge : F ↪ E) (es : List E) (f : F) :
    f ∈ restrictIncidences edge es ↔ edge f ∈ es := by
  classical
  unfold restrictIncidences
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hf⟩
    by_cases h : e ∈ Set.range edge
    · simp only [dif_pos h, Option.some.injEq] at hf
      exact hf ▸ (h.choose_spec.symm ▸ he)
    · simp [h] at hf
  · intro h
    let range : edge f ∈ Set.range edge := ⟨f, rfl⟩
    exact ⟨edge f, h, by
      rw [dif_pos range]
      exact congrArg some (edge.injective range.choose_spec)⟩

theorem restrictIncidences_project (edge : F ↪ E) (es : List E) :
    (restrictIncidences edge es).map edge =
      es.filter (fun e => @decide (e ∈ Set.range edge) (Classical.propDecidable _)) := by
  classical
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e ∈ Set.range edge
    · simp only [restrictIncidences, List.filterMap_cons, dif_pos h, List.map_cons]
      rw [h.choose_spec]
      simp only [List.filter_cons, decide_true, h, if_true]
      exact congrArg (List.cons e) ih
    · have drop : @decide (e ∈ Set.range edge) (Classical.propDecidable _) = false :=
        decide_eq_false h
      simpa only [restrictIncidences, List.filterMap_cons, dif_neg h, List.filter_cons, drop,
        Bool.false_eq_true, if_false] using ih

theorem restrictIncidences_nodup (edge : F ↪ E) {es : List E} (h : es.Nodup) :
    (restrictIncidences edge es).Nodup := by
  apply List.Nodup.of_map edge
  rw [restrictIncidences_project]
  exact h.filter _

theorem restrictIncidences_length (edge : F ↪ E) (es : List E) :
    (restrictIncidences edge es).length ≤ es.length := by
  rw [← List.length_map (f := edge) (as := restrictIncidences edge es), restrictIncidences_project]
  exact List.length_filter_le _ _

namespace Decoration

/-- Restrict the orders of a decoration through physical incidence names.
The caller supplies the labels of the resulting vertices. -/
noncomputable def pullback (d : G.Decoration Q) (vertex : W → V) (edge : F ↪ E)
    (incident : ∀ f w, H.Incident f w ↔ G.Incident (edge f) (vertex w))
    (label : W → Q') : H.Decoration Q' where
  label := label
  order w := (d.order (vertex w)).map (restrictIncidences edge)
  valid w es eq := by
    cases h : d.order (vertex w) with
    | none => simp [h] at eq
    | some old =>
      simp only [h, Option.map_some, Option.some.injEq] at eq
      subst es
      obtain ⟨hd, hm⟩ := d.valid _ _ h
      exact ⟨restrictIncidences_nodup edge hd,
        fun f => (mem_restrictIncidences edge old f).trans ((hm _).trans (incident f w).symm)⟩

theorem pullback_bounded (d : G.Decoration Q) (vertex : W → V) (edge : F ↪ E)
    (incident : ∀ f w, H.Incident f w ↔ G.Incident (edge f) (vertex w))
    (label : W → Q') {D : ℕ} (bound : d.BoundedMarks D) :
    (d.pullback vertex edge incident label).BoundedMarks D := by
  intro w es eq
  cases h : d.order (vertex w) with
  | none => simp [pullback, h] at eq
  | some old =>
    simp only [pullback, h, Option.map_some, Option.some.injEq] at eq
    rw [← eq]
    exact (restrictIncidences_length edge old).trans (bound _ _ h)

noncomputable def planted (d : G.Decoration Q) (S : Set V)
    (label : Option S → Q') : (G.planted S).Decoration Q' where
  label := label
  order
    | none => none
    | some x => (d.order x.val).map (restrictIncidences ⟨Subtype.val, Subtype.val_injective⟩)
  valid x es eq := by
    cases x with
    | none => contradiction
    | some v =>
      cases h : d.order v.val with
      | none => simp [h] at eq
      | some old =>
        simp only [h, Option.map_some, Option.some.injEq] at eq
        subst es
        obtain ⟨hd, hm⟩ := d.valid _ _ h
        exact ⟨restrictIncidences_nodup _ hd,
          fun f => (mem_restrictIncidences _ old f).trans ((hm _).trans Route.incident_some.symm)⟩

theorem planted_bounded (d : G.Decoration Q) (S : Set V)
    (label : Option S → Q') {D : ℕ} (bound : d.BoundedMarks D) :
    (d.planted S label).BoundedMarks D := by
  rintro (v | v) es eq
  · contradiction
  · cases h : d.order v.val with
    | none => simp [planted, h] at eq
    | some old =>
      simp only [planted, h, Option.map_some, Option.some.injEq] at eq
      rw [← eq]
      exact (restrictIncidences_length _ old).trans (bound _ _ h)

/-- Planting preserves every physical incidence at each retained vertex. -/
theorem planted_order_physical (d : G.Decoration Q) (S : Set V)
    (label : Option S → Q') (x : S) :
    ((d.planted S label).order (some x)).map (List.map Subtype.val) = d.order x.val := by
  classical
  let names : G.PlantEdge S ↪ E := ⟨Subtype.val, Subtype.val_injective⟩
  change ((d.order x.val).map (restrictIncidences names)).map (List.map names) = d.order x.val
  cases h : d.order x.val with
  | none => rfl
  | some es =>
    rw [Option.map_some, Option.map_some, restrictIncidences_project]
    apply congrArg some
    apply List.filter_eq_self.mpr
    intro e he
    have incident := (d.valid _ _ h).2 e |>.mp he
    exact decide_eq_true (show e ∈ Set.range names from
      ⟨⟨e, incident.elim (fun h => Or.inl (h.symm ▸ x.property))
        (fun h => Or.inr (h.symm ▸ x.property))⟩, rfl⟩)

end Decoration

variable {V E Q : Type*} {G : Multigraph V E}

@[implicit_reducible] noncomputable def plantEdgeFintype (G : Multigraph V E) [Finite E] (S : Set V) :
    Fintype (G.PlantEdge S) := by
  change Fintype {e // G.tail e ∈ S ∨ G.head e ∈ S}
  exact Fintype.ofFinite _

namespace Decoration

/-- Give the planted root an incidence order while retaining labels and
orders at the underlying shore vertices. -/
noncomputable def plantWithOrder (d : G.Decoration Q) (S : Set V) (q : Q)
    (order : List (G.PlantEdge S)) (valid : order.Nodup ∧ ∀ e, e ∈ order ↔ (G.planted S).Incident e none) :
    (G.planted S).Decoration Q where
  label := fun x => x.elim q (fun v => d.label v.val)
  order
    | none => some order
    | some v => (d.planted S (fun x => x.elim q (fun w => d.label w.val))).order (some v)
  valid v es he := by
    cases v with
    | none => exact (Option.some.inj he) ▸ valid
    | some v => exact (d.planted S (fun x => x.elim q (fun w => d.label w.val))).valid _ _ he

theorem plantWithOrder_bounded (d : G.Decoration Q) (S : Set V) (q : Q)
    (order : List (G.PlantEdge S)) (valid : order.Nodup ∧ ∀ e, e ∈ order ↔ (G.planted S).Incident e none)
    {D : ℕ} (bound : d.BoundedMarks D) (rootBound : order.length ≤ D) :
    (d.plantWithOrder S q order valid).BoundedMarks D := by
  intro v es he
  cases v with
  | none => exact (Option.some.inj he) ▸ rootBound
  | some v => exact d.planted_bounded S (fun x => x.elim q (fun w => d.label w.val)) bound (some v) es he

end Decoration

end ImmersionAssembly.Multigraph
