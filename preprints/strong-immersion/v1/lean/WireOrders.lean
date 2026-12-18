import LayoutSuppression
import DecoratedGraphs

namespace ImmersionAssembly.Multigraph.Layout.Parts

variable {V E W F Q Q' : Type*} {n m : ℕ}
variable {G : Multigraph V E} {H : Multigraph W F}
variable (L : Parts V n) (M : Parts W m)

theorem suppressTarget_endEdge (hl : H.Loopless) (f : G.Immersion (M.wiredGraph H))
    (φ : V ↪ W) (hφ : ∀ x, f.vertex x = .inl (φ x)) (e : E) (x : V) :
    (M.suppressTarget H hl f φ hφ).endEdge e x = (f.endEdge e x).2.val := by
  classical
  unfold Immersion.endEdge
  by_cases side : G.tail e = x
  · rw [if_pos side, if_pos side]
    unfold suppressTarget
    dsimp only
    rw [M.suppressRoute_first]
    exact congrArg (fun s : M.Segment H => s.2.val) (Route.copy_first _ _ _)
  · rw [if_neg side, if_neg side]
    unfold suppressTarget
    dsimp only
    rw [M.suppressRoute_last]
    exact congrArg (fun s : M.Segment H => s.2.val) (Route.copy_last _ _ _)

/-- There is exactly one copy of a given original incidence after
subdivision, even when the edge occupies many bands. -/
theorem incident_segment_unique (hl : G.Loopless) {x : V} {s t : L.Segment G}
    (names : s.2.val = t.2.val)
    (hs : (L.wiredGraph G).Incident s (.inl x))
    (ht : (L.wiredGraph G).Incident t (.inl x)) : s = t := by
  obtain ⟨i, e, he⟩ := s
  obtain ⟨j, f, hf⟩ := t
  change e = f at names
  subst f
  change L.segmentTail G ⟨i, e, he⟩ = .inl x ∨ L.segmentHead G ⟨i, e, he⟩ = .inl x at hs
  change L.segmentTail G ⟨j, e, hf⟩ = .inl x ∨ L.segmentHead G ⟨j, e, hf⟩ = .inl x at ht
  have tailAt (i : Fin n) (h : L.occupies G i e)
      (eq : L.segmentTail G ⟨i, e, h⟩ = .inl x) :
      L.lower G e = x ∧ i.val = L.lo G e / 2 := by
    have right := h.1
    unfold segmentTail at eq
    split at eq
    · contradiction
    · rename_i bound
      change ¬ L.lo G e < 2 * i.val at bound
      exact ⟨Sum.inl.inj eq, by omega⟩
  have headAt (i : Fin n) (h : L.occupies G i e)
      (eq : L.segmentHead G ⟨i, e, h⟩ = .inl x) :
      L.upper G e = x ∧ i.val = (L.hi G e - 1) / 2 := by
    have left := h.2
    unfold segmentHead at eq
    split at eq
    · contradiction
    · rename_i bound
      change ¬ 2 * (i.val + 1) < L.hi G e at bound
      exact ⟨Sum.inl.inj eq, by omega⟩
  have distinct : L.lower G e ≠ L.upper G e := by
    intro eq
    apply hl e
    rcases L.oriented G e with ⟨tail, head⟩ | ⟨tail, head⟩
    · exact tail.trans (eq.trans head.symm)
    · exact tail.trans (eq.symm.trans head.symm)
  have equal : i = j := by
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · exact Fin.ext ((tailAt i he hs).2.trans (tailAt j hf ht).2.symm)
    · exact (distinct ((tailAt i he hs).1.trans (headAt j hf ht).1.symm)).elim
    · exact (distinct ((tailAt j hf ht).1.trans (headAt i he hs).1.symm)).elim
    · exact Fin.ext ((headAt i he hs).2.trans (headAt j hf ht).2.symm)
  subst j
  rfl

/-- Subdivide the ordered incidence lists along with the graph.
The wire labels can contain the slot, role and colour data of a layout. -/
noncomputable def subdividedDecoration (hl : G.Loopless) (d : G.Decoration Q)
    (label : L.WiredVertex G → Q') : (L.wiredGraph G).Decoration Q' where
  label := label
  order
    | .inl x => (d.order x).map (List.map (fun e => ((L.subdivision G hl).toImmersion hl).endEdge e x))
    | .inr _ => none
  valid x es eq := by
    cases x with
    | inr p => contradiction
    | inl x =>
      cases hd : d.order x with
      | none => simp [hd] at eq
      | some xs =>
        simp only [hd, Option.map_some, Option.some.injEq] at eq
        subst es
        let embed := (L.subdivision G hl).toImmersion hl
        have h := d.valid x xs hd
        refine ⟨h.1.map (fun e f eq => ?_), fun s => ?_⟩
        · exact (L.subdivision_endEdge_name G hl e x).symm.trans
            ((congrArg (fun s : L.Segment G => s.2.val) eq).trans (L.subdivision_endEdge_name G hl f x))
        · constructor
          · rintro hs
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
            exact (embed.endEdge_spec ((h.2 e).mp he)).2
          · intro hs
            let e := s.2.val
            have he := L.incident_original G hs
            apply List.mem_map.mpr
            refine ⟨e, (h.2 e).mpr he, ?_⟩
            exact L.incident_segment_unique hl (L.subdivision_endEdge_name G hl e x)
              (embed.endEdge_spec he).2 hs

theorem subdividedDecoration_bounded (hl : G.Loopless) (d : G.Decoration Q)
    (label : L.WiredVertex G → Q') {D : ℕ} (bound : d.BoundedMarks D) :
    (L.subdividedDecoration hl d label).BoundedMarks D := by
  rintro (x | p) es eq
  · cases h : d.order x with
    | none => simp [subdividedDecoration, h] at eq
    | some xs =>
      simp only [subdividedDecoration, h, Option.map_some, Option.some.injEq] at eq
      rw [← eq, List.length_map]
      exact bound x xs h
  · contradiction

theorem subdividedDecoration_order_project (hl : G.Loopless) (d : G.Decoration Q)
    (label : L.WiredVertex G → Q') (x : V) :
    ((L.subdividedDecoration hl d label).order (.inl x)).map
      (List.map (fun s : L.Segment G => s.2.val)) = d.order x := by
  cases h : d.order x <;> simp [subdividedDecoration, h, List.map_map,
    Function.comp_def, L.subdivision_endEdge_name]

variable [Preorder Q] [Preorder Q']
variable {a : G.Decoration Q} {b : H.Decoration Q}
variable {a' : (L.wiredGraph G).Decoration Q'} {b' : (M.wiredGraph H).Decoration Q'}

/-- Suppression of wires preserves the incidence orders of the original
vertices. The encoded source order uses the segment at each original
incidence; the encoded target order projects onto those same original
edge names. -/
noncomputable def ordered_reflection (hl : G.Loopless) (hh : H.Loopless)
    (comparison : OrderedImmersion a' b')
    (φ : V ↪ W) (original : ∀ x, comparison.vertex (.inl x) = .inl (φ x))
    (labels : ∀ x, a.label x ≤ b.label (φ x))
    (sourceOrder : ∀ x, a'.order (.inl x) = (a.order x).map
      (List.map (fun e => ((L.subdivision G hl).toImmersion hl).endEdge e x)))
    (targetOrder : ∀ x, (b'.order (.inl x)).map
      (List.map fun e => e.2.val) = b.order x) :
    OrderedImmersion a b := by
  let subdivision := (L.subdivision G hl).toImmersion hl
  let composed := subdivision.trans comparison.toImmersion (L.wired_loopless G hl)
  let suppressed := M.suppressTarget H hh composed φ original
  refine ⟨suppressed, labels, fun x => ?_⟩
  have preserved := comparison.orders (.inl x)
  rw [sourceOrder x, original x] at preserved
  have projected := congrArg (Option.map (List.map (fun e : M.Segment H => e.2.val))) preserved
  rw [targetOrder] at projected
  change (a.order x).map _ = b.order (φ x)
  rw [← projected, Option.map_map, Option.map_map]
  cases hx : a.order x with
  | none => rfl
  | some es =>
    simp only [Option.map_some, List.map_map, Function.comp_def, Option.some.injEq]
    apply List.map_congr_left
    intro e he
    have incidence := ((a.valid x es hx).2 e).mp he
    have endEdge := subdivision.trans_endEdge comparison.toImmersion (L.wired_loopless G hl) incidence
    exact (M.suppressTarget_endEdge hh composed φ original e x).trans
      (congrArg (fun s : M.Segment H => s.2.val) endEdge)

end ImmersionAssembly.Multigraph.Layout.Parts
