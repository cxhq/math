import StubSplitting
import NumberedConsolidation

namespace ImmersionAssembly.Multigraph

variable {V E I Q : Type*} (G : Multigraph V E) (endSite : I → Bool → V)

/-- Add one new internal vertex and two physical edges for each designated
two-edge path. The Boolean distinguishes the edges at its two ends. -/
def addTwoEdgePaths : Multigraph (V ⊕ I) (E ⊕ (I × Bool)) :=
  ⟨fun
    | .inl e => (.inl (G.tail e), .inl (G.head e))
    | .inr (i, end') => (.inl (endSite i end'), .inr i)⟩

theorem addTwoEdgePaths_loopless (hl : G.Loopless) : (G.addTwoEdgePaths endSite).Loopless := by
  intro e h
  cases e with
  | inl e => exact hl e (Sum.inl.inj h)
  | inr i => exact Sum.inl_ne_inr h

theorem addTwoEdgePaths_keptDegree [Finite E] [Finite I] (v : V) :
    Nat.card {e // G.Incident e v} ≤ Nat.card {e // (G.addTwoEdgePaths endSite).Incident e (.inl v)} := by
  let embed (e : {e // G.Incident e v}) : {e // (G.addTwoEdgePaths endSite).Incident e (.inl v)} :=
    ⟨.inl e.val, e.property.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩
  apply Nat.card_le_card_of_injective embed
  intro x y he
  exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val he))

theorem addTwoEdgePaths_degree_eq (v : V) (away : ∀ i t, endSite i t ≠ v) :
    Nat.card {e // (G.addTwoEdgePaths endSite).Incident e (.inl v)} = Nat.card {e // G.Incident e v} := by
  let embed (e : {e // G.Incident e v}) : {e // (G.addTwoEdgePaths endSite).Incident e (.inl v)} :=
    ⟨.inl e.val, e.property.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩
  apply (Nat.card_congr (Equiv.ofBijective embed ⟨?_, ?_⟩)).symm
  · intro x y he
    exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val he))
  · rintro ⟨e, he⟩
    cases e with
    | inl f => exact ⟨⟨f, he.imp Sum.inl.inj Sum.inl.inj⟩, rfl⟩
    | inr i =>
      exact he.elim (fun h => (away i.1 i.2 (Sum.inl.inj h)).elim)
        (fun h => (Sum.inr_ne_inl h).elim)

theorem addTwoEdgePaths_addedDegree (i : I) :
    Nat.card {e // (G.addTwoEdgePaths endSite).Incident e (.inr i)} = 2 := by
  have iff' (e : E ⊕ (I × Bool)) : (G.addTwoEdgePaths endSite).Incident e (.inr i) ↔
      ∃ t, e = .inr (i, t) := by
    cases e with
    | inl e =>
      exact iff_of_false (fun h => h.elim Sum.inl_ne_inr Sum.inl_ne_inr)
        (by rintro ⟨_, h⟩; cases h)
    | inr p =>
      refine ⟨fun h => ?_, ?_⟩
      · rcases p with ⟨j, t⟩
        have eq := h.resolve_left Sum.inl_ne_inr
        change Sum.inr j = Sum.inr i at eq
        obtain rfl := Sum.inr.inj eq
        exact ⟨t, rfl⟩
      · rintro ⟨t, ht⟩
        exact Or.inr (by rw [ht]; rfl)
  let embed (t : Bool) : {e // (G.addTwoEdgePaths endSite).Incident e (.inr i)} :=
    ⟨.inr (i, t), (iff' _).mpr ⟨t, rfl⟩⟩
  have inj : Function.Injective embed := fun _ _ h => congrArg Prod.snd (Sum.inr.inj (congrArg Subtype.val h))
  have surj : Function.Surjective embed := fun ⟨e, he⟩ => by
    obtain ⟨t, rfl⟩ := (iff' e).mp he
    exact ⟨t, rfl⟩
  simpa using (Nat.card_congr (Equiv.ofBijective embed ⟨inj, surj⟩)).symm

variable {G endSite}

def Decoration.addTwoEdgePaths (d : G.Decoration Q) (unmarked : ∀ i t, d.order (endSite i t) = none) :
    (G.addTwoEdgePaths endSite).Decoration (Q ⊕ EqualityTag PUnit.{1}) where
  label := Sum.elim (fun v => .inl (d.label v)) (fun _ => .inr ⟨⟨⟩⟩)
  order := Sum.elim (fun v => (d.order v).map (List.map Sum.inl)) (fun _ => none)
  valid := by
    rintro (v | i) es he
    · cases h : d.order v with
      | none => simp [h] at he
      | some old =>
        obtain rfl : old.map Sum.inl = es := by simpa [h] using he
        refine ⟨(d.valid v old h).1.map Sum.inl_injective, ?_⟩
        rintro (e | ⟨i, t⟩)
        · exact List.mem_map_of_injective Sum.inl_injective |>.trans
            (((d.valid v old h).2 e).trans ⟨fun he => he.imp (congrArg Sum.inl) (congrArg Sum.inl),
              fun he => he.imp Sum.inl.inj Sum.inl.inj⟩)
        · refine iff_of_false (by simp) ?_
          intro incident
          have eq := Sum.inl.inj (incident.resolve_right Sum.inr_ne_inl)
          have impossible : some old = none := h.symm.trans (eq ▸ unmarked i t)
          cases impossible
    · cases he

theorem Decoration.addTwoEdgePaths_bounded (d : G.Decoration Q) {D : ℕ} (hm : d.BoundedMarks D)
    (unmarked : ∀ i t, d.order (endSite i t) = none) :
    (d.addTwoEdgePaths unmarked).BoundedMarks D := by
  rintro (v | i) es he
  · cases h : d.order v with
    | none => simp [Decoration.addTwoEdgePaths, h] at he
    | some old =>
      obtain rfl : old.map Sum.inl = es := by simpa [Decoration.addTwoEdgePaths, h] using he
      exact (List.length_map _).trans_le (hm v old h)
  · cases he

section RemovePadding

variable {W F J : Type*} {H : Multigraph W F} {endSite' : J → Bool → W}
  [Finite I] [Finite J] [Preorder Q] {d : G.Decoration Q} {d' : H.Decoration Q}

/-- Equal numbers of added vertices ensure that every added host vertex
is a branch vertex. Routes of the old edges therefore use only old edges. -/
theorem removeTwoEdgePaths
    (unmarked : ∀ i t, d.order (endSite i t) = none)
    (unmarked' : ∀ j t, d'.order (endSite' j t) = none)
    (count : Nat.card I = Nat.card J)
    (c : OrderedImmersion (d.addTwoEdgePaths unmarked) (d'.addTwoEdgePaths unmarked')) :
    Nonempty (OrderedImmersion d d') := by
  have keep (v : V) : ∃ w : W, c.vertex (.inl v) = .inl w := by
    have lab := c.labels (.inl v)
    cases h : c.vertex (.inl v) with
    | inl w => exact ⟨w, rfl⟩
    | inr j => rw [h] at lab; exact (Sum.not_inl_le_inr lab).elim
  have add (i : I) : ∃ j : J, c.vertex (.inr i) = .inr j := by
    have lab := c.labels (.inr i)
    cases h : c.vertex (.inr i) with
    | inl w => rw [h] at lab; exact (Sum.not_inr_le_inl lab).elim
    | inr j => exact ⟨j, rfl⟩
  let embed : I ↪ J := ⟨fun i => (add i).choose, fun i j he => Sum.inr.inj
    (c.vertex.injective ((add i).choose_spec.trans ((congrArg Sum.inr he).trans (add j).choose_spec.symm)))⟩
  letI : Fintype I := Fintype.ofFinite I
  letI : Fintype J := Fintype.ofFinite J
  have size : Fintype.card I = Fintype.card J := by simpa only [Nat.card_eq_fintype_card] using count
  have surj := ((Fintype.bijective_iff_injective_and_card embed).mpr ⟨embed.injective, size⟩).2
  let vertex : V ↪ W := ⟨fun v => (keep v).choose, fun v w he => Sum.inl.inj
    (c.vertex.injective ((keep v).choose_spec.trans ((congrArg Sum.inl he).trans (keep w).choose_spec.symm)))⟩
  have keepEq (v : V) : c.vertex (.inl v) = .inl (vertex v) := (keep v).choose_spec
  have usesOld (e : E) (f : F ⊕ J × Bool) (hf : f ∈ (c.route (.inl e)).edges) :
      ∃ g : F, f = .inl g := by
    cases f with
    | inl g => exact ⟨g, rfl⟩
    | inr jt =>
      let j := jt.1
      obtain ⟨i, hi⟩ := surj j
      have branch : (Sum.inr j : W ⊕ J) ∈ Set.range c.vertex :=
        ⟨.inr i, (add i).choose_spec.trans (congrArg Sum.inr hi)⟩
      have incident : (H.addTwoEdgePaths endSite').Incident (.inr jt) (.inr j) := Or.inr rfl
      rcases (c.route (.inl e)).contacts hf branch incident with h | h
      · exact (Sum.inr_ne_inl (h.1.trans (keepEq (G.tail e)))).elim
      · exact (Sum.inr_ne_inl (h.1.trans (keepEq (G.head e)))).elim
  let route (e : E) : H.Route (Set.range vertex) (vertex (G.tail e)) (vertex (G.head e)) := by
    let cRoute := c.route (.inl e)
    let fs := (usesOld e cRoute.first cRoute.first_mem).choose
    let ls := (usesOld e cRoute.last cRoute.last_mem).choose
    have hfs : cRoute.first = .inl fs := (usesOld e cRoute.first cRoute.first_mem).choose_spec
    have hls : cRoute.last = .inl ls := (usesOld e cRoute.last cRoute.last_mem).choose_spec
    let used : Set F := Sum.inl ⁻¹' cRoute.edges
    have start : c.vertex ((G.addTwoEdgePaths endSite).tail (.inl e)) = .inl (vertex (G.tail e)) := keepEq _
    have finish : c.vertex ((G.addTwoEdgePaths endSite).head (.inl e)) = .inl (vertex (G.head e)) := keepEq _
    have reaches : H.Reaches used (vertex (G.tail e)) (vertex (G.head e)) := by
      have walk : (H.addTwoEdgePaths endSite').Reaches cRoute.edges
          (.inl (vertex (G.tail e))) (.inl (vertex (G.head e))) :=
        start ▸ finish ▸ cRoute.reaches
      let project : W ⊕ J → W := Sum.elim id (fun _ => vertex (G.tail e))
      apply walk.substitute project
      intro f hf
      obtain ⟨g, rfl⟩ := usesOld e f hf
      exact Reaches.single (e := g) hf (Or.inl ⟨rfl, rfl⟩)
    refine ⟨fun h => cRoute.distinct (start.trans ((congrArg Sum.inl h).trans finish.symm)),
      used, fs, ls, ?_, ?_, ?_, ?_, reaches, ?_⟩
    · exact (show Sum.inl fs ∈ cRoute.edges from hfs ▸ cRoute.first_mem)
    · exact (show Sum.inl ls ∈ cRoute.edges from hls ▸ cRoute.last_mem)
    · have h : (H.addTwoEdgePaths endSite').Incident (.inl fs) (.inl (vertex (G.tail e))) :=
        hfs ▸ start ▸ cRoute.first_inc
      exact h.imp Sum.inl.inj Sum.inl.inj
    · have h : (H.addTwoEdgePaths endSite').Incident (.inl ls) (.inl (vertex (G.head e))) :=
        hls ▸ finish ▸ cRoute.last_inc
      exact h.imp Sum.inl.inj Sum.inl.inj
    · rintro f w hf ⟨x, rfl⟩ hi
      have branch : (Sum.inl (vertex x) : W ⊕ J) ∈ Set.range c.vertex := ⟨.inl x, keepEq x⟩
      have incident : (H.addTwoEdgePaths endSite').Incident (.inl f) (.inl (vertex x)) :=
        hi.imp (congrArg Sum.inl) (congrArg Sum.inl)
      rcases cRoute.contacts hf branch incident with h | h
      · exact Or.inl ⟨Sum.inl.inj (h.1.trans start), Sum.inl.inj (h.2.trans hfs)⟩
      · exact Or.inr ⟨Sum.inl.inj (h.1.trans finish), Sum.inl.inj (h.2.trans hls)⟩
  let imm : G.Immersion H :=
    ⟨vertex, route, fun _ _ he => Set.disjoint_left.mpr fun _ hl hr =>
      Set.disjoint_left.mp (c.disjoint (Sum.inl_injective.ne he)) hl hr⟩
  have terminals (e : E) (v : V) : c.endEdge (.inl e) (.inl v) = .inl (imm.endEdge e v) := by
    unfold Immersion.endEdge
    by_cases h : G.tail e = v
    · have h' : (G.addTwoEdgePaths endSite).tail (.inl e) = .inl v := congrArg Sum.inl h
      rw [if_pos h, if_pos h']
      exact (usesOld e (c.route (.inl e)).first (c.route (.inl e)).first_mem).choose_spec
    · have h' : (G.addTwoEdgePaths endSite).tail (.inl e) ≠ .inl v := Sum.inl_injective.ne h
      rw [if_neg h, if_neg h']
      exact (usesOld e (c.route (.inl e)).last (c.route (.inl e)).last_mem).choose_spec
  refine ⟨⟨imm, ?_, ?_⟩⟩
  · intro v
    have lab := c.labels (.inl v)
    rw [keepEq] at lab
    exact Sum.inl_le_inl_iff.mp lab
  · intro v
    have ho := c.orders (.inl v)
    rw [keepEq] at ho
    change ((d.order v).map (List.map Sum.inl)).map (List.map fun e => c.endEdge e (.inl v)) =
      (d'.order (vertex v)).map (List.map Sum.inl) at ho
    rw [Option.map_map] at ho
    apply (Option.map_injective (List.map_injective_iff.mpr Sum.inl_injective))
    rw [Option.map_map, ← ho]
    simp only [Function.comp_def, List.map_map, terminals]

end RemovePadding

end ImmersionAssembly.Multigraph
