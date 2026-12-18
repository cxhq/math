import LoopRoutes
import EqualityLabels
import DecoratedGraphs

namespace ImmersionAssembly.Multigraph

variable {V E W F Q N : Type*} {G : Multigraph V E} {H : Multigraph W F}

/-- The two incidences of an edge have separate identities. -/
def incidenceVertex (G : Multigraph V E) (p : E × Bool) : V :=
  if p.2 then G.tail p.1 else G.head p.1

abbrev Stub (G : Multigraph V E) (X : Set V) := {p : E × Bool // G.incidenceVertex p ∈ X}
abbrev SplitVertex (G : Multigraph V E) (X : Set V) := ↥(Xᶜ : Set V) ⊕ G.Stub X

noncomputable def splitEnd (G : Multigraph V E) (X : Set V) (p : E × Bool) : G.SplitVertex X := by
  classical
  exact if hx : G.incidenceVertex p ∈ X then .inr ⟨p, hx⟩ else .inl ⟨G.incidenceVertex p, hx⟩

/-- Split off the named vertices, retaining one stub per incidence and
retaining all edge identities. -/
noncomputable def splitOff (G : Multigraph V E) (X : Set V) : Multigraph (G.SplitVertex X) E :=
  ⟨fun e => (G.splitEnd X (e, true), G.splitEnd X (e, false))⟩

def restoreStub (G : Multigraph V E) {X : Set V} : G.SplitVertex X → V :=
  Sum.elim Subtype.val (fun p => G.incidenceVertex p.val)

variable {X : Set V} {Y : Set W}

@[simp] theorem restore_splitEnd (p : E × Bool) : G.restoreStub (G.splitEnd X p) = G.incidenceVertex p := by
  classical
  unfold splitEnd
  split <;> rfl

theorem splitOff_loopless (hl : G.Loopless) : (G.splitOff X).Loopless := by
  intro e h
  exact hl e ((restore_splitEnd (e, true)).symm.trans
    ((congrArg G.restoreStub h).trans (restore_splitEnd (e, false))))

theorem splitEnd_inl {p : E × Bool} {v : ↥(Xᶜ : Set V)} :
    G.splitEnd X p = .inl v ↔ G.incidenceVertex p = v.val := by
  classical
  unfold splitEnd
  split
  · rename_i h
    exact ⟨fun he => (Sum.inr_ne_inl he).elim, fun he => (v.property (he ▸ h)).elim⟩
  · exact ⟨fun he => congrArg Subtype.val (Sum.inl.inj he),
      fun he => congrArg Sum.inl (Subtype.ext he)⟩

theorem split_stub_incident {e : E} {p : G.Stub X} (he : (G.splitOff X).Incident e (.inr p)) :
    e = p.val.1 := by
  classical
  have locate (q : E × Bool) (eq : G.splitEnd X q = .inr p) : q = p.val := by
    unfold splitEnd at eq
    split at eq
    · exact congrArg Subtype.val (Sum.inr.inj eq)
    · exact (Sum.inl_ne_inr eq).elim
  exact he.elim (fun h => congrArg Prod.fst (locate (e, true) h))
    (fun h => congrArg Prod.fst (locate (e, false) h))

/-- The only edge incident with a stub is its original physical edge. -/
theorem split_stub_incident_iff {e : E} (p : G.Stub X) :
    (G.splitOff X).Incident e (.inr p) ↔ e = p.val.1 := by
  constructor
  · exact split_stub_incident
  · intro h
    subst e
    classical
    obtain ⟨⟨a, b⟩, hp⟩ := p
    have eq : G.splitEnd X (a, b) = .inr ⟨(a, b), hp⟩ := by
      rw [splitEnd, dif_pos hp]
    cases b
    · exact Or.inr eq
    · exact Or.inl eq

theorem split_incident {e : E} {v : ↥(Xᶜ : Set V)} :
    (G.splitOff X).Incident e (.inl v) ↔ G.Incident e v.val := by
  change (G.splitEnd X (e, true) = .inl v ∨ G.splitEnd X (e, false) = .inl v) ↔ _
  rw [splitEnd_inl, splitEnd_inl]
  rfl

theorem split_stub_degree (p : G.Stub X) :
    Nat.card {e // (G.splitOff X).Incident e (.inr p)} = 1 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun _ : E => split_stub_incident_iff p))]
  simp

theorem split_kept_degree (v : ↥(Xᶜ : Set V)) :
    Nat.card {e // (G.splitOff X).Incident e (.inl v)} = Nat.card {e // G.Incident e v.val} :=
  Nat.card_congr (Equiv.subtypeEquivRight (fun _ => split_incident))

/-- An edge with both ends split becomes an isolated edge with two
different stubs, even when the two original ends are adjacent elsewhere. -/
theorem splitOff_edge_between_stubs (e : E) (ht : G.tail e ∈ X) (hh : G.head e ∈ X) :
    ∃ p q : G.Stub X, p ≠ q ∧ (G.splitOff X).Joins e (.inr p) (.inr q) ∧
      (∀ f, (G.splitOff X).Incident f (.inr p) ↔ f = e) ∧
      (∀ f, (G.splitOff X).Incident f (.inr q) ↔ f = e) := by
  classical
  let p : G.Stub X := ⟨(e, true), by simpa [incidenceVertex] using ht⟩
  let q : G.Stub X := ⟨(e, false), by simpa [incidenceVertex] using hh⟩
  refine ⟨p, q, fun eq => Bool.noConfusion (congrArg (fun r : G.Stub X => r.val.2) eq),
    Or.inl ⟨?_, ?_⟩, fun _ => split_stub_incident_iff p, fun _ => split_stub_incident_iff q⟩
  · exact dif_pos p.property
  · exact dif_pos q.property

def Decoration.splitDecorationBy (d : G.Decoration Q) (tag : G.Stub X → N) :
    (G.splitOff X).Decoration (Q ⊕ EqualityTag N) where
  label
    | .inl v => .inl (d.label v.val)
    | .inr p => .inr ⟨tag p⟩
  order
    | .inl v => d.order v.val
    | .inr _ => none
  valid
    | .inl v, es, he => ⟨(d.valid _ es he).1, fun e => ((d.valid _ es he).2 e).trans split_incident.symm⟩
    | .inr _, _, he => by cases he

def Decoration.splitDecoration (d : G.Decoration Q) (name : X ↪ N) :
    (G.splitOff X).Decoration (Q ⊕ EqualityTag N) :=
  d.splitDecorationBy (fun p => name ⟨G.incidenceVertex p.val, p.property⟩)

theorem Decoration.splitDecorationBy_bounded (d : G.Decoration Q) (tag : G.Stub X → N)
    {m : ℕ} (bound : d.BoundedMarks m) : (d.splitDecorationBy tag).BoundedMarks m := by
  rintro (v | p) es he
  · exact bound v.val es he
  · cases he

theorem Decoration.splitDecoration_bounded (d : G.Decoration Q) (name : X ↪ N)
    {m : ℕ} (bound : d.BoundedMarks m) : (d.splitDecoration name).BoundedMarks m :=
  d.splitDecorationBy_bounded _ bound

private theorem restore_joins {e : E} {x y : G.SplitVertex X}
    (h : (G.splitOff X).Joins e x y) : G.Joins e (G.restoreStub x) (G.restoreStub y) := by
  have tail : G.restoreStub ((G.splitOff X).tail e) = G.tail e := restore_splitEnd (e, true)
  have head : G.restoreStub ((G.splitOff X).head e) = G.head e := restore_splitEnd (e, false)
  exact h.imp (fun ⟨h, j⟩ => ⟨tail.symm.trans (congrArg G.restoreStub h),
      head.symm.trans (congrArg G.restoreStub j)⟩)
    (fun ⟨h, j⟩ => ⟨tail.symm.trans (congrArg G.restoreStub h),
      head.symm.trans (congrArg G.restoreStub j)⟩)

namespace EdgeWalk

private theorem leaf_endpoint {a b x : V} (p : G.EdgeWalk a b) (trail : p.edges.Nodup)
    (unique : ∀ e f, G.Incident e x → G.Incident f x → e = f)
    (hx : x ∈ p.vertices) : x = a ∨ x = b := by
  induction p with
  | nil => exact Or.inl (List.mem_singleton.mp hx)
  | @cons a v b e step p ih =>
    rw [vertices_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · obtain he | he := ih (List.nodup_cons.mp trail).2 hx
      · subst v
        by_cases h : p.edges = []
        · exact Or.inr (p.ends_eq_of_no_edges h)
        · exact ((List.nodup_cons.mp trail).1
            ((unique e (p.first h) step.right (p.first_incident h)).symm ▸ p.first_mem h)).elim
      · exact Or.inr he

end EdgeWalk

variable [Preorder Q] {d : G.Decoration Q} {d' : H.Decoration Q}
  {name : X ↪ N} {name' : Y ↪ N}

private theorem keptImage (cmp : OrderedImmersion (d.splitDecoration name) (d'.splitDecoration name'))
    (x : ↥(Xᶜ : Set V)) : ∃ y : ↥(Yᶜ : Set W), cmp.vertex (.inl x) = .inl y := by
  have label := cmp.labels (.inl x)
  cases eq : cmp.vertex (.inl x) with
  | inl y => exact ⟨y, rfl⟩
  | inr p => rw [eq] at label; exact (Sum.not_inl_le_inr label).elim

private theorem stubImage (cmp : OrderedImmersion (d.splitDecoration name) (d'.splitDecoration name'))
    (matchNames : X ≃ Y) (named : ∀ x, name x = name' (matchNames x)) (p : G.Stub X) :
    ∃ q : H.Stub Y, cmp.vertex (.inr p) = .inr q ∧
      H.incidenceVertex q.val = (matchNames ⟨G.incidenceVertex p.val, p.property⟩).val := by
  have label := cmp.labels (.inr p)
  cases eq : cmp.vertex (.inr p) with
  | inl y => rw [eq] at label; exact (Sum.not_inr_le_inl label).elim
  | inr q =>
    rw [eq] at label
    have same := EqualityTag.le_iff _ _ |>.mp (Sum.inr_le_inr_iff.mp label)
    exact ⟨q, rfl, congrArg Subtype.val (name'.injective (same.symm.trans (named _)))⟩

/-- The stubs lemma of Section 3. Restoring corresponding named unmarked
vertices lifts an ordered comparison, with the same edge identities on
the selected routes. -/
theorem restore_splitOff (hl : G.Loopless) (hm : ∀ x ∈ X, d.order x = none)
    (hm' : ∀ y ∈ Y, d'.order y = none)
    (matchNames : X ≃ Y) (named : ∀ x, name x = name' (matchNames x))
    (labels : ∀ x, d.label x.val ≤ d'.label (matchNames x).val)
    (cmp : OrderedImmersion (d.splitDecoration name) (d'.splitDecoration name')) :
    ∃ f : OrderedImmersion d d',
      (∀ x : X, f.vertex x.val = (matchNames x).val) ∧
      (∀ x : ↥(Xᶜ : Set V), ∀ y : ↥(Yᶜ : Set W), cmp.vertex (.inl x) = .inl y → f.vertex x.val = y.val) ∧
      ∀ e, (f.route e).edges ⊆ (cmp.route e).edges ∧
        (f.route e).first = (cmp.route e).first ∧ (f.route e).last = (cmp.route e).last := by
  classical
  let keep (x : ↥(Xᶜ : Set V)) := (keptImage cmp x).choose
  have keeps (x : ↥(Xᶜ : Set V)) := (keptImage cmp x).choose_spec
  let image (x : V) := if hx : x ∈ X then (matchNames ⟨x, hx⟩).val else (keep ⟨x, hx⟩).val
  have imageIn (x : X) : image x.val = (matchNames x).val := by simp [image, x.property]
  have imageOut (x : ↥(Xᶜ : Set V)) : image x.val = (keep x).val := by
    exact dif_neg x.property
  have imageMem {x : V} : image x ∈ Y ↔ x ∈ X := by
    by_cases hx : x ∈ X
    · simp [image, hx, (matchNames ⟨x, hx⟩).property]
    · exact iff_of_false (fun h => (keep ⟨x, hx⟩).property ((dif_neg hx : image x = _) ▸ h)) hx
  let vertex : V ↪ W := ⟨image, by
    intro x y he
    by_cases hx : x ∈ X
    · have hy : y ∈ X := imageMem.mp (he ▸ imageMem.mpr hx)
      exact congrArg Subtype.val (matchNames.injective (Subtype.ext
        ((imageIn ⟨x, hx⟩).symm.trans (he.trans (imageIn ⟨y, hy⟩)))))
    · have hy : y ∉ X := fun hy => hx (imageMem.mp (he.symm ▸ imageMem.mpr hy))
      exact congrArg Subtype.val (Sum.inl.inj (cmp.vertex.injective
        ((keeps ⟨x, hx⟩).trans ((congrArg Sum.inl (Subtype.ext
          ((imageOut ⟨x, hx⟩).symm.trans (he.trans (imageOut ⟨y, hy⟩))))).trans
            (keeps ⟨y, hy⟩).symm))))⟩
  have projects (z : G.SplitVertex X) : H.restoreStub (cmp.vertex z) = vertex (G.restoreStub z) := by
    cases z with
    | inl x =>
      rw [keeps]
      exact (imageOut x).symm
    | inr p =>
      obtain ⟨q, eq, own⟩ := stubImage cmp matchNames named p
      rw [eq]
      exact own.trans (imageIn ⟨_, p.property⟩).symm
  have lifted (e : E) :
      ∃ r : H.Route (Set.range vertex) (vertex (G.tail e)) (vertex (G.head e)),
        r.edges ⊆ (cmp.route e).edges ∧ r.first = (cmp.route e).first ∧ r.last = (cmp.route e).last := by
    let a := (G.splitOff X).tail e
    let b := (G.splitOff X).head e
    let r := cmp.route e
    obtain ⟨p, _, trail, used⟩ := EdgeWalk.exists_path r.reaches
    let usedEdges : Set F := {g | g ∈ p.edges}
    have start : H.restoreStub (cmp.vertex a) = vertex (G.tail e) :=
      (projects a).trans (congrArg vertex (restore_splitEnd (e, true)))
    have finish : H.restoreStub (cmp.vertex b) = vertex (G.head e) :=
      (projects b).trans (congrArg vertex (restore_splitEnd (e, false)))
    have reaches : H.Reaches usedEdges (vertex (G.tail e)) (vertex (G.head e)) := by
      rw [← start, ← finish]
      apply (p.reaches (S := usedEdges) (fun _ h => h)).substitute H.restoreStub
      intro g hg
      exact Reaches.single hg (restore_joins (Or.inl ⟨rfl, rfl⟩))
    have nonempty : p.edges ≠ [] := fun h =>
      r.distinct (p.ends_eq_of_no_edges h)
    have first : r.first ∈ usedEdges := by
      have same := r.at_first ⟨a, rfl⟩ (used _ (p.first_mem nonempty)) (p.first_incident nonempty)
      exact same ▸ p.first_mem nonempty
    have last : r.last ∈ usedEdges := by
      have nonempty' : p.reverse.edges ≠ [] := by simpa using nonempty
      have mem : p.reverse.first nonempty' ∈ p.edges := by simpa using p.reverse.first_mem nonempty'
      have same := r.at_last ⟨b, rfl⟩ (used _ mem) (p.reverse.first_incident nonempty')
      exact same ▸ mem
    have incidentRestore {g : F} {z : H.SplitVertex Y} (hi : (H.splitOff Y).Incident g z) :
        H.Incident g (H.restoreStub z) :=
      hi.elim (fun h => Or.inl ((restore_splitEnd (g, true)).symm.trans (congrArg H.restoreStub h)))
        (fun h => Or.inr ((restore_splitEnd (g, false)).symm.trans (congrArg H.restoreStub h)))
    refine ⟨{
      distinct := vertex.injective.ne (hl e)
      edges := usedEdges
      first := r.first
      last := r.last
      first_mem := first
      last_mem := last
      first_inc := start ▸ incidentRestore r.first_inc
      last_inc := finish ▸ incidentRestore r.last_inc
      reaches := reaches
      contacts := ?_
    }, used, rfl, rfl⟩
    rintro g _ hg ⟨x, rfl⟩ hi
    have incidentAlias : ∃ z, H.restoreStub (X := Y) z = vertex x ∧ (H.splitOff Y).Incident g z := by
      rcases hi with h | h
      · exact ⟨_, (restore_splitEnd (g, true)).trans h, Or.inl rfl⟩
      · exact ⟨_, (restore_splitEnd (g, false)).trans h, Or.inr rfl⟩
    obtain ⟨z, hz, hzI⟩ := incidentAlias
    have loc : z ∈ Set.range cmp.vertex := by
      cases z with
      | inl y =>
        have hy : y.val = image x := hz
        have hx : x ∉ X := fun h => y.property (hy.symm ▸ imageMem.mpr h)
        have eq : keep ⟨x, hx⟩ = y := Subtype.ext ((imageOut ⟨x, hx⟩).symm.trans hy.symm)
        exact ⟨.inl ⟨x, hx⟩, (keeps ⟨x, hx⟩).trans (congrArg Sum.inl eq)⟩
      | inr stub =>
        have endpoint := p.leaf_endpoint trail
          (fun _ _ h h' => (split_stub_incident h).trans (split_stub_incident h').symm)
          (p.vertex_mem_of_incident hg hzI)
        exact endpoint.elim (fun h => ⟨a, h.symm⟩) (fun h => ⟨b, h.symm⟩)
    rcases r.contacts (used _ hg) loc hzI with l | right
    · exact Or.inl ⟨hz.symm.trans ((congrArg H.restoreStub l.1).trans start), l.2⟩
    · exact Or.inr ⟨hz.symm.trans ((congrArg H.restoreStub right.1).trans finish), right.2⟩
  choose route usage using lifted
  let f : G.Immersion H :=
    ⟨vertex, route, fun _ _ h => (cmp.disjoint h).mono (usage _).1 (usage _).1⟩
  have terminal (e : E) (x : ↥(Xᶜ : Set V)) : f.endEdge e x.val = cmp.toImmersion.endEdge e (.inl x) := by
    unfold Immersion.endEdge
    by_cases h : G.tail e = x.val
    · have h' : (G.splitOff X).tail e = .inl x := splitEnd_inl.mpr h
      rw [if_pos h, if_pos h']
      exact (usage e).2.1
    · have h' : (G.splitOff X).tail e ≠ .inl x := fun he => h (splitEnd_inl.mp he)
      rw [if_neg h, if_neg h']
      exact (usage e).2.2
  refine ⟨⟨f, ?_, ?_⟩, imageIn, ?_, usage⟩
  · intro x
    change d.label x ≤ d'.label (image x)
    by_cases hx : x ∈ X
    · exact (imageIn ⟨x, hx⟩).symm ▸ labels ⟨x, hx⟩
    · let v : ↥(Xᶜ : Set V) := ⟨x, hx⟩
      have h := cmp.labels (.inl v)
      rw [keeps v] at h
      exact (imageOut v).symm ▸ Sum.inl_le_inl_iff.mp h
  · intro x
    by_cases hx : x ∈ X
    · change (d.order x).map _ = d'.order (image x)
      rw [hm x hx, hm' _ (imageMem.mpr hx)]
      rfl
    · let v : ↥(Xᶜ : Set V) := ⟨x, hx⟩
      have h := cmp.orders (.inl v)
      rw [keeps v] at h
      change (d.order x).map (List.map (fun e => cmp.toImmersion.endEdge e (.inl v))) =
        d'.order (keep v).val at h
      change (d.order x).map (List.map (fun e => f.endEdge e x)) = d'.order (image x)
      rw [imageOut v, ← h]
      exact congrArg (fun g => (d.order x).map (List.map g)) (funext fun e => terminal e v)
  · intro x y he
    exact (imageOut x).trans (congrArg Subtype.val (Sum.inl.inj ((keeps x).symm.trans he)))

end ImmersionAssembly.Multigraph
