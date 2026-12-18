import BandCuts

namespace ImmersionAssembly.Multigraph.Layout

variable {V E : Type*} {n : ℕ}

/-- The ordered parts of a layout, numbered consecutively. Even ranks are
individual sites and odd ranks are bags. -/
structure Parts (V : Type*) (n : ℕ) where
  rank : V → ℕ
  site : Fin (n + 1) ↪ V
  rank_le : ∀ v, rank v ≤ 2 * n
  eq_site : ∀ i v, rank v = 2 * i.val ↔ v = site i

namespace Parts

variable (L : Parts V n) (G : Multigraph V E)

abbrev leftSite (i : Fin n) : Fin (n + 1) := ⟨i.val, by omega⟩
abbrev rightSite (i : Fin n) : Fin (n + 1) := ⟨i.val + 1, by omega⟩

def shore (i : Fin (n + 1)) : Set V := {v | L.rank v < 2 * i.val}
def bag (i : Fin n) : Set V := {v | L.rank v = 2 * i.val + 1}

theorem rank_site (i : Fin (n + 1)) : L.rank (L.site i) = 2 * i.val :=
  (L.eq_site i (L.site i)).mpr rfl

theorem mem_prefix_site (i j : Fin (n + 1)) : L.site j ∈ L.shore i ↔ j < i := by
  change L.rank (L.site j) < 2 * i.val ↔ j.val < i.val
  rw [L.rank_site]
  omega

theorem prefix_first : L.shore 0 = ∅ := by
  ext v
  simp [shore]

theorem prefix_last : L.shore (Fin.last n) = {L.site (Fin.last n)}ᶜ := by
  ext v
  change L.rank v < 2 * n ↔ v ≠ L.site (Fin.last n)
  have he : L.rank v ≠ 2 * n ↔ v ≠ L.site (Fin.last n) :=
    not_congr (L.eq_site (Fin.last n) v)
  have h := L.rank_le v
  exact (show L.rank v < 2 * n ↔ L.rank v ≠ 2 * n by omega).trans he

theorem prefix_next (i : Fin n) :
    L.shore (rightSite i) = L.shore (leftSite i) ∪ {L.site (leftSite i)} ∪ L.bag i := by
  ext v
  simp only [shore, bag, Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff, ← L.eq_site]
  omega

/-- Order an edge's ends by their part ranks, retaining its physical name. -/
def orientedEnds (e : E) : V × V :=
  if L.rank (G.tail e) ≤ L.rank (G.head e) then G.ends e else (G.head e, G.tail e)

abbrev lower (e : E) := (L.orientedEnds G e).1
abbrev upper (e : E) := (L.orientedEnds G e).2
abbrev lo (e : E) := L.rank (L.lower G e)
abbrev hi (e : E) := L.rank (L.upper G e)

theorem oriented (e : E) : G.Joins e (L.lower G e) (L.upper G e) := by
  unfold lower upper orientedEnds
  split
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem lo_le_hi (e : E) : L.lo G e ≤ L.hi G e := by
  unfold lo hi lower upper orientedEnds
  split
  · assumption
  · rename_i h
    exact (Nat.le_of_lt (Nat.lt_of_not_ge h))

def bypass (i : Fin (n + 1)) (e : E) : Prop := L.lo G e < 2 * i.val ∧ 2 * i.val < L.hi G e

def occupies (i : Fin n) (e : E) : Prop :=
  L.lo G e < 2 * (i.val + 1) ∧ 2 * i.val < L.hi G e

theorem bypass_iff_mem_cut [Fintype E] {i : Fin (n + 1)} {e : E} :
    L.bypass G i e ↔ e ∈ G.cut {L.site i} (L.shore i) := by
  rw [mem_cut]
  have hh := L.lo_le_hi G e
  have classify (a : V) : a ≠ L.site i ↔ L.rank a ≠ 2 * i.val := (not_congr (L.eq_site i a)).symm
  simp only [Set.mem_singleton_iff, classify, shore, Set.mem_setOf_eq]
  unfold bypass lo hi at *
  rcases L.oriented G e with ⟨he₁, he₂⟩ | ⟨he₁, he₂⟩ <;> rw [he₁, he₂] <;> omega

theorem bypass_internal {i : Fin (n + 1)} {e : E} (h : L.bypass G i e) :
    0 < i.val ∧ i.val < n := by
  have hb : L.hi G e ≤ 2 * n := L.rank_le (L.upper G e)
  exact ⟨by have := h.1; omega, by have := h.2; omega⟩

theorem bypass_consecutive {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k) {e : E}
    (hi : L.bypass G i e) (hk : L.bypass G k e) : L.bypass G j e := by
  exact ⟨by have := hi.1; change i.val ≤ j.val at hij; omega,
    by have := hk.2; change j.val ≤ k.val at hjk; omega⟩

abbrev Wire := {p : E × Fin (n + 1) // L.bypass G p.2 p.1}
abbrev Segment := Σ i : Fin n, {e : E // L.occupies G i e}

abbrev WireAt (i : Fin (n + 1)) := {e : E // L.bypass G i e}

/-- Every original edge occupies some band, including edges internal to a bag. -/
theorem exists_band_of_ne (e : E) (hl : G.tail e ≠ G.head e) :
    ∃ i : Fin n, L.occupies G i e := by
  have horder := L.lo_le_hi G e
  have hmax : L.hi G e ≤ 2 * n := L.rank_le (L.upper G e)
  have different : L.lower G e ≠ L.upper G e := by
    rcases L.oriented G e with ⟨he₁, he₂⟩ | ⟨he₁, he₂⟩
    · simpa only [he₁, he₂] using hl
    · simpa only [he₁, he₂] using hl.symm
  have noSiteLoop (i : Fin (n + 1)) : ¬ (L.lo G e = 2 * i.val ∧ L.hi G e = 2 * i.val) := by
    intro h
    exact different (((L.eq_site i _).mp h.1).trans ((L.eq_site i _).mp h.2).symm)
  let i := L.lo G e / 2
  have hi : i < n := by
    have := noSiteLoop (Fin.last n)
    change ¬ (L.lo G e = 2 * n ∧ L.hi G e = 2 * n) at this
    dsimp [i]
    omega
  refine ⟨⟨i, hi⟩, ?_, ?_⟩
  · dsimp [i]
    omega
  · have := noSiteLoop ⟨i, by omega⟩
    change ¬ (L.lo G e = 2 * i ∧ L.hi G e = 2 * i) at this
    dsimp [i] at *
    omega

theorem exists_band (hl : G.Loopless) (e : E) : ∃ i : Fin n, L.occupies G i e :=
  L.exists_band_of_ne G e (hl e)

/-- A vertex of the subdivided layout belongs to the original graph or is the
unique subdivision vertex of an edge at a bypassed site. -/
abbrev WiredVertex := V ⊕ L.Wire G

def vertexRank : L.WiredVertex G → ℕ
  | .inl v => L.rank v
  | .inr p => 2 * p.val.2.val

def boundary (i : Fin (n + 1)) : Set (L.WiredVertex G) :=
  {v | L.vertexRank G v = 2 * i.val}

def bandVertices (i : Fin n) : Set (L.WiredVertex G) :=
  {v | 2 * i.val ≤ L.vertexRank G v ∧ L.vertexRank G v ≤ 2 * (i.val + 1)}

theorem boundary_original {i : Fin (n + 1)} {v : V} :
    Sum.inl v ∈ L.boundary G i ↔ v = L.site i := L.eq_site i v

theorem boundary_wire {i : Fin (n + 1)} {p : L.Wire G} :
    Sum.inr p ∈ L.boundary G i ↔ p.val.2 = i := by
  change 2 * p.val.2.val = 2 * i.val ↔ p.val.2 = i
  rw [Fin.ext_iff]
  omega

theorem bandVertices_eq (i : Fin n) :
    L.bandVertices G i = L.boundary G (leftSite i) ∪ Sum.inl '' L.bag i ∪
      L.boundary G (rightSite i) := by
  ext v
  simp only [bandVertices, boundary, Set.mem_setOf_eq, Set.mem_union, Set.mem_image]
  change (2 * i.val ≤ L.vertexRank G v ∧ L.vertexRank G v ≤ 2 * (i.val + 1)) ↔
    (L.vertexRank G v = 2 * i.val ∨ ∃ a ∈ L.bag i, Sum.inl a = v) ∨
      L.vertexRank G v = 2 * (i.val + 1)
  cases v with
  | inl v =>
    simp only [vertexRank, Sum.inl.injEq, exists_eq_right, bag, Set.mem_setOf_eq]
    omega
  | inr p =>
    simp only [vertexRank, reduceCtorEq, and_false, exists_false, or_false]
    omega

/-- The left end of a band segment is the lower original end if it lies in
the band, and the left-boundary wire otherwise. -/
def segmentTail (s : L.Segment G) : L.WiredVertex G :=
  if h : L.lo G s.2.val < 2 * s.1.val then
    .inr ⟨(s.2.val, leftSite s.1), h, s.2.property.2⟩
  else .inl (L.lower G s.2.val)

/-- The right end of a band segment is the upper original end if it lies in
the band, and the right-boundary wire otherwise. -/
def segmentHead (s : L.Segment G) : L.WiredVertex G :=
  if h : 2 * (s.1.val + 1) < L.hi G s.2.val then
    .inr ⟨(s.2.val, rightSite s.1), s.2.property.1, h⟩
  else .inl (L.upper G s.2.val)

def wiredGraph : Multigraph (L.WiredVertex G) (L.Segment G) :=
  ⟨fun s => (L.segmentTail G s, L.segmentHead G s)⟩

theorem segmentTail_rank (s : L.Segment G) :
    L.vertexRank G (L.segmentTail G s) = max (2 * s.1.val) (L.lo G s.2.val) := by
  unfold segmentTail
  split
  · change 2 * s.1.val = _
    exact (max_eq_left (by omega)).symm
  · change L.lo G s.2.val = _
    exact (max_eq_right (by omega)).symm

theorem segmentHead_rank (s : L.Segment G) :
    L.vertexRank G (L.segmentHead G s) = min (2 * (s.1.val + 1)) (L.hi G s.2.val) := by
  unfold segmentHead
  split
  · change 2 * (s.1.val + 1) = _
    exact (min_eq_left (by omega)).symm
  · change L.hi G s.2.val = _
    exact (min_eq_right (by omega)).symm

/-- Induced membership is equivalent to the band index in the segment identity.
In particular, the band edge sets partition the edges of the wired graph. -/
theorem segment_band_iff (s : L.Segment G) (i : Fin n) :
    L.segmentTail G s ∈ L.bandVertices G i ∧ L.segmentHead G s ∈ L.bandVertices G i ↔ s.1 = i := by
  have ho : L.lo G s.2.val < 2 * (s.1.val + 1) ∧ 2 * s.1.val < L.hi G s.2.val := s.2.property
  have horder := L.lo_le_hi G s.2.val
  change (_ ≤ _ ∧ _ ≤ _) ∧ (_ ≤ _ ∧ _ ≤ _) ↔ _
  rw [segmentTail_rank, segmentHead_rank, Fin.ext_iff]
  constructor
  · intro h
    omega
  · intro h
    omega

theorem segment_no_boundary (s : L.Segment G) (i : Fin (n + 1)) :
    ¬ (L.segmentTail G s ∈ L.boundary G i ∧ L.segmentHead G s ∈ L.boundary G i) := by
  change ¬ (L.vertexRank G (L.segmentTail G s) = 2 * i.val ∧
    L.vertexRank G (L.segmentHead G s) = 2 * i.val)
  rw [segmentTail_rank, segmentHead_rank]
  have ho : L.lo G s.2.val < 2 * (s.1.val + 1) ∧ 2 * s.1.val < L.hi G s.2.val := s.2.property
  omega

theorem wired_loopless (hl : G.Loopless) : (L.wiredGraph G).Loopless := by
  intro s
  change L.segmentTail G s ≠ L.segmentHead G s
  unfold segmentTail segmentHead
  split <;> split
  · intro h
    have he := congrArg (fun p : L.Wire G => p.val.2.val) (Sum.inr.inj h)
    change s.1.val = s.1.val + 1 at he
    omega
  · simp
  · simp
  · intro h
    have he := Sum.inl.inj h
    rcases L.oriented G s.2.val with ⟨he₁, he₂⟩ | ⟨he₁, he₂⟩
    · exact hl s.2.val (he₁.trans (he.trans he₂.symm))
    · exact hl s.2.val (he₁.trans (he.symm.trans he₂.symm))

theorem segmentTail_eq_wire_iff (s : L.Segment G) (p : L.Wire G) :
    L.segmentTail G s = Sum.inr p ↔ s.2.val = p.val.1 ∧ leftSite s.1 = p.val.2 := by
  rcases p with ⟨⟨e, j⟩, hp⟩
  unfold segmentTail
  split
  · simp
  · simp only [reduceCtorEq, false_iff]
    rintro ⟨he, hj⟩
    have hp' : L.lo G e < 2 * j.val := hp.1
    have hval := congrArg Fin.val hj
    change s.1.val = j.val at hval
    exact ‹¬ L.lo G s.2.val < 2 * s.1.val› (by rw [he, hval]; exact hp')

theorem segmentHead_eq_wire_iff (s : L.Segment G) (p : L.Wire G) :
    L.segmentHead G s = Sum.inr p ↔ s.2.val = p.val.1 ∧ rightSite s.1 = p.val.2 := by
  rcases p with ⟨⟨e, j⟩, hp⟩
  unfold segmentHead
  split
  · simp
  · simp only [reduceCtorEq, false_iff]
    rintro ⟨he, hj⟩
    have hp' : 2 * j.val < L.hi G e := hp.2
    have hval := congrArg Fin.val hj
    change s.1.val + 1 = j.val at hval
    exact ‹¬ 2 * (s.1.val + 1) < L.hi G s.2.val› (by rw [he, hval]; exact hp')

private theorem segment_eq {s t : L.Segment G} (h : s.1 = t.1) (he : s.2.val = t.2.val) : s = t := by
  cases s with
  | mk i a =>
    cases t with
    | mk j b =>
      cases h
      exact congrArg (Sigma.mk i) (Subtype.ext he)

/-- Each wire has one incident segment in each adjacent band and has no
other incidences. -/
theorem wire_ports (p : L.Wire G) :
    ∃ a b : L.Segment G, a.1.val + 1 = p.val.2.val ∧ b.1.val = p.val.2.val ∧
      ∀ s, (L.wiredGraph G).Incident s (.inr p) ↔ s = a ∨ s = b := by
  obtain ⟨hpos, hn⟩ := L.bypass_internal G p.property
  have hlo : L.lo G p.val.1 < 2 * p.val.2.val := p.property.1
  have hhi : 2 * p.val.2.val < L.hi G p.val.1 := p.property.2
  let i : Fin n := ⟨p.val.2.val - 1, by omega⟩
  let j : Fin n := ⟨p.val.2.val, hn⟩
  have heq : i.val + 1 = p.val.2.val := by dsimp [i]; omega
  let a : L.Segment G := ⟨i, p.val.1, by constructor <;> omega⟩
  let b : L.Segment G := ⟨j, p.val.1, by constructor <;> (dsimp [j]; omega)⟩
  refine ⟨a, b, heq, rfl, fun s => ?_⟩
  change L.segmentTail G s = .inr p ∨ L.segmentHead G s = .inr p ↔ s = a ∨ s = b
  rw [L.segmentTail_eq_wire_iff, L.segmentHead_eq_wire_iff]
  constructor
  · rintro (⟨he, hi⟩ | ⟨he, hi⟩)
    · have hval := congrArg Fin.val hi
      change s.1.val = b.1.val at hval
      exact Or.inr (L.segment_eq G (Fin.ext hval) he)
    · have hval := congrArg Fin.val hi
      change s.1.val + 1 = p.val.2.val at hval
      exact Or.inl (L.segment_eq G (Fin.ext (show s.1.val = i.val by omega)) he)
  · rintro (rfl | rfl)
    · exact Or.inr ⟨rfl, Fin.ext heq⟩
    · exact Or.inl ⟨rfl, rfl⟩

/-- A wire at one boundary of a band is never adjacent to the site on that
boundary. -/
theorem wire_not_at_site (s : L.Segment G) (i : Fin (n + 1)) (p : L.Wire G)
    (hp : p.val.2 = i) : ¬ (L.wiredGraph G).Joins s (.inr p) (.inl (L.site i)) := by
  intro h
  have hw : Sum.inr p ∈ L.boundary G i := (L.boundary_wire G).mpr hp
  have hs : Sum.inl (L.site i) ∈ L.boundary G i := (L.boundary_original G).mpr rfl
  change (L.segmentTail G s = .inr p ∧ L.segmentHead G s = .inl (L.site i)) ∨
    (L.segmentTail G s = .inl (L.site i) ∧ L.segmentHead G s = .inr p) at h
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact L.segment_no_boundary G s i ⟨h₁.symm ▸ hw, h₂.symm ▸ hs⟩
  · exact L.segment_no_boundary G s i ⟨h₁.symm ▸ hs, h₂.symm ▸ hw⟩

theorem wire_card [Fintype E] (i : Fin (n + 1)) :
    Nat.card (L.WireAt G i) = (G.cut {L.site i} (L.shore i)).card := by
  classical
  let e : L.WireAt G i ≃ {e // e ∈ G.cut {L.site i} (L.shore i)} :=
    { toFun := fun a => ⟨a.val, (L.bypass_iff_mem_cut G).mp a.property⟩
      invFun := fun a => ⟨a.val, (L.bypass_iff_mem_cut G).mpr a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

end Parts
end ImmersionAssembly.Multigraph.Layout
