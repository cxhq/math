import BandHalfJoin
import BandContinuations
import IncidenceOrders

namespace ImmersionAssembly.Multigraph.BandHalfJoin

variable {V E W F Q T I J : Type*} [Preorder Q]
variable {G : Multigraph V E} {H : Multigraph W F}
variable {S : Set V} {U R : Set W}

/-- The packing in one end band. Its paths are oriented from the retained
shore towards the boundary of the skipped interval. Each path uses just
one edge of the cut and stays in the edge region of this band. -/
structure EndPacking (H : Multigraph W F) [Fintype F] (own other : Set W)
    (boundary : T → W) (I : Type*) where
  region : Set F
  tag : I → T
  edges : I → Set F
  start : I → W
  cutEdge : I → F
  starts_in : ∀ i, start i ∈ own
  ends_out : ∀ i, boundary (tag i) ∉ own
  reaches : ∀ i, H.Reaches (edges i) (start i) (boundary (tag i))
  cut_mem : ∀ i, cutEdge i ∈ edges i
  cut_unique : ∀ i f, f ∈ edges i → f ∈ H.cut ∅ own → f = cutEdge i
  contained : ∀ i, edges i ⊆ region
  avoids_other : ∀ ⦃f⦄, f ∈ region → H.tail f ∉ other ∧ H.head f ∉ other
  disjoint : Pairwise (fun i j => Disjoint (edges i) (edges j))

namespace EndPacking

variable [Fintype F] {own other : Set W} {boundary : T → W}
    (p : EndPacking H own other boundary I)

/-- Retain the part of a packing path lying on the side of the skipped interval. -/
def trimmed (i : I) : Set F := H.shoreEdges ownᶜ (p.edges i)

theorem trimmed_reaches (i : I) {near far : W} (h : H.Joins (p.cutEdge i) near far)
    (hn : near ∈ own) (hf : far ∉ own) : H.Reaches (p.trimmed i) far (boundary (p.tag i)) :=
  ((p.reaches i).split_at_unique_cut (p.starts_in i) (p.ends_out i) h hn hf (p.cut_unique i)).2

theorem trimmed_contained (i : I) : p.trimmed i ⊆ p.region := fun _ h => p.contained i h.1

theorem trimmed_disjoint : Pairwise (fun i j => Disjoint (p.trimmed i) (p.trimmed j)) :=
  fun _ _ h => (p.disjoint h).mono (fun _ hf => hf.1) (fun _ hf => hf.1)

theorem far_avoids_other (i : I) {near far : W} (h : H.Joins (p.cutEdge i) near far) : far ∉ other := by
  have region := p.avoids_other (p.contained i (p.cut_mem i))
  exact h.right.elim (fun h => h ▸ region.1) (fun h => h ▸ region.2)

/-- A packing and a cut of the same size give the outer cut-edge assignment.
Every cut edge is used by a unique path, and every path crosses the cut once. -/
theorem exists_of_saturated_cut [Fintype I] (region : Set F) (tag : I → T) (edges : I → Set F)
    (start : I → W) (starts_in : ∀ i, start i ∈ own) (ends_out : ∀ i, boundary (tag i) ∉ own)
    (reaches : ∀ i, H.Reaches (edges i) (start i) (boundary (tag i)))
    (contained : ∀ i, edges i ⊆ region)
    (avoids_other : ∀ ⦃f⦄, f ∈ region → H.tail f ∉ other ∧ H.head f ∉ other)
    (disjoint : Pairwise (fun i j => Disjoint (edges i) (edges j)))
    (size : Fintype.card I = (H.cut ∅ own).card) :
    ∃ q : EndPacking H own other boundary I, q.region = region ∧ q.tag = tag ∧ q.edges = edges ∧
      (∀ f ∈ H.cut ∅ own, ∃ i, q.cutEdge i = f) := by
  have meets (i : I) := (reaches i).hits_cut (starts_in i) (ends_out i)
  obtain ⟨single, all⟩ := packing_saturates_cut own edges disjoint meets size
  classical
  choose edge usable unique using single
  refine ⟨{
    region := region
    tag := tag
    edges := edges
    start := start
    cutEdge := edge
    starts_in := starts_in
    ends_out := ends_out
    reaches := reaches
    cut_mem := fun i => (usable i).1
    cut_unique := fun i f hf hc => unique i f ⟨hf, hc⟩
    contained := contained
    avoids_other := avoids_other
    disjoint := disjoint }, rfl, rfl, rfl, ?_⟩
  intro f hf
  obtain ⟨i, hi, _⟩ := all f hf
  exact ⟨i, (unique i f ⟨hi, hf⟩).symm⟩

end EndPacking

/-- Paths in the internal bands have a tag and use the physical endpoints
of their tag at the two shared boundaries. An ordinary tag can occur on
many paths from the same site, and a wire colour can occur on one path. -/
structure InnerPacking (H : Multigraph W F) (outside : Set W)
    (boundary : ℕ → T → W) (n : ℕ) (Path : ℕ → Type*) where
  region : ℕ → Set F
  tag : ∀ i, Path i → T
  edges : ∀ i, Path i → Set F
  reaches : ∀ i < n, ∀ p : Path i, H.Reaches (edges i p) (boundary i (tag i p)) (boundary (i + 1) (tag i p))
  contained : ∀ i < n, ∀ p : Path i, edges i p ⊆ region i
  inside : ∀ i < n, ∀ ⦃f⦄, f ∈ region i → H.tail f ∈ outside ∧ H.head f ∈ outside
  disjoint : ∀ i < n, Pairwise (fun a b : Path i => Disjoint (edges i a) (edges i b))
  separate : Pairwise (fun i j => Disjoint (region i) (region j))

variable [Fintype F] (c : BandHalfJoin G H S U R Q T)

private theorem mem_cut_of_joins {A : Set W} {f : F} {x y : W}
    (h : H.Joins f x y) (hx : x ∈ A) (hy : y ∉ A) : f ∈ H.cut ∅ A := by
  apply H.mem_cut.mpr
  refine ⟨Set.notMem_empty _, Set.notMem_empty _, ?_⟩
  rcases h with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · rw [ht, hh]
    exact fun h => hy (h.mp hx)
  · rw [ht, hh]
    exact fun h => hy (h.mpr hx)

/-- The selected entry is a physical edge of the left host cut. -/
theorem leftCut_mem_cut (e : G.BandCutEdge S) : c.leftCut e ∈ H.cut ∅ U :=
  mem_cut_of_joins (c.leftCut_joins e) (c.leftNear_inside e) (c.leftFar_outside e)

/-- The selected exit is a physical edge of the right host cut. -/
theorem rightCut_mem_cut (e : G.BandCutEdge S) : c.rightCut e ∈ H.cut ∅ R :=
  mem_cut_of_joins (c.rightCut_joins e) (c.rightNear_inside e) (c.rightFar_outside e)

omit [Fintype F] in
/-- For coloured packings the only numerical capacity condition is the
one for ordinary paths. A colour is requested at most once and has an
available path in every intermediate band. -/
theorem tag_capacity_of_colours {C A B : Type*} [Finite A] [Finite B]
    (source : A → Option C) (host : B → Option C)
    (ordinary : Nat.card {a // source a = none} ≤ Nat.card {b // host b = none})
    (unique_colour : ∀ (c : C) ⦃a a'⦄, source a = some c → source a' = some c → a = a')
    (covers_colour : ∀ c : C, ∃ b, host b = some c) :
    ∀ t, Nat.card {a // source a = t} ≤ Nat.card {b // host b = t} := by
  intro t
  cases t with
  | none => exact ordinary
  | some c =>
    obtain ⟨b, hb⟩ := covers_colour c
    exact Nat.card_le_card_of_injective (fun _ : {a // source a = some c} =>
      (⟨b, hb⟩ : {b // host b = some c}))
      (fun a a' _ => Subtype.ext (unique_colour c a.property a'.property))

omit [Fintype F] in
/-- With one path of each colour, subtracting the number of colours from
packing size counts the ordinary paths. -/
theorem card_ordinary_paths {A : Type*} [Finite A] {b : ℕ} (paint : A → Option (Fin b))
    (once : ∀ t, ∃! a, paint a = some t) : Nat.card {a // paint a = none} = Nat.card A - b := by
  let split (a : A) : {a // paint a = none} ⊕ Fin b :=
    match h : paint a with
    | none => .inl ⟨a, h⟩
    | some t => .inr t
  have ordinary {a : A} (h : paint a = none) : split a = .inl ⟨a, h⟩ := by
    unfold split
    split <;> simp_all
  have coloured {a : A} {t : Fin b} (h : paint a = some t) : split a = .inr t := by
    unfold split
    split <;> simp_all
  have injective : Function.Injective split := by
    intro a a' h
    cases ha : paint a with
    | none =>
      cases ha' : paint a' with
      | none => exact congrArg Subtype.val (Sum.inl.inj ((ordinary ha).symm.trans (h.trans (ordinary ha'))))
      | some t => exact (Sum.inl_ne_inr ((ordinary ha).symm.trans (h.trans (coloured ha')))).elim
    | some t =>
      cases ha' : paint a' with
      | none => exact (Sum.inr_ne_inl ((coloured ha).symm.trans (h.trans (ordinary ha')))).elim
      | some t' =>
        obtain rfl := Sum.inr.inj ((coloured ha).symm.trans (h.trans (coloured ha')))
        obtain ⟨x, _, unique⟩ := once t
        exact (unique a ha).trans (unique a' ha').symm
  have surjective : Function.Surjective split := by
    rintro (a | t)
    · exact ⟨a.val, ordinary a.property⟩
    · obtain ⟨a, ha, _⟩ := once t
      exact ⟨a, coloured ha⟩
  have card := Nat.card_congr (Equiv.ofBijective split ⟨injective, surjective⟩)
  rw [Nat.card_sum, Nat.card_fin] at card
  omega

variable [Finite E]

/-- The tags on the cut edges pick the terminal paths. In each intermediate
band, the number of paths for each tag provides an injective selection.
Their trimmed and intervening pieces form the required physical middle. -/
theorem middle_of_tagged_packings {n : ℕ} (boundary : ℕ → T → W)
    (left : EndPacking H U R (boundary 0) I) (right : EndPacking H R U (boundary n) J)
    {Path : ℕ → Type*} [∀ i, Finite (Path i)]
    (packing : InnerPacking H (U ∪ R)ᶜ boundary n Path)
    (source_agrees : ∀ e : G.BandCutEdge S, c.sourceLeftTag e.leftEdge = c.sourceRightTag e.rightEdge)
    (left_cover : ∀ e, ∃ i, left.cutEdge i = c.leftCut e)
    (right_cover : ∀ e, ∃ j, right.cutEdge j = c.rightCut e)
    (left_tag : ∀ i (f : H.PlantEdge U), f.val = left.cutEdge i → c.hostLeftTag f = left.tag i)
    (right_tag : ∀ j (f : H.PlantEdge R), f.val = right.cutEdge j → c.hostRightTag f = right.tag j)
    (enough : ∀ i < n, ∀ t : T,
      Nat.card {e : G.BandCutEdge S // c.sourceLeftTag e.leftEdge = t} ≤
        Nat.card {p : Path i // packing.tag i p = t})
    (end_separate : Disjoint left.region right.region)
    (left_separate : ∀ i < n, Disjoint left.region (packing.region i))
    (right_separate : ∀ i < n, Disjoint right.region (packing.region i)) : Nonempty c.Middle := by
  classical
  let sourceTag (e : G.BandCutEdge S) := c.sourceLeftTag e.leftEdge
  let leftPick (e : G.BandCutEdge S) := (left_cover e).choose
  let rightPick (e : G.BandCutEdge S) := (right_cover e).choose
  have left_cut (e : G.BandCutEdge S) : left.cutEdge (leftPick e) = c.leftCut e := (left_cover e).choose_spec
  have right_cut (e : G.BandCutEdge S) : right.cutEdge (rightPick e) = c.rightCut e := (right_cover e).choose_spec
  have left_inj : Function.Injective leftPick := fun e f h => c.leftCut_injective
    ((left_cut e).symm.trans ((congrArg left.cutEdge h).trans (left_cut f)))
  have right_inj : Function.Injective rightPick := fun e f h => c.rightCut_injective
    ((right_cut e).symm.trans ((congrArg right.cutEdge h).trans (right_cut f)))
  have left_paint (e : G.BandCutEdge S) : left.tag (leftPick e) = sourceTag e :=
    (left_tag _ _ (left_cut e).symm).symm.trans (c.leftCut_tag e)
  have right_paint (e : G.BandCutEdge S) : right.tag (rightPick e) = sourceTag e :=
    (right_tag _ _ (right_cut e).symm).symm.trans ((c.rightCut_tag e).trans (source_agrees e).symm)
  have choose (i : ℕ) (hi : i < n) := inject_by_tag sourceTag (packing.tag i) (enough i hi)
  let selected (i : ℕ) (hi : i < n) := (choose i hi).choose
  let piece (i : ℕ) (e : G.BandCutEdge S) : Set F :=
    if hi : i < n then packing.edges i (selected i hi e) else ∅
  let interior (e : G.BandCutEdge S) := ⋃ i < n, piece i e
  let start (e : G.BandCutEdge S) := left.trimmed (leftPick e)
  let finish (e : G.BandCutEdge S) := right.trimmed (rightPick e)
  have contained (i : ℕ) (hi : i < n) (e : G.BandCutEdge S) : piece i e ⊆ packing.region i := by
    simpa only [piece, dif_pos hi] using packing.contained i hi (selected i hi e)
  have disjoint (i : ℕ) (hi : i < n) : Pairwise (fun e f => Disjoint (piece i e) (piece i f)) := by
    intro e f hef
    simpa only [piece, dif_pos hi] using packing.disjoint i hi ((selected i hi).injective.ne hef)
  have middle_reaches (e : G.BandCutEdge S) : H.Reaches (interior e) (boundary 0 (sourceTag e)) (boundary n (sourceTag e)) := by
    apply Reaches.along_parts (fun i => boundary i (sourceTag e))
    intro i hi
    have agrees := (choose i hi).choose_spec e
    simpa only [piece, dif_pos hi, selected, ← agrees] using packing.reaches i hi (selected i hi e)
  have start_joins (e : G.BandCutEdge S) : H.Joins (left.cutEdge (leftPick e)) (c.leftNear e) (c.leftFar e) :=
    (left_cut e).symm ▸ c.leftCut_joins e
  have finish_joins (e : G.BandCutEdge S) : H.Joins (right.cutEdge (rightPick e)) (c.rightNear e) (c.rightFar e) :=
    (right_cut e).symm ▸ c.rightCut_joins e
  have start_reaches (e : G.BandCutEdge S) : H.Reaches (start e) (c.leftFar e) (boundary 0 (sourceTag e)) := by
    rw [← left_paint e]
    exact left.trimmed_reaches _ (start_joins e) (c.leftNear_inside e) (c.leftFar_outside e)
  have finish_reaches (e : G.BandCutEdge S) : H.Reaches (finish e) (boundary n (sourceTag e)) (c.rightFar e) := by
    rw [← right_paint e]
    exact (right.trimmed_reaches _ (finish_joins e) (c.rightNear_inside e) (c.rightFar_outside e)).symm
  have start_inside (e : G.BandCutEdge S) : start e ⊆ left.region := left.trimmed_contained _
  have finish_inside (e : G.BandCutEdge S) : finish e ⊆ right.region := right.trimmed_contained _
  have interior_inside (e : G.BandCutEdge S) : interior e ⊆ ⋃ i < n, packing.region i := by
    intro f hf
    obtain ⟨i, hi, used⟩ := Set.mem_iUnion₂.mp hf
    exact Set.mem_iUnion₂.mpr ⟨i, hi, contained i hi e used⟩
  have leftMiddle : Disjoint left.region (⋃ i < n, packing.region i) := by
    rw [Set.disjoint_left]
    rintro f lf hf
    obtain ⟨i, hi, mf⟩ := Set.mem_iUnion₂.mp hf
    exact Set.disjoint_left.mp (left_separate i hi) lf mf
  have rightMiddle : Disjoint right.region (⋃ i < n, packing.region i) := by
    rw [Set.disjoint_left]
    rintro f rf hf
    obtain ⟨i, hi, mf⟩ := Set.mem_iUnion₂.mp hf
    exact Set.disjoint_left.mp (right_separate i hi) rf mf
  refine ⟨{
    edges := fun e => start e ∪ interior e ∪ finish e
    reaches := ?_
    left_outside := fun e => left.far_avoids_other _ (start_joins e)
    right_outside := fun e => right.far_avoids_other _ (finish_joins e)
    inside := ?_
    disjoint := ?_ }⟩
  · intro e
    exact ((start_reaches e).mono (fun _ h => Or.inl (Or.inl h))).trans
      (((middle_reaches e).mono (fun _ h => Or.inl (Or.inr h))).trans
        ((finish_reaches e).mono (fun _ h => Or.inr h)))
  · rintro e f ((h | h) | h)
    · have hOther := left.avoids_other (start_inside e h)
      exact ⟨fun hf => hf.elim h.2.1 hOther.1, fun hf => hf.elim h.2.2 hOther.2⟩
    · obtain ⟨i, hi, hf⟩ := Set.mem_iUnion₂.mp (interior_inside e h)
      exact packing.inside i hi hf
    · have hOther := right.avoids_other (finish_inside e h)
      exact ⟨fun hf => hf.elim hOther.1 h.2.1, fun hf => hf.elim hOther.2 h.2.2⟩
  · intro e f hef
    simp only [Set.disjoint_union_left, Set.disjoint_union_right]
    and_intros
    · exact left.trimmed_disjoint (left_inj.ne hef)
    · exact (leftMiddle.mono (start_inside f) (interior_inside e)).symm
    · exact (end_separate.mono (start_inside f) (finish_inside e)).symm
    · exact leftMiddle.mono (start_inside e) (interior_inside f)
    · exact continuation_parts_disjoint packing.region piece contained disjoint packing.separate hef
    · exact rightMiddle.mono (finish_inside e) (interior_inside f)
    · exact end_separate.mono (start_inside e) (finish_inside f)
    · exact (rightMiddle.mono (finish_inside f) (interior_inside e)).symm
    · exact right.trimmed_disjoint (right_inj.ne hef)

end ImmersionAssembly.Multigraph.BandHalfJoin
