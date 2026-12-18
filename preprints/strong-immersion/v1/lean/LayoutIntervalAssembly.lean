import BandHalfJoinLayout
import LayoutDecorations
import OrderedParts

namespace ImmersionAssembly.Multigraph

namespace Part

variable {V E Q : Type*} {G : Multigraph V E}

/-- Restrict a decoration to the vertices and physical edges of a part. -/
noncomputable def decoration (P : G.Part) (d : G.Decoration Q) : P.graph.Decoration Q :=
  d.pullback Subtype.val (Function.Embedding.subtype _) (fun _ _ => P.incident_iff)
    (fun v => d.label v.val)

theorem decoration_order (P : G.Part) (d : G.Decoration Q) (v : P.vertices) :
    ((P.decoration d).order v).map (List.map Subtype.val) =
      (d.order v.val).map (List.filter (fun e => @decide (e ∈ P.edges) (Classical.propDecidable _))) := by
  classical
  change ((d.order v.val).map (restrictIncidences (Function.Embedding.subtype _))).map _ = _
  rw [Option.map_map]
  apply congrArg (fun filter => (d.order v.val).map filter)
  funext es
  let f : P.edges ↪ E := Function.Embedding.subtype _
  change (restrictIncidences f es).map f = _
  rw [restrictIncidences_project]
  apply List.filter_congr
  intro e _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, f, Function.Embedding.coe_subtype, Subtype.range_coe_subtype]
  rfl

/-- Labels and ordered incidences determine a decoration. -/
theorem compareDecoration {a b : G.Decoration Q}
    (labels : ∀ v, a.label v = b.label v) (orders : ∀ v, a.order v = b.order v) : a = b := by
  have hl := funext labels
  have ho := funext orders
  cases a
  cases b
  cases hl
  cases ho
  rfl

private theorem restrictIncidences_comp {A B C : Type*} (f : A ↪ B) (g : B ↪ C) (es : List C) :
    restrictIncidences f (restrictIncidences g es) = restrictIncidences (f.trans g) es := by
  classical
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases hg : e ∈ Set.range g
    · by_cases hf : hg.choose ∈ Set.range f
      · have comp : e ∈ Set.range (f.trans g) :=
          ⟨hf.choose, (congrArg g hf.choose_spec).trans hg.choose_spec⟩
        have same : hf.choose = comp.choose :=
          (f.trans g).injective ((congrArg g hf.choose_spec).trans
            (hg.choose_spec.trans comp.choose_spec.symm))
        simp only [restrictIncidences, List.filterMap_cons, dif_pos hg, dif_pos hf, dif_pos comp] at ih ⊢
        rw [ih, same]
      · have comp : e ∉ Set.range (f.trans g) := by
          rintro ⟨a, ha⟩
          exact hf ⟨a, g.injective (ha.trans hg.choose_spec.symm)⟩
        simpa only [restrictIncidences, List.filterMap_cons, dif_pos hg, dif_neg hf, dif_neg comp] using ih
    · have comp : e ∉ Set.range (f.trans g) := by
        rintro ⟨a, ha⟩
        exact hg ⟨f a, ha⟩
      simpa only [restrictIncidences, List.filterMap_cons, dif_neg hg, dif_neg comp] using ih

private theorem rename_restrictIncidences {A B C : Type*} (f : A ↪ C) (g : B ↪ C) (q : A ≃ B)
    (commute : ∀ v, g (q v) = f v) (es : List C) :
    (restrictIncidences f es).map q = restrictIncidences g es := by
  classical
  apply List.map_injective_iff.mpr g.injective
  rw [List.map_map, show (g ∘ q : A → C) = f from funext commute,
    restrictIncidences_project, restrictIncidences_project]
  apply List.filter_congr
  intro e _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨fun ⟨v, h⟩ => ⟨q v, (commute v).trans h⟩,
    fun ⟨v, h⟩ => ⟨q.symm v, (commute (q.symm v)).symm.trans (by simpa only [Equiv.apply_symm_apply] using h)⟩⟩

end Part

namespace Layout.Parts

variable {n k : ℕ}

/-- Identify a physical band with the interval consisting of that band. -/
def bandIntervalSingletonRenaming {V E : Type*} (L : Parts V n) (G : Multigraph V E) (i : Fin n) :
    (L.bandGraph G i).Renaming (L.bandInterval G i i).graph where
  vertex := Equiv.refl _
  edge :=
    { toFun := fun e => ⟨⟨i, e⟩, le_rfl, le_rfl⟩
      invFun := fun e => by
        obtain ⟨⟨j, f⟩, hj₁, hj₂⟩ := e
        obtain rfl : j = i := le_antisymm hj₂ hj₁
        exact f
      left_inv _ := rfl
      right_inv := by
        rintro ⟨⟨j, f⟩, hj₁, hj₂⟩
        obtain rfl : j = i := le_antisymm hj₂ hj₁
        rfl }
  tail _ := rfl
  head _ := rfl

/-- A partition of a nonempty interval of bands by strictly increasing site indices. -/
structure IntervalPartition (n k : ℕ) where
  positive : 0 < k
  mark : Fin (k + 1) ↪o Fin (n + 1)

namespace IntervalPartition

variable (P : IntervalPartition n k)

def firstSlot : Fin k := ⟨0, P.positive⟩

def lastSlot : Fin k := ⟨k - 1, by have := P.positive; omega⟩

theorem left_lt_right (i : Fin k) : P.mark (leftSite i) < P.mark (rightSite i) :=
  P.mark.strictMono (show (leftSite i).val < (rightSite i).val by change i.val < i.val + 1; omega)

def firstBand (i : Fin k) : Fin n :=
  ⟨(P.mark (leftSite i)).val, by
    have h : (P.mark (leftSite i)).val < (P.mark (rightSite i)).val := P.left_lt_right i
    omega⟩

def lastBand (i : Fin k) : Fin n :=
  ⟨(P.mark (rightSite i)).val - 1, by
    have h : (P.mark (leftSite i)).val < (P.mark (rightSite i)).val := P.left_lt_right i
    omega⟩

@[simp] theorem firstBand_val (i : Fin k) : (P.firstBand i).val = (P.mark (leftSite i)).val := rfl

@[simp] theorem lastBand_val_add_one (i : Fin k) :
    (P.lastBand i).val + 1 = (P.mark (rightSite i)).val := by
  have h : (P.mark (leftSite i)).val < (P.mark (rightSite i)).val := P.left_lt_right i
  change (P.mark (rightSite i)).val - 1 + 1 = _
  omega

private theorem first_left : leftSite P.firstSlot = 0 := rfl

private theorem last_right : rightSite P.lastSlot = Fin.last k := by
  have := P.positive
  apply Fin.ext
  change (k - 1) + 1 = k
  omega

private theorem left_le (i : Fin k) : P.mark 0 ≤ P.mark (leftSite i) :=
  P.mark.monotone (Fin.zero_le _)

private theorem right_le (i : Fin k) : P.mark (rightSite i) ≤ P.mark (Fin.last k) :=
  P.mark.monotone (Fin.le_last _)

private theorem exists_slot (j : ℕ) (lo : (P.mark 0).val ≤ j) (hi : j < (P.mark (Fin.last k)).val) :
    ∃ i : Fin k, (P.mark (leftSite i)).val ≤ j ∧ j < (P.mark (rightSite i)).val := by
  classical
  let valid (a : ℕ) := ∃ ha : a < k + 1, j < (P.mark ⟨a, ha⟩).val
  have found : ∃ a : ℕ, valid a := ⟨k, by omega, hi⟩
  let a := Nat.find found
  obtain ⟨ha, above⟩ := Nat.find_spec found
  have positive : 0 < a := by
    by_contra! h
    have hzero : (⟨a, ha⟩ : Fin (k + 1)) = 0 := Fin.ext (by change a = 0; omega)
    rw [hzero] at above
    omega
  let i : Fin k := ⟨a - 1, by omega⟩
  have right : rightSite i = ⟨a, ha⟩ := Fin.ext (by change a - 1 + 1 = a; omega)
  refine ⟨i, ?_, right ▸ above⟩
  by_contra! below
  exact Nat.find_min found (show (leftSite i).val < a by change a - 1 < a; omega)
    ⟨(leftSite i).isLt, below⟩

private theorem separate_bands {i j : Fin k} (h : i < j) : P.lastBand i < P.firstBand j := by
  have order : P.mark (rightSite i) ≤ P.mark (leftSite j) :=
    P.mark.monotone (show (rightSite i).val ≤ (leftSite j).val by change i.val + 1 ≤ j.val; omega)
  have after : (P.mark (rightSite i)).val ≤ (P.mark (leftSite j)).val := order
  have last := P.lastBand_val_add_one i
  change (P.lastBand i).val < (P.mark (leftSite j)).val
  omega

private theorem shared_rank {i j : Fin k} (h : i < j) {r : ℕ}
    (before : r ≤ 2 * (P.mark (rightSite i)).val) (after : 2 * (P.mark (leftSite j)).val ≤ r) :
    rightSite i = leftSite j ∧
      r = 2 * (P.mark (rightSite i)).val ∧ r = 2 * (P.mark (leftSite j)).val := by
  have hi : P.mark (rightSite i) ≤ P.mark (leftSite j) :=
    P.mark.monotone (show (rightSite i).val ≤ (leftSite j).val by change i.val + 1 ≤ j.val; omega)
  have le : (P.mark (rightSite i)).val ≤ (P.mark (leftSite j)).val := hi
  exact ⟨P.mark.injective (Fin.ext (by omega)), by omega, by omega⟩

variable {V E : Type*} (L : Parts V n) (G : Multigraph V E)

/-- The complete physical interval covered by the partition. -/
abbrev span : (L.wiredGraph G).Part :=
  L.bandInterval G (P.firstBand P.firstSlot) (P.lastBand P.lastSlot)

/-- One of the partition intervals as a part of the complete physical interval. -/
def piece (i : Fin k) : (P.span L G).graph.Part where
  vertices := Subtype.val ⁻¹' (L.bandInterval G (P.firstBand i) (P.lastBand i)).vertices
  edges := Subtype.val ⁻¹' (L.bandInterval G (P.firstBand i) (P.lastBand i)).edges
  tail_mem := fun {_} h => (L.bandInterval G (P.firstBand i) (P.lastBand i)).tail_mem h
  head_mem := fun {_} h => (L.bandInterval G (P.firstBand i) (P.lastBand i)).head_mem h

theorem span_vertex_iff (v : L.WiredVertex G) :
    v ∈ (P.span L G).vertices ↔
      2 * (P.mark 0).val ≤ L.vertexRank G v ∧ L.vertexRank G v ≤ 2 * (P.mark (Fin.last k)).val := by
  change (2 * (P.firstBand P.firstSlot).val ≤ _ ∧ _ ≤ 2 * ((P.lastBand P.lastSlot).val + 1)) ↔ _
  rw [P.firstBand_val, P.lastBand_val_add_one, P.first_left, P.last_right]

theorem span_edge_iff (e : L.Segment G) :
    e ∈ (P.span L G).edges ↔ (P.mark 0).val ≤ e.1.val ∧ e.1.val < (P.mark (Fin.last k)).val := by
  change ((P.firstBand P.firstSlot).val ≤ e.1.val ∧ e.1.val ≤ (P.lastBand P.lastSlot).val) ↔ _
  have h := P.lastBand_val_add_one P.lastSlot
  rw [P.last_right] at h
  rw [P.firstBand_val, P.first_left]
  omega

theorem piece_vertex_iff (i : Fin k) (v : (P.span L G).vertices) :
    v ∈ (P.piece L G i).vertices ↔ 2 * (P.mark (leftSite i)).val ≤ L.vertexRank G v.val ∧
      L.vertexRank G v.val ≤ 2 * (P.mark (rightSite i)).val := by
  change (2 * (P.firstBand i).val ≤ _ ∧ _ ≤ 2 * ((P.lastBand i).val + 1)) ↔ _
  rw [P.firstBand_val, P.lastBand_val_add_one]

theorem piece_edge_iff (i : Fin k) (e : (P.span L G).edges) :
    e ∈ (P.piece L G i).edges ↔ (P.mark (leftSite i)).val ≤ e.val.1.val ∧
      e.val.1.val < (P.mark (rightSite i)).val := by
  change ((P.firstBand i).val ≤ e.val.1.val ∧ e.val.1.val ≤ (P.lastBand i).val) ↔ _
  have h := P.lastBand_val_add_one i
  rw [P.firstBand_val]
  omega

private theorem vertex_cover (v : (P.span L G).vertices) : ∃ i, v ∈ (P.piece L G i).vertices := by
  let r := L.vertexRank G v.val
  obtain ⟨lo, hi⟩ := (P.span_vertex_iff L G v.val).mp v.property
  by_cases h : r = 2 * (P.mark (Fin.last k)).val
  · refine ⟨P.lastSlot, (P.piece_vertex_iff L G _ v).mpr ⟨?_, ?_⟩⟩
    · have hle : (P.mark (leftSite P.lastSlot)).val ≤ (P.mark (Fin.last k)).val :=
        P.mark.monotone (Fin.le_last _)
      change 2 * (P.mark (leftSite P.lastSlot)).val ≤ r
      omega
    · rwa [P.last_right]
  · obtain ⟨i, low, high⟩ := P.exists_slot (r / 2) (by change 2 * (P.mark 0).val ≤ r at lo; omega)
      (by change r ≤ 2 * (P.mark (Fin.last k)).val at hi; omega)
    refine ⟨i, (P.piece_vertex_iff L G _ v).mpr ⟨?_, ?_⟩⟩
    · change 2 * (P.mark (leftSite i)).val ≤ r
      omega
    · change r ≤ 2 * (P.mark (rightSite i)).val
      omega

private theorem edge_cover (e : (P.span L G).edges) : ∃ i, e ∈ (P.piece L G i).edges := by
  obtain ⟨lo, hi⟩ := (P.span_edge_iff L G e.val).mp e.property
  obtain ⟨i, lower, upper⟩ := P.exists_slot e.val.1.val lo hi
  exact ⟨i, (P.piece_edge_iff L G _ e).mpr ⟨lower, upper⟩⟩

private theorem edge_separate : Pairwise (fun i j => Disjoint (P.piece L G i).edges (P.piece L G j).edges) := by
  have ordered (i j : Fin k) (h : i < j) : Disjoint (P.piece L G i).edges (P.piece L G j).edges := by
    rw [Set.disjoint_left]
    intro e hi hj
    have upper : e.val.1.val ≤ (P.lastBand i).val := hi.2
    have lower : (P.firstBand j).val ≤ e.val.1.val := hj.1
    have sep : (P.lastBand i).val < (P.firstBand j).val := P.separate_bands h
    omega
  intro i j h
  rcases h.lt_or_gt with hij | hij
  · exact ordered i j hij
  · exact (ordered j i hij).symm

/-- Assign an edge to the unique interval in which its band lies. -/
noncomputable def owner (e : (P.span L G).edges) : Fin k := (P.edge_cover L G e).choose

theorem owner_eq_iff (e : (P.span L G).edges) (i : Fin k) :
    P.owner L G e = i ↔ e ∈ (P.piece L G i).edges := by
  have assigned : e ∈ (P.piece L G (P.owner L G e)).edges := (P.edge_cover L G e).choose_spec
  exact ⟨fun h => h ▸ assigned, fun h => by
    by_contra hne
    exact Set.disjoint_left.mp (P.edge_separate L G hne) assigned h⟩

private theorem owner_at_boundary {i j : Fin k} (adj : rightSite i = leftSite j)
    {v : (P.span L G).vertices} (atBoundary : L.vertexRank G v.val = 2 * (P.mark (rightSite i)).val)
    {e : (P.span L G).edges} (inc : (P.span L G).graph.Incident e v) :
    P.owner L G e = if e.val.1.val + 1 == (P.mark (rightSite i)).val then i else j := by
  have original := (P.span L G).incident_iff.mp inc
  have ends := (L.segment_band_iff G e.val e.val.1).mpr rfl
  have bounds : 2 * e.val.1.val ≤ L.vertexRank G v.val ∧ L.vertexRank G v.val ≤ 2 * (e.val.1.val + 1) :=
    original.elim (fun h => h ▸ ends.1) (fun h => h ▸ ends.2)
  rw [atBoundary] at bounds
  have left : (P.mark (leftSite i)).val < (P.mark (rightSite i)).val := P.left_lt_right i
  have right : (P.mark (leftSite j)).val < (P.mark (rightSite j)).val := P.left_lt_right j
  rw [← adj] at right
  by_cases earlier : e.val.1.val + 1 = (P.mark (rightSite i)).val
  · rw [if_pos (beq_iff_eq.mpr earlier)]
    exact (P.owner_eq_iff L G e i).mpr ((P.piece_edge_iff L G i e).mpr ⟨by omega, by omega⟩)
  · rw [if_neg (fun h => earlier (beq_iff_eq.mp h))]
    apply (P.owner_eq_iff L G e j).mpr
    rw [P.piece_edge_iff, ← adj]
    exact ⟨by omega, by omega⟩

private theorem projected_order {Q : Type*} (d : (P.span L G).graph.Decoration Q) (i : Fin k)
    (v : (P.piece L G i).vertices) :
    (((P.piece L G i).decoration d).order v).map (List.map Subtype.val) =
      (d.order v.val).map (List.filter (fun e => P.owner L G e == i)) := by
  rw [Part.decoration_order]
  apply congrArg (fun order => (d.order v.val).map order)
  funext es
  apply List.filter_congr
  intro e _
  classical
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, beq_iff_eq]
  exact (P.owner_eq_iff L G e i).symm

/-- Each interval as a part of the span and as a part of the full layout has the same physical names. -/
def pieceRenaming (i : Fin k) :
    (P.piece L G i).graph.Renaming (L.bandInterval G (P.firstBand i) (P.lastBand i)).graph where
  vertex :=
    { toFun := fun v => ⟨v.val.val, v.property⟩
      invFun := fun v => ⟨⟨v.val, (P.span_vertex_iff L G v.val).mpr
          ⟨Nat.mul_le_mul_left 2 (P.left_le i) |>.trans v.property.1,
            v.property.2.trans (by rw [P.lastBand_val_add_one]; exact Nat.mul_le_mul_left 2 (P.right_le i))⟩⟩,
        v.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  edge :=
    { toFun := fun e => ⟨e.val.val, e.property⟩
      invFun := fun e => ⟨⟨e.val, (P.span_edge_iff L G e.val).mpr
          ⟨(show (P.mark 0).val ≤ (P.firstBand i).val from P.left_le i).trans e.property.1,
            (show e.val.1.val < (P.mark (rightSite i)).val by
              rw [← P.lastBand_val_add_one]
              exact Nat.lt_succ_of_le e.property.2).trans_le (P.right_le i)⟩⟩, e.property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  tail _ := rfl
  head _ := rfl

/-- With the two extreme sites as boundaries, the span is the whole wired graph. -/
def spanRenaming (first : P.mark 0 = 0) (last : P.mark (Fin.last k) = Fin.last n) :
    (P.span L G).graph.Renaming (L.wiredGraph G) where
  vertex :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v, by
        rw [P.span_vertex_iff, first, last]
        refine ⟨Nat.zero_le _, ?_⟩
        cases v with
        | inl v => exact L.rank_le v
        | inr w =>
          change 2 * w.val.2.val ≤ 2 * n
          have := w.val.2.isLt
          omega⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  edge :=
    { toFun := Subtype.val
      invFun := fun e => ⟨e, by
        rw [P.span_edge_iff, first, last]
        exact ⟨Nat.zero_le _, e.1.isLt⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  tail _ := rfl
  head _ := rfl

/-- Restricting to the whole span produces the same decoration as renaming it. -/
theorem spanRenaming_decoration {Q : Type*} (d : (L.wiredGraph G).Decoration Q)
    (first : P.mark 0 = 0) (last : P.mark (Fin.last k) = Fin.last n) :
    ((P.spanRenaming L G first last).symm.decoration d) = (P.span L G).decoration d := by
  classical
  refine Part.compareDecoration ?_ ?_
  · intro _
    rfl
  intro v
  let rename := P.spanRenaming L G first last
  let includeEdge : (P.span L G).edges ↪ L.Segment G := Function.Embedding.subtype _
  change (d.order v.val).map (List.map rename.edge.symm) =
    (d.order v.val).map (restrictIncidences includeEdge)
  have inv (e : L.Segment G) : includeEdge (rename.edge.symm e) = e := rfl
  cases d.order v.val with
  | none => rfl
  | some es =>
    simp only [Option.map_some, Option.some.injEq]
    apply List.map_injective_iff.mpr includeEdge.injective
    rw [List.map_map, restrictIncidences_project]
    calc
      es.map (includeEdge ∘ rename.edge.symm) = es := by simp [Function.comp_def, inv]
      _ = _ := (List.filter_eq_self.mpr fun e _ => decide_eq_true ⟨rename.edge.symm e, inv e⟩).symm

/-- Restricting first to the containing span and then to a piece is equivalent
to restricting the original wired decoration directly to that interval. -/
theorem pieceRenaming_decoration {Q : Type*} (d : (L.wiredGraph G).Decoration Q) (i : Fin k) :
    (P.pieceRenaming L G i).decoration ((P.piece L G i).decoration ((P.span L G).decoration d)) =
      (L.bandInterval G (P.firstBand i) (P.lastBand i)).decoration d := by
  refine Part.compareDecoration ?_ ?_
  · intro _
    rfl
  intro v
  let rename := P.pieceRenaming L G i
  let inside : (P.piece L G i).edges ↪ (P.span L G).edges := Function.Embedding.subtype _
  let span : (P.span L G).edges ↪ L.Segment G := Function.Embedding.subtype _
  let absolute : (L.bandInterval G (P.firstBand i) (P.lastBand i)).edges ↪ L.Segment G :=
    Function.Embedding.subtype _
  change (((d.order v.val).map (restrictIncidences span)).map
    (restrictIncidences inside)).map (List.map rename.edge) =
      (d.order v.val).map (restrictIncidences absolute)
  cases d.order v.val with
  | none => rfl
  | some es =>
    simp only [Option.map_some, Option.some.injEq, Part.restrictIncidences_comp]
    exact Part.rename_restrictIncidences (inside.trans span) absolute rename.edge (fun _ => rfl) es

/-- Every incidence at a shared boundary is retained in the complete span. -/
theorem spanDecoration_order_at_shared {Q : Type*} (d : (L.wiredGraph G).Decoration Q)
    {i j : Fin k} (adj : rightSite i = leftSite j) (v : (P.span L G).vertices)
    (rank : L.vertexRank G v.val = 2 * (P.mark (rightSite i)).val) :
    (((P.span L G).decoration d).order v).map (List.map Subtype.val) = d.order v.val := by
  classical
  rw [Part.decoration_order]
  cases h : d.order v.val with
  | none => rfl
  | some es =>
    simp only [Option.map_some, Option.some.injEq]
    apply List.filter_eq_self.mpr
    intro e he
    have inc := (d.valid v.val es h).2 e |>.mp he
    have ends := (L.segment_band_iff G e e.1).mpr rfl
    have ranges : 2 * e.1.val ≤ L.vertexRank G v.val ∧ L.vertexRank G v.val ≤ 2 * (e.1.val + 1) :=
      inc.elim (fun h => h ▸ ends.1) (fun h => h ▸ ends.2)
    have left : (P.mark 0).val ≤ (P.mark (leftSite i)).val := P.left_le i
    have right : (P.mark (rightSite j)).val ≤ (P.mark (Fin.last k)).val := P.right_le j
    have before : (P.mark (leftSite i)).val < (P.mark (rightSite i)).val := P.left_lt_right i
    have after : (P.mark (leftSite j)).val < (P.mark (rightSite j)).val := P.left_lt_right j
    rw [← adj] at after
    rw [rank] at ranges
    exact decide_eq_true ((P.span_edge_iff L G e).mpr ⟨by omega, by omega⟩)

end IntervalPartition

section Comparison

variable {V E W F Q : Type*} [Preorder Q] {m : ℕ}
  {L : Parts V n} {J : Parts W m} {G : Multigraph V E} {H : Multigraph W F}
  {P : IntervalPartition n k} {R : IntervalPartition m k}
  {a : (P.span L G).graph.Decoration Q} {b : (R.span J H).graph.Decoration Q}

/-- Regard an ordered comparison of two physical intervals as a comparison
of the same intervals indexed inside their containing spans. -/
noncomputable def importIntervalComparison (hl : G.Loopless) (hh : H.Loopless) (i : Fin k)
    (d : (L.wiredGraph G).Decoration Q) (d' : (J.wiredGraph H).Decoration Q)
    (c : OrderedImmersion ((L.bandInterval G (P.firstBand i) (P.lastBand i)).decoration d)
      ((J.bandInterval H (R.firstBand i) (R.lastBand i)).decoration d')) :
    OrderedImmersion ((P.piece L G i).decoration ((P.span L G).decoration d))
      ((R.piece J H i).decoration ((R.span J H).decoration d')) := by
  let source := P.pieceRenaming L G i
  let target := R.pieceRenaming J H i
  let da := (P.piece L G i).decoration ((P.span L G).decoration d)
  let db := (R.piece J H i).decoration ((R.span J H).decoration d')
  have hg := (P.piece L G i).graph_loopless ((P.span L G).graph_loopless (L.wired_loopless G hl))
  have hf := (R.piece J H i).graph_loopless ((R.span J H).graph_loopless (J.wired_loopless H hh))
  have left : source.decoration da = (L.bandInterval G (P.firstBand i) (P.lastBand i)).decoration d :=
    P.pieceRenaming_decoration L G d i
  have right : target.decoration db = (J.bandInterval H (R.firstBand i) (R.lastBand i)).decoration d' :=
    R.pieceRenaming_decoration J H d' i
  let renamed : OrderedImmersion (source.decoration da) (target.decoration db) :=
    ⟨c.toImmersion, by rw [left, right]; exact c.labels, by rw [left, right]; exact c.orders⟩
  exact ((source.ordered hg da).trans renamed (source.loopless hg)).trans
    (target.orderedSymm hf db) (target.loopless hf)

theorem importIntervalComparison_vertex (hl : G.Loopless) (hh : H.Loopless) (i : Fin k)
    (d : (L.wiredGraph G).Decoration Q) (d' : (J.wiredGraph H).Decoration Q)
    (c : OrderedImmersion ((L.bandInterval G (P.firstBand i) (P.lastBand i)).decoration d)
      ((J.bandInterval H (R.firstBand i) (R.lastBand i)).decoration d'))
    (v : (P.piece L G i).vertices) :
    ((importIntervalComparison hl hh i d d' c).vertex v).val.val =
      (c.vertex ((P.pieceRenaming L G i).vertex v)).val := rfl

/-- Local ordered comparisons that agree at shared physical boundaries. The two
boundary equivalences prevent a vertex in another interval from becoming an
additional branch vertex in the routes of this interval. -/
structure IntervalComparisons (P : IntervalPartition n k) (R : IntervalPartition m k)
    (a : (P.span L G).graph.Decoration Q) (b : (R.span J H).graph.Decoration Q) where
  compare : ∀ i, OrderedImmersion ((P.piece L G i).decoration a) ((R.piece J H i).decoration b)
  left : ∀ i (v : (P.piece L G i).vertices),
    L.vertexRank G v.val.val = 2 * (P.mark (leftSite i)).val ↔
      J.vertexRank H (((compare i).vertex v).val.val) = 2 * (R.mark (leftSite i)).val
  right : ∀ i (v : (P.piece L G i).vertices),
    L.vertexRank G v.val.val = 2 * (P.mark (rightSite i)).val ↔
      J.vertexRank H (((compare i).vertex v).val.val) = 2 * (R.mark (rightSite i)).val
  adjacent : ∀ {i j}, rightSite i = leftSite j → ∀ (v : (P.span L G).vertices)
    (hi : v ∈ (P.piece L G i).vertices) (hj : v ∈ (P.piece L G j).vertices),
    ((compare i).vertex ⟨v, hi⟩).val = ((compare j).vertex ⟨v, hj⟩).val

namespace IntervalComparisons

variable (C : IntervalComparisons P R a b)

/-- Pick the image in any interval containing the source vertex. -/
noncomputable def image (v : (P.span L G).vertices) : (R.span J H).vertices :=
  let choice := P.vertex_cover L G v
  ((C.compare choice.choose).vertex ⟨v, choice.choose_spec⟩).val

private theorem images_agree (i j : Fin k) (v : (P.span L G).vertices)
    (hi : v ∈ (P.piece L G i).vertices) (hj : v ∈ (P.piece L G j).vertices) :
    ((C.compare i).vertex ⟨v, hi⟩).val = ((C.compare j).vertex ⟨v, hj⟩).val := by
  have vi := (P.piece_vertex_iff L G i v).mp hi
  have vj := (P.piece_vertex_iff L G j v).mp hj
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact C.adjacent (P.shared_rank hij vi.2 vj.1).1 v hi hj
  · rfl
  · exact (C.adjacent (P.shared_rank hij vj.2 vi.1).1 v hj hi).symm

theorem image_eq (i : Fin k) (v : (P.piece L G i).vertices) :
    ((C.compare i).vertex v).val = C.image v.val :=
  C.images_agree i _ v.val v.property _

private theorem reflects_piece (j : Fin k) (v : (P.span L G).vertices)
    (hj : C.image v ∈ (R.piece J H j).vertices) : v ∈ (P.piece L G j).vertices := by
  obtain ⟨i, hi⟩ := P.vertex_cover L G v
  let x : (P.piece L G i).vertices := ⟨v, hi⟩
  have img := C.image_eq i x
  have vi := (R.piece_vertex_iff J H i (C.image v)).mp (img ▸ ((C.compare i).vertex x).property)
  have vj := (R.piece_vertex_iff J H j (C.image v)).mp hj
  rcases lt_trichotomy i j with hij | rfl | hij
  · obtain ⟨adjacent, atRight, _⟩ := R.shared_rank hij vi.2 vj.1
    have atSource : L.vertexRank G v.val = 2 * (P.mark (leftSite j)).val := by
      rw [← adjacent]
      exact (C.right i x).mpr (img.symm ▸ atRight)
    refine (P.piece_vertex_iff L G j v).mpr ⟨atSource.ge, ?_⟩
    rw [atSource]
    exact Nat.mul_le_mul_left 2 (P.left_lt_right j).le
  · exact hi
  · obtain ⟨adjacent, _, atLeft⟩ := R.shared_rank hij vj.2 vi.1
    have atSource : L.vertexRank G v.val = 2 * (P.mark (rightSite j)).val := by
      rw [adjacent]
      exact (C.left i x).mpr (img.symm ▸ atLeft)
    refine (P.piece_vertex_iff L G j v).mpr ⟨?_, atSource.le⟩
    rw [atSource]
    exact Nat.mul_le_mul_left 2 (P.left_lt_right j).le

/-- The sequence of interval indices of the incident edges at each marked vertex. -/
def PositionsAgree : Prop :=
  ∀ i (v : (P.piece L G i).vertices) xs ys,
    a.order v.val = some xs → b.order ((C.compare i).vertex v).val = some ys →
    xs.map (P.owner L G) = ys.map (R.owner J H)

/-- At a shared boundary it suffices to remember which marked incidence
positions belong to the immediately preceding physical band. -/
def SharedMasksAgree : Prop :=
  ∀ i j, rightSite i = leftSite j → ∀ (v : (P.piece L G i).vertices),
    v.val ∈ (P.piece L G j).vertices → ∀ xs ys,
    a.order v.val = some xs → b.order ((C.compare i).vertex v).val = some ys →
    xs.map (fun e => e.val.1.val + 1 == (P.mark (rightSite i)).val) =
      ys.map (fun e => e.val.1.val + 1 == (R.mark (rightSite i)).val)

private theorem sharedPositions (masks : C.SharedMasksAgree) {i j : Fin k}
    (adj : rightSite i = leftSite j) (v : (P.piece L G i).vertices)
    (vj : v.val ∈ (P.piece L G j).vertices) {xs ys}
    (hx : a.order v.val = some xs) (hy : b.order ((C.compare i).vertex v).val = some ys) :
    xs.map (P.owner L G) = ys.map (R.owner J H) := by
  have hij : i < j := by
    have h : i.val + 1 = j.val := congrArg Fin.val adj
    change i.val < j.val
    omega
  have atRight := (P.shared_rank hij ((P.piece_vertex_iff L G i v.val).mp v.property).2
    ((P.piece_vertex_iff L G j v.val).mp vj).1).2.1
  have atHost := (C.right i v).mp atRight
  let slot (earlier : Bool) : Fin k := if earlier then i else j
  have left : xs.map (P.owner L G) =
      (xs.map (fun e => e.val.1.val + 1 == (P.mark (rightSite i)).val)).map slot := by
    rw [List.map_map]
    exact List.map_congr_left (fun e he =>
      P.owner_at_boundary L G adj atRight ((a.valid _ _ hx).2 e |>.mp he))
  have right : ys.map (R.owner J H) =
      (ys.map (fun e => e.val.1.val + 1 == (R.mark (rightSite i)).val)).map slot := by
    rw [List.map_map]
    exact List.map_congr_left (fun e he =>
      R.owner_at_boundary J H adj atHost ((b.valid _ _ hy).2 e |>.mp he))
  rw [left, right, masks i j adj v vj xs ys hx hy]

private theorem unsharedPositions {i : Fin k} (v : (P.piece L G i).vertices)
    (onlyHere : ∀ j, v.val ∈ (P.piece L G j).vertices → j = i) {xs ys}
    (hx : a.order v.val = some xs) (hy : b.order ((C.compare i).vertex v).val = some ys) :
    xs.map (P.owner L G) = ys.map (R.owner J H) := by
  have sourceOwner (e) (he : e ∈ xs) : P.owner L G e = i :=
    onlyHere _ ((P.piece L G _).incident_vertex ((P.owner_eq_iff L G e _).mp rfl)
      ((a.valid _ _ hx).2 e |>.mp he))
  have hostOwner (e) (he : e ∈ ys) : R.owner J H e = i := by
    apply onlyHere _ (C.reflects_piece _ v.val _)
    rw [← C.image_eq i v]
    exact (R.piece J H _).incident_vertex ((R.owner_eq_iff J H e _).mp rfl)
      ((b.valid _ _ hy).2 e |>.mp he)
  have srcFilter : xs.filter (fun e => P.owner L G e == i) = xs :=
    List.filter_eq_self.mpr (fun e he => beq_iff_eq.mpr (sourceOwner e he))
  have dstFilter : ys.filter (fun e => R.owner J H e == i) = ys :=
    List.filter_eq_self.mpr (fun e he => beq_iff_eq.mpr (hostOwner e he))
  have so := P.projected_order L G a i v
  have ho := R.projected_order J H b i ((C.compare i).vertex v)
  rw [hx, Option.map_some, srcFilter] at so
  rw [hy, Option.map_some, dstFilter] at ho
  have len : xs.length = ys.length := by
    cases hsrc : ((P.piece L G i).decoration a).order v with
    | none => rw [hsrc] at so; contradiction
    | some es =>
      have compared := (C.compare i).orders v
      rw [hsrc] at compared so
      rw [← compared] at ho
      simp only [Option.map_some, Option.some.injEq] at so ho
      rw [← so, ← ho, List.length_map, List.length_map, List.length_map]
  rw [List.map_congr_left sourceOwner, List.map_congr_left hostOwner, List.map_const', List.map_const', len]

theorem positionsAgree_of_sharedMasks (masks : C.SharedMasksAgree) : C.PositionsAgree := by
  intro i v xs ys hx hy
  by_cases shared : ∃ j ≠ i, v.val ∈ (P.piece L G j).vertices
  · obtain ⟨j, hne, vj⟩ := shared
    let w : (P.piece L G j).vertices := ⟨v.val, vj⟩
    have source := (P.piece_vertex_iff L G i v.val).mp v.property
    have other := (P.piece_vertex_iff L G j v.val).mp vj
    rcases hne.lt_or_gt with hji | hij
    · have hsame := C.images_agree j i v.val vj v.property
      exact C.sharedPositions masks (P.shared_rank hji other.2 source.1).1 w v.property hx
        (hsame ▸ hy)
    · exact C.sharedPositions masks (P.shared_rank hij source.2 other.1).1 v vj hx hy
  · exact C.unsharedPositions v (fun j hj => by_contra (fun he => shared ⟨j, he, hj⟩)) hx hy

/-- Glue comparisons of the physical intervals into an ordered comparison of
the entire spans. The lists of interval indices at a marked vertex specify
how to interleave the orders of its incident edges. -/
noncomputable def glue (positions : C.PositionsAgree) : OrderedImmersion a b := by
  refine glueOrderedParts (P.piece L G) (R.piece J H) (P.owner L G) (R.owner J H)
    (fun e => (P.owner_eq_iff L G e _).mp rfl) (P.vertex_cover L G)
    (fun e => (R.owner_eq_iff J H e _).mp rfl) (fun i e => (R.owner_eq_iff J H e i).mpr)
    C.compare C.image C.image_eq C.reflects_piece (R.edge_separate J H) ?_
    (fun i v => P.projected_order L G a i v) ?_ ?_
  · intro v
    obtain ⟨i, hi⟩ := P.vertex_cover L G v
    let localV : (P.piece L G i).vertices := ⟨v, hi⟩
    rw [← C.image_eq i localV]
    exact (C.compare i).labels localV
  · intro i v
    rw [← C.image_eq i v]
    exact R.projected_order J H b _ _
  · intro v xs ys hxs hys
    obtain ⟨i, hi⟩ := P.vertex_cover L G v
    let localV : (P.piece L G i).vertices := ⟨v, hi⟩
    exact positions i localV xs ys hxs (C.image_eq i localV ▸ hys)

theorem glue_vertex (positions : C.PositionsAgree) (v : (P.span L G).vertices) :
    (C.glue positions).vertex v = C.image v := rfl

theorem glue_left (positions : C.PositionsAgree) (v : (P.span L G).vertices) :
    v.val ∈ L.boundary G (P.mark 0) ↔ ((C.glue positions).vertex v).val ∈ J.boundary H (R.mark 0) := by
  obtain ⟨i, hi⟩ := P.vertex_cover L G v
  let x : (P.piece L G i).vertices := ⟨v, hi⟩
  rw [C.glue_vertex, ← C.image_eq i x]
  by_cases first : i = P.firstSlot
  · subst i
    change (L.vertexRank G x.val.val = 2 * (P.mark 0).val) ↔
      J.vertexRank H (((C.compare P.firstSlot).vertex x).val.val) = 2 * (R.mark 0).val
    simpa only [P.first_left] using C.left P.firstSlot x
  · have after : 0 < (leftSite i).val := by
      by_contra! h
      exact first (Fin.ext (by change i.val = 0; exact Nat.eq_zero_of_le_zero h))
    have sourceBefore : (P.mark 0).val < (P.mark (leftSite i)).val := P.mark.strictMono after
    have targetBefore : (R.mark 0).val < (R.mark (leftSite i)).val := R.mark.strictMono after
    have inSource := ((P.piece_vertex_iff L G i x.val).mp x.property).1
    have inTarget := ((R.piece_vertex_iff J H i ((C.compare i).vertex x).val).mp
      ((C.compare i).vertex x).property).1
    change (L.vertexRank G x.val.val = 2 * (P.mark 0).val) ↔
      J.vertexRank H (((C.compare i).vertex x).val.val) = 2 * (R.mark 0).val
    exact ⟨fun h => False.elim (by omega), fun h => False.elim (by omega)⟩

theorem glue_right (positions : C.PositionsAgree) (v : (P.span L G).vertices) :
    v.val ∈ L.boundary G (P.mark (Fin.last k)) ↔
      ((C.glue positions).vertex v).val ∈ J.boundary H (R.mark (Fin.last k)) := by
  obtain ⟨i, hi⟩ := P.vertex_cover L G v
  let x : (P.piece L G i).vertices := ⟨v, hi⟩
  rw [C.glue_vertex, ← C.image_eq i x]
  by_cases last : i = P.lastSlot
  · subst i
    change (L.vertexRank G x.val.val = 2 * (P.mark (Fin.last k)).val) ↔
      J.vertexRank H (((C.compare P.lastSlot).vertex x).val.val) = 2 * (R.mark (Fin.last k)).val
    simpa only [P.last_right] using C.right P.lastSlot x
  · have before : (rightSite i).val < k := by
      by_contra! h
      exact last (Fin.ext (by change i.val = k - 1; change k ≤ i.val + 1 at h; have := i.isLt; omega))
    have sourceAfter : (P.mark (rightSite i)).val < (P.mark (Fin.last k)).val :=
      P.mark.strictMono before
    have targetAfter : (R.mark (rightSite i)).val < (R.mark (Fin.last k)).val :=
      R.mark.strictMono before
    have inSource := ((P.piece_vertex_iff L G i x.val).mp x.property).2
    have inTarget := ((R.piece_vertex_iff J H i ((C.compare i).vertex x).val).mp
      ((C.compare i).vertex x).property).2
    change (L.vertexRank G x.val.val = 2 * (P.mark (Fin.last k)).val) ↔
      J.vertexRank H (((C.compare i).vertex x).val.val) = 2 * (R.mark (Fin.last k)).val
    exact ⟨fun h => False.elim (by omega), fun h => False.elim (by omega)⟩

end IntervalComparisons

variable {d : G.Decoration Q} {d' : H.Decoration Q} {Q' : Type*} [Preorder Q']

/-- For partitions covering the entire wired layouts, assemble their local
comparisons and suppress the subdivision wires. The comparison's labels
must preserve original vertices and their labels. -/
noncomputable def glueAndSuppress (hl : G.Loopless) (hh : H.Loopless)
    {label : L.WiredVertex G → Q'} {label' : J.WiredVertex H → Q'}
    {first : P.mark 0 = 0} {last : P.mark (Fin.last k) = Fin.last n}
    {first' : R.mark 0 = 0} {last' : R.mark (Fin.last k) = Fin.last m}
    (C : IntervalComparisons P R
      ((P.span L G).decoration (L.subdividedDecoration hl d label))
      ((R.span J H).decoration (J.subdividedDecoration hh d' label')))
    (positions : C.PositionsAgree)
    (original : ∀ x : V, ∃ y : W,
      (C.image ((P.spanRenaming L G first last).vertex.symm (.inl x))).val = .inl y ∧
      d.label x ≤ d'.label y) : OrderedImmersion d d' := by
  let source := P.spanRenaming L G first last
  let target := R.spanRenaming J H first' last'
  let a := L.subdividedDecoration hl d label
  let b := J.subdividedDecoration hh d' label'
  let sourceComparison := source.symm.ordered (L.wired_loopless G hl) a
  let targetComparison := target.symm.orderedSymm (J.wired_loopless H hh) b
  have renameA : source.symm.decoration a = (P.span L G).decoration a :=
    P.spanRenaming_decoration L G a first last
  have renameB : target.symm.decoration b = (R.span J H).decoration b :=
    R.spanRenaming_decoration J H b first' last'
  let src : OrderedImmersion a ((P.span L G).decoration a) :=
    ⟨sourceComparison.toImmersion, by rw [← renameA]; exact sourceComparison.labels,
      by rw [← renameA]; exact sourceComparison.orders⟩
  let dst : OrderedImmersion ((R.span J H).decoration b) b :=
    ⟨targetComparison.toImmersion, by rw [← renameB]; exact targetComparison.labels,
      by rw [← renameB]; exact targetComparison.orders⟩
  let glued := (src.trans (C.glue positions) ((P.span L G).graph_loopless (L.wired_loopless G hl))).trans
    dst ((R.span J H).graph_loopless (J.wired_loopless H hh))
  have physical (x : V) : glued.vertex (.inl x) =
      (C.image (source.vertex.symm (.inl x))).val := rfl
  let φ : V ↪ W :=
    ⟨fun x => (original x).choose, by
      intro x y he
      apply Sum.inl.inj
      apply glued.vertex.injective
      exact (physical x).trans ((original x).choose_spec.1.trans
        ((congrArg Sum.inl he).trans (((original y).choose_spec.1).symm.trans (physical y).symm)))⟩
  exact L.ordered_reflection J hl hh glued φ
    (fun x => (physical x).trans (original x).choose_spec.1)
    (fun x => (original x).choose_spec.2) (fun _ => rfl)
    (J.subdividedDecoration_order_project hh d' label')

end Comparison
end Layout.Parts
end ImmersionAssembly.Multigraph
