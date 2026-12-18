import BandHalfJoinLayout
import LayoutDecorations
import LayoutBandPacking
import LeftToRightColours

namespace ImmersionAssembly.Multigraph.Layout.Parts

noncomputable section

variable {V E : Type*} {n : ℕ} (L : Parts V n) (G : Multigraph V E) [Fintype E]

/-- A maximum crossing packing together with its saturating physical cut. -/
structure SaturatedBand (i : Fin n) where
  count : ℕ
  packing : L.BandPacking G i (Fin count)
  covers : packing.CoversWires L G i
  shore : Set (L.bandVertices G i)
  leftInside : L.leftBoundary G i ⊆ shore
  rightOutside : Disjoint (L.rightBoundary G i) shore
  saturated : Fintype.card (Fin count) = ((L.bandGraph G i).cut ∅ shore).card

variable {L G} {i : Fin n}

namespace SaturatedBand

abbrev Path (band : L.SaturatedBand G i) := Fin band.count

variable (band : L.SaturatedBand G i)

@[simp] theorem mem_cut_iff (e : L.BandEdge G i) :
    e ∈ (L.bandGraph G i).cut ∅ band.shore ↔ ¬ ((L.bandGraph G i).tail e ∈ band.shore ↔
      (L.bandGraph G i).head e ∈ band.shore) := by simp

private theorem unique_crossing (a : band.Path) :
    ∃! e, e ∈ (band.packing.path a).edges ∧ e ∈ (L.bandGraph G i).cut ∅ band.shore := by
  have meets (p : band.Path) := (band.packing.path p).reaches.hits_cut
    (band.leftInside (band.packing.path p).left_mem)
    (fun h => Set.disjoint_left.mp band.rightOutside (band.packing.path p).right_mem h)
  exact (packing_saturates_cut band.shore (fun p => (band.packing.path p).edges)
    band.packing.disjoint meets band.saturated).1 a

private def crossing (a : band.Path) : (L.bandGraph G i).BandCutEdge band.shore :=
  ⟨(band.unique_crossing a).exists.choose,
    (band.mem_cut_iff _).mp (band.unique_crossing a).exists.choose_spec.2⟩

private theorem crossing_mem (a : band.Path) : (band.crossing a).val ∈ (band.packing.path a).edges :=
  (band.unique_crossing a).exists.choose_spec.1

/-- The bijection between paths and cut edges, with physical band edge names. -/
def cutEquiv : band.Path ≃ (L.bandGraph G i).BandCutEdge band.shore := by
  classical
  apply Equiv.ofBijective band.crossing
  constructor
  · intro a a' h
    by_contra ne
    have eq := congrArg Subtype.val h
    exact Set.disjoint_left.mp (band.packing.disjoint ne) (band.crossing_mem a) (eq ▸ band.crossing_mem a')
  · intro f
    have atCut := (band.mem_cut_iff f.val).mpr f.property
    have meets (a : band.Path) : ∃ e ∈ (band.packing.path a).edges, e ∈ (L.bandGraph G i).cut ∅ band.shore := ⟨(band.crossing a).val, band.crossing_mem a,
      (band.mem_cut_iff _).mpr (band.crossing a).property⟩
    obtain ⟨a, ha, _⟩ := (packing_saturates_cut band.shore (fun a => (band.packing.path a).edges)
      band.packing.disjoint meets band.saturated).2 f.val atCut
    exact ⟨a, Subtype.ext ((band.unique_crossing a).unique
      (band.unique_crossing a).exists.choose_spec ⟨ha, atCut⟩)⟩

@[simp] theorem cutEquiv_mem (a : band.Path) : (band.cutEquiv a).val ∈ (band.packing.path a).edges :=
  band.crossing_mem a

theorem cutEquiv_eq_of_mem (a : band.Path) (e : (L.bandGraph G i).BandCutEdge band.shore)
    (mem : e.val ∈ (band.packing.path a).edges) : band.cutEquiv a = e :=
  Subtype.ext ((band.unique_crossing a).unique (band.unique_crossing a).exists.choose_spec
    ⟨mem, (band.mem_cut_iff _).mpr e.property⟩)

/-- Give the physical cut edge the colour of the unique path that uses it. -/
def cutPaint {T : Type*} (paint : band.Path → Option T) (e : L.BandEdge G i) : Option T := by
  classical
  exact if h : e ∈ (L.bandGraph G i).cut ∅ band.shore then paint (band.cutEquiv.symm ⟨e, (band.mem_cut_iff e).mp h⟩)
  else none

@[simp] theorem cutPaint_cutEquiv {T : Type*} (paint : band.Path → Option T) (a : band.Path) :
    band.cutPaint paint (band.cutEquiv a).val = paint a := by
  classical
  rw [cutPaint, dif_pos ((band.mem_cut_iff _).mpr (band.cutEquiv a).property)]
  exact congrArg paint (band.cutEquiv.symm_apply_apply a)

theorem cutPaint_eq_of_mem {T : Type*} (paint : band.Path → Option T) (e : L.BandEdge G i) (a : band.Path)
    (cut : e ∈ (L.bandGraph G i).cut ∅ band.shore) (mem : e ∈ (band.packing.path a).edges) :
    band.cutPaint paint e = paint a := by
  rw [← band.cutPaint_cutEquiv paint a]
  exact congrArg (band.cutPaint paint) (congrArg Subtype.val
    (band.cutEquiv_eq_of_mem a ⟨e, (band.mem_cut_iff _).mp cut⟩ mem).symm)

/-- The bijection with packing paths preserves each colour class on the cut. -/
theorem card_cutPaint {T : Type*} (paint : band.Path → Option T) (t : Option T) :
    Nat.card {e : (L.bandGraph G i).BandCutEdge band.shore // band.cutPaint paint e.val = t} =
      Nat.card {a : band.Path // paint a = t} := by
  apply Nat.card_congr
  exact band.cutEquiv.symm.subtypeEquiv (fun e => by
    change band.cutPaint paint e.val = t ↔ paint (band.cutEquiv.symm e) = t
    rw [← band.cutPaint_cutEquiv paint (band.cutEquiv.symm e), band.cutEquiv.apply_symm_apply])

end SaturatedBand

private def wireName : L.WiredVertex G → Option E
  | .inl _ => none
  | .inr p => some p.val.1

omit [Fintype E] in
private theorem wireName_some {j : Fin (n + 1)} {v : L.WiredVertex G}
    (boundary : v ∈ L.boundary G j) {e : E} (name : wireName (L := L) (G := G) v = some e) :
    ∃ p : L.Wire G, v = .inr p ∧ p.val = (e, j) := by
  cases v with
  | inl v => cases name
  | inr p =>
    exact ⟨p, rfl, Prod.ext (Option.some.inj name) ((L.boundary_wire G).mp boundary)⟩

omit [Fintype E] in
private theorem wireName_none {j : Fin (n + 1)} {v : L.WiredVertex G}
    (boundary : v ∈ L.boundary G j) (name : wireName (L := L) (G := G) v = none) :
    v = .inl (L.site j) := by
  cases v with
  | inl v => exact congrArg Sum.inl ((L.boundary_original G).mp boundary)
  | inr p => cases name

omit [Fintype E] in
private theorem boundary_eq_of_wireName {j : Fin (n + 1)} {u v : L.WiredVertex G}
    (hu : u ∈ L.boundary G j) (hv : v ∈ L.boundary G j)
    (same : wireName (L := L) (G := G) u = wireName (L := L) (G := G) v) : u = v := by
  cases name : wireName (L := L) (G := G) u with
  | none => exact (wireName_none hu name).trans (wireName_none hv (same.symm.trans name)).symm
  | some e =>
    obtain ⟨p, rfl, hp⟩ := wireName_some hu name
    obtain ⟨q, rfl, hq⟩ := wireName_some hv (same.symm.trans name)
    exact congrArg Sum.inr (Subtype.ext (hp.trans hq.symm))

private theorem incident_on_reach {A B : Type*} [Fintype B] {H : Multigraph A B}
    {x y : A} {P : Set B} (r : H.Reaches P x y) (ne : x ≠ y) :
    ∃ e ∈ P, H.Incident e x := by
  classical
  obtain ⟨e, he, cut⟩ := r.hits_cut (Set.mem_singleton x) (by simpa using ne.symm)
  have hc := (H.mem_cut.mp cut).2.2
  refine ⟨e, he, ?_⟩
  by_contra no
  exact hc (iff_of_false (fun h => no (Or.inl h)) (fun h => no (Or.inr h)))

omit [Fintype E] in
private theorem BandCrossing.ends_distinct (p : L.BandCrossing G i) : p.left ≠ p.right := by
  have l := p.left_mem
  have r := p.right_mem
  change L.vertexRank G p.left.val = 2 * i.val at l
  change L.vertexRank G p.right.val = 2 * (i.val + 1) at r
  intro eq
  rw [eq] at l
  omega

private theorem SaturatedBand.unique_at_wire (band : L.SaturatedBand G i)
    {a a' : band.Path} {v : L.bandVertices G i} {p : L.Wire G} (hp : v.val = .inr p)
    (ha : ∃ e ∈ (band.packing.path a).edges, (L.bandGraph G i).Incident e v)
    (ha' : ∃ e ∈ (band.packing.path a').edges, (L.bandGraph G i).Incident e v) : a = a' := by
  obtain ⟨e, he, hinc⟩ := ha
  obtain ⟨f, hf, hfinc⟩ := ha'
  have unique := (Finite.card_le_one_iff_subsingleton).mp (L.band_wire_degree G i v hp)
  have eq : e = f := congrArg Subtype.val (unique.elim ⟨e, hinc⟩ ⟨f, hfinc⟩)
  by_contra ne
  exact Set.disjoint_left.mp (band.packing.disjoint ne) he (eq ▸ hf)

variable {k b : ℕ} (locate : Fin k ↪ Fin n)

/-- Compatible packings along an actual interval of good bands. -/
structure PaintedRun where
  consecutive : ∀ ⦃j j' : Fin k⦄, j'.val = j.val + 1 → (locate j').val = (locate j).val + 1
  band : ∀ j, L.SaturatedBand G (locate j)
  paint : ∀ j, (band j).Path → Option (Fin b)
  once : ∀ j c, ∃! a, paint j a = some c
  ordinary : ∀ j a, paint j a = none →
    ((band j).packing.path a).left = L.bandLeftSite G (locate j) ∧
    ((band j).packing.path a).right = L.bandRightSite G (locate j)
  aligned : ∀ ⦃j j' : Fin k⦄, j'.val = j.val + 1 → ∀ ⦃a a'⦄ ⦃c⦄,
    paint j a = some c → paint j' a' = some c →
    ((band j).packing.path a).right.val = ((band j').packing.path a').left.val

variable {locate}

namespace PaintedRun

/-- The minimum capacities and wire widths give a common colouring of
the selected crossing packings. -/
theorem exists_painting_of_capacity {w : ℕ} (minimum : L.Minimum G w) (_positive : 0 < b) (width : 2 * (w - 1) ≤ b)
    (consecutive : ∀ ⦃j j' : Fin k⦄, j'.val = j.val + 1 → (locate j').val = (locate j).val + 1)
    (band : ∀ j, L.SaturatedBand G (locate j)) (capacity : ∀ j, b ≤ Fintype.card (band j).Path) :
    ∃ run : PaintedRun (L := L) (G := G) (b := b) locate, run.band = band := by
  classical
  let I := Σ j : Fin k, (band j).Path
  let left (a : I) := wireName (L := L) (G := G) ((band a.1).packing.path a.2).left.val
  let right (a : I) := wireName (L := L) (G := G) ((band a.1).packing.path a.2).right.val
  have uniqueLeft ⦃a a' : I⦄ ⦃e : E⦄ (same : a.1 = a'.1)
      (ha : left a = some e) (ha' : left a' = some e) : a = a' := by
    rcases a with ⟨j, a⟩
    rcases a' with ⟨j', a'⟩
    change j = j' at same
    subst j'
    let p := (band j).packing.path a
    let q := (band j).packing.path a'
    have v := Subtype.ext (boundary_eq_of_wireName p.left_mem q.left_mem (ha.trans ha'.symm))
    obtain ⟨x, hx, _⟩ := wireName_some p.left_mem ha
    exact congrArg (Sigma.mk j) ((band j).unique_at_wire hx
      (incident_on_reach p.reaches p.ends_distinct) (v ▸ incident_on_reach q.reaches q.ends_distinct))
  have uniqueRight ⦃a a' : I⦄ ⦃e : E⦄ (same : a.1 = a'.1)
      (ha : right a = some e) (ha' : right a' = some e) : a = a' := by
    rcases a with ⟨j, a⟩
    rcases a' with ⟨j', a'⟩
    change j = j' at same
    subst j'
    let p := (band j).packing.path a
    let q := (band j).packing.path a'
    have v := Subtype.ext (boundary_eq_of_wireName p.right_mem q.right_mem (ha.trans ha'.symm))
    obtain ⟨x, hx, _⟩ := wireName_some p.right_mem ha
    exact congrArg (Sigma.mk j) ((band j).unique_at_wire hx
      (incident_on_reach p.reaches.symm p.ends_distinct.symm)
      (v ▸ incident_on_reach q.reaches.symm q.ends_distinct.symm))
  have large (j : Fin k) : b ≤ (Finset.univ.filter (fun a : I => a.1 = j)).card := by
    let eq : {a : I // a.1 = j} ≃ (band j).Path :=
      { toFun := fun a => a.property ▸ a.val.2
        invFun := fun a => ⟨⟨j, a⟩, rfl⟩
        left_inv := by rintro ⟨⟨i, a⟩, eq⟩; change i = j at eq; cases eq; rfl
        right_inv := fun _ => rfl }
    have card := Fintype.card_congr eq
    rw [Fintype.card_subtype] at card
    exact (capacity j).trans_eq card.symm
  have bypassAt {j : Fin (n + 1)} {v : L.WiredVertex G}
      (hv : v ∈ L.boundary G j) {e : E} (name : wireName (L := L) (G := G) v = some e) :
      L.bypass G j e := by
    obtain ⟨p, _, eq⟩ := wireName_some hv name
    simpa [eq] using p.property
  have load (j : Fin k) : (Finset.univ.filter (fun a : I => a.1 = j ∧ HasWire left right a)).card ≤ b := by
    let ls := leftSite (locate j)
    let rs := rightSite (locate j)
    let leftWires := G.cut {L.site ls} (L.shore ls)
    let rightWires := G.cut {L.site rs} (L.shore rs)
    refine (wire_load_bound Sigma.fst left right j leftWires rightWires ?_ ?_ uniqueLeft uniqueRight).trans ?_
    · rintro ⟨i, a⟩ e eq he
      change i = j at eq
      subst i
      exact (L.bypass_iff_mem_cut G).mp (bypassAt ((band j).packing.path a).left_mem he)
    · rintro ⟨i, a⟩ e eq he
      change i = j at eq
      subst i
      exact (L.bypass_iff_mem_cut G).mp (bypassAt ((band j).packing.path a).right_mem he)
    · have h₁ : leftWires.card < w := minimum.narrow ls
      have h₂ : rightWires.card < w := minimum.narrow rs
      omega
  have coverLeft (j : Fin k) {e : E} (passes : L.bypass G (leftSite (locate j)) e) :
      ∃ a : (band j).Path, left ⟨j, a⟩ = some e := by
    let p : L.Wire G := ⟨(e, leftSite (locate j)), passes⟩
    let v : L.bandVertices G (locate j) := ⟨.inr p, by
      change 2 * (locate j).val ≤ 2 * (locate j).val ∧ 2 * (locate j).val ≤ 2 * ((locate j).val + 1)
      omega⟩
    obtain ⟨a, ha⟩ := (band j).covers.1 v rfl ⟨p, rfl⟩
    exact ⟨a, congrArg (fun x : L.bandVertices G (locate j) => wireName (L := L) (G := G) x.val) ha⟩
  have coverRight (j : Fin k) {e : E} (passes : L.bypass G (rightSite (locate j)) e) :
      ∃ a : (band j).Path, right ⟨j, a⟩ = some e := by
    let p : L.Wire G := ⟨(e, rightSite (locate j)), passes⟩
    let v : L.bandVertices G (locate j) := ⟨.inr p, by
      change 2 * (locate j).val ≤ 2 * ((locate j).val + 1) ∧
        2 * ((locate j).val + 1) ≤ 2 * ((locate j).val + 1)
      omega⟩
    obtain ⟨a, ha⟩ := (band j).covers.2 v rfl ⟨p, rfl⟩
    exact ⟨a, congrArg (fun x : L.bandVertices G (locate j) => wireName (L := L) (G := G) x.val) ha⟩
  obtain ⟨paint, once, onWires, linked⟩ := colour_run_paths_left_to_right
    Sigma.fst left right uniqueLeft uniqueRight large load
  refine ⟨⟨fun {j j'} next => @consecutive j j' next, band, fun j a => paint ⟨j, a⟩, ?_, ?_, ?_⟩, rfl⟩
  · intro j c
    obtain ⟨⟨i, a⟩, ⟨eq, ha⟩, unique⟩ := once j c
    change i = j at eq
    subst i
    refine ⟨a, ha, fun a' h => ?_⟩
    exact eq_of_heq (Sigma.mk.inj_iff.mp (unique ⟨j, a'⟩ ⟨rfl, h⟩)).2
  · intro j a h
    let p := (band j).packing.path a
    have noWire : ¬ HasWire left right ⟨j, a⟩ := by
      intro wire
      obtain ⟨c, hc⟩ := onWires ⟨j, a⟩ wire
      rw [h] at hc
      contradiction
    have atLeft : left ⟨j, a⟩ = none := by_contradiction fun h => noWire (Or.inl h)
    have atRight : right ⟨j, a⟩ = none := by_contradiction fun h => noWire (Or.inr h)
    exact ⟨Subtype.ext (wireName_none p.left_mem atLeft), Subtype.ext (wireName_none p.right_mem atRight)⟩
  · intro j j' next a a' c ha ha'
    let p := (band j).packing.path a
    let q := (band j').packing.path a'
    have adjacent : leftSite (locate j') = rightSite (locate j) := Fin.ext (consecutive next)
    have names : right ⟨j, a⟩ = left ⟨j', a'⟩ := by
      refine adjacent_colour_endpoints Sigma.fst left right paint once linked ?_ ?_ (i := ⟨j, a⟩)
        (j := ⟨j', a'⟩) next ha ha'
      · intro x l e hl hx
        have eq : leftSite (locate l) = rightSite (locate x.1) := Fin.ext (consecutive hl)
        obtain ⟨y, hy⟩ := coverLeft l (eq.symm ▸ bypassAt ((band x.1).packing.path x.2).right_mem hx)
        exact ⟨⟨l, y⟩, rfl, hy⟩
      · intro y l e hl hy
        have eq : leftSite (locate y.1) = rightSite (locate l) := Fin.ext (consecutive hl)
        obtain ⟨x, hx⟩ := coverRight l (eq ▸ bypassAt ((band y.1).packing.path y.2).left_mem hy)
        exact ⟨⟨l, x⟩, rfl, hx⟩
    exact boundary_eq_of_wireName p.right_mem (adjacent ▸ q.left_mem) names

theorem exists_of_capacity {w : ℕ} (minimum : L.Minimum G w) (_positive : 0 < b) (width : 2 * (w - 1) ≤ b)
    (consecutive : ∀ ⦃j j' : Fin k⦄, j'.val = j.val + 1 → (locate j').val = (locate j).val + 1)
    (band : ∀ j, L.SaturatedBand G (locate j)) (capacity : ∀ j, b ≤ Fintype.card (band j).Path) :
    Nonempty (PaintedRun (L := L) (G := G) (b := b) locate) := by
  obtain ⟨run, _⟩ := exists_painting_of_capacity minimum _positive width consecutive band capacity
  exact ⟨run⟩

variable (run : PaintedRun (L := L) (G := G) (b := b) locate)

/-- The unique path of a colour in a band of the run. -/
def colourPath (j : Fin k) (c : Fin b) : (run.band j).Path := (run.once j c).exists.choose

@[simp] theorem paint_colourPath (j : Fin k) (c : Fin b) : run.paint j (run.colourPath j c) = some c :=
  (run.once j c).exists.choose_spec

/-- Each colour occupies a distinct path of the packing. -/
theorem colourCapacity (j : Fin k) : b ≤ Nat.card (run.band j).Path := by
  have injective : Function.Injective (run.colourPath j) := by
    intro c d same
    have paint := congrArg (run.paint j) same
    simpa only [run.paint_colourPath, Option.some.injEq] using paint
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective (run.colourPath j) injective

theorem eq_colourPath {j : Fin k} {a : (run.band j).Path} {c : Fin b} (paint : run.paint j a = some c) :
    a = run.colourPath j c := (run.once j c).unique paint (run.paint_colourPath j c)

/-- Endpoint of the common colour at the left of the band. The ordinary
paths have the site itself as their common endpoint even if there are none. -/
def leftEnd (j : Fin k) : Option (Fin b) → L.bandVertices G (locate j)
  | none => L.bandLeftSite G (locate j)
  | some c => ((run.band j).packing.path (run.colourPath j c)).left

/-- Endpoint of the common colour at the right of the band. -/
def rightEnd (j : Fin k) : Option (Fin b) → L.bandVertices G (locate j)
  | none => L.bandRightSite G (locate j)
  | some c => ((run.band j).packing.path (run.colourPath j c)).right

@[simp] theorem leftEnd_paint (j : Fin k) (a : (run.band j).Path) :
    run.leftEnd j (run.paint j a) = ((run.band j).packing.path a).left := by
  cases h : run.paint j a with
  | none =>
    exact (run.ordinary j a h).1.symm
  | some c => exact congrArg (fun x => ((run.band j).packing.path x).left) (run.eq_colourPath h).symm

@[simp] theorem rightEnd_paint (j : Fin k) (a : (run.band j).Path) :
    run.rightEnd j (run.paint j a) = ((run.band j).packing.path a).right := by
  cases h : run.paint j a with
  | none =>
    exact (run.ordinary j a h).2.symm
  | some c => exact congrArg (fun x => ((run.band j).packing.path x).right) (run.eq_colourPath h).symm

/-- The path endpoints of each tag agree on the physical shared boundary. -/
theorem sharedEnd {j j' : Fin k} (next : j'.val = j.val + 1) (t : Option (Fin b)) :
    (run.rightEnd j t).val = (run.leftEnd j' t).val := by
  cases t with
  | none =>
    change Sum.inl (L.site (rightSite (locate j))) = Sum.inl (L.site (leftSite (locate j')))
    exact congrArg (fun idx => Sum.inl (L.site idx)) (Fin.ext (run.consecutive next).symm)
  | some c =>
    exact run.aligned next (run.paint_colourPath j c) (run.paint_colourPath j' c)


include run in
theorem locate_strictMono : StrictMono locate := by
  cases k with
  | zero => intro j; exact Fin.elim0 j
  | succ k =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    have step : j.succ.val = j.castSucc.val + 1 := rfl
    show (locate j.castSucc).val < (locate j.succ).val
    rw [run.consecutive step]
    exact Nat.lt_succ_self _

variable {first last : Fin k} (gap : first < last)

/-- The number of bands strictly between the two end bands. -/
abbrev innerCount (first last : Fin k) := last.val - first.val - 1

private def beforeInner (position : ℕ) (valid : position ≤ innerCount first last) : Fin k :=
  ⟨first.val + position, by have := last.isLt; have : first.val < last.val := gap; dsimp [innerCount] at valid; omega⟩

private theorem beforeInner_bounds (position : ℕ) (valid : position ≤ innerCount first last) :
    first ≤ beforeInner gap position valid ∧ beforeInner gap position valid < last := by
  have : first.val < last.val := gap
  change position ≤ last.val - first.val - 1 at valid
  change first.val ≤ first.val + position ∧ first.val + position < last.val
  omega

private def innerAt (position : ℕ) (valid : position < innerCount first last) : Fin k :=
  beforeInner gap (position + 1) valid

private theorem innerAt_bounds (position : ℕ) (valid : position < innerCount first last) :
    first < innerAt gap position valid ∧ innerAt gap position valid < last :=
  ⟨Nat.lt_add_of_pos_right (Nat.zero_lt_succ _), (beforeInner_bounds gap (position + 1) valid).2⟩

private abbrev interval := L.bandInterval G (locate first) (locate last)

/-- The boundary after each band preceding an intermediate band, and the
last internal boundary preceding the right end band. -/
def intervalBoundary (position : ℕ) (t : Option (Fin b)) : (interval (L := L) (G := G) (locate := locate)
    (first := first) (last := last)).vertices := by
  if h : position ≤ innerCount first last then
    let j := beforeInner gap position h
    have bounds := beforeInner_bounds gap position h
    exact L.intervalVertex G ⟨run.locate_strictMono.monotone bounds.1, run.locate_strictMono.monotone bounds.2.le⟩
      (run.rightEnd j t)
  else
    exact L.intervalVertex G ⟨le_rfl, (run.locate_strictMono gap).le⟩ (run.rightEnd first t)

@[simp] theorem intervalBoundary_zero (t : Option (Fin b)) :
    run.intervalBoundary gap 0 t = L.intervalVertex G ⟨le_rfl, (run.locate_strictMono gap).le⟩
      (run.rightEnd first t) := by
  rw [intervalBoundary, dif_pos (Nat.zero_le _)]
  apply Subtype.ext
  have index : beforeInner gap 0 (Nat.zero_le _) = first := Fin.ext (Nat.add_zero _)
  change (run.rightEnd (beforeInner gap 0 (Nat.zero_le _)) t).val = (run.rightEnd first t).val
  rw [index]

theorem intervalBoundary_last (t : Option (Fin b)) :
    run.intervalBoundary gap (innerCount first last) t =
      L.intervalVertex G ⟨(run.locate_strictMono gap).le, le_rfl⟩ (run.leftEnd last t) := by
  rw [intervalBoundary, dif_pos le_rfl]
  apply Subtype.ext
  apply run.sharedEnd
  have : first.val < last.val := gap
  dsimp [beforeInner, innerCount]
  omega

private theorem intervalBoundary_inner (position : ℕ) (h : position < innerCount first last) (t : Option (Fin b)) :
    let j := innerAt gap position h
    let bounds := innerAt_bounds gap position h
    let hi := ⟨(run.locate_strictMono bounds.1).le, (run.locate_strictMono bounds.2).le⟩
    run.intervalBoundary gap position t = L.intervalVertex G hi (run.leftEnd j t) ∧
      run.intervalBoundary gap (position + 1) t = L.intervalVertex G hi (run.rightEnd j t) := by
  dsimp only
  constructor
  · rw [intervalBoundary, dif_pos h.le]
    apply Subtype.ext
    exact run.sharedEnd (Nat.add_assoc first.val position 1) t
  · have hnext : position + 1 ≤ innerCount first last := h
    rw [intervalBoundary, dif_pos hnext]
    rfl

private def middleIndex (position : ℕ) : Fin k :=
  if h : position < innerCount first last then innerAt gap position h else first

private theorem middleIndex_bounds (position : ℕ) (h : position < innerCount first last) :
    first < middleIndex gap position ∧ middleIndex gap position < last := by
  rw [middleIndex, dif_pos h]
  exact innerAt_bounds gap position h

/-- Intermediate paths carry the run's paint, transported to their segment
edges in the physical host interval. -/
def intervalInnerPacking :
    let H := interval (L := L) (G := G) (locate := locate) (first := first) (last := last)
    let left := L.intervalShore G ⟨le_rfl, (run.locate_strictMono gap).le⟩ (run.band first).shore
    let right := L.intervalShore G ⟨(run.locate_strictMono gap).le, le_rfl⟩ (run.band last).shoreᶜ
    BandHalfJoin.InnerPacking H.graph (left ∪ right)ᶜ (run.intervalBoundary gap)
      (innerCount first last) (fun position => (run.band (middleIndex gap position)).Path) := by
  dsimp only
  refine L.innerPacking G (run.locate_strictMono gap) (X := (run.band first).shore)
    (Y := (run.band last).shoreᶜ) (run.band first).rightOutside
    (Set.disjoint_left.mpr fun _ hl hr => hr ((run.band last).leftInside hl))
    (fun p => locate (middleIndex gap p)) ?_ ?_ (fun p _ => (run.band (middleIndex gap p)).packing)
    (fun p => run.paint (middleIndex gap p)) (run.intervalBoundary gap) ?_
  · intro p hp
    obtain ⟨hleft, hright⟩ := middleIndex_bounds gap p hp
    exact ⟨run.locate_strictMono hleft, run.locate_strictMono hright⟩
  · intro p q hp hq ne eq
    have same := locate.injective eq
    simp only [middleIndex, dif_pos hp, dif_pos hq] at same
    have vals := congrArg Fin.val same
    dsimp [innerAt, beforeInner] at vals
    omega
  · intro p hp a
    dsimp only
    have eq : middleIndex gap p = innerAt gap p hp := by rw [middleIndex, dif_pos hp]
    let t := run.paint (middleIndex gap p) a
    have aligned := run.intervalBoundary_inner gap p hp t
    constructor
    · apply Subtype.ext
      exact (congrArg Subtype.val aligned.1).trans
        ((congrArg (fun j => (run.leftEnd j t).val) eq.symm).trans
          (congrArg Subtype.val (run.leftEnd_paint (middleIndex gap p) a)))
    · apply Subtype.ext
      exact (congrArg Subtype.val aligned.2).trans
        ((congrArg (fun j => (run.rightEnd j t).val) eq.symm).trans
          (congrArg Subtype.val (run.rightEnd_paint (middleIndex gap p) a)))


private theorem cut_compl {A B : Type*} (H : Multigraph A B) [Fintype B] (S : Set A) :
    H.cut ∅ Sᶜ = H.cut ∅ S := by
  ext e
  simp only [mem_cut, Set.notMem_empty, not_false_eq_true, true_and, Set.mem_compl_iff]
  tauto

private theorem outside_compl (j : Fin k) : Disjoint (L.leftBoundary G (locate j)) (run.band j).shoreᶜ :=
  Set.disjoint_left.mpr fun _ hl hr => hr ((run.band j).leftInside hl)

section Join

variable {A B Q : Type*} [Fintype B] [Preorder Q] {m : ℕ}
variable {S : Parts A m} {K : Multigraph A B} {i : Fin m}
variable (source : S.SaturatedBand K i) (paint : source.Path → Option (Fin b))
variable {a : ((S.bandGraph K i).planted source.shore).Decoration Q}
variable {b' : ((S.bandGraph K i).planted source.shoreᶜ).Decoration Q}
variable {x : ((L.bandGraph G (locate first)).planted (run.band first).shore).Decoration Q}
variable {y : ((L.bandGraph G (locate last)).planted (run.band last).shoreᶜ).Decoration Q}
variable (left : CutTerminalComparison a x none none (fun e => source.cutPaint paint e.val)
  (fun e => (run.band first).cutPaint (run.paint first) e.val))
variable (right : CutTerminalComparison b' y none none (fun e => source.cutPaint paint e.val)
  (fun e => (run.band last).cutPaint (run.paint last) e.val))

/-- The selected half comparisons for a source band and a nontrivial host
interval, with common path tags on both copies of each source cut edge. -/
abbrev intervalJoin (hl : G.Loopless) := L.intervalHalfJoin G hl (run.locate_strictMono gap)
  (run.band first).rightOutside (run.outside_compl last) left right

/-- The half comparisons prescribed by a weighted-path match can be joined
across the physical host interval. The only required capacity comparison is
for the ordinary paths in each intermediate band. -/
theorem intervalJoin_middle (hl : G.Loopless) (sourceOnce : ∀ c, ∃! a, paint a = some c)
    (capacity : ∀ j, first < j → j < last →
      Nat.card source.Path - b ≤ Nat.card (run.band j).Path - b) :
    Nonempty (run.intervalJoin gap source paint left right hl).Middle := by
  classical
  let branch := run.intervalJoin gap source paint left right hl
  let firstLe : locate first ≤ locate last := (run.locate_strictMono gap).le
  let leftLift := L.intervalEdge G ⟨le_rfl, firstLe⟩
  let rightLift := L.intervalEdge G ⟨firstLe, le_rfl⟩
  have leftAligned (a : (run.band first).Path) :
      run.intervalBoundary gap 0 (run.paint first a) =
        L.intervalVertex G ⟨le_rfl, firstLe⟩ ((run.band first).packing.path a).right := by
    rw [intervalBoundary_zero, rightEnd_paint]
  have rightAligned (a : (run.band last).Path) :
      run.intervalBoundary gap (innerCount first last) (run.paint last a) =
        L.intervalVertex G ⟨firstLe, le_rfl⟩ ((run.band last).packing.path a).left := by
    rw [intervalBoundary_last, leftEnd_paint]
  have rightContains : L.rightBoundary G (locate last) ⊆ (run.band last).shoreᶜ :=
    fun _ h hr => Set.disjoint_left.mp (run.band last).rightOutside h hr
  obtain ⟨lp, lregion, lpaint, ledges, lcover⟩ := L.left_endPacking G (run.locate_strictMono gap)
    (run.band first).leftInside (run.band first).rightOutside (run.outside_compl last)
    (run.band first).packing (run.paint first) (run.intervalBoundary gap 0) leftAligned (run.band first).saturated
  obtain ⟨rp, rregion, rpaint, redges, rcover⟩ := L.right_endPacking G (run.locate_strictMono gap)
    rightContains (run.band first).rightOutside (run.outside_compl last)
    (run.band last).packing (run.paint last) (run.intervalBoundary gap (innerCount first last)) rightAligned
    (by rw [cut_compl]; exact (run.band last).saturated)
  have leftCut (a : (run.band first).Path) :
      lp.cutEdge a = leftLift ((run.band first).cutEquiv a).val := by
    symm
    apply lp.cut_unique a
    · rw [ledges]
      exact Set.mem_image_of_mem _ ((run.band first).cutEquiv_mem a)
    · rw [← L.left_intervalCut G firstLe (run.band first).rightOutside]
      exact Finset.mem_map.mpr ⟨_, ((run.band first).mem_cut_iff _).mpr ((run.band first).cutEquiv a).property, rfl⟩
  have rightCut (a : (run.band last).Path) :
      rp.cutEdge a = rightLift ((run.band last).cutEquiv a).val := by
    symm
    apply rp.cut_unique a
    · rw [redges]
      exact Set.mem_image_of_mem _ ((run.band last).cutEquiv_mem a)
    · rw [← L.right_intervalCut G firstLe (run.outside_compl last), cut_compl]
      exact Finset.mem_map.mpr ⟨_, ((run.band last).mem_cut_iff _).mpr ((run.band last).cutEquiv a).property, rfl⟩
  apply L.intervalMiddle G (run.locate_strictMono gap) (run.intervalBoundary gap) branch lp rp
    (run.intervalInnerPacking gap) lcover rcover (by rw [lregion]) (by rw [rregion])
  · intro j hj
    obtain ⟨hleft, hright⟩ := middleIndex_bounds gap j hj
    exact ⟨locate (middleIndex gap j), ⟨run.locate_strictMono hleft, run.locate_strictMono hright⟩,
      by simp only [intervalInnerPacking, innerPacking, id_eq, dif_pos hj, subset_rfl]⟩
  · intro e
    rfl
  · intro a f same
    let names := L.left_intervalPlantRenaming G firstLe (run.band first).rightOutside
    have cut := leftCut a
    have edge : (names.edge.symm f).val = ((run.band first).cutEquiv a).val := by
      apply leftLift.injective
      change (names.edge (names.edge.symm f)).val = _
      rw [Equiv.apply_symm_apply, same, cut]
    change (run.band first).cutPaint (run.paint first) (names.edge.symm f).val = lp.tag a
    rw [edge, lpaint, SaturatedBand.cutPaint_cutEquiv]
  · intro a f same
    let names := L.right_intervalPlantRenaming G firstLe (run.outside_compl last)
    have cut := rightCut a
    have edge : (names.edge.symm f).val = ((run.band last).cutEquiv a).val := by
      apply rightLift.injective
      change (names.edge (names.edge.symm f)).val = _
      rw [Equiv.apply_symm_apply, same, cut]
    change (run.band last).cutPaint (run.paint last) (names.edge.symm f).val = rp.tag a
    rw [edge, rpaint, SaturatedBand.cutPaint_cutEquiv]
  · intro j hj
    have hb := middleIndex_bounds gap j hj
    change Nat.card {e : (S.bandGraph K i).BandCutEdge source.shore // source.cutPaint paint e.val = none} ≤
      Nat.card {p : (run.band (middleIndex gap j)).Path // run.paint (middleIndex gap j) p = none}
    rw [source.card_cutPaint, BandHalfJoin.card_ordinary_paths paint sourceOnce,
      BandHalfJoin.card_ordinary_paths _ (run.once _)]
    exact capacity _ hb.1 hb.2
  · intro t e f he hf
    change source.cutPaint paint e.val = some t at he
    change source.cutPaint paint f.val = some t at hf
    rw [← source.cutEquiv.apply_symm_apply e] at he
    rw [← source.cutEquiv.apply_symm_apply f] at hf
    simp only [SaturatedBand.cutPaint_cutEquiv] at he hf
    exact source.cutEquiv.symm.injective ((sourceOnce t).unique he hf)
  · intro j _ t
    exact (run.once (middleIndex gap j) t).exists

end Join

end PaintedRun

end
end ImmersionAssembly.Multigraph.Layout.Parts
