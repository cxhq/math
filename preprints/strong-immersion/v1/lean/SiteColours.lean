import SiteBandPacking
import LoopRoutes

namespace ImmersionAssembly.Multigraph.Layout.Parts

noncomputable section

variable {V E : Type*} [Fintype E] {n b w : ℕ} {L : Parts V n} {G : Multigraph V E}

/-- Lemma 6.4 on all the bands, with one path per colour and only
site-to-site paths left ordinary. `PaintedRun.sharedEnd` gives the
common endpoints on each shared boundary. -/
theorem exists_line_colouring (minimum : L.Minimum G w) (positive : 0 < w)
    (band : ∀ i, L.SaturatedBand G i)
    (large : ∀ i, 2 * w ≤ Fintype.card (band i).Path) :
    ∃ run : PaintedRun (L := L) (G := G) (b := 2 * w) (Function.Embedding.refl (Fin n)),
      run.band = band := by
  exact PaintedRun.exists_painting_of_capacity (locate := Function.Embedding.refl (Fin n))
    (b := 2 * w) minimum (by omega) (by omega) (fun {_ _} h => h) band large

namespace PaintedRun

variable (run : PaintedRun (L := L) (G := G) (b := b) (Function.Embedding.refl (Fin n)))

private theorem left_wire_path (p : L.Wire G) :
    ∃ (i : Fin n) (a : (run.band i).Path), ((run.band i).packing.path a).left.val = .inr p := by
  have h := (L.bypass_internal G p.property).2
  let i : Fin n := ⟨p.val.2.val, h⟩
  have ix : p.val.2 = leftSite i := Fin.ext rfl
  have mem : (Sum.inr p : L.WiredVertex G) ∈ L.boundary G (leftSite i) := (L.boundary_wire G).mpr ix
  let v : L.bandVertices G i := ⟨.inr p, by
    change L.vertexRank G (.inr p) = 2 * i.val at mem
    change 2 * i.val ≤ L.vertexRank G (.inr p) ∧ L.vertexRank G (.inr p) ≤ 2 * (i.val + 1)
    rw [mem]
    exact ⟨le_rfl, by omega⟩⟩
  have cover := (run.band i).covers.1 v mem ⟨p, rfl⟩
  obtain ⟨a, ha⟩ := cover
  exact ⟨i, a, congrArg Subtype.val ha⟩

private theorem colour_at_wire (p : L.Wire G) :
    ∃ (i : Fin n) (c : Fin b), (run.leftEnd i (some c)).val = .inr p := by
  obtain ⟨i, a, atWire⟩ := run.left_wire_path p
  cases eq : run.paint i a with
  | none =>
    have atSite := run.leftEnd_paint i a
    rw [eq] at atSite
    exact (Sum.inl_ne_inr ((congrArg Subtype.val atSite).trans atWire)).elim
  | some c =>
    exact ⟨i, c, (congrArg Subtype.val (eq ▸ run.leftEnd_paint i a)).trans atWire⟩

/-- Colour a wire by the path starting at it in the band immediately
to its right. -/
def wireColour (p : L.Wire G) : Fin b :=
  (run.colour_at_wire p).choose_spec.choose

theorem wireColour_spec (p : L.Wire G) :
    ∃ i : Fin n, (run.leftEnd i (some (run.wireColour p))).val = .inr p :=
  ⟨(run.colour_at_wire p).choose, (run.colour_at_wire p).choose_spec.choose_spec⟩

theorem wireColour_injective {p q : L.Wire G} (sameBoundary : p.val.2 = q.val.2)
    (sameColour : run.wireColour p = run.wireColour q) : p = q := by
  obtain ⟨i, hp⟩ := run.wireColour_spec p
  obtain ⟨j, hq⟩ := run.wireColour_spec q
  have whereIs (k : Fin n) (c : Fin b) (r : L.Wire G)
      (hr : (run.leftEnd k (some c)).val = .inr r) : r.val.2 = leftSite k := by
    apply (L.boundary_wire G).mp
    rw [← hr]
    exact ((run.band k).packing.path (run.colourPath k c)).left_mem
  have ij : i = j := Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ)
    ((whereIs i _ p hp).symm.trans (sameBoundary.trans (whereIs j _ q hq))))
  exact Sum.inr.inj (hp.symm.trans ((congrArg₂ (fun k c => (run.leftEnd k (some c)).val)
    ij sameColour).trans hq))

/-- Concatenate the physical paths of a colour, keeping every band
edge used by those paths. Since each segment belongs to one band, the
result is a trail. -/
theorem exists_colour_trail (positive : 0 < n) (colour : Fin b) :
    ∃ p : (L.wiredGraph G).EdgeWalk (.inl (L.site 0)) (.inl (L.site (Fin.last n))),
      p.edges.Nodup ∧ ∀ e ∈ p.edges,
        e.2 ∈ ((run.band e.1).packing.path (run.colourPath e.1 colour)).edges := by
  let first : Fin n := ⟨0, positive⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  let left (i : Fin n) := (run.leftEnd i (some colour)).val
  let right (i : Fin n) := (run.rightEnd i (some colour)).val
  let uses (e : L.Segment G) :=
    e.2 ∈ ((run.band e.1).packing.path (run.colourPath e.1 colour)).edges
  have localPath (i : Fin n) : ∃ p : (L.wiredGraph G).EdgeWalk (left i) (right i),
      p.edges.Nodup ∧ ∀ e ∈ p.edges, e.1 = i ∧ uses e := by
    let c := (run.band i).packing.path (run.colourPath i colour)
    obtain ⟨p, _, trail, supported⟩ := EdgeWalk.exists_path (c.segment_reaches L G i)
    refine ⟨p, trail, ?_⟩
    intro e he
    obtain ⟨f, hf, rfl⟩ := supported e he
    exact ⟨rfl, hf⟩
  have through (j : ℕ) (hj : j < n) :
      ∃ p : (L.wiredGraph G).EdgeWalk (left first) (right ⟨j, hj⟩),
        p.edges.Nodup ∧ ∀ e ∈ p.edges, e.1.val ≤ j ∧ uses e := by
    induction j with
    | zero =>
      obtain ⟨p, hp, used⟩ := localPath first
      exact ⟨p, hp, fun e he => ⟨(congrArg Fin.val (used e he).1).le, (used e he).2⟩⟩
    | succ j ih =>
      let prev : Fin n := ⟨j, by omega⟩
      let next : Fin n := ⟨j + 1, hj⟩
      obtain ⟨p, hp, used⟩ := ih prev.isLt
      obtain ⟨q, hq, used'⟩ := localPath next
      have join : right prev = left next := run.sharedEnd rfl (some colour)
      let trail := p.append (q.copy join.symm rfl)
      have edges : trail.edges = p.edges ++ q.edges := by
        simp only [trail, EdgeWalk.edges_append, EdgeWalk.edges_copy]
      refine ⟨trail, ?_, ?_⟩
      · rw [edges, List.nodup_append]
        refine ⟨hp, hq, ?_⟩
        intro e he f hq' eq
        have before := (used e he).1
        have after := congrArg Fin.val (used' f hq').1
        rw [← eq] at after
        change e.1.val = j + 1 at after
        omega
      · intro e he
        rw [edges, List.mem_append] at he
        exact he.elim (fun h => ⟨(used _ h).1.trans (Nat.le_succ j), (used _ h).2⟩)
          (fun h => ⟨(congrArg Fin.val (used' _ h).1).le, (used' _ h).2⟩)
  obtain ⟨p, hp, used⟩ := through last.val last.isLt
  have firstAt : left first = .inl (L.site 0) := by
    have boundary : left first ∈ L.boundary G 0 :=
      ((run.band first).packing.path (run.colourPath first colour)).left_mem
    cases eq : left first with
    | inl v => exact congrArg Sum.inl ((L.boundary_original G).mp (eq ▸ boundary))
    | inr wire =>
      have atZero := (L.boundary_wire G).mp (eq ▸ boundary)
      have pos := (L.bypass_internal G wire.property).1
      rw [atZero] at pos
      exact (Nat.not_lt_zero _ pos).elim
  have lastAt : right last = .inl (L.site (Fin.last n)) := by
    have idx : rightSite last = Fin.last n := Fin.ext (by
      change n - 1 + 1 = n
      omega)
    have boundary : right last ∈ L.boundary G (rightSite last) :=
      ((run.band last).packing.path (run.colourPath last colour)).right_mem
    rw [idx] at boundary
    cases eq : right last with
    | inl v => exact congrArg Sum.inl ((L.boundary_original G).mp (eq ▸ boundary))
    | inr wire =>
      have atEnd := (L.boundary_wire G).mp (eq ▸ boundary)
      have bound := (L.bypass_internal G wire.property).2
      rw [atEnd] at bound
      exact (lt_irrefl n bound).elim
  exact ⟨p.copy firstAt lastAt, by simpa only [EdgeWalk.edges_copy] using hp,
    fun e he => (used e (by simpa only [EdgeWalk.edges_copy] using he)).2⟩

end PaintedRun
end
end ImmersionAssembly.Multigraph.Layout.Parts
