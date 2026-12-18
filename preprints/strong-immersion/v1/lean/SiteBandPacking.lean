import AuxiliaryBandMenger
import LayoutRun
import LineOfSites
import SiteWirePaths

namespace ImmersionAssembly.Multigraph.Layout.Parts

variable {V E : Type*} [Fintype E] {n : ℕ} (L : Parts V n) (G : Multigraph V E) (i : Fin n)

/-- A fixed minimum cut across one band. -/
structure MinimumBandCut where
  shore : Set (L.bandVertices G i)
  leftInside : L.leftBoundary G i ⊆ shore
  rightOutside : Disjoint (L.rightBoundary G i) shore
  minimum : ∀ S, L.leftBoundary G i ⊆ S → Disjoint (L.rightBoundary G i) S →
    ((L.bandGraph G i).cut ∅ shore).card ≤ ((L.bandGraph G i).cut ∅ S).card

theorem exists_minimumBandCut : Nonempty (L.MinimumBandCut G i) := by
  classical
  have avail : Disjoint (L.rightBoundary G i) (L.leftBoundary G i) := by
    rw [Set.disjoint_left]
    intro x hright hleft
    change L.vertexRank G x.val = 2 * (i.val + 1) at hright
    change L.vertexRank G x.val = 2 * i.val at hleft
    omega
  let IsCut (k : ℕ) := ∃ S, L.leftBoundary G i ⊆ S ∧ Disjoint (L.rightBoundary G i) S ∧
    ((L.bandGraph G i).cut ∅ S).card = k
  have found : ∃ k, IsCut k := ⟨_, L.leftBoundary G i, Set.Subset.rfl, avail, rfl⟩
  obtain ⟨S, left, right, count⟩ := Nat.find_spec found
  exact ⟨⟨S, left, right, fun T hl hr => count.symm ▸
    Nat.find_min' found (show IsCut _ from ⟨T, hl, hr, rfl⟩)⟩⟩

variable {L G i}

namespace MinimumBandCut

variable (cut : L.MinimumBandCut G i)

noncomputable def size : ℕ := ((L.bandGraph G i).cut ∅ cut.shore).card

theorem card_edges : Nat.card ((L.bandGraph G i).BandCutEdge cut.shore) = cut.size := by
  have eq : ((L.bandGraph G i).BandCutEdge cut.shore) ≃
      ↥((L.bandGraph G i).cut ∅ cut.shore) :=
    Equiv.subtypeEquivRight (fun _ => by simp)
  rw [Nat.card_congr eq, Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

theorem size_ge (capacity : ∀ U, IsInitialShore L.site i U → 2 * w ≤ (G.cut ∅ U).card) :
    2 * w ≤ cut.size :=
  L.band_cut_capacity G i capacity _ cut.leftInside cut.rightOutside

end MinimumBandCut

namespace SaturatedBand

variable (band : L.SaturatedBand G i)

/-- The two pieces of the packing path on the sides of its assigned cut
edge. The reaches certificates can be shortened to paths on each shore. -/
theorem path_sides (a : band.Path) :
    let e := band.cutEquiv a
    let p := band.packing.path a
    (L.bandGraph G i).Reaches ((L.bandGraph G i).shoreEdges band.shore p.edges) p.left e.left.val ∧
    (L.bandGraph G i).Reaches ((L.bandGraph G i).shoreEdges band.shoreᶜ p.edges) e.right.val p.right := by
  dsimp only
  let e := band.cutEquiv a
  let p := band.packing.path a
  apply p.reaches.split_at_unique_cut (band.leftInside p.left_mem)
    (fun hm => Set.disjoint_left.mp band.rightOutside p.right_mem hm)
    (e.oriented.imp (fun h => ⟨h.1.symm, h.2.symm⟩) (fun h => ⟨h.2.symm, h.1.symm⟩))
    e.left.property e.right.property
  intro f hf hc
  exact congrArg Subtype.val (band.cutEquiv_eq_of_mem a ⟨f, (band.mem_cut_iff f).mp hc⟩ hf).symm

end SaturatedBand

omit [Fintype E] in
private theorem boundary_shape {j : Fin (n + 1)} {x v : L.bandVertices G i}
    (hx : x.val = .inl (L.site j)) :
    v.val ∈ L.boundary G j ↔ v = x ∨ (v.val ∈ L.boundary G j ∧ L.IsWire G i v) := by
  constructor
  · intro hm
    cases hv : v.val with
    | inl z =>
      have hz := (L.boundary_original G).mp (hv ▸ hm)
      exact Or.inl (Subtype.ext (hv.trans ((congrArg Sum.inl hz).trans hx.symm)))
    | inr p => exact Or.inr ⟨hv ▸ hm, p, hv⟩
  · rintro (rfl | h)
    · rw [hx]
      exact (L.boundary_original G).mpr rfl
    · exact h.1

/-- Apply the auxiliary construction to either boundary, with the original
site and its wires as the permitted starts. -/
private theorem exists_boundary_shore_packing [Finite V] {j : Fin (n + 1)}
    {x : L.bandVertices G i} {S B : Set (L.bandVertices G i)} (hx : x.val = .inl (L.site j))
    (nearInside : Subtype.val ⁻¹' L.boundary G j ⊆ S) (farOutside : Disjoint B S)
    (minimum : ∀ U, Subtype.val ⁻¹' L.boundary G j ⊆ U → Disjoint B U →
      ((L.bandGraph G i).cut ∅ S).card ≤ ((L.bandGraph G i).cut ∅ U).card)
    (wirePaths : ∃ (finish : {v : L.bandVertices G i // v.val ∈ L.boundary G j ∧ L.IsWire G i v} →
        L.bandVertices G i) (edges : _ → Set (L.BandEdge G i)),
      (∀ a, finish a ∈ B ∧ (L.bandGraph G i).Reaches (edges a) a.val (finish a)) ∧
      Pairwise (fun a b => Disjoint (edges a) (edges b))) :
    ∃ (start : (L.bandGraph G i).BandCutEdge S → L.bandVertices G i)
      (used : (L.bandGraph G i).BandCutEdge S → Set (L.BandEdge G i)),
      (∀ e, (start e).val ∈ L.boundary G j ∧ used e ⊆ (L.bandGraph G i).shoreEdges S Set.univ ∧
        (L.bandGraph G i).Reaches (used e) (start e) e.left.val) ∧
      Pairwise (fun e f => Disjoint (used e) (used f)) ∧
      ∀ a ∈ Subtype.val ⁻¹' L.boundary G j, L.IsWire G i a → ∃ e, start e = a := by
  let W : Set (L.bandVertices G i) := {v | v.val ∈ L.boundary G j ∧ L.IsWire G i v}
  obtain ⟨finish, edges, path, disjoint⟩ := wirePaths
  have ports (a : W) : ∃! e, (L.bandGraph G i).Incident e a.val := by
    classical
    have ne : a.val ≠ finish a := fun eq =>
      Set.disjoint_left.mp farOutside (path a).1 (eq ▸ nearInside a.property.1)
    obtain ⟨e, _, he⟩ := (path a).2.hits_cut (Set.mem_singleton a.val) (by simpa using ne.symm)
    have incident : (L.bandGraph G i).Incident e a.val := by
      by_contra absent
      apply ((L.bandGraph G i).mem_cut.mp he).2.2
      exact iff_of_false (fun h => absent (Or.inl h)) (fun h => absent (Or.inr h))
    obtain ⟨p, hp⟩ := a.property.2
    have single := (Finite.card_le_one_iff_subsingleton).mp (L.band_wire_degree G i a.val hp)
    exact ⟨e, incident, fun f hf => congrArg Subtype.val (single.elim ⟨f, hf⟩ ⟨e, incident⟩)⟩
  obtain ⟨start, used, reach, separate, covers⟩ := (L.bandGraph G i).exists_auxiliary_shore_packing
    (nearInside ((boundary_shape hx).mpr (Or.inl rfl))) (W := W)
    (by rintro ⟨_, p, hp⟩; rw [hx] at hp; cases hp)
    (fun _ hv => nearInside hv.1) farOutside
    (fun U hs hw => minimum U (fun v hv => ((boundary_shape hx).mp hv).elim
      (fun he => he.symm ▸ hs) (fun h => hw h)))
    (fun e h => L.segment_no_boundary G (L.toSegment G i e) j ⟨h.1.1, h.2.1⟩)
    ports path disjoint
  exact ⟨start, used, fun e => ⟨(boundary_shape hx).mpr (reach e).1, (reach e).2⟩,
    separate, fun a ha hw => covers ⟨a, ha, hw⟩⟩

namespace MinimumBandCut

/-- Lemma 6.3, for an arbitrary fixed minimum band cut. The paths are
indexed by the cut edges, with shore-restricted certificates, and
the packing covers the wires at both boundaries. -/
theorem exists_crossing_paths [Finite V] {w : ℕ} (cut : L.MinimumBandCut G i)
    (minimum : L.Minimum G w) :
    ∃ pack : L.BandPacking G i ((L.bandGraph G i).BandCutEdge cut.shore),
      pack.CoversWires L G i ∧ ∀ e,
      e.val ∈ (pack.path e).edges ∧
      (L.bandGraph G i).Reaches ((L.bandGraph G i).shoreEdges cut.shore (pack.path e).edges)
        (pack.path e).left e.left.val ∧
      (L.bandGraph G i).Reaches ((L.bandGraph G i).shoreEdges cut.shoreᶜ (pack.path e).edges)
        e.right.val (pack.path e).right := by
  have oppositeMinimum (U : Set (L.bandVertices G i)) (near : L.rightBoundary G i ⊆ U)
      (far : Disjoint (L.leftBoundary G i) U) :
      ((L.bandGraph G i).cut ∅ cut.shoreᶜ).card ≤ ((L.bandGraph G i).cut ∅ U).card := by
    have complement (X : Set (L.bandVertices G i)) :
        (L.bandGraph G i).cut ∅ Xᶜ = (L.bandGraph G i).cut ∅ X := by
      ext e
      simp only [mem_cut, Set.mem_compl_iff]
      tauto
    rw [complement cut.shore, ← complement U]
    exact cut.minimum Uᶜ (fun _ hv h => Set.disjoint_left.mp far hv h)
      (Set.disjoint_left.mpr fun _ hv h => h (near hv))
  obtain ⟨left, before, leftPath, leftDisjoint, leftCovers⟩ :=
    exists_boundary_shore_packing (x := L.bandLeftSite G i) rfl cut.leftInside cut.rightOutside
      cut.minimum (exists_left_wire_paths minimum i)
  obtain ⟨right, after, rightPath, rightDisjoint, rightCovers⟩ :=
    exists_boundary_shore_packing (x := L.bandRightSite G i) rfl
      (fun _ hv h => Set.disjoint_left.mp cut.rightOutside hv h)
      (Set.disjoint_left.mpr fun _ hv h => h (cut.leftInside hv)) oppositeMinimum
      (exists_right_wire_paths minimum i)
  let H := L.bandGraph G i
  let flip (e : H.BandCutEdge cut.shore) : H.BandCutEdge cut.shoreᶜ :=
    ⟨e.val, fun h => e.property (by change ¬ H.tail e.val ∈ cut.shore ↔ ¬ H.head e.val ∈ cut.shore at h; tauto)⟩
  have flip_inj : Function.Injective flip := fun _ _ h => Subtype.ext (congrArg (fun e : H.BandCutEdge cut.shoreᶜ => e.val) h)
  have joins (e : H.BandCutEdge cut.shore) : H.Joins e.val e.left.val e.right.val :=
    e.oriented.imp (fun h => ⟨h.1.symm, h.2.symm⟩) (fun h => ⟨h.2.symm, h.1.symm⟩)
  have flip_end (e : H.BandCutEdge cut.shore) : (flip e).left.val = e.right.val := by
    have incident : H.Incident e.val (flip e).left.val :=
      (flip e).oriented.imp (fun h => h.1.symm) (fun h => h.1.symm)
    exact ((joins e).incident_iff.mp incident).resolve_left
      (fun h => (flip e).left.property (h.symm ▸ e.left.property))
  let used (e : H.BandCutEdge cut.shore) : Set (L.BandEdge G i) :=
    before e ∪ {e.val} ∪ after (flip e)
  have prefixPath (e : H.BandCutEdge cut.shore) :
      H.Reaches (H.shoreEdges cut.shore (used e)) (left e) e.left.val :=
    (leftPath e).2.2.mono (fun _ hf => ⟨Or.inl (Or.inl hf), ((leftPath e).2.1 hf).2⟩)
  have suffixPath (e : H.BandCutEdge cut.shore) :
      H.Reaches (H.shoreEdges cut.shoreᶜ (used e)) e.right.val (right (flip e)) :=
    (flip_end e) ▸ (rightPath (flip e)).2.2.symm.mono
      (fun _ hf => ⟨Or.inr hf, ((rightPath (flip e)).2.1 hf).2⟩)
  have crossPath (e : H.BandCutEdge cut.shore) :
      H.Reaches (used e) (left e) (right (flip e)) :=
    ((prefixPath e).mono (fun _ h => h.1)).trans
      ((Reaches.single (S := used e) (Or.inl (Or.inr rfl)) (joins e)).trans
        ((suffixPath e).mono (fun _ h => h.1)))
  have separate : Pairwise fun e f => Disjoint (used e) (used f) := by
    intro e f ne
    rw [Set.disjoint_left]
    intro g he hf
    have side (a : H.BandCutEdge cut.shore) (hg : g ∈ used a) :
        (g ∈ before a ∧ H.tail g ∈ cut.shore ∧ H.head g ∈ cut.shore) ∨
          g = a.val ∨ (g ∈ after (flip a) ∧ H.tail g ∉ cut.shore ∧ H.head g ∉ cut.shore) := by
      rcases hg with (h | h) | h
      · exact Or.inl ⟨h, ((leftPath a).2.1 h).2⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h, ((rightPath (flip a)).2.1 h).2⟩)
    rcases side e he with ⟨he, ht, hh⟩ | he | ⟨he, ht, hh⟩ <;>
      rcases side f hf with ⟨hf, ht', hh'⟩ | hf | ⟨hf, ht', hh'⟩
    · exact Set.disjoint_left.mp (leftDisjoint ne) he hf
    · exact f.property (hf ▸ iff_of_true ht hh)
    · exact ht' ht
    · exact e.property (he ▸ iff_of_true ht' hh')
    · exact ne (Subtype.ext (he.symm.trans hf))
    · exact e.property (he ▸ iff_of_false ht' hh')
    · exact ht ht'
    · exact f.property (hf ▸ iff_of_false ht hh)
    · exact Set.disjoint_left.mp (rightDisjoint (flip_inj.ne ne)) he hf
  let pack : L.BandPacking G i (H.BandCutEdge cut.shore) :=
    ⟨fun e => ⟨left e, right (flip e), (leftPath e).1, (rightPath (flip e)).1, used e, crossPath e⟩,
      separate⟩
  refine ⟨pack, ⟨?_, ?_⟩, fun e => ⟨Or.inl (Or.inr rfl), prefixPath e, suffixPath e⟩⟩
  · exact leftCovers
  · intro a ha hw
    obtain ⟨f, hf⟩ := rightCovers a ha hw
    let e : H.BandCutEdge cut.shore := ⟨f.val, fun h => f.property (not_congr h)⟩
    exact ⟨e, (congrArg right (show flip e = f from Subtype.ext rfl)).trans hf⟩

/-- Index the fixed-cut packing by a finite ordinal for the colouring. -/
theorem exists_saturatedBand [Finite V] {w : ℕ} (cut : L.MinimumBandCut G i)
    (minimum : L.Minimum G w) : ∃ band : L.SaturatedBand G i, band.shore = cut.shore := by
  classical
  obtain ⟨paths, wires, _⟩ := cut.exists_crossing_paths minimum
  letI : Fintype ((L.bandGraph G i).BandCutEdge cut.shore) := Fintype.ofFinite _
  let names := Fintype.equivFin ((L.bandGraph G i).BandCutEdge cut.shore)
  let pack : L.BandPacking G i (Fin (Fintype.card ((L.bandGraph G i).BandCutEdge cut.shore))) :=
    ⟨fun a => paths.path (names.symm a),
      fun _ _ ne => paths.disjoint (names.symm.injective.ne ne)⟩
  refine ⟨⟨_, pack, ⟨?_, ?_⟩, cut.shore, cut.leftInside, cut.rightOutside, ?_⟩, rfl⟩
  · intro a ha hw
    obtain ⟨e, he⟩ := wires.1 a ha hw
    exact ⟨names e, by simpa [pack] using he⟩
  · intro a ha hw
    obtain ⟨e, he⟩ := wires.2 a ha hw
    exact ⟨names e, by simpa [pack] using he⟩
  · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact cut.card_edges

private theorem vertices_in_shore {A B : Type*} {H : Multigraph A B} {S : Set A} {P : Set B}
    {x y : A} (p : H.EdgeWalk x y) (start : x ∈ S)
    (used : ∀ e ∈ p.edges, e ∈ H.shoreEdges S P) :
    ∀ z ∈ p.vertices, z ∈ S := by
  induction p with
  | nil => simpa [EdgeWalk.vertices] using start
  | @cons a b c e joins p ih =>
    intro z hz
    rw [EdgeWalk.vertices_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact start
    · have h := used e (by simp)
      have atNext : b ∈ S := joins.right.elim (fun eq => eq ▸ h.2.1) (fun eq => eq ▸ h.2.2)
      exact ih atNext (fun f hf => used f (by simp [hf])) z hz

/-- Choose simple paths for the fixed-cut packing. Each crosses at its
index edge and has its two pieces in the two cut shores. -/
theorem exists_path_family [Finite V] {w : ℕ} (cut : L.MinimumBandCut G i)
    (minimum : L.Minimum G w) :
    ∃ pack : L.BandPacking G i ((L.bandGraph G i).BandCutEdge cut.shore),
      pack.CoversWires L G i ∧ ∀ e : (L.bandGraph G i).BandCutEdge cut.shore,
      ∃ (p : (L.bandGraph G i).EdgeWalk (pack.path e).left e.left.val)
        (q : (L.bandGraph G i).EdgeWalk e.right.val (pack.path e).right)
        (joins : (L.bandGraph G i).Joins e.val e.left.val e.right.val),
        (p.append (.cons e.val joins q)).vertices.Nodup ∧
        (p.append (.cons e.val joins q)).edges.Nodup ∧
        (∀ f ∈ (p.append (.cons e.val joins q)).edges, f ∈ (pack.path e).edges) ∧
        (∀ z ∈ p.vertices, z ∈ cut.shore) ∧ (∀ z ∈ q.vertices, z ∉ cut.shore) := by
  obtain ⟨pack, covers, route⟩ := cut.exists_crossing_paths minimum
  refine ⟨pack, covers, fun e => ?_⟩
  obtain ⟨cross, before, after⟩ := route e
  obtain ⟨p, verticesP, edgesP, usedP⟩ := EdgeWalk.exists_path before
  obtain ⟨q, verticesQ, edgesQ, usedQ⟩ := EdgeWalk.exists_path after
  have onLeft := vertices_in_shore p (cut.leftInside (pack.path e).left_mem) usedP
  have onRight := vertices_in_shore q e.right.property usedQ
  have joins : (L.bandGraph G i).Joins e.val e.left.val e.right.val :=
    e.oriented.imp (fun h => ⟨h.1.symm, h.2.symm⟩) (fun h => ⟨h.2.symm, h.1.symm⟩)
  refine ⟨p, q, joins, ?_, ?_, ?_, onLeft, onRight⟩
  · rw [EdgeWalk.vertices_append, EdgeWalk.vertices_cons, List.tail_cons, List.nodup_append]
    exact ⟨verticesP, verticesQ, fun a ha b hb eq => onRight b hb (eq ▸ onLeft a ha)⟩
  · rw [EdgeWalk.edges_append, EdgeWalk.edges_cons, List.nodup_append, List.nodup_cons]
    have notInside {S : Set (L.bandVertices G i)} {P : Set (L.BandEdge G i)}
        (excluded : e.left.val ∉ S ∨ e.right.val ∉ S) :
        e.val ∉ (L.bandGraph G i).shoreEdges S P := by
      intro h
      exact excluded.elim (fun h' => h' (joins.left.elim (fun eq => eq ▸ h.2.1) (fun eq => eq ▸ h.2.2)))
        (fun h' => h' (joins.right.elim (fun eq => eq ▸ h.2.1) (fun eq => eq ▸ h.2.2)))
    have leftOutside : e.left.val ∉ cut.shoreᶜ := fun h => h e.left.property
    refine ⟨edgesP, ⟨fun h => notInside (Or.inl leftOutside) (usedQ _ h), edgesQ⟩, ?_⟩
    intro a ha b hb eq
    subst b
    rcases List.mem_cons.mp hb with rfl | hm
    · exact notInside (Or.inr e.right.property) (usedP _ ha)
    · exact (usedQ _ hm).2.1 (usedP _ ha).2.1
  · intro f hf
    rw [EdgeWalk.edges_append, EdgeWalk.edges_cons, List.mem_append, List.mem_cons] at hf
    exact hf.elim (fun h => (usedP _ h).1) (fun h => h.elim (fun eq => eq.symm ▸ cross)
      (fun h => (usedQ _ h).1))

end MinimumBandCut

/-- Choose a saturated packing in every band of a minimizing layout. -/
theorem SaturatedBand.exists_of_minimum [Finite V] {w : ℕ} (minimum : L.Minimum G w) (i : Fin n) :
    Nonempty (L.SaturatedBand G i) := by
  obtain ⟨cut⟩ := L.exists_minimumBandCut G i
  obtain ⟨band, _⟩ := cut.exists_saturatedBand minimum
  exact ⟨band⟩

end ImmersionAssembly.Multigraph.Layout.Parts
