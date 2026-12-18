import CutPathSplit
import LayoutBandPacking
import LayoutSuppression
import TerminalMenger
import VertexDeletion

namespace ImmersionAssembly.Multigraph.Layout.Parts

variable {V E : Type*} {n : ℕ} {L : Parts V n} {G : Multigraph V E}

/-- Menger's paths in the site-deleted graph, named by their unique bypassing edges. -/
private theorem exists_site_packing [Finite V] [Fintype E] {w : ℕ} (minimum : L.Minimum G w)
    (j : Fin (n + 1)) :
    ∃ edges : L.WireAt G j → Set E,
      (∀ a, a.val ∈ edges a ∧ (∀ e ∈ edges a, ¬ G.Incident e (L.site j)) ∧
        (∀ e ∈ edges a, L.bypass G j e → e = a.val) ∧
        ∃ x y, L.rank x + 2 ≤ 2 * j.val ∧ 2 * j.val + 2 ≤ L.rank y ∧ G.Reaches (edges a) x y) ∧
      Pairwise (fun a b => Disjoint (edges a) (edges b)) := by
  classical
  let J := G.deleteSetPart {L.site j}
  let U : Set J.vertices := Subtype.val ⁻¹' L.shore j
  let first : Set J.vertices := {v | ∃ k < j, L.site k = v.val}
  let last : Set J.vertices := {v | ∃ k > j, L.site k = v.val}
  have before : first ⊆ U := by
    rintro v ⟨k, hk, hv⟩
    change v.val ∈ L.shore j
    rw [← hv]
    exact (L.mem_prefix_site j k).mpr hk
  have after : Disjoint last U := by
    rw [Set.disjoint_left]
    rintro v ⟨k, hk, eq⟩ (hv : v.val ∈ L.shore j)
    exact hk.asymm ((L.mem_prefix_site j k).mp (eq.symm ▸ hv))
  have cut_card (X : Set J.vertices) :
      (J.graph.cut ∅ X).card = (G.cut {L.site j} (Subtype.val '' X)).card :=
    G.deleteSetPart_cut_card _ _
  have pullback : Subtype.val '' U = L.shore j := by
    ext v
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hv
      have ne : v ≠ L.site j := fun h => (lt_irrefl j) ((L.mem_prefix_site j j).mp (h ▸ hv))
      exact ⟨⟨v, ne⟩, hv, rfl⟩
  let m := (J.graph.cut ∅ U).card
  have rankCut : m = (G.cut {L.site j} (L.shore j)).card := by
    rw [show m = (J.graph.cut ∅ U).card from rfl, cut_card, pullback]
  obtain ⟨x, y, p, bounds, separate⟩ := J.graph.edge_menger_sets (S := first) (after.mono_right before) (k := m) (by
    intro X hbefore hafter
    rw [rankCut, cut_card]
    apply minimum.min j
    intro k
    rcases lt_trichotomy k j with hk | rfl | hk
    · refine iff_of_true ?_ hk
      have ne : L.site k ≠ L.site j := L.site.injective.ne hk.ne
      exact ⟨⟨L.site k, ne⟩, hbefore ⟨k, hk, rfl⟩, rfl⟩
    · exact iff_of_false (by rintro ⟨a, _, eq⟩; exact a.property eq) (lt_irrefl _)
    · refine iff_of_false ?_ hk.asymm
      rintro ⟨a, ha, he⟩
      exact Set.disjoint_left.mp hafter (show a ∈ last from ⟨k, hk, he.symm⟩) ha)
  let used (a : Fin m) : Set J.edges := {e | e ∈ (p a).edges}
  have reach (a : Fin m) : J.graph.Reaches (used a) (x a) (y a) := (p a).reaches (fun _ he => he)
  have edge_iff (e : J.edges) : e ∈ J.graph.cut ∅ U ↔ L.bypass G j e.val := by
    rw [L.bypass_iff_mem_cut G, J.graph.mem_cut, G.mem_cut]
    change (_ ∧ _ ∧ ¬ (G.tail e.val ∈ L.shore j ↔ G.head e.val ∈ L.shore j)) ↔ _
    exact ⟨fun h => ⟨e.property.1, e.property.2, h.2.2⟩,
      fun h => ⟨Set.notMem_empty _, Set.notMem_empty _, h.2.2⟩⟩
  obtain ⟨unique, covers⟩ := J.graph.packing_saturates_cut U used separate
    (fun a => (reach a).hits_cut (before (bounds a).1)
      (fun h => Set.disjoint_left.mp after (bounds a).2.1 h)) (Fintype.card_fin m)
  have find (a : L.WireAt G j) : ∃ b : Fin m, ∃ e ∈ used b, e.val = a.val ∧
      e ∈ J.graph.cut ∅ U := by
    have hc := (G.mem_cut).mp ((L.bypass_iff_mem_cut G).mp a.property)
    let e : J.edges := ⟨a.val, hc.1, hc.2.1⟩
    have he := (edge_iff e).mpr a.property
    obtain ⟨b, hb, _⟩ := covers e he
    exact ⟨b, e, hb, rfl, he⟩
  choose name cutEdge present original crossing using find
  have injective : Function.Injective name := by
    intro a b eq
    obtain ⟨f, hf, only⟩ := unique (name a)
    have ha := only (cutEdge a) ⟨present a, crossing a⟩
    have hb := only (cutEdge b) ⟨eq.symm ▸ present b, crossing b⟩
    exact Subtype.ext ((original a).symm.trans ((congrArg Subtype.val (ha.trans hb.symm)).trans
      (original b)))
  refine ⟨fun a => Subtype.val '' used (name a), ?_, ?_⟩
  · intro a
    refine ⟨⟨cutEdge a, present a, original a⟩, ?_, ?_, (x (name a)).val, (y (name a)).val, ?_, ?_,
      J.reaches_image (reach _)⟩
    · rintro _ ⟨e, _, rfl⟩ (h | h)
      · exact e.property.1 h
      · exact e.property.2 h
    · rintro _ ⟨e, he, rfl⟩ hb
      obtain ⟨f, _, only⟩ := unique (name a)
      have eq := only e ⟨he, (edge_iff e).mpr hb⟩
      have eq' := only (cutEdge a) ⟨present a, crossing a⟩
      exact (congrArg Subtype.val (eq.trans eq'.symm)).trans (original a)
    · obtain ⟨k, hk, he⟩ := (bounds (name a)).1
      rw [← he, L.rank_site]
      change k.val < j.val at hk
      omega
    · obtain ⟨k, hk, he⟩ := (bounds (name a)).2.1
      rw [← he, L.rank_site]
      change j.val < k.val at hk
      omega
  · intro a b hab
    rw [Set.disjoint_left]
    rintro e ⟨ea, ha, rfl⟩ ⟨eb, hb, he⟩
    exact Set.disjoint_left.mp (separate (injective.ne hab)) ha (Subtype.ext he ▸ hb)

private theorem segment_crosses_rank {s : L.Segment G} {r : ℕ}
    (h : ¬ (L.vertexRank G (L.segmentTail G s) ≤ r ↔ L.vertexRank G (L.segmentHead G s) ≤ r)) :
    L.vertexRank G (L.segmentTail G s) ≤ r ∧ r < L.vertexRank G (L.segmentHead G s) := by
  have ho := L.lo_le_hi G s.2.val
  have ⟨h₁, h₂⟩ := s.2.property
  change L.lo G s.2.val < 2 * (s.1.val + 1) at h₁
  change 2 * s.1.val < L.hi G s.2.val at h₂
  rw [L.segmentTail_rank, L.segmentHead_rank] at h ⊢
  omega

private noncomputable local instance [Finite E] : Fintype (L.Segment G) := Fintype.ofFinite _

/-- Within the lift of a site-deleted path, the rank cut on either side of
the wire is crossed only by the chosen wire's segment in this band. -/
private theorem unique_wire_segment [Finite E] {i : Fin n} {j : Fin (n + 1)} {r : ℕ}
    (bandRank : 2 * i.val ≤ r ∧ r < 2 * (i.val + 1))
    (siteRank : r ≤ 2 * j.val ∧ 2 * j.val ≤ r + 1)
    {a : L.WireAt G j} {P : Set E}
    (avoids : ∀ e ∈ P, ¬ G.Incident e (L.site j))
    (unique : ∀ e ∈ P, L.bypass G j e → e = a.val)
    {s : L.Segment G} (used : s.2.val ∈ P)
    (crossing : s ∈ (L.wiredGraph G).cut ∅ {v | L.vertexRank G v ≤ r}) :
    s.1 = i ∧ s.2.val = a.val := by
  have ⟨ht, hh⟩ := segment_crosses_rank ((mem_cut _).mp crossing).2.2
  rw [L.segmentTail_rank] at ht
  rw [L.segmentHead_rank] at hh
  have hlo : L.lo G s.2.val ≠ 2 * j.val := fun h => avoids _ used
    ((L.eq_site j _).mp h ▸ (L.oriented G _).left)
  have hhi : L.hi G s.2.val ≠ 2 * j.val := fun h => avoids _ used
    ((L.eq_site j _).mp h ▸ (L.oriented G _).right)
  exact ⟨Fin.ext (by omega), unique _ used ⟨by omega, by omega⟩⟩

private theorem lift_site_path {P : Set E} {x y : V} (p : G.Reaches P x y) :
    (L.wiredGraph G).Reaches {s | s.2.val ∈ P} (.inl x) (.inl y) := by
  apply p.substitute Sum.inl
  intro e he
  by_cases h : G.tail e = G.head e
  · rw [h]
    exact .refl
  · exact (L.through_endpoints_of_ne G e h).mono (fun s (hs : s.2.val = e) => show s.2.val ∈ P from hs.symm ▸ he)

/-- Trim a lifted suffix at the next boundary. Before that boundary the
allowed vertices in the band are strictly inside it, so each step is a
segment of this band. -/
private theorem band_prefix {i : Fin n} {P : Set E} {S B : Set (L.WiredVertex G)}
    {start : L.bandVertices G i} {finish : L.WiredVertex G}
    (p : (L.wiredGraph G).Reaches
      ((L.wiredGraph G).shoreEdges S {s | s.2.val ∈ P}) start.val finish)
    (allowed : start.val ∈ S)
    (interior : ∀ v : L.bandVertices G i, v.val ∈ S → v.val ∉ B →
      2 * i.val < L.vertexRank G v.val ∧ L.vertexRank G v.val < 2 * (i.val + 1))
    (endAt : finish ∈ L.bandVertices G i → finish ∈ B) :
    ∃ z : L.bandVertices G i, z.val ∈ B ∧
      (L.bandGraph G i).Reaches {e | e.val ∈ P} start z := by
  let found := ∃ z : L.bandVertices G i, z.val ∈ B ∧
    (L.bandGraph G i).Reaches {e | e.val ∈ P} start z
  have reachPrefix {v : L.WiredVertex G} (q : (L.wiredGraph G).Reaches
      ((L.wiredGraph G).shoreEdges S {s | s.2.val ∈ P}) start.val v) :
      found ∨ ∃ h : v ∈ L.bandVertices G i, v ∈ S ∧
        (L.bandGraph G i).Reaches {e | e.val ∈ P} start ⟨v, h⟩ := by
    induction q with
    | refl => exact Or.inr ⟨start.property, allowed, .refl⟩
    | @tail x y _ step ih =>
      rcases ih with stop | ⟨hx, hxS, before⟩
      · exact Or.inl stop
      by_cases boundary : x ∈ B
      · exact Or.inl ⟨⟨x, hx⟩, boundary, before⟩
      obtain ⟨s, hs, joins⟩ := step
      have ⟨low, high⟩ := interior ⟨x, hx⟩ hxS boundary
      change 2 * i.val < L.vertexRank G x at low
      change L.vertexRank G x < 2 * (i.val + 1) at high
      have inOwnBand := (L.segment_band_iff G s s.1).mpr rfl
      have rankBounds : x ∈ L.bandVertices G s.1 := joins.left.elim
        (fun h => h ▸ inOwnBand.1) (fun h => h ▸ inOwnBand.2)
      change 2 * s.1.val ≤ L.vertexRank G x ∧ L.vertexRank G x ≤ 2 * (s.1.val + 1) at rankBounds
      have band : s.1 = i := Fin.ext (by omega)
      have endpoints := (L.segment_band_iff G s i).mpr band
      have hy : y ∈ L.bandVertices G i := joins.right.elim
        (fun h => h ▸ endpoints.1) (fun h => h ▸ endpoints.2)
      have hyS : y ∈ S := joins.right.elim (fun h => h ▸ hs.2.1) (fun h => h ▸ hs.2.2)
      have link : (L.bandGraph G i).Reaches {e | e.val ∈ P} ⟨x, hx⟩ ⟨y, hy⟩ := by
        obtain rfl := band
        exact .single (e := s.2) hs.1
          (joins.imp (fun h => ⟨Subtype.ext h.1, Subtype.ext h.2⟩)
            (fun h => ⟨Subtype.ext h.1, Subtype.ext h.2⟩))
      exact Or.inr ⟨hy, hyS, before.trans link⟩
  rcases reachPrefix p with stop | ⟨h, _, reached⟩
  · exact stop
  · exact ⟨⟨finish, h⟩, endAt h, reached⟩

private theorem split_at_wire_segment [Finite E] {i : Fin n} {j : Fin (n + 1)} {r : ℕ}
    (bandRank : 2 * i.val ≤ r ∧ r < 2 * (i.val + 1))
    (siteRank : r ≤ 2 * j.val ∧ 2 * j.val ≤ r + 1)
    {a : L.WireAt G j} {P : Set E} {x y : V}
    (avoids : ∀ e ∈ P, ¬ G.Incident e (L.site j))
    (unique : ∀ e ∈ P, L.bypass G j e → e = a.val)
    (hx : L.rank x < 2 * j.val) (hy : 2 * j.val < L.rank y) (p : G.Reaches P x y)
    (e : L.BandEdge G i) (he : e.val = a.val)
    (ht : L.vertexRank G ((L.bandGraph G i).tail e).val ≤ r)
    (hh : r < L.vertexRank G ((L.bandGraph G i).head e).val) :
    let S : Set (L.WiredVertex G) := {v | L.vertexRank G v ≤ r}
    let edges : Set (L.Segment G) := {s | s.2.val ∈ P}
    (L.wiredGraph G).Reaches ((L.wiredGraph G).shoreEdges S edges)
        (.inl x) ((L.bandGraph G i).tail e).val ∧
      (L.wiredGraph G).Reaches ((L.wiredGraph G).shoreEdges Sᶜ edges)
        ((L.bandGraph G i).head e).val (.inl y) := by
  apply (lift_site_path (L := L) p).split_at_unique_cut
    (e := L.toSegment G i e) (show L.rank x ≤ r by omega)
    (show ¬ L.rank y ≤ r by omega) (Or.inl ⟨rfl, rfl⟩) ht (Nat.not_le.mpr hh)
  intro s hs hc
  obtain ⟨h, hname⟩ := unique_wire_segment bandRank siteRank avoids unique hs hc
  rcases s with ⟨k, f⟩
  change k = i at h
  subst k
  exact congrArg (Sigma.mk i) (Subtype.ext (hname.trans he.symm))

private noncomputable def boundaryWireEquiv (i : Fin n) (j : Fin (n + 1))
    (bounds : 2 * i.val ≤ 2 * j.val ∧ 2 * j.val ≤ 2 * (i.val + 1)) :
    L.WireAt G j ≃ {v : L.bandVertices G i // v.val ∈ L.boundary G j ∧ L.IsWire G i v} :=
  Equiv.ofBijective
    (fun a =>
      let p : L.Wire G := ⟨(a.val, j), a.property⟩
      ⟨⟨.inr p, bounds⟩, rfl, p, rfl⟩)
    (by
      constructor
      · intro a b eq
        exact Subtype.ext (congrArg (fun p : L.Wire G => p.val.1)
          (Sum.inr.inj (congrArg (fun v => v.val.val) eq)))
      · rintro ⟨v, boundary, p, hp⟩
        have atJ : p.val.2 = j := (L.boundary_wire G).mp (hp ▸ boundary)
        refine ⟨⟨p.val.1, atJ ▸ p.property⟩, Subtype.ext (Subtype.ext ?_)⟩
        let q : L.Wire G := ⟨(p.val.1, j), atJ ▸ p.property⟩
        change Sum.inr q = v.val
        have eq : q = p := Subtype.ext (Prod.ext rfl atJ.symm)
        exact (congrArg Sum.inr eq).trans hp.symm)

/-- The wire paths at the left boundary start at their wires and stop at
the first vertex of the right boundary. -/
theorem exists_left_wire_paths [Finite V] [Fintype E] {w : ℕ} (minimum : L.Minimum G w) (i : Fin n) :
    ∃ (finish : {v : L.bandVertices G i // v ∈ L.leftBoundary G i ∧ L.IsWire G i v} →
        L.bandVertices G i) (edges : _ → Set (L.BandEdge G i)),
      (∀ a, finish a ∈ L.rightBoundary G i ∧ (L.bandGraph G i).Reaches (edges a) a.val (finish a)) ∧
      Pairwise (fun a b => Disjoint (edges a) (edges b)) := by
  classical
  let j := leftSite i
  let equiv := boundaryWireEquiv (L := L) (G := G) i j ⟨le_rfl, by change 2 * i.val ≤ 2 * (i.val + 1); omega⟩
  obtain ⟨paths, properties, disjoint⟩ := exists_site_packing minimum j
  let edges (a : L.WireAt G j) : Set (L.BandEdge G i) := {e | e.val ∈ paths a}
  have trimmed (a : L.WireAt G j) : ∃ z ∈ L.rightBoundary G i,
      (L.bandGraph G i).Reaches (edges a) (equiv a).val z := by
    obtain ⟨used, avoids, unique, x, y, hx, hy, p⟩ := properties a
    have ⟨lo, hi⟩ := a.property
    change L.lo G a.val < 2 * i.val at lo
    change 2 * i.val < L.hi G a.val at hi
    let e : L.BandEdge G i := ⟨a.val, by exact ⟨by omega, hi⟩⟩
    have ht : (L.bandGraph G i).tail e = (equiv a).val := by
      apply Subtype.ext
      exact (L.segmentTail_eq_wire_iff G _ _).mpr ⟨rfl, rfl⟩
    have hh : 2 * i.val < L.vertexRank G ((L.bandGraph G i).head e).val := by
      change 2 * i.val < L.vertexRank G (L.segmentHead G (L.toSegment G i e))
      rw [L.segmentHead_rank]
      change 2 * i.val < min (2 * (i.val + 1)) (L.hi G a.val)
      exact lt_min (by omega) hi
    change L.rank x + 2 ≤ 2 * i.val at hx
    change 2 * i.val + 2 ≤ L.rank y at hy
    let r := 2 * i.val
    have split := split_at_wire_segment (i := i) (j := j) (r := r) ⟨le_rfl, by omega⟩
      ⟨le_rfl, by change 2 * i.val ≤ 2 * i.val + 1; omega⟩ avoids unique (by change L.rank x < 2 * i.val; omega)
      (by change 2 * i.val < L.rank y; omega) p e rfl
      (show L.vertexRank G ((L.bandGraph G i).tail e).val ≤ r by rw [ht]; exact le_rfl) hh
    obtain ⟨z, hz, reached⟩ := band_prefix (B := L.boundary G (rightSite i)) split.2
      (Nat.not_le.mpr hh) (by
        intro v hv hb
        change ¬ L.vertexRank G v.val ≤ 2 * i.val at hv
        change L.vertexRank G v.val ≠ 2 * (i.val + 1) at hb
        exact ⟨by omega, lt_of_le_of_ne v.property.2 hb⟩) (by
        intro h
        change 2 * i.val ≤ L.rank y ∧ L.rank y ≤ 2 * (i.val + 1) at h
        change L.rank y = 2 * (i.val + 1)
        omega)
    have first : (L.bandGraph G i).Reaches (edges a) (equiv a).val ((L.bandGraph G i).head e) :=
      ht ▸ Reaches.single (e := e) (show e ∈ edges a from used) (Or.inl ⟨rfl, rfl⟩)
    exact ⟨z, hz, first.trans reached⟩
  choose finish crosses reached using trimmed
  refine ⟨fun a => finish (equiv.symm a), fun a => edges (equiv.symm a), ?_, ?_⟩
  · intro a
    exact ⟨crosses _, by simpa only [Equiv.apply_symm_apply] using reached (equiv.symm a)⟩
  · intro a b hab
    exact Set.disjoint_left.mpr (fun _ ha hb => Set.disjoint_left.mp (disjoint (equiv.symm.injective.ne hab)) ha hb)

/-- Follow the right boundary's Menger paths backwards from their wires,
stopping at the first vertex of the left boundary. -/
theorem exists_right_wire_paths [Finite V] [Fintype E] {w : ℕ} (minimum : L.Minimum G w) (i : Fin n) :
    ∃ (finish : {v : L.bandVertices G i // v ∈ L.rightBoundary G i ∧ L.IsWire G i v} →
        L.bandVertices G i) (edges : _ → Set (L.BandEdge G i)),
      (∀ a, finish a ∈ L.leftBoundary G i ∧ (L.bandGraph G i).Reaches (edges a) a.val (finish a)) ∧
      Pairwise (fun a b => Disjoint (edges a) (edges b)) := by
  classical
  let j := rightSite i
  let equiv := boundaryWireEquiv (L := L) (G := G) i j ⟨by change _ ≤ 2 * (i.val + 1); omega, le_rfl⟩
  obtain ⟨paths, properties, disjoint⟩ := exists_site_packing minimum j
  let edges (a : L.WireAt G j) : Set (L.BandEdge G i) := {e | e.val ∈ paths a}
  have trimmed (a : L.WireAt G j) : ∃ z ∈ L.leftBoundary G i,
      (L.bandGraph G i).Reaches (edges a) (equiv a).val z := by
    obtain ⟨used, avoids, unique, x, y, hx, hy, p⟩ := properties a
    have ⟨lo, hi⟩ := a.property
    change L.lo G a.val < 2 * (i.val + 1) at lo
    change 2 * (i.val + 1) < L.hi G a.val at hi
    let e : L.BandEdge G i := ⟨a.val, lo, by omega⟩
    have hh : (L.bandGraph G i).head e = (equiv a).val := by
      apply Subtype.ext
      exact (L.segmentHead_eq_wire_iff G _ _).mpr ⟨rfl, rfl⟩
    have ht : L.vertexRank G ((L.bandGraph G i).tail e).val ≤ 2 * i.val + 1 := by
      change L.vertexRank G (L.segmentTail G (L.toSegment G i e)) ≤ _
      rw [L.segmentTail_rank]
      change max (2 * i.val) (L.lo G a.val) ≤ 2 * i.val + 1
      exact max_le (by omega) (by omega)
    change L.rank x + 2 ≤ 2 * (i.val + 1) at hx
    change 2 * (i.val + 1) + 2 ≤ L.rank y at hy
    let r := 2 * i.val + 1
    have split := split_at_wire_segment (i := i) (j := j) (r := r)
      ⟨by dsimp [r]; omega, by dsimp [r]; omega⟩
      ⟨by change r ≤ 2 * (i.val + 1); dsimp [r]; omega,
        by change 2 * (i.val + 1) ≤ r + 1; dsimp [r]; omega⟩
      avoids unique (by change L.rank x < 2 * (i.val + 1); omega)
      (by change 2 * (i.val + 1) < L.rank y; omega) p e rfl ht
      (show r < L.vertexRank G ((L.bandGraph G i).head e).val by
        rw [hh]
        change r < 2 * (i.val + 1)
        dsimp [r]
        omega)
    obtain ⟨z, hz, reached⟩ := band_prefix (B := L.boundary G (leftSite i)) split.1.symm ht (by
      intro v hv hb
      change L.vertexRank G v.val ≤ 2 * i.val + 1 at hv
      change L.vertexRank G v.val ≠ 2 * i.val at hb
      exact ⟨lt_of_le_of_ne v.property.1 (Ne.symm hb), by omega⟩) (by
      intro h
      change 2 * i.val ≤ L.rank x ∧ L.rank x ≤ 2 * (i.val + 1) at h
      change L.rank x = 2 * i.val
      omega)
    have first : (L.bandGraph G i).Reaches (edges a) (equiv a).val ((L.bandGraph G i).tail e) :=
      hh ▸ Reaches.single (e := e) (show e ∈ edges a from used) (Or.inr ⟨rfl, rfl⟩)
    exact ⟨z, hz, first.trans reached⟩
  choose finish crosses reached using trimmed
  refine ⟨fun a => finish (equiv.symm a), fun a => edges (equiv.symm a), ?_, ?_⟩
  · intro a
    exact ⟨crosses _, by simpa only [Equiv.apply_symm_apply] using reached (equiv.symm a)⟩
  · intro a b hab
    exact Set.disjoint_left.mpr (fun _ ha hb => Set.disjoint_left.mp (disjoint (equiv.symm.injective.ne hab)) ha hb)

end ImmersionAssembly.Multigraph.Layout.Parts
