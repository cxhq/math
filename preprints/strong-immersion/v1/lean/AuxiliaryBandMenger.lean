import BandHalfJoin
import CutPathSplit
import LayoutSuppression
import TerminalMenger

namespace ImmersionAssembly.Multigraph

open scoped Classical

variable {V E : Type*} {G : Multigraph V E} [Fintype E]

/-- Add a fresh source vertex and the specified parallel edges. Its
consolidation with the wires is performed by `edge_menger_sets`. -/
private def addSource (G : Multigraph V E) (x : V) (k : ℕ) :
    Multigraph (Option V) (E ⊕ Fin k) where
  ends
    | .inl e => (some (G.tail e), some (G.head e))
    | .inr _ => (none, some x)

private theorem addSource_cut_card {x : V} {k : ℕ} (U : Set (Option V)) :
    ((G.addSource x k).cut ∅ U).card =
      (G.cut ∅ (some ⁻¹' U)).card + if ¬ (none ∈ U ↔ some x ∈ U) then k else 0 := by
  classical
  let added := (Finset.univ : Finset (Fin k)).filter (fun _ => ¬ (none ∈ U ↔ some x ∈ U))
  have eq : (G.addSource x k).cut ∅ U = (G.cut ∅ (some ⁻¹' U)).disjSum added := by
    ext e
    cases e with
    | inl e => simp [mem_cut, tail, head, addSource]
    | inr e => by_cases h : none ∈ U ↔ some x ∈ U <;> simp [mem_cut, tail, head, addSource, added, h]
  rw [eq, Finset.card_disjSum]
  by_cases h : none ∈ U ↔ some x ∈ U <;> simp [added, h]

private theorem wire_paths_cut_bound {W B : Set V} [Fintype W]
    {finish : W → V} {edges : W → Set E}
    (wirePaths : ∀ a, finish a ∈ B ∧ G.Reaches (edges a) a.val (finish a))
    (disjoint : Pairwise fun a b => Disjoint (edges a) (edges b))
    {U : Set V} (inside : W ⊆ U) (outside : Disjoint B U) :
    Fintype.card W ≤ (G.cut ∅ U).card := by
  classical
  have hits (a : W) := (wirePaths a).2.hits_cut (inside a.property)
    (fun h => Set.disjoint_left.mp outside (wirePaths a).1 h)
  choose e used cut using hits
  let pick (a : W) : (G.cut ∅ U : Finset E) := ⟨e a, cut a⟩
  have inj : Function.Injective pick := by
    intro a b eq
    by_contra hab
    have same : e b = e a := congrArg Subtype.val eq.symm
    exact Set.disjoint_left.mp (disjoint hab) (used a) (same ▸ used b)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pick inj

private theorem wire_incident_mem_cut {W : Set V} {a : W} {e : E}
    (noInternalEdge : ∀ f, ¬ (G.tail f ∈ W ∧ G.head f ∈ W))
    (h : G.Incident e a.val) : e ∈ G.cut ∅ W := by
  refine G.mem_cut.mpr ⟨Set.notMem_empty _, Set.notMem_empty _, fun eq => ?_⟩
  exact noInternalEdge e (h.elim (fun ht => ⟨ht.symm ▸ a.property,
    eq.mp (ht.symm ▸ a.property)⟩) (fun hh => ⟨eq.mpr (hh.symm ▸ a.property),
    hh.symm ▸ a.property⟩))

private theorem wire_cut_card {W : Set V} [Fintype W]
    (noInternalEdge : ∀ e, ¬ (G.tail e ∈ W ∧ G.head e ∈ W))
    (ports : ∀ a : W, ∃! e, G.Incident e a.val) :
    (G.cut ∅ W).card = Fintype.card W := by
  classical
  choose edge incident unique using ports
  let pick (a : W) : (G.cut ∅ W : Finset E) := ⟨edge a, wire_incident_mem_cut noInternalEdge (incident a)⟩
  have bij : Function.Bijective pick := by
    constructor
    · intro a b eq
      have ha := incident a
      have same : edge b = edge a := congrArg Subtype.val eq.symm
      have hb : G.Incident (edge a) b.val := same ▸ incident b
      apply Subtype.ext
      rcases ha with ht | hh <;> rcases hb with ht' | hh'
      · exact ht.symm.trans ht'
      · exact (noInternalEdge (edge a) ⟨ht.symm ▸ a.property, hh'.symm ▸ b.property⟩).elim
      · exact (noInternalEdge (edge a) ⟨ht'.symm ▸ b.property, hh.symm ▸ a.property⟩).elim
      · exact hh.symm.trans hh'
    · intro e
      have h := (G.mem_cut.mp e.property).2.2
      by_cases ht : G.tail e.val ∈ W
      · exact ⟨⟨G.tail e.val, ht⟩, Subtype.ext (unique _ _ (Or.inl rfl)).symm⟩
      · have hh : G.head e.val ∈ W := by
          by_contra hn
          exact h (iff_of_false ht hn)
        exact ⟨⟨G.head e.val, hh⟩, Subtype.ext (unique _ _ (Or.inr rfl)).symm⟩
  simpa only [Fintype.card_coe] using (Fintype.card_congr (Equiv.ofBijective pick bij)).symm

/-- The auxiliary graph at a minimum band cut has no smaller source to
sink cut. A cut containing the site inherits the band minimum; a cut
excluding it meets the wire paths and all new edges. Saturation at both
terminals lifts the Menger packing to shore paths ending at the fixed
cut, with every wire used as a start. -/
theorem exists_auxiliary_shore_packing [Finite V] {S W B : Set V} {x : V}
    (siteInside : x ∈ S) (siteNotWire : x ∉ W) (wireInside : W ⊆ S) (farOutside : Disjoint B S)
    (minimum : ∀ U, x ∈ U → W ⊆ U → Disjoint B U →
      (G.cut ∅ S).card ≤ (G.cut ∅ U).card)
    (noInternalEdge : ∀ e, ¬ (G.tail e ∈ W ∧ G.head e ∈ W))
    (ports : ∀ a : W, ∃! e, G.Incident e a.val)
    {finish : W → V} {edges : W → Set E}
    (wirePaths : ∀ a, finish a ∈ B ∧ G.Reaches (edges a) a.val (finish a))
    (wireDisjoint : Pairwise fun a b => Disjoint (edges a) (edges b)) :
    ∃ (start : G.BandCutEdge S → V) (used : G.BandCutEdge S → Set E),
      (∀ e, (start e = x ∨ start e ∈ W) ∧ used e ⊆ G.shoreEdges S Set.univ ∧
        G.Reaches (used e) (start e) e.left.val) ∧
      Pairwise (fun e f => Disjoint (used e) (used f)) ∧
      ∀ a : W, ∃ e, start e = a.val := by
  classical
  letI : Fintype W := Fintype.ofFinite _
  let m := Fintype.card W
  let c := (G.cut ∅ S).card
  let H := G.addSource x (c - m)
  let A : Set (Option V) := {z | z.elim True (· ∈ S)}
  let source : Set (Option V) := {z | z.elim True (· ∈ W)}
  let sink : Set (Option V) := {z | z.elim False (· ∉ S)}
  have mle : m ≤ c := wire_paths_cut_bound wirePaths wireDisjoint wireInside farOutside
  have hs : source ⊆ A := by
    intro z hz
    cases z with
    | none => exact trivial
    | some v => exact wireInside hz
  have ha : Disjoint sink A := by
    rw [Set.disjoint_left]
    intro z hz hz'
    cases z with
    | none => exact hz
    | some v => exact hz hz'
  have sep : Disjoint sink source := ha.mono_right hs
  have lower (U : Set (Option V)) (sourceIn : source ⊆ U) (sinkOut : Disjoint sink U) :
      c ≤ (H.cut ∅ U).card := by
    have hu : W ⊆ some ⁻¹' U := fun _ hv => sourceIn hv
    have hb : Disjoint B (some ⁻¹' U) := by
      rw [Set.disjoint_left]
      intro v hv h
      exact Set.disjoint_left.mp sinkOut
        (show some v ∈ sink from fun hin => Set.disjoint_left.mp farOutside hv hin) h
    have hn : none ∈ U := sourceIn trivial
    rw [addSource_cut_card]
    by_cases hx : some x ∈ U
    · rw [if_neg (not_not_intro (iff_of_true hn hx)), add_zero]
      exact minimum _ hx hu hb
    · have cross : ¬ (none ∈ U ↔ some x ∈ U) := fun h => hx (h.mp hn)
      rw [if_pos cross]
      have bound := wire_paths_cut_bound wirePaths wireDisjoint hu hb
      change m ≤ _ at bound
      omega
  obtain ⟨u, v, path, bounds, separate⟩ := H.edge_menger_sets sep lower
  let support (a : Fin c) : Set (E ⊕ Fin (c - m)) := {e | e ∈ (path a).edges}
  have reach (a : Fin c) : H.Reaches (support a) (u a) (v a) :=
    (path a).reaches (fun _ he => he)
  have sizeA : (H.cut ∅ A).card = c := by
    rw [addSource_cut_card]
    have hx : some x ∈ A := siteInside
    have hn : none ∈ A := trivial
    rw [if_neg (not_not_intro (iff_of_true hn hx)), add_zero]
    rfl
  have sizeSource : (H.cut ∅ source).card = c := by
    rw [addSource_cut_card]
    have hx : some x ∉ source := siteNotWire
    have cross : ¬ (none ∈ source ↔ some x ∈ source) := fun h => hx (h.mp trivial)
    rw [if_pos cross]
    change (G.cut ∅ W).card + (c - m) = c
    rw [wire_cut_card noInternalEdge ports, Nat.add_sub_of_le mle]
  obtain ⟨unique, covers⟩ := H.packing_saturates_cut A support separate
    (fun a => (reach a).hits_cut (hs (bounds a).1) (Set.disjoint_left.mp ha (bounds a).2.1))
    ((Fintype.card_fin c).trans sizeA.symm)
  obtain ⟨_, coversSource⟩ := H.packing_saturates_cut source support separate
    (fun a => (reach a).hits_cut (bounds a).1 (Set.disjoint_left.mp sep (bounds a).2.1))
    ((Fintype.card_fin c).trans sizeSource.symm)
  have atCut : ∀ e : G.BandCutEdge S, Sum.inl e.val ∈ H.cut ∅ A :=
    fun e => H.mem_cut.mpr ⟨Set.notMem_empty _, Set.notMem_empty _, e.property⟩
  have find (e : G.BandCutEdge S) : ∃ a, Sum.inl e.val ∈ support a := (covers _ (atCut e)).exists
  choose index onPath using find
  have injective : Function.Injective index := by
    intro e f eq
    obtain ⟨g, _, only⟩ := unique (index e)
    have hg := only _ ⟨onPath e, atCut e⟩
    have hg' := only _ ⟨eq.symm ▸ onPath f, atCut f⟩
    exact Subtype.ext (Sum.inl.inj (hg.trans hg'.symm))
  have surjective : Function.Surjective index := by
    intro a
    obtain ⟨g, hg, _⟩ := unique a
    cases g with
    | inr t =>
      exact ((H.mem_cut.mp hg.2).2.2 (iff_of_true trivial siteInside)).elim
    | inl e =>
      let f : G.BandCutEdge S := ⟨e, (H.mem_cut.mp hg.2).2.2⟩
      exact ⟨f, (covers _ (atCut f)).unique (onPath f) hg.1⟩
  let project : Option V → V := fun z => z.elim x id
  let used (e : G.BandCutEdge S) : Set E :=
    G.shoreEdges S {f | Sum.inl f ∈ support (index e)}
  refine ⟨fun e => project (u (index e)), used, ?_, ?_, ?_⟩
  · intro e
    have begins : project (u (index e)) = x ∨ project (u (index e)) ∈ W := by
      have h := (bounds (index e)).1
      cases eq : u (index e) with
      | none => exact Or.inl rfl
      | some z =>
        rw [eq] at h
        exact Or.inr h
    have joints : H.Joins (Sum.inl e.val) (some e.left.val) (some e.right.val) :=
      e.oriented.imp (fun h => ⟨congrArg some h.1.symm, congrArg some h.2.symm⟩)
        (fun h => ⟨congrArg some h.2.symm, congrArg some h.1.symm⟩)
    have split := (reach (index e)).split_at_unique_cut
      (S := A) (hs (bounds _).1) (Set.disjoint_left.mp ha (bounds _).2.1)
      joints e.left.property e.right.property (by
        intro f hf hc
        obtain ⟨g, _, only⟩ := unique (index e)
        exact (only f ⟨hf, hc⟩).trans (only _ ⟨onPath e, atCut e⟩).symm)
    refine ⟨begins, fun _ h => ⟨trivial, h.2⟩, ?_⟩
    apply split.1.substitute project
    rintro (f | t) hf
    · exact .single (e := f) hf (Or.inl ⟨rfl, rfl⟩)
    · exact .refl
  · intro e f ne
    exact Set.disjoint_left.mpr (fun _ he hf =>
      Set.disjoint_left.mp (separate (injective.ne ne)) he.1 hf.1)
  · intro a
    obtain ⟨f, hf, uniquePort⟩ := ports a
    have sourceEdge : Sum.inl f ∈ H.cut ∅ source := by
      exact H.mem_cut.mpr ⟨Set.notMem_empty _, Set.notMem_empty _,
        (G.mem_cut.mp (wire_incident_mem_cut noInternalEdge hf)).2.2⟩
    obtain ⟨b, hb, _⟩ := coversSource _ sourceEdge
    have atWire : H.Incident (Sum.inl f) (some a.val) :=
      hf.imp (congrArg some) (congrArg some)
    have finishElsewhere : some a.val ≠ v b :=
      fun h => Set.disjoint_left.mp ha (bounds b).2.1 (h ▸ wireInside a.property)
    have startHere : some a.val = u b := by
      by_contra h
      obtain ⟨g, _, different, inc⟩ := (path b).exists_other_incident (bounds b).2.2 hb atWire h finishElsewhere
      cases g with
      | inl g =>
        have incident : G.Incident g a.val := inc.imp Option.some.inj Option.some.inj
        exact different (congrArg Sum.inl (uniquePort g incident))
      | inr t =>
        rcases inc with hnone | hsite
        · change none = some a.val at hnone
          cases hnone
        · exact siteNotWire ((Option.some.inj hsite).symm ▸ a.property)
    obtain ⟨e, he⟩ := surjective b
    refine ⟨e, ?_⟩
    change project (u (index e)) = a.val
    rw [he, ← startHere]
    rfl

end ImmersionAssembly.Multigraph
