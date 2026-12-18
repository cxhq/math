import BandCuts

namespace ImmersionAssembly.Multigraph

variable {V E P : Type*} {G : Multigraph V E} [Fintype E]

/-- Every walk between opposite sides of a cut uses a cut edge. -/
theorem Reaches.hits_cut {S : Set V} {T : Set E} {u v : V} (r : G.Reaches T u v)
    (hu : u ∈ S) (hv : v ∉ S) : ∃ e ∈ T, e ∈ G.cut ∅ S := by
  by_contra! miss
  have unchanged {x y : V} (walk : G.Reaches T x y) : x ∈ S ↔ y ∈ S := by
    induction walk with
    | refl => exact Iff.rfl
    | tail _ step ih =>
      obtain ⟨e, he, hj⟩ := step
      have same : G.tail e ∈ S ↔ G.head e ∈ S := by
        by_contra hs
        exact miss e he (G.mem_cut.mpr ⟨Set.notMem_empty _, Set.notMem_empty _, hs⟩)
      apply ih.trans
      rcases hj with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · simpa only [hl, hr] using same
      · simpa only [hl, hr] using same.symm
  exact hv ((unchanged r).mp hu)

/-- A packing that meets a cut of the same size meets it once per path
and uses every cut edge. -/
theorem packing_saturates_cut [Fintype P]
    (S : Set V) (path : P → Set E)
    (disjoint : Pairwise fun i j => Disjoint (path i) (path j))
    (meets : ∀ i, ∃ e ∈ path i, e ∈ G.cut ∅ S)
    (size : Fintype.card P = (G.cut ∅ S).card) :
    (∀ i, ∃! e, e ∈ path i ∧ e ∈ G.cut ∅ S) ∧
      (∀ e ∈ G.cut ∅ S, ∃! i, e ∈ path i) := by
  classical
  choose edge mem cut using meets
  let pick (i : P) : (G.cut ∅ S : Finset E) := ⟨edge i, cut i⟩
  have unique {i j : P} {e : E} (hi : e ∈ path i) (hj : e ∈ path j) : i = j :=
    by_contra (fun hn => Set.disjoint_left.mp (disjoint hn) hi hj)
  have injective : Function.Injective pick := by
    intro i j h
    have eq : edge i = edge j := congrArg Subtype.val h
    exact unique (mem i) (eq ▸ mem j)
  have sizes : Fintype.card P = Fintype.card (G.cut ∅ S : Finset E) :=
    size.trans (Fintype.card_coe _).symm
  have surjective : Function.Surjective pick :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨injective, sizes⟩ |>.2
  constructor
  · intro i
    refine ⟨edge i, ⟨mem i, cut i⟩, ?_⟩
    intro e he
    obtain ⟨j, hj⟩ := surjective ⟨e, he.2⟩
    have equal : edge j = e := congrArg Subtype.val hj
    have ij := unique he.1 (equal ▸ mem j)
    exact equal.symm.trans (congrArg edge ij.symm)
  · intro e he
    obtain ⟨i, hi⟩ := surjective ⟨e, he⟩
    have heq : edge i = e := congrArg Subtype.val hi
    have hmem : e ∈ path i := heq ▸ mem i
    exact ⟨i, hmem, fun j hj => unique hj hmem⟩

/-- Two equal-size cuts met by the same packing have their edges matched by
the paths of the packing. This transports the incidence order at the incoming
vertex of a torso to the next cut. -/
theorem match_cut_edges [Fintype P]
    (S T : Set V) (path : P → Set E)
    (disjoint : Pairwise fun i j => Disjoint (path i) (path j))
    (meetsS : ∀ i, ∃ e ∈ path i, e ∈ G.cut ∅ S)
    (meetsT : ∀ i, ∃ e ∈ path i, e ∈ G.cut ∅ T)
    (sizeS : Fintype.card P = (G.cut ∅ S).card)
    (sizeT : Fintype.card P = (G.cut ∅ T).card) :
    ∃ pairing : (G.cut ∅ S : Finset E) ≃ (G.cut ∅ T : Finset E),
      ∀ e, ∃ i, e.val ∈ path i ∧ (pairing e).val ∈ path i := by
  classical
  have matching (A : Set V) (meets : ∀ i, ∃ e ∈ path i, e ∈ G.cut ∅ A)
      (size : Fintype.card P = (G.cut ∅ A).card) :
      ∃ link : P ≃ (G.cut ∅ A : Finset E), ∀ i, (link i).val ∈ path i := by
    obtain ⟨single, all⟩ := packing_saturates_cut A path disjoint meets size
    choose edge usable sole using single
    let pick (i : P) : (G.cut ∅ A : Finset E) := ⟨edge i, (usable i).2⟩
    have inj : Function.Injective pick := by
      intro i j h
      by_contra hn
      have eq : edge i = edge j := congrArg Subtype.val h
      exact Set.disjoint_left.mp (disjoint hn) (usable i).1 (eq ▸ (usable j).1)
    have surj : Function.Surjective pick := by
      intro e
      obtain ⟨i, hi, _⟩ := all e.val e.property
      have he : e.val = edge i := sole i e.val ⟨hi, e.property⟩
      exact ⟨i, Subtype.ext he.symm⟩
    exact ⟨Equiv.ofBijective pick ⟨inj, surj⟩, fun i => (usable i).1⟩
  obtain ⟨left, hleft⟩ := matching S meetsS sizeS
  obtain ⟨right, hright⟩ := matching T meetsT sizeT
  exact ⟨left.symm.trans right, fun e => ⟨left.symm e, by simpa using hleft (left.symm e), hright _⟩⟩

end ImmersionAssembly.Multigraph
