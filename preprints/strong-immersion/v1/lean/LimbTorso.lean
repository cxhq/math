import PlantedGraphs

namespace ImmersionAssembly.Multigraph.CutFamily

variable {V E I : Type*} [Fintype E] {G : Multigraph V E} {k : ℕ} (A : G.CutFamily I k)

theorem port_degree (i : I) :
    Nat.card {e : G.TorsoEdge A.project // A.graph.Incident e (.inr i)} = k := by
  rw [← Nat.card_congr ((A.order i).trans (A.portAlias i)), Nat.card_fin]

theorem outside_degree (hG : G.Loopless) (x : A.Outside) :
    Nat.card {e : G.TorsoEdge A.project // A.graph.Incident e (.inl x)} =
      Nat.card {e : E // G.Incident e x.val} := by
  let eq : {e : G.TorsoEdge A.project // A.graph.Incident e (.inl x)} ≃
      {e : E // G.Incident e x.val} :=
    { toFun := fun e => ⟨e.val.val, (A.outside_incident x e.val).mp e.property⟩
      invFun := fun e => ⟨⟨e.val, A.outside_crosses hG x e.property⟩,
        (A.outside_incident x _).mpr e.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr eq

noncomputable instance : Fintype (G.TorsoEdge A.project) := by
  change Fintype {e : E // A.project (G.tail e) ≠ A.project (G.head e)}
  exact Fintype.ofFinite _

end ImmersionAssembly.Multigraph.CutFamily

namespace ImmersionAssembly.FiniteGraph.Planted

open Multigraph

variable {Q : Type*} {m t h k : ℕ} (P : Planted Q m t h k)

/-- The finite disjoint families considered in the maximum-union argument. -/
structure LimbFamily where
  members : Finset P.LimbSet
  disjoint : (↑members : Set P.LimbSet).Pairwise fun S T => Disjoint S.val T.val

namespace LimbFamily

variable {P} (L : P.LimbFamily)

noncomputable def covered : Finset (Fin P.carrier.vertices) := by
  classical
  exact Finset.univ.filter fun v => ∃ S ∈ L.members, v ∈ (S : Set _)

theorem mem_covered {v : Fin P.carrier.vertices} :
    v ∈ L.covered ↔ ∃ S ∈ L.members, v ∈ (S : Set _) := by
  classical
  simp [covered]

theorem exists_largest (P : Planted Q m t h k) :
    ∃ L : P.LimbFamily, ∀ L' : P.LimbFamily, L'.covered.card ≤ L.covered.card := by
  classical
  letI : Finite P.LimbFamily := Finite.of_injective LimbFamily.members (by
    rintro ⟨_, _⟩ ⟨_, _⟩ rfl
    rfl)
  letI := Fintype.ofFinite P.LimbFamily
  have hn : (Finset.univ : Finset P.LimbFamily).Nonempty :=
    ⟨⟨∅, by simp⟩, Finset.mem_univ _⟩
  obtain ⟨L, _, best⟩ := Finset.exists_max_image Finset.univ (fun L : P.LimbFamily => L.covered.card) hn
  exact ⟨L, fun L' => best L' (Finset.mem_univ _)⟩

abbrev Index := (↑L.members : Type)

def cutFamily (order : ∀ i : L.Index, P.carrier.graph.BoundaryOrder i.val.val k) :
    P.carrier.graph.CutFamily L.Index k where
  shore i := i.val.val
  disjoint := fun _ _ ne => L.disjoint (Subtype.property _) (Subtype.property _) (Subtype.val_injective.ne ne)
  order := order

private theorem enlarge {Z : P.LimbSet} {v : Fin P.carrier.vertices}
    (hv : v ∈ Z.val) (out : v ∉ L.covered)
    (compatible : ∀ S ∈ L.members, S.val ⊆ Z.val ∨ Disjoint S.val Z.val) :
    ∃ L' : P.LimbFamily, L.covered.card < L'.covered.card := by
  classical
  let keep := L.members.filter (fun S => Disjoint S.val Z.val)
  let L' : P.LimbFamily :=
    ⟨insert Z keep, by
      intro A hA B hB ne
      rcases Finset.mem_insert.mp hA with rfl | ha <;>
        rcases Finset.mem_insert.mp hB with rfl | hb
      · exact (ne rfl).elim
      · exact (Finset.mem_filter.mp hb).2.symm
      · exact (Finset.mem_filter.mp ha).2
      · exact L.disjoint (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 ne⟩
  have new : v ∈ L'.covered := L'.mem_covered.mpr ⟨Z, Finset.mem_insert_self _ _, hv⟩
  have sub : L.covered ⊆ L'.covered := by
    intro w hw
    obtain ⟨S, hS, h⟩ := L.mem_covered.mp hw
    apply L'.mem_covered.mpr
    rcases compatible S hS with sub | disjoint
    · exact ⟨Z, Finset.mem_insert_self _ _, sub h⟩
    · exact ⟨S, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hS, disjoint⟩), h⟩
  exact ⟨L', Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨sub, fun eq => out (eq.symm ▸ new)⟩)⟩

/-- Lemma 4.3. Consolidating a disjoint family of limb sets with largest
union produces a graph in the next connectivity class. -/
theorem torso (best : ∀ L' : P.LimbFamily, L'.covered.card ≤ L.covered.card)
    (hk : k < h) (order : ∀ i : L.Index, P.carrier.graph.BoundaryOrder i.val.val k) :
    ((L.cutFamily order).graph.numberedGraph (P.carrier.graph.torso_loopless _)) ∈
      highClass t h (k + 1) := by
  classical
  let A := L.cutFamily order
  let loopless := P.carrier.graph.torso_loopless A.project
  let names := A.graph.numberedRenaming loopless
  let r : A.Outside := ⟨P.root, fun i => i.val.property.avoids_root⟩
  have onto : Function.Surjective A.project := by
    rintro (x | i)
    · exact ⟨x.val, A.project_outside.mpr rfl⟩
    · obtain ⟨g, hg, _⟩ := i.val.property.high
      exact ⟨g, A.project_port.mpr hg⟩
  have ground (b : A.Vertex) : Nonempty (P.carrier.graph.TorsoGrounding A.project b) := by
    cases b with
    | inl x =>
      exact ⟨TorsoGrounding.singleton x.val (A.project_outside.mpr rfl)
        (fun _ hx => A.project_outside.mp hx)⟩
    | inr i =>
      obtain ⟨g, hg, high⟩ := i.val.property.high
      have fiber : {v | A.project v = .inr i} = i.val.val := Set.ext (fun _ => A.project_port)
      have hr : A.project P.root ≠ .inr i := fun eq => i.val.property.avoids_root (A.project_port.mp eq)
      apply grounded_child A.project (.inr i) ⟨g, A.project_port.mpr hg⟩ hr
      intro S hgs hrs
      rw [fiber, i.val.property.boundary]
      exact (P.root_linked g high).symm S hgs hrs
  let arms (b : A.Vertex) := (ground b).some
  refine ⟨numbered_connected loopless (.inl r) (fun u v => ?_),
    numbered_exclusion P.mem_class.2.1 loopless ⟨TorsoGrounding.torsoImmersion arms⟩, ?_⟩
  · obtain ⟨u, rfl⟩ := onto u
    obtain ⟨v, rfl⟩ := onto v
    exact (P.mem_class.1.2 u v).consolidate
  · intro u v hu hv
    have low (i : L.Index) :
        (A.graph.numberedGraph loopless).degree (names.vertex (.inr i)) = k := by
      rw [degree_eq_card, names.degree_card, A.port_degree]
    have retained (x : A.Outside) :
        (A.graph.numberedGraph loopless).degree (names.vertex (.inl x)) = P.carrier.degree x.val := by
      rw [degree_eq_card, names.degree_card, A.outside_degree P.carrier.loopless, ← degree_eq_card]
    obtain ⟨x | i, rfl⟩ := names.vertex.surjective u
    · obtain ⟨y | j, rfl⟩ := names.vertex.surjective v
      · have hx : h ≤ P.carrier.degree x.val := retained x ▸ hu
        have hy : h ≤ P.carrier.degree y.val := retained y ▸ hv
        intro T hxt hyt
        by_contra! small
        let lift := names.vertex ∘ A.project
        have same (U : Set (Fin (A.graph.numberedGraph loopless).vertices)) :
            ((A.graph.numberedGraph loopless).graph.cut ∅ U).card =
              (P.carrier.graph.cut ∅ (lift ⁻¹' U)).card :=
          (names.cut_card U).trans (P.carrier.graph.torso_cut_card A.project _)
        have ex : ∃ Z : Set (Fin P.carrier.vertices), P.root ∉ Z ∧
            (P.carrier.graph.cut ∅ Z).card ≤ k ∧
            (x.val ∈ Z ∧ y.val ∉ Z ∨ y.val ∈ Z ∧ x.val ∉ Z) ∧
            ∀ i : L.Index, i.val.val ⊆ Z ∨ Disjoint i.val.val Z := by
          let Y := lift ⁻¹' T
          have a : x.val ∈ Y := by simpa [Y, lift, (A.project_outside (x := x)).mpr rfl] using hxt
          have b : y.val ∉ Y := by simpa [Y, lift, (A.project_outside (x := y)).mpr rfl] using hyt
          have c : (P.carrier.graph.cut ∅ Y).card ≤ k := by
            change ((A.graph.numberedGraph loopless).graph.cut ∅ T).card < k + 1 at small
            rw [← same T]
            omega
          have compatible (U : Set (Fin (A.graph.numberedGraph loopless).vertices)) (i : L.Index) :
              i.val.val ⊆ lift ⁻¹' U ∨ Disjoint i.val.val (lift ⁻¹' U) := by
            have map (z : Fin P.carrier.vertices) (hz : z ∈ i.val.val) :
                lift z = names.vertex (.inr i) := congrArg names.vertex (A.project_port.mpr hz)
            by_cases hi : names.vertex (.inr i) ∈ U
            · exact Or.inl (fun z hz => show lift z ∈ U by rw [map z hz]; exact hi)
            · exact Or.inr (Set.disjoint_left.mpr (fun z hz hz' => hi (map z hz ▸ hz')))
          by_cases hr : P.root ∈ Y
          · exact ⟨lift ⁻¹' Tᶜ, (fun h => h hr), by simpa only [Set.preimage_compl, cut_compl] using c,
              Or.inr ⟨b, fun h => h a⟩, compatible Tᶜ⟩
          · exact ⟨Y, hr, c, Or.inl ⟨a, b⟩, compatible T⟩
        obtain ⟨Z, hr, hZ, separated, compat⟩ := ex
        have contra (a b : A.Outside) (ha : h ≤ P.carrier.degree a.val)
            (hb : h ≤ P.carrier.degree b.val) (haZ : a.val ∈ Z) (hbZ : b.val ∉ Z) : False := by
          have br : b.val ≠ P.root := fun eq => by
            have deg : P.carrier.degree b.val = k := eq ▸ P.root_degree
            omega
          have card := P.mem_class.2.2 a.val b.val ha hb Z haZ hbZ
          let limb : P.LimbSet := ⟨Z, ⟨⟨a.val, haZ, ha⟩, hr, ⟨b.val, hbZ, br⟩, le_antisymm hZ card⟩⟩
          have away : a.val ∉ L.covered := fun hm => by
            obtain ⟨S, hS, h⟩ := L.mem_covered.mp hm
            exact a.property ⟨S, hS⟩ h
          obtain ⟨L', bigger⟩ := L.enlarge (Z := limb) haZ away (fun S hS => compat ⟨S, hS⟩)
          exact (not_lt_of_ge (best L')) bigger
        exact separated.elim (fun hs => contra x y hx hy hs.1 hs.2)
          (fun hs => contra y x hy hx hs.1 hs.2)
      · exact (not_le_of_gt hk (low j ▸ hv)).elim
    · exact (not_le_of_gt hk (low i ▸ hu)).elim

end LimbFamily
end ImmersionAssembly.FiniteGraph.Planted
