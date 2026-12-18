import DvorakWollanNarrowOrder
import MultistarNormalization
import LineOfSites

namespace ImmersionAssembly.Multigraph.Layout

open Finset

variable {V E : Type*} [Fintype E] {G : Multigraph V E}

/-- The path-like decomposition in Theorem 5.2. Odd ranks are the
singleton sites and even ranks are the bags, including both end bags. -/
structure PathLike (G : Multigraph V E) (w : ℕ) where
  count : ℕ
  site : Fin count ↪ V
  rank : V → ℕ
  rank_le : ∀ v, rank v ≤ 2 * count
  rank_site : ∀ i v, rank v = 2 * i.val + 1 ↔ v = site i
  width : ∀ i, (G.cut {site i} {v | rank v < 2 * i.val + 1}).card < w

namespace PathLike

variable {w : ℕ} (L : PathLike G w)

def preceding (i : Fin L.count) : Set V := {v | L.rank v < 2 * i.val + 1}

def bag (i : Fin (L.count + 1)) : Set V := {v | L.rank v = 2 * i.val}

theorem site_rank (i : Fin L.count) : L.rank (L.site i) = 2 * i.val + 1 :=
  (L.rank_site i _).mpr rfl

theorem site_mem_prefix (i j : Fin L.count) : L.site j ∈ L.preceding i ↔ j < i := by
  change L.rank (L.site j) < 2 * i.val + 1 ↔ j.val < i.val
  rw [L.site_rank]
  omega

theorem partition (v : V) :
    (∃ i : Fin L.count, v = L.site i) ∨ ∃ i : Fin (L.count + 1), v ∈ L.bag i := by
  have hl := L.rank_le v
  by_cases even : L.rank v % 2 = 0
  · exact Or.inr ⟨⟨L.rank v / 2, by omega⟩, by change L.rank v = 2 * (L.rank v / 2); omega⟩
  · let i : Fin L.count := ⟨L.rank v / 2, by omega⟩
    exact Or.inl ⟨i, (L.rank_site i _).mp (by change L.rank v = 2 * (L.rank v / 2) + 1; omega)⟩

abbrev Band := Fin (L.count - 1)

def left (i : L.Band) : Fin L.count := ⟨i.val, by have := i.isLt; omega⟩
def right (i : L.Band) : Fin L.count := ⟨i.val + 1, by have := i.isLt; omega⟩

def IsInitial (i : L.Band) (U : Set V) : Prop :=
  ∀ j, L.site j ∈ U ↔ j ≤ L.left i

def Weak (i : L.Band) : Prop := ∃ U, L.IsInitial i U ∧ (G.cut ∅ U).card < 2 * w

noncomputable def weakIndices : Finset L.Band := by
  classical
  exact univ.filter L.Weak

@[simp] theorem mem_weakIndices (i : L.Band) : i ∈ L.weakIndices ↔ L.Weak i := by
  simp [weakIndices]

end PathLike
end ImmersionAssembly.Multigraph.Layout

namespace ImmersionAssembly.FiniteGraph

open Multigraph Multigraph.Layout Finset

/-- The printed structural conclusion, including an ordering when
there are fewer than three sites. The rank encodes the partition into
singleton sites and bags. -/
def PathLikeDecompositions (t a w p : ℕ) : Prop :=
  ∀ (G : FiniteGraph) (W : Finset (Fin G.vertices)), G.ExcludesClique t →
    (∀ x ∈ W, ∀ y ∈ W, x ≠ y → G.EdgeConnected w x y) →
    ∃ A : Finset (Fin G.vertices), A ⊆ W ∧ A.card ≤ a ∧
      let J := G.graph.deleteSetPart (A : Set (Fin G.vertices))
      ∃ L : PathLike J.graph w, Set.range L.site = {v | v.val ∈ W} ∧
        ∃ footprint : Fin G.vertices → Finset ℕ,
          (∀ u ∈ A, (footprint u).card ≤ p) ∧
          ∀ u ∈ A, ∀ z : J.vertices, ∀ e : Fin G.edges,
            G.graph.Incident e u → G.graph.Incident e z.val → L.rank z ∈ footprint u

theorem DvorakWollanLayoutData.to_pathLike {t a w p : ℕ}
    (data : DvorakWollanLayoutData t a w p) (hw : 0 < w) (hp : 0 < p) :
    PathLikeDecompositions t (a + 2) w p := by
  classical
  intro G W exclusion linkage
  obtain ⟨A, inside, size, few | ⟨n, x, cuts, _, sites, footprint, count, near⟩⟩ :=
    data G W exclusion linkage
  · have total := card_sdiff_add_card_eq_card inside
    refine ⟨W, Subset.rfl, by omega, ?_⟩
    let J := G.graph.deleteSetPart (W : Set (Fin G.vertices))
    let L : PathLike J.graph w :=
      ⟨0, ⟨Fin.elim0, fun i => i.elim0⟩, fun _ => 0, fun _ => le_rfl,
        fun i => i.elim0, fun i => i.elim0⟩
    refine ⟨L, ?_, fun _ => {0}, fun _ _ => by simpa using Nat.succ_le_of_lt hp,
      fun _ _ _ _ _ _ => by simp [L]⟩
    ext v
    exact iff_of_false (fun ⟨i, _⟩ => i.elim0) v.property
  · let J := G.graph.deleteSetPart (A : Set (Fin G.vertices))
    let P := cuts.parts
    let L : PathLike J.graph w :=
      { count := n + 1
        site := x
        rank := fun v => P.rank v + 1
        rank_le := fun v => by have := P.rank_le v; omega
        rank_site := fun i v => by
          rw [Nat.add_right_cancel_iff]
          exact P.eq_site i v
        width := fun i => by
          have eq : {v | P.rank v + 1 < 2 * i.val + 1} = P.shore i := by
            ext v
            change P.rank v + 1 < 2 * i.val + 1 ↔ P.rank v < 2 * i.val
            omega
          rw [eq]
          exact (cuts.minimum hw).narrow i }
    let tags (u : Fin G.vertices) := (footprint u).map ⟨Nat.succ, Nat.succ_injective⟩
    refine ⟨A, inside, by omega, L, sites, tags, fun u hu => by simpa [tags] using count u hu, ?_⟩
    intro u hu z e eu ez
    obtain ⟨r, hr, name⟩ := near u hu z e eu ez
    exact mem_map.mpr ⟨r, hr, congrArg Nat.succ (cuts.rank_eq_of_hasRank name).symm⟩

/-- Theorem 5.2 in the clique case. -/
theorem dvorak_wollan_path_like {t : ℕ} (ht : 3 ≤ t) :
    ∃ a w p, 1 ≤ a ∧ 1 ≤ w ∧ 1 ≤ p ∧ PathLikeDecompositions t a w p := by
  obtain ⟨a, w, p, ha, hw, hp, data⟩ :=
    dvorakWollanLayoutData_of_multistarExtraction cliqueMultistarExtractionForLayouts t ht
  exact ⟨a + 2, w, p, by omega, hw, hp, data.to_pathLike hw hp⟩

end ImmersionAssembly.FiniteGraph
