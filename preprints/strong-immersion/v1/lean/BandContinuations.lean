import BandAssembly
import CutPathSplit
import EdgeReservation

namespace ImmersionAssembly.Multigraph

variable {V E I : Type*} {G : Multigraph V E}

/-- Assemble the continuation between the two prescribed end-cut edges.
The pieces include the suffix in the first band, the paths in skipped
bands and the prefix in the last band. The common vertex function
records agreement of consecutive pieces at the sites or wires. -/
def BandBridge.of_parts {B R : Set V} {u v : V} {entry exit : E} {n : ℕ}
    (vertex : ℕ → V) (pieces : ℕ → Set E)
    (enters : G.Joins entry u (vertex 0)) (exits : G.Joins exit (vertex n) v)
    (within : ∀ i ≤ n, vertex i ∈ R) (avoids : Disjoint R B)
    (stays : ∀ i < n, ∀ e ∈ pieces i, G.tail e ∈ R ∧ G.head e ∈ R)
    (reaches : ∀ i < n, G.Reaches (pieces i) (vertex i) (vertex (i + 1))) :
    G.BandBridge B u v where
  entry := entry
  exit := exit
  left := vertex 0
  right := vertex n
  enters := enters
  exits := exits
  middle := ⋃ i < n, pieces i
  connects := Reaches.along_parts vertex pieces reaches
  left_avoids := Set.disjoint_left.mp avoids (within 0 (Nat.zero_le _))
  right_avoids := Set.disjoint_left.mp avoids (within n le_rfl)
  avoids := by
    intro e x he hx incident
    obtain ⟨i, hi, used⟩ := Set.mem_iUnion₂.mp he
    have bounds := stays i hi e used
    have inRegion : x ∈ R := incident.elim (fun h => h ▸ bounds.1) (fun h => h ▸ bounds.2)
    exact Set.disjoint_left.mp avoids inRegion hx

/-- Different source edges can request different path pieces in the same
host band. Once each band chooses its pieces disjointly, the whole
continuations are edge-disjoint as well. -/
theorem continuation_parts_disjoint (region : ℕ → Set E)
    (pieces : ℕ → I → Set E) {n : ℕ}
    (contained : ∀ i < n, ∀ d, pieces i d ⊆ region i)
    (within : ∀ i < n, Pairwise (fun a b => Disjoint (pieces i a) (pieces i b)))
    (separate : Pairwise (fun a b => Disjoint (region a) (region b))) :
    Pairwise (fun a b => Disjoint (⋃ i < n, pieces i a) (⋃ i < n, pieces i b)) := by
  intro a b hab
  rw [Set.disjoint_left]
  rintro e he hf
  obtain ⟨i, hi, hpiece⟩ := Set.mem_iUnion₂.mp he
  obtain ⟨j, hj, hpiece'⟩ := Set.mem_iUnion₂.mp hf
  by_cases same : i = j
  · subst j
    exact Set.disjoint_left.mp (within i hi hab) hpiece hpiece'
  · exact Set.disjoint_left.mp (separate same) (contained i hi a hpiece) (contained j hj b hpiece')

end ImmersionAssembly.Multigraph
