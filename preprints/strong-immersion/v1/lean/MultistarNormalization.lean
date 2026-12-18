import SplittingMader
import MultistarCore
import MultistarSplitFan
import MultistarTightCuts

namespace ImmersionAssembly.Multigraph

universe u v

variable {V : Type u} {E : Type v} {G : Multigraph V E} {c : V}
  {q k size : ℕ} {site : Fin q ↪ V}

/-- A reduction used in the multistar proof preserves the center and sends
its terminals into the original terminals. The edges avoid those images
except at their declared endpoints. -/
structure TerminalReduction {W D : Type*} (H : Multigraph W D) (x : W) {r : ℕ} (term : Fin r ↪ W)
    (G : Multigraph V E) (c : V) {q : ℕ} (site : Fin q ↪ V) where
  immersion : H.RelativeImmersion G (insert x (Set.range term))
  center : immersion.vertex x = c
  terminals : immersion.vertex '' Set.range term ⊆ Set.range site

namespace TerminalReduction

variable {W D X B : Type*} {H : Multigraph W D} {K : Multigraph X B} {x : W} {y : X}
  {r s : ℕ} {term : Fin r ↪ W} {ports : Fin s ↪ X}

private theorem marked_subset (R : TerminalReduction H x term G c site) :
    R.immersion.vertex '' (insert x (Set.range term)) ⊆ insert c (Set.range site) := by
  rw [Set.image_insert_eq, R.center]
  exact Set.insert_subset_insert R.terminals

noncomputable def trans (R : TerminalReduction K y ports H x term)
    (T : TerminalReduction H x term G c site) : TerminalReduction K y ports G c site where
  immersion := R.immersion.trans T.immersion R.marked_subset
  center := by
    change T.immersion.vertex (R.immersion.vertex y) = c
    rw [R.center, T.center]
  terminals := by
    rintro _ ⟨z, hz, rfl⟩
    exact T.terminals ⟨R.immersion.vertex z, R.terminals ⟨z, hz, rfl⟩, rfl⟩

/-- A strong immersion preserving the named sites gives a terminal reduction. -/
def ofImmersion (I : H.Immersion G) (center : I.vertex x = c)
    (terminals : I.vertex '' Set.range term ⊆ Set.range site) : TerminalReduction H x term G c site :=
  ⟨I.relativeOn _, center, terminals⟩

/-- Restrict the named sites in the source of a terminal reduction. -/
def restrict (R : TerminalReduction H x term G c site) (pick : Fin s ↪ Fin r) :
    TerminalReduction H x (pick.trans term) G c site := by
  refine ⟨{ vertex := R.immersion.vertex
            route := fun e => { R.immersion.route e with contacts := ?_ }
            disjoint := R.immersion.disjoint }, R.center, ?_⟩
  · intro e z he hz hi
    apply (R.immersion.route _).contacts he _ hi
    obtain ⟨a, ha, rfl⟩ := hz
    refine ⟨a, ?_, rfl⟩
    rcases Set.mem_insert_iff.mp ha with rfl | ⟨j, rfl⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨pick j, rfl⟩
  · rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact R.terminals ⟨term (pick j), ⟨pick j, rfl⟩, rfl⟩

/-- Lift an extracted uniform fan through one or more terminal reductions. -/
theorem liftUniform (R : TerminalReduction H x term G c site)
    {t : ℕ} (pick : Fin t ↪ Fin r) (fan : H.UniformTerminalFan x (pick.trans term) k) :
    ∃ ray : Fin t ↪ Fin q, Nonempty (G.UniformTerminalFan c (ray.trans site) k) := by
  classical
  have covered (i : Fin t) : ∃ j, site j = R.immersion.vertex (term (pick i)) :=
    R.terminals ⟨term (pick i), ⟨pick i, rfl⟩, rfl⟩
  choose ray eq using covered
  let names : Fin t ↪ Fin q := ⟨ray, fun a b h => pick.injective (term.injective (R.immersion.vertex.injective
    ((eq a).symm.trans ((congrArg site h).trans (eq b)))))⟩
  have selected : insert x (Set.range (pick.trans term)) ⊆ insert x (Set.range term) :=
    Set.insert_subset_insert fun _ ⟨i, hi⟩ => ⟨pick i, hi⟩
  have sameSites : (pick.trans term).trans R.immersion.vertex = names.trans site := by
    ext i
    exact (eq i).symm
  exact ⟨names, by
    rw [← R.center, ← sameSites]
    exact ⟨R.immersion.liftUniformTerminalFan fan selected⟩⟩

end TerminalReduction

namespace TerminalFan

variable [Finite V] [Fintype E]

/-- A minimum terminal reduction admits a shortest saturated fan with at
most three unused incidences at each vertex outside the designated vertices. -/
theorem exists_normalized (initial : G.TerminalFan c site size k) (loopless : G.Loopless)
    (hk : 3 ≤ k) (outside : c ∉ Set.range site)
    (linked : ∀ j, G.CutLinked c (site j) k) :
    ∃ (W : Type u) (D : Type v) (_ : Finite W) (_ : Fintype D) (H : Multigraph W D)
      (x : W) (r : ℕ) (term : Fin r ↪ W) (magnitude : ℕ) (F : H.WalkTerminalFan x term magnitude k),
      H.Loopless ∧ x ∉ Set.range term ∧ size ≤ magnitude ∧
      (∀ j, H.CutLinked x (term j) k) ∧
      Function.Surjective (fun i => (F.arm i).1) ∧
      (∀ other : H.WalkTerminalFan x term magnitude k, F.length ≤ other.length) ∧
      (∀ e, (∀ i, e ∉ (F.arm i).2.edges) → ¬ H.Incident e x) ∧
      (∀ e, (∀ i, e ∉ (F.arm i).2.edges) →
        ∃ j, H.Incident e (term j) ∧ H.incidenceDegree (term j) = k) ∧
      (∀ v, v ≠ x → v ∉ Set.range term →
        Nat.card {e : D // H.Incident e v ∧ ∀ i, e ∉ (F.arm i).2.edges} ≤ 3) ∧
      Nonempty (TerminalReduction H x term G c site) := by
  classical
  let valid (n : ℕ) :=
    ∃ (W : Type u) (D : Type v) (_ : Finite W) (_ : Fintype D) (H : Multigraph W D)
      (x : W) (r : ℕ) (term : Fin r ↪ W), Nat.card W + Fintype.card D = n ∧
      H.Loopless ∧ x ∉ Set.range term ∧ (∀ j, H.CutLinked x (term j) k) ∧
      (∃ magnitude ≥ size, Nonempty (H.TerminalFan x term magnitude k)) ∧
      Nonempty (TerminalReduction H x term G c site)
  have possible : ∃ n, valid n := by
    refine ⟨_, V, E, ‹Finite V›, ‹Fintype E›, G, c, q, site, rfl, loopless, outside, linked,
      ⟨size, le_rfl, ⟨initial⟩⟩, ⟨TerminalReduction.ofImmersion (Immersion.refl G loopless) rfl ?_⟩⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hw
  obtain ⟨W, D, finite, fintype, H, x, r, term, order, hloop, xOutside, hlinked,
    ⟨m, mh, ⟨fan⟩⟩, ⟨R⟩⟩ := Nat.find_spec possible
  have smaller {U : Type u} {B : Type v} [Finite U] [Fintype B]
      (K : Multigraph U B) (y : U) {s : ℕ} (ends : Fin s ↪ U)
      (kloop : K.Loopless) (off : y ∉ Set.range ends) (klinked : ∀ j, K.CutLinked y (ends j) k)
      (witness : ∃ n ≥ size, Nonempty (K.TerminalFan y ends n k))
      (J : TerminalReduction K y ends H x term) :
      Nat.card W + Fintype.card D ≤ Nat.card U + Fintype.card B := by
    rw [order]
    apply Nat.find_min' possible
    exact ⟨U, B, inferInstance, inferInstance, K, y, s, ends, rfl, kloop, off, klinked, witness, ⟨J.trans R⟩⟩
  obtain ⟨three, _, support⟩ := fan.tight_cut_properties_of_minimal mh hloop hk xOutside hlinked
    (fun K y _ ends hl off hlink witness I center images =>
      smaller K y ends hl off hlink witness (TerminalReduction.ofImmersion I center images))
  obtain ⟨n, nm, s, pick, best, active, smallest, saturated⟩ :=
    WalkTerminalFan.exists_shortest_saturated fan xOutside (by
      intro p select count enough other e unused
      obtain ⟨i, he, degree⟩ := support p select count (mh.trans enough) other e unused
      exact ⟨other.endpoint i, he, degree.le⟩)
  let ports := pick.trans term
  have newOutside : x ∉ Set.range ports := fun ⟨j, hj⟩ => xOutside ⟨pick j, hj⟩
  have newLinked (j : Fin s) : H.CutLinked x (ports j) k := hlinked (pick j)
  have unusedLight (e : D) (unused : ∀ i, e ∉ (best.arm i).2.edges) :
      ∃ j, H.Incident e (ports j) ∧ H.incidenceDegree (ports j) = k := by
    obtain ⟨i, he, degree⟩ := support s pick n (mh.trans nm) (best.toTerminalFan newOutside) e unused
    exact ⟨(best.arm i).1, he, degree⟩
  refine ⟨W, D, finite, fintype, H, x, s, ports, n, best, hloop, newOutside, mh.trans nm,
    newLinked, active, smallest, saturated, unusedLight, ?_, ⟨R.restrict pick⟩⟩
  intro v offCenter offTerm
  by_contra! high
  have links : H.LinkedOff v 3 := by
    intro a b _ _ S ha hb
    by_cases h : x ∈ S
    · exact three S h ⟨b, hb⟩
    · rw [← H.cut_compl S]
      exact three Sᶜ h ⟨a, fun ha' => ha' ha⟩
  letI : Fintype W := Fintype.ofFinite W
  have offMarked : v ∉ insert x (Set.range ports) := fun h => (Set.mem_insert_iff.mp h).elim offCenter offTerm
  obtain ⟨p, adm, ⟨newFan⟩⟩ := H.exists_width_reducing_split ordinarySplitting hloop best newOutside
    offMarked links (fun e unused => by
      obtain ⟨j, incident, degree⟩ := unusedLight e unused
      exact ⟨j, incident, degree.le⟩) high
  have preserve (j : Fin s) : p.graph.CutLinked x (ports j) k :=
    adm _ _ offCenter.symm (fun e => offTerm ⟨j, e⟩) _ (newLinked j)
  let red : TerminalReduction p.graph x ports H x term :=
    ⟨p.relativeImmersion hloop offMarked, rfl, by
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨pick j, rfl⟩⟩
  have least := smaller p.graph x ports (p.loopless hloop) newOutside preserve
    ⟨n, mh.trans nm, ⟨newFan.toTerminalFan newOutside⟩⟩ red
  have fewer := PeeledShortArmCover.split_edge_card_lt p
  omega

/-- The uniform-fan case of Dvořák–Klimošová multistar extraction. A
bounded loss restricts to degree-k terminals before the peeled-core proof. -/
theorem exists_uniform_of_large (initial : G.TerminalFan c site size k) {t : ℕ}
    (loopless : G.Loopless) (hk : 3 ≤ k) (outside : c ∉ Set.range site)
    (linked : ∀ j, G.CutLinked c (site j) k)
    (large : (k * (k + 1)) * ((t * (2 * k + 3 + 1) ^ (2 * (8 * k + 6))) * k) ≤ size) :
    ∃ ray : Fin t ↪ Fin q, Nonempty (G.UniformTerminalFan c (ray.trans site) k) := by
  obtain ⟨W, D, _, _, H, x, r, ends, m, F, hloop, xOutside, enough, hlinked, firstActive, _, _, support, _, ⟨R⟩⟩ :=
    initial.exists_normalized loopless hk outside linked
  let fan := F.toTerminalFan xOutside
  have degreeLower (j : Fin r) : k ≤ H.incidenceDegree (ends j) :=
    H.incident_card_ge_of_linkage (fun eq => xOutside ⟨j, eq.symm⟩) (hlinked j)
  obtain ⟨p, light, count, degrees, ⟨lightFan⟩⟩ := fan.light_ray_restriction (by omega) xOutside
    (fun j _ => degreeLower j) (by
      intro e unused
      obtain ⟨j, he, degree⟩ := support e unused
      obtain ⟨i, hi⟩ := firstActive j
      exact ⟨j, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩, degree, he⟩)
  have outsideLight : x ∉ Set.range (light.trans ends) := fun ⟨j, hj⟩ => xOutside ⟨light j, hj⟩
  obtain ⟨U, B, _, _, K, y, s, ports, n, best, kloop, yOutside, kept, klinked, active, smallest, saturated,
    unusedLight, width, ⟨S⟩⟩ :=
    lightFan.exists_normalized hloop hk outsideLight (fun j => hlinked (light j))
  have terminalBound (j : Fin s) : K.incidenceDegree (ports j) ≤ k := by
    obtain ⟨a, ha⟩ := S.terminals ⟨ports j, ⟨j, rfl⟩, rfl⟩
    have bound := S.immersion.incident_card_le (ports j)
    change ends (light a) = S.immersion.vertex (ports j) at ha
    rw [← ha, degrees a] at bound
    exact bound
  have positive : 0 < k := by omega
  have enoughLight : (t * (2 * k + 3 + 1) ^ (2 * (8 * k + 6))) * k ≤ p :=
    Nat.le_of_mul_le_mul_left ((large.trans enough).trans count) (Nat.mul_pos positive (by omega))
  have available : n ≤ s * k := (best.toTerminalFan yOutside).magnitude_le_cutoff.trans
    (Nat.mul_le_mul_right k ((Finset.card_le_univ _).trans_eq (Fintype.card_fin s)))
  have enoughRays : t * (2 * k + 3 + 1) ^ (2 * (8 * k + 6)) ≤ s :=
    Nat.le_of_mul_le_mul_right ((enoughLight.trans kept).trans available) positive
  letI : Fintype U := Fintype.ofFinite U
  obtain ⟨picked, ⟨uniform⟩⟩ := best.uniformTerminalFan_of_bounded_unused kloop yOutside smallest
    (fun e unused => by
      obtain ⟨j, incident, degree⟩ := unusedLight e unused
      exact ⟨j, incident, degree.le⟩)
    active saturated width terminalBound klinked enoughRays
  exact (S.trans (R.restrict light)).liftUniform picked uniform

end TerminalFan
end ImmersionAssembly.Multigraph

namespace ImmersionAssembly.FiniteGraph

open Multigraph

/-- The multistar extraction bound used by the selected-separator theorem. -/
theorem cliqueMultistarExtraction {t k : ℕ} (ht : 3 ≤ t) (hk : 3 ≤ k) :
    ∃ magnitude ≥ 1, CliqueMultistarExtraction t k magnitude := by
  let magnitude := (k * (k + 1)) * ((t * (2 * k + 3 + 1) ^ (2 * (8 * k + 6))) * k)
  have kp : 0 < k := by omega
  have tp : 0 < t := by omega
  have exponent : 0 < 2 * k + 3 + 1 := by omega
  have positive : 0 < magnitude := Nat.mul_pos (Nat.mul_pos kp (by omega))
    (Nat.mul_pos (Nat.mul_pos tp (Nat.pow_pos exponent)) kp)
  refine ⟨magnitude, positive, ?_⟩
  intro G q sites c outside linked fan
  obtain ⟨initial⟩ := fan
  exact initial.exists_uniform_of_large G.loopless hk outside linked le_rfl

theorem cliqueMultistarExtractionForLayouts :
    ∀ t ≥ 3, ∃ magnitude ≥ 1, CliqueMultistarExtraction t (max 3 (t - 1)) magnitude :=
  fun _ ht => cliqueMultistarExtraction ht (le_max_left _ _)

end ImmersionAssembly.FiniteGraph
