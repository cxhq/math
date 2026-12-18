import SplittingCuts

/-!
# Dangerous shores

A pair is admissible exactly when no shore of surplus at most one contains
both of its far ends. Contracting a tight shore preserves the ability to lift
an admissible pair. When all nonempty tight shores away from the centre are
singletons, every local connectivity is the smaller of the two cut degrees.
-/

namespace ImmersionAssembly.Multigraph
namespace Splitting

open scoped Classical
open Finset

variable {V E : Type*} (G : Multigraph V E) [Fintype E] {s : V}

/-- Every cut crossed by an edge at the centre has order at least two. -/
def NoBridge (s : V) : Prop :=
  ∀ X : Set V, ∀ e ∈ G.cut ∅ X, G.Incident e s → 2 ≤ order G X

/-- A neighbour of the centre, with parallel copies counted separately in cuts. -/
def Neighbor (s x : V) : Prop := ∃ e, G.Joins e s x

/-- The physical incidences from the centre to a shore. -/
noncomputable abbrev ports (s : V) (X : Set V) : Finset E := G.between ∅ {s} X

theorem mem_ports {e : E} {X : Set V} :
    e ∈ ports G s X ↔ ∃ x ∈ X, G.Joins e s x := by
  simp only [mem_between, Set.notMem_empty, not_false_eq_true, true_and, Set.mem_singleton_iff, Joins]
  constructor
  · rintro (⟨hs, hx⟩ | ⟨hx, hs⟩)
    · exact ⟨G.head e, hx, Or.inl ⟨hs, rfl⟩⟩
    · exact ⟨G.tail e, hx, Or.inr ⟨rfl, hs⟩⟩
  · rintro ⟨x, hx, ⟨hs, h⟩ | ⟨h, hs⟩⟩
    · exact Or.inl ⟨hs, h ▸ hx⟩
    · exact Or.inr ⟨h ▸ hx, hs⟩

omit [Fintype E] in
theorem exists_join {e : E} (h : G.Incident e s) : ∃ x, G.Joins e s x :=
  h.elim (fun hs => ⟨G.head e, Or.inl ⟨hs, rfl⟩⟩)
    (fun hs => ⟨G.tail e, Or.inr ⟨rfl, hs⟩⟩)

omit [Fintype E] in
theorem other_ne (hl : G.Loopless) {e : E} {x : V} (h : G.Joins e s x) : x ≠ s := by
  rintro rfl
  exact hl e (h.elim (fun h => h.1.trans h.2.symm) (fun h => h.1.trans h.2.symm))

omit [Fintype E] in
theorem joins_other_unique (hl : G.Loopless) {e : E} {x y : V}
    (hx : G.Joins e s x) (hy : G.Joins e s y) : x = y :=
  ((hx.incident_iff.mp hy.right).resolve_left (other_ne G hl hy)).symm

theorem joins_cut {e : E} {x y : V} (h : G.Joins e x y) {X : Set V}
    (hx : x ∉ X) (hy : y ∈ X) : e ∈ G.cut ∅ X := by
  rcases h with h | h <;> simp [h.1, h.2, hx, hy]

theorem ports_union (s : V) (X Y : Set V) :
    ports G s (X ∪ Y) = ports G s X ∪ ports G s Y := by
  ext e
  simp only [mem_ports, Finset.mem_union, Set.mem_union]
  aesop

theorem ports_all_card (hl : G.Loopless) {X : Set V}
    (covers : ∀ x, Neighbor G s x → x ∈ X) :
    (ports G s X).card = G.incidenceDegree s := by
  rw [← cut_singleton_eq_degree hl]
  congr 1
  ext e
  rw [mem_ports]
  constructor
  · rintro ⟨x, _, h⟩
    exact joins_cut G h.symm (by simpa using other_ne G hl h) (by simp)
  · intro h
    have hi : G.Incident e s := by
      by_contra hn
      simp only [Incident, not_or] at hn
      simp [hn.1, hn.2] at h
    obtain ⟨x, hx⟩ := exists_join G hi
    exact ⟨x, covers x ⟨e, hx⟩, hx⟩

theorem bridge_condition_split (hl : G.Loopless) (safe : NoBridge G s)
    (p : G.SplitPair s) (adm : p.Admissible) (large : 2 ≤ p.graph.incidenceDegree s) :
    NoBridge p.graph s := by
  intro X e he hi
  by_contra! hsmall
  have hc : (p.graph.cut ∅ X).card = 1 := by
    have := Finset.card_pos.mpr ⟨e, he⟩
    change (p.graph.cut ∅ X).card < 2 at hsmall
    omega
  have eq := cut_singleton_eq_degree (p.loopless hl) s
  obtain ⟨f, hf, hfe⟩ := Finset.exists_mem_ne (s := p.graph.cut ∅ {s}) (a := e) (by omega)
  have hfi : p.graph.Incident f s := by
    by_contra no
    simp only [Incident, not_or] at no
    simp [no.1, no.2] at hf
  have off : f ∉ p.graph.cut ∅ X := by
    intro hf'
    exact hfe (Finset.card_le_one.mp hc.le f hf' e he)
  obtain ⟨x, hx⟩ := exists_join p.graph hi
  obtain ⟨y, hy⟩ := exists_join p.graph hfi
  have xx := other_ne p.graph (p.loopless hl) hx
  have yy := other_ne p.graph (p.loopless hl) hy
  have sep : ¬ (x ∈ X ↔ y ∈ X) := by
    have h₁ : ¬ (s ∈ X ↔ x ∈ X) := by
      rcases hx with h | h <;> simpa [h.1, h.2, iff_comm] using he
    have h₂ : s ∈ X ↔ y ∈ X := by
      rcases hy with h | h <;> simpa [h.1, h.2, iff_comm] using off
    exact fun h => h₁ (h₂.trans h.symm)
  have original (a : p.Edges) {v : V} (j : p.graph.Joins a s v) :
      ∃ b : E, G.Joins b s v := by
    cases a with
    | inl b => exact ⟨b.val, j⟩
    | inr _ =>
      have bad : p.left = s ∨ p.right = s := j.left
      exact (bad.elim (other_ne G hl p.first_joins) (other_ne G hl p.second_joins)).elim
  obtain ⟨ex, hex⟩ := original e hx
  obtain ⟨ey, hey⟩ := original f hy
  have link : G.CutLinked x y 2 := by
    intro S hxs hys
    by_cases hs : s ∈ S
    · exact safe S ey (joins_cut G hey.symm hys hs) hey.left
    · exact safe S ex (joins_cut G hex hs hxs) hex.left
  have after := adm x y xx yy 2 link
  by_cases hxX : x ∈ X
  · have hyX : y ∉ X := fun h => sep (iff_of_true hxX h)
    have h' := after X hxX hyX
    omega
  · have hyX : y ∈ X := by by_contra h; exact sep (iff_of_false hxX h)
    have h' := after Xᶜ hxX (by simpa using hyX)
    rw [cut_compl] at h'
    omega

/-- A shore whose order can drop below a local cut bound after a split. -/
def Dangerous (s : V) (X : Set V) : Prop := s ∉ X ∧ surplus G s X ≤ 1

theorem pair_order_ge_two (p : G.SplitPair s) {X : Set V} (hs : s ∉ X)
    (hx : p.left ∈ X) (hy : p.right ∈ X) : 2 ≤ order G X := by
  have h := p.cut_card X hs
  rw [if_pos ⟨hx, hy⟩] at h
  change 2 ≤ (G.cut ∅ X).card
  omega

theorem admissible_iff_margin (p : G.SplitPair s) :
    p.Admissible ↔ ∀ X : Set V, s ∉ X → p.left ∈ X → p.right ∈ X →
      requirement G s X + 2 ≤ order G X := by
  constructor
  · intro adm X hs hx hy
    rcases requirement_witness G (s := s) (X := X) with hzero | ⟨a, b, ha, hb, haX, hbX, he⟩
    · simpa only [hzero, zero_add] using pair_order_ge_two G p hs hx hy
    · rw [he]
      exact (p.preserves_cutBound_iff (cutLinked_localOrder G a b)).mp
        (adm a b ha hb _ (cutLinked_localOrder G a b)) X hs hx hy (Or.inl ⟨haX, hbX⟩)
  · intro margin a b ha hb k link
    apply (p.preserves_cutBound_iff link).mpr
    intro X hs hx hy sep
    have ne : a ≠ b := fun he => sep.elim (fun h => h.2 (he ▸ h.1))
      (fun h => h.2 (he.symm ▸ h.1))
    have req : k ≤ requirement G s X := by
      rcases sep with h | h
      · exact (le_localOrder G ne link).trans (localOrder_le_requirement G ha hb h.1 h.2)
      · exact (le_localOrder G (Ne.symm ne) (cutLinked_symm G link)).trans
          (localOrder_le_requirement G hb ha h.1 h.2)
    exact (Nat.add_le_add_right req 2).trans (margin X hs hx hy)

theorem admissible_iff_no_danger (p : G.SplitPair s) :
    p.Admissible ↔ ∀ X : Set V, Dangerous G s X → p.left ∈ X → p.right ∈ X → False := by
  rw [admissible_iff_margin]
  constructor
  · intro h X hX hx hy
    have := h X hX.1 hx hy
    have := surplus_add_requirement G s X
    have := hX.2
    omega
  · intro h X hs hx hy
    have := surplus_add_requirement G s X
    by_contra! hn
    exact h X ⟨hs, by omega⟩ hx hy

theorem localOrder_eq_min_of_tight_singletons
    (single : ∀ X : Set V, s ∉ X → X.Nonempty → surplus G s X = 0 →
      ∃ x, X = {x})
    {x y : V} (hx : x ≠ s) (hy : y ≠ s) (hne : x ≠ y) :
    localOrder G x y = min (order G {x}) (order G {y}) := by
  have a : localOrder G x y ≤ order G {x} := localOrder_le G (by simp) (by simpa using Ne.symm hne)
  have b : localOrder G x y ≤ order G {y} := by
    rw [localOrder_symm G x y]
    exact localOrder_le G (by simp) (by simpa using hne)
  apply le_antisymm (le_min a b)
  obtain ⟨X, hxX, hyX, hX⟩ := localOrder_attained G hne
  have tight {A : Set V} {u v : V} (hu : u ≠ s) (hv : v ≠ s)
      (huA : u ∈ A) (hvA : v ∉ A) (hA : order G A = localOrder G u v) (hs : s ∉ A) :
      A = {u} := by
    have req := localOrder_le_requirement G hu hv huA hvA
    obtain ⟨z, rfl⟩ := single A hs ⟨u, huA⟩ (by
      have := surplus_add_requirement G s A
      omega)
    have eq : u = z := by simpa using huA
    rw [eq]
  by_cases hs : s ∈ X
  · have eq := tight hy hx (A := Xᶜ) hyX (by simpa using hxX)
      (by rw [order_compl, localOrder_symm G y x, hX]) (by simpa using hs)
    have : order G X = order G {y} := by rw [← order_compl G X, eq]
    rw [← hX, this]
    exact min_le_right _ _
  · rw [← hX, tight hx hy hxX hyX hX hs]
    exact min_le_left _ _

end Splitting
end ImmersionAssembly.Multigraph
