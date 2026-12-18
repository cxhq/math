import MarkedMinorEraseEdge
import Mathlib.Logic.Equiv.Fin.Basic

namespace ImmersionAssembly.MarkedHypergraph

open RobertsonSeymour

variable {Q : Type*} {rank : ℕ}

private abbrev TiedLabel (Q : Type*) (n : ℕ) :=
  CompletionLabel Q (EqualityTag (Fin n))

private def tieLabel {n : ℕ} (i : Fin n) : TiedLabel Q n :=
  .fresh ⟨i⟩

/-- Attach one singleton edge per prescribed port, with distinct labels
isolated from the original label order. -/
def tiePorts (G : MarkedHypergraph Q rank) {n : ℕ} (ports : Fin n → Fin G.vertices)
    (bounded : Fin n → 1 ≤ rank) : MarkedHypergraph (TiedLabel Q n) rank where
  vertices := G.vertices
  edges := G.edges + n
  label e := match finSumFinEquiv.symm e with
    | .inl old => .original (G.label old)
    | .inr i => tieLabel i
  ends e := match finSumFinEquiv.symm e with
    | .inl old => G.ends old
    | .inr i => [ports i]
  distinct e := by
    split
    · exact G.distinct _
    · exact List.nodup_singleton _
  bounded e := by
    split
    · exact G.bounded _
    · rename_i i _
      exact bounded i

private theorem old_ends (G : MarkedHypergraph Q rank) {n : ℕ} (ports : Fin n → Fin G.vertices)
    (h : Fin n → 1 ≤ rank) (e : Fin G.edges) :
    (G.tiePorts ports h).ends (Fin.castAdd n e) = G.ends e := by
  simp [tiePorts]

private theorem old_label (G : MarkedHypergraph Q rank) {n : ℕ} (ports : Fin n → Fin G.vertices)
    (h : Fin n → 1 ≤ rank) (e : Fin G.edges) :
    (G.tiePorts ports h).label (Fin.castAdd n e) = .original (G.label e) := by
  simp [tiePorts]

private theorem tie_ends (G : MarkedHypergraph Q rank) {n : ℕ} (ports : Fin n → Fin G.vertices)
    (h : Fin n → 1 ≤ rank) (i : Fin n) :
    (G.tiePorts ports h).ends (Fin.natAdd G.edges i) = [ports i] := by
  simp [tiePorts]

private theorem tie_label (G : MarkedHypergraph Q rank) {n : ℕ} (ports : Fin n → Fin G.vertices)
    (h : Fin n → 1 ≤ rank) (i : Fin n) :
    (G.tiePorts ports h).label (Fin.natAdd G.edges i) = tieLabel i := by
  simp [tiePorts]

namespace Collapse

variable [Preorder Q] {G H : MarkedHypergraph Q rank}
variable {n : ℕ} {u : Fin n → Fin G.vertices} {v : Fin n → Fin H.vertices}
variable {bound : Fin n → 1 ≤ rank}
variable (c : Collapse (G.tiePorts u bound) (H.tiePorts v bound))

private theorem tiedMatch (i : Fin n) :
    c.edge (Fin.natAdd G.edges i) = Fin.natAdd H.edges i := by
  have compare := c.labels (Fin.natAdd G.edges i)
  rw [tie_label] at compare
  cases h : finSumFinEquiv.symm (c.edge (Fin.natAdd G.edges i)) with
  | inl e =>
      have eq := congrArg finSumFinEquiv h
      simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left] at eq
      rw [eq, old_label] at compare
      exact False.elim compare
  | inr j =>
      have eq := congrArg finSumFinEquiv h
      simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right] at eq
      rw [eq, tie_label] at compare
      change i = j at compare
      exact eq.trans (congrArg (Fin.natAdd H.edges) compare.symm)

private theorem retainedMatch (e : Fin G.edges) :
    ∃ f : Fin H.edges, c.edge (Fin.castAdd n e) = Fin.castAdd n f := by
  cases h : finSumFinEquiv.symm (c.edge (Fin.castAdd n e)) with
  | inl f =>
      have eq := congrArg finSumFinEquiv h
      refine ⟨f, ?_⟩
      simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left] at eq
      exact eq
  | inr i =>
      have eq := congrArg finSumFinEquiv h
      simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right] at eq
      have compare := c.labels (Fin.castAdd n e)
      rw [eq, old_label, tie_label] at compare
      exact False.elim compare

/-- The uniquely labelled singleton markers enforce the prescribed
port assignments in any collapse. -/
theorem tied_ports_mem (i : Fin n) : v i ∈ c.cluster (u i) := by
  have pos := c.positions (Fin.natAdd G.edges i)
  rw [c.tiedMatch i, tie_ends, tie_ends] at pos
  exact (List.forall₂_cons.mp pos).1

/-- Remove the temporary ties from a comparison. Their one-ended edges
can contribute only reflexive steps to the branch paths. -/
noncomputable def dropTies : Collapse G H where
  edge :=
    { toFun := fun e => (c.retainedMatch e).choose
      inj' := by
        intro e f same
        change (c.retainedMatch e).choose = (c.retainedMatch f).choose at same
        apply Fin.castAdd_injective G.edges n
        apply c.edge.injective
        rw [(c.retainedMatch e).choose_spec, (c.retainedMatch f).choose_spec, same] }
  cluster := c.cluster
  nonempty := c.nonempty
  disjoint := c.disjoint
  connected u₀ x y := by
    refine Relation.ReflTransGen.lift' (fun z : c.cluster u₀ => z) ?_ _ _ (c.connected u₀ x y)
    rintro a b ⟨e, ha, hb⟩
    cases h : finSumFinEquiv.symm e with
    | inl f =>
        have eq := congrArg finSumFinEquiv h
        simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left] at eq
        rw [eq, old_ends] at ha hb
        exact .single ⟨f, ha, hb⟩
    | inr i =>
        have eq := congrArg finSumFinEquiv h
        simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right] at eq
        rw [eq, tie_ends] at ha hb
        have same : a = b := Subtype.ext
          ((List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm)
        rw [same]
  labels e := by
    have compare := c.labels (Fin.castAdd n e)
    rw [(c.retainedMatch e).choose_spec, old_label, old_label] at compare
    exact compare
  positions e := by
    have ports := c.positions (Fin.castAdd n e)
    rw [(c.retainedMatch e).choose_spec, old_ends, old_ends] at ports
    exact ports

end Collapse

variable [Preorder Q] {G H : MarkedHypergraph Q rank}

/-- Replace the deleted edge by one tie for each port. Any comparison of
the resulting hypergraphs extends to a comparison of the original graphs
when the deleted edge labels compare. -/
theorem collapse_of_tied_ports {e : Fin G.edges} {f : Fin H.edges}
    (sameArity : (G.ends e).length = (H.ends f).length)
    (label : G.label e ≤ H.label f)
    (compares : Nonempty (Collapse
      ((G.eraseEdge e).tiePorts (G.ends e).get (fun i => (Nat.zero_lt_of_lt i.isLt).trans_le (G.bounded e)))
      ((H.eraseEdge f).tiePorts (fun i => (H.ends f).get (i.cast sameArity))
        (fun i => (Nat.zero_lt_of_lt i.isLt).trans_le (G.bounded e))))) :
    Nonempty (Collapse G H) := by
  obtain ⟨sim⟩ := compares
  refine ⟨sim.dropTies.restoreEdge label (List.forall₂_of_length_eq_of_get sameArity ?_)⟩
  intro i hi _
  exact sim.tied_ports_mem ⟨i, hi⟩

end ImmersionAssembly.MarkedHypergraph
