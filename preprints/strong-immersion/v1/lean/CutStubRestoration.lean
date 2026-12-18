import StubSplitting
import Renaming


namespace ImmersionAssembly.Multigraph

variable {V E W F Q T : Type*} [Preorder Q] {G : Multigraph V E} {H : Multigraph W F}

/-- A comparison rooted at a consolidated cut. Only the terminal edge
at the root is prescribed by its tag. -/
structure CutTerminalComparison (d : G.Decoration Q) (d' : H.Decoration Q)
    (r : V) (s : W) (tag : E → T) (tag' : F → T) where
  comparison : OrderedImmersion d d'
  root : comparison.vertex r = s
  terminal : ∀ e, G.Incident e r → tag' (comparison.endEdge e r) = tag e

namespace CutTerminalComparison

variable {d : G.Decoration Q} {d' : H.Decoration Q} {r : V} {s : W} {tag : E → T} {tag' : F → T}

noncomputable def refl (d : G.Decoration Q) (hl : G.Loopless) (r : V) (tag : E → T) :
    CutTerminalComparison d d r r tag tag where
  comparison := OrderedImmersion.refl d hl
  root := rfl
  terminal e _ := by
    classical
    unfold Immersion.endEdge
    split <;> rfl

noncomputable def trans {X I : Type*} {K : Multigraph X I} {d'' : K.Decoration Q} {t : X} {tag'' : I → T}
    (c : CutTerminalComparison d d' r s tag tag')
    (c' : CutTerminalComparison d' d'' s t tag' tag'') (hl : H.Loopless) :
    CutTerminalComparison d d'' r t tag tag'' where
  comparison := c.comparison.trans c'.comparison hl
  root := (congrArg c'.comparison.vertex c.root).trans c'.root
  terminal e he := by
    change tag'' ((c.comparison.toImmersion.trans c'.comparison.toImmersion hl).endEdge e r) = tag e
    rw [Immersion.trans_endEdge _ _ hl he, c.root]
    have incident : H.Incident (c.comparison.endEdge e r) s :=
      Eq.mp (congrArg (H.Incident (c.comparison.endEdge e r)) c.root)
        (c.comparison.toImmersion.endEdge_spec he).2
    exact (c'.terminal _ incident).trans (c.terminal e he)

noncomputable def ofRenaming {Z K : Type*} {target : Multigraph Z K}
    (d : G.Decoration Q) (r : V) (tag : E → T) (f : G.Renaming target) (hl : G.Loopless) :
    CutTerminalComparison d (f.decoration d) r (f.vertex r) tag (tag ∘ f.edge.symm) where
  comparison := f.ordered hl d
  root := rfl
  terminal e _ := by
    change tag (f.edge.symm ((f.immersion hl).endEdge e r)) = _
    rw [Renaming.immersion_endEdge, f.edge.symm_apply_apply]

noncomputable def renameTarget {Z K : Type*} {target : Multigraph Z K}
    (c : CutTerminalComparison d d' r s tag tag') (f : H.Renaming target) (hl : H.Loopless) :
    CutTerminalComparison d (f.decoration d') r (f.vertex s) tag (tag' ∘ f.edge.symm) where
  comparison := c.comparison.trans (f.ordered hl d') hl
  root := congrArg f.vertex c.root
  terminal e he := by
    show tag' (f.edge.symm ((c.comparison.toImmersion.trans (f.immersion hl) hl).endEdge e r)) = _
    rw [Immersion.trans_endEdge _ _ hl he, Renaming.immersion_endEdge, f.edge.symm_apply_apply]
    exact c.terminal e he

end CutTerminalComparison

private def rootEquiv (r : V) (s : W) : ({r} : Set V) ≃ ({s} : Set W) :=
  ⟨fun _ => ⟨s, rfl⟩, fun _ => ⟨r, rfl⟩,
    fun x => Subtype.ext x.property.symm, fun y => Subtype.ext y.property.symm⟩

private def rootName {V : Type*} (r : V) : ({r} : Set V) ↪ PUnit.{1} :=
  ⟨fun _ => ⟨⟩, fun a b _ => Subtype.ext (a.property.trans b.property.symm)⟩

/-- Restore a single consolidated root whose stubs carry individual edge
tags. The tag is read at the terminal edge at the restored root. -/
theorem restore_cutStubs {d : G.Decoration Q} {d' : H.Decoration Q} {r : V} {s : W}
    (hl : G.Loopless) (hm : d.order r = none) (hm' : d'.order s = none)
    (tag : E → T) (tag' : F → T) (rootLabel : d.label r ≤ d'.label s)
    (c : OrderedImmersion (d.splitDecorationBy (X := {r}) (fun p => tag p.val.1))
      (d'.splitDecorationBy (X := {s}) (fun p => tag' p.val.1))) :
    Nonempty (CutTerminalComparison d d' r s tag tag') := by
  classical
  let aux : OrderedImmersion (d.splitDecoration (rootName r)) (d'.splitDecoration (rootName s)) :=
    ⟨c.toImmersion, (fun v => by
      have h := c.labels v
      cases v with
      | inl v =>
        change (d.splitDecoration (rootName r)).label (.inl v) ≤
          (d'.splitDecoration (rootName s)).label (c.vertex (.inl v))
        cases eq : c.vertex (.inl v) with
        | inl w => rw [eq] at h; exact Sum.inl_le_inl_iff.mpr (Sum.inl_le_inl_iff.mp h)
        | inr w => rw [eq] at h; exact (Sum.not_inl_le_inr h).elim
      | inr v =>
        change (d.splitDecoration (rootName r)).label (.inr v) ≤
          (d'.splitDecoration (rootName s)).label (c.vertex (.inr v))
        cases eq : c.vertex (.inr v) with
        | inl w => rw [eq] at h; exact (Sum.not_inr_le_inl h).elim
        | inr w => exact Sum.inr_le_inr_iff.mpr rfl), c.orders⟩
  obtain ⟨f, maps, _, routes⟩ := restore_splitOff hl
    (fun _ hx => (Set.mem_singleton_iff.mp hx).symm ▸ hm)
    (fun _ hx => (Set.mem_singleton_iff.mp hx).symm ▸ hm')
    (rootEquiv r s) (fun _ => rfl) (fun x => x.property.symm ▸ rootLabel) aux
  have stub_edge (e : E) (t : Bool) (atR : G.incidenceVertex (e, t) = r) :
      ∃ (q : H.Stub {s}), c.vertex (G.splitEnd {r} (e, t)) = .inr q ∧
        tag' q.val.1 = tag e := by
    let p : G.Stub {r} := ⟨(e, t), atR⟩
    have eq : G.splitEnd {r} (e, t) = .inr p := dif_pos p.property
    rw [eq]
    have labels := c.labels (.inr p)
    cases im : c.vertex (.inr p) with
    | inl q => rw [im] at labels; exact (Sum.not_inr_le_inl labels).elim
    | inr q =>
      rw [im] at labels
      exact ⟨q, rfl, (Sum.inr_le_inr_iff.mp labels).symm⟩
  refine ⟨⟨f, maps ⟨r, rfl⟩, ?_⟩⟩
  intro e he
  by_cases ht : G.tail e = r
  · obtain ⟨q, hq, lab⟩ := stub_edge e true ht
    have inc : (H.splitOff {s}).Incident (c.route e).first (.inr q) := hq ▸ (c.route e).first_inc
    have ef : (c.route e).first = q.val.1 := split_stub_incident inc
    change tag' (if G.tail e = r then (f.route e).first else (f.route e).last) = tag e
    rw [if_pos ht, (routes e).2.1, ef]
    exact lab
  · have hh := he.resolve_left ht
    obtain ⟨q, hq, lab⟩ := stub_edge e false hh
    have inc : (H.splitOff {s}).Incident (c.route e).last (.inr q) := hq ▸ (c.route e).last_inc
    have ef : (c.route e).last = q.val.1 := split_stub_incident inc
    change tag' (if G.tail e = r then (f.route e).first else (f.route e).last) = tag e
    rw [if_neg ht, (routes e).2.2, ef]
    exact lab

end ImmersionAssembly.Multigraph
