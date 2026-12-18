import LayoutBandDegree
import WireOrders
import CutDecorations
import HalfBands

namespace ImmersionAssembly.Multigraph

variable {V E W F Q Q' : Type*} {G : Multigraph V E} {H : Multigraph W F}

namespace Layout.Parts

variable {n : ℕ} (L : Parts V n) (G : Multigraph V E) (i : Fin n)

def bandEdgeEmbedding : L.BandEdge G i ↪ L.Segment G where
  toFun := L.toSegment G i
  inj' := fun _ _ h => Subtype.ext (congrArg (fun s : L.Segment G => s.2.val) h)

theorem bandEdgeEmbedding_range (s : L.Segment G) :
    s ∈ Set.range (L.bandEdgeEmbedding G i) ↔ s.1 = i := by
  obtain ⟨j, e⟩ := s
  constructor
  · rintro ⟨f, eq⟩
    exact (congrArg Sigma.fst eq).symm
  · intro eq
    change j = i at eq
    subst j
    exact ⟨e, rfl⟩

theorem band_incident_iff (e : L.BandEdge G i) (x : L.bandVertices G i) :
    (L.bandGraph G i).Incident e x ↔
      (L.wiredGraph G).Incident (L.bandEdgeEmbedding G i e) x.val := by
  exact or_congr Subtype.ext_iff Subtype.ext_iff

/-- Decorate an actual induced band by restriction to its physical segments. -/
noncomputable def bandDecoration (d : (L.wiredGraph G).Decoration Q)
    (label : L.bandVertices G i → Q') : (L.bandGraph G i).Decoration Q' :=
  d.pullback Subtype.val (L.bandEdgeEmbedding G i) (L.band_incident_iff G i) label

theorem bandDecoration_bounded (d : (L.wiredGraph G).Decoration Q)
    (label : L.bandVertices G i → Q') {D : ℕ} (bound : d.BoundedMarks D) :
    (L.bandDecoration G i d label).BoundedMarks D :=
  d.pullback_bounded Subtype.val (L.bandEdgeEmbedding G i) (L.band_incident_iff G i) label bound

theorem bandDecoration_order_project (d : (L.wiredGraph G).Decoration Q)
    (label : L.bandVertices G i → Q') (x : L.bandVertices G i) :
    ((L.bandDecoration G i d label).order x).map (List.map (L.bandEdgeEmbedding G i)) =
      (d.order x.val).map (List.filter (fun e => e.1 == i)) := by
  classical
  cases h : d.order x.val with
  | none => simp [bandDecoration, Decoration.pullback, h]
  | some es =>
    simp only [bandDecoration, Decoration.pullback, h, Option.map_some, Option.some.injEq]
    rw [restrictIncidences_project]
    apply List.filter_congr
    intro e _
    exact Bool.eq_iff_iff.mpr (by simp [L.bandEdgeEmbedding_range])

/-- The order data needed at a marked site shared by adjacent bands.
The Boolean vector records exactly the positions of the preceding band. -/
abbrev SiteSignature (D : ℕ) := Option (Fin (D + 1) × (Fin D → Bool))

noncomputable def siteSignature (d : (L.wiredGraph G).Decoration Q) {D : ℕ}
    (bound : d.BoundedMarks D) (x : L.WiredVertex G) (before : Fin n) : SiteSignature D :=
  match h : d.order x with
  | none => none
  | some es => some (⟨es.length, Nat.lt_succ_of_le (bound x es h)⟩,
      fun k => (es[k.val]?).any (fun e => e.1 == before))

theorem siteSignature_owner {W F : Type*} {m D : ℕ} (M : Parts W m) (H : Multigraph W F)
    (a : (L.wiredGraph G).Decoration Q) (b : (M.wiredGraph H).Decoration Q')
    (ha : a.BoundedMarks D) (hb : b.BoundedMarks D)
    {x : L.WiredVertex G} {y : M.WiredVertex H} {before : Fin n} {prior : Fin m}
    {xs : List (L.Segment G)} {ys : List (M.Segment H)}
    (ax : a.order x = some xs) (by' : b.order y = some ys)
    (same : L.siteSignature G a ha x before = M.siteSignature H b hb y prior) :
    xs.map (fun e => e.1 == before) = ys.map (fun e => e.1 == prior) := by
  unfold siteSignature at same
  split at same
  · rename_i h
    rw [ax] at h
    contradiction
  · rename_i es h
    have equal : es = xs := Option.some.inj (h.symm.trans ax)
    subst es
    split at same
    · rename_i h
      rw [by'] at h
      contradiction
    · rename_i es h
      have equal : es = ys := Option.some.inj (h.symm.trans by')
      subst es
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      have lengthEq : xs.length = ys.length := congrArg Fin.val same.1
      apply List.ext_getElem
      · simpa only [List.length_map] using lengthEq
      intro k first second
      simp only [List.length_map] at first second
      have hk : k < D := first.trans_le (ha x xs ax)
      have position := congrFun same.2 ⟨k, hk⟩
      simpa only [List.getElem_map, List.getElem?_eq_getElem first,
        List.getElem?_eq_getElem second, Option.any_some] using position

section Numbering

variable [Finite V] [Finite E]

/-- Number a decorated induced band. -/
noncomputable def numberedBand (hG : G.Loopless) (d : (L.bandGraph G i).Decoration Q)
    {D : ℕ} (bound : d.BoundedMarks D) : FiniteGraph.Decorated Q D :=
  let graph := L.bandGraph G i
  let loopless := L.bandGraph_loopless G i hG
  let names := graph.numberedRenaming loopless
  ⟨graph.numberedGraph loopless, names.decoration d, names.boundedMarks bound⟩

local instance {A B : Type*} [Finite B] (H : Multigraph A B) (S : Set A) :
    Finite (H.PlantEdge S) := inferInstanceAs (Finite {e : B // H.tail e ∈ S ∨ H.head e ∈ S})

/-- Number a planted half-band without changing its cut tags or orders. -/
noncomputable def numberedHalfBand {T : Type*} {S : Set (L.bandVertices G i)}
    (hG : G.Loopless) (d : ((L.bandGraph G i).planted S).Decoration Q)
    {D : ℕ} (bound : d.BoundedMarks D) (tags : (L.bandGraph G i).PlantEdge S → T) :
    FiniteGraph.HalfBand Q T D :=
  let graph := (L.bandGraph G i).planted S
  let loopless := (L.bandGraph G i).planted_loopless (L.bandGraph_loopless G i hG) S
  let names := graph.numberedRenaming loopless
  ⟨⟨graph.numberedGraph loopless, names.decoration d, names.boundedMarks bound⟩,
    names.vertex none, tags ∘ names.edge.symm⟩

end Numbering

end Layout.Parts
end ImmersionAssembly.Multigraph
