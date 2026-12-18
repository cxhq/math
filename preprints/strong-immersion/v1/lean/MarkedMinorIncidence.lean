import MarkedHypergraph

namespace ImmersionAssembly.MarkedHypergraph

variable {Q : Type*} {rank : ℕ}

/-- The two kinds of vertices of the bipartite incidence graph. -/
abbrev IncidencePoint (H : MarkedHypergraph Q rank) :=
  Fin H.vertices ⊕ Fin H.edges

/-- The adjacency relation after forgetting the colors on incidence edges. -/
def IncidenceAdjacent (H : MarkedHypergraph Q rank) :
    H.IncidencePoint → H.IncidencePoint → Prop
  | .inl v, .inr e | .inr e, .inl v => v ∈ H.ends e
  | _, _ => False

instance (H : MarkedHypergraph Q rank) (x y : H.IncidencePoint) :
    Decidable (H.IncidenceAdjacent x y) := by
  cases x <;> cases y <;> unfold IncidenceAdjacent <;> infer_instance

/-- An incidence edge, with the position of its endpoint as its color. -/
def IncidencePort (H : MarkedHypergraph Q rank) (e : Fin H.edges)
    (i : Fin rank) (v : Fin H.vertices) : Prop :=
  (H.ends e)[i.val]? = some v

instance (H : MarkedHypergraph Q rank) (e : Fin H.edges) (i : Fin rank) (v : Fin H.vertices) :
    Decidable (H.IncidencePort e i v) := by
  unfold IncidencePort
  infer_instance

/-- A branch-set minor model of the incidence graphs that retains vertex
kinds, center labels and arities, and gives each incidence its original color. -/
structure ColoredIncidenceMinor [Preorder Q] (G H : MarkedHypergraph Q rank) where
  branch : G.IncidencePoint → Finset H.IncidencePoint
  vertexKind : ∀ v, ∃ x : Fin H.vertices, Sum.inl x ∈ branch (Sum.inl v)
  labels : ∀ e, ∃ f : Fin H.edges,
    Sum.inr f ∈ branch (Sum.inr e) ∧ G.label e ≤ H.label f ∧ (G.ends e).length = (H.ends f).length
  disjoint : Pairwise (fun a b => Disjoint (branch a) (branch b))
  connected : ∀ p (x y : {x // x ∈ branch p}),
    Relation.ReflTransGen (fun a b : {x // x ∈ branch p} => H.IncidenceAdjacent a.val b.val) x y
  preservesPorts : ∀ e i v, G.IncidencePort e i v →
    ∃ (f : Fin H.edges) (w : Fin H.vertices),
      Sum.inr f ∈ branch (Sum.inr e) ∧ Sum.inl w ∈ branch (Sum.inl v) ∧ H.IncidencePort f i w

private theorem restrict_incidence_walk (H : MarkedHypergraph Q rank) (S : Finset H.IncidencePoint)
    (u v : {x : Fin H.vertices // Sum.inl x ∈ S})
    (walk : Relation.ReflTransGen
      (fun a b : {x // x ∈ S} => H.IncidenceAdjacent a.val b.val)
      ⟨Sum.inl u.val, u.property⟩ ⟨Sum.inl v.val, v.property⟩) :
    Relation.ReflTransGen
      (fun a b : {x : Fin H.vertices // Sum.inl x ∈ S} => H.Adjacent a.val b.val) u v := by
  classical
  let project : {x // x ∈ S} → {x : Fin H.vertices // Sum.inl x ∈ S}
    | ⟨.inl x, hx⟩ => ⟨x, hx⟩
    | ⟨.inr e, _⟩ =>
        if h : ∃ x : {x : Fin H.vertices // Sum.inl x ∈ S}, x.val ∈ H.ends e then
          h.choose
        else
          u
  have projects : ∀ (a b : {x // x ∈ S}), H.IncidenceAdjacent a.val b.val →
      H.Adjacent (project a).val (project b).val := by
    rintro ⟨a | e, ha⟩ ⟨b | f, hb⟩ adjacent
    · exact adjacent.elim
    · let vertex : {x : Fin H.vertices // Sum.inl x ∈ S} := ⟨a, ha⟩
      have h : ∃ x : {x : Fin H.vertices // Sum.inl x ∈ S}, x.val ∈ H.ends f :=
        ⟨vertex, adjacent⟩
      have chosen : project ⟨Sum.inr f, hb⟩ = h.choose := dif_pos h
      rw [chosen]
      exact ⟨f, adjacent, h.choose_spec⟩
    · let vertex : {x : Fin H.vertices // Sum.inl x ∈ S} := ⟨b, hb⟩
      have h : ∃ x : {x : Fin H.vertices // Sum.inl x ∈ S}, x.val ∈ H.ends e :=
        ⟨vertex, adjacent⟩
      have chosen : project ⟨Sum.inr e, ha⟩ = h.choose := dif_pos h
      rw [chosen]
      exact ⟨e, h.choose_spec, adjacent⟩
    · exact adjacent.elim
  exact Relation.ReflTransGen.lift project projects _ _ walk

namespace ColoredIncidenceMinor

variable [Preorder Q] {G H : MarkedHypergraph Q rank}

/-- Single, arity-preserving centers are sufficient for recovering a marked
collapse from the colored incidence minor model. -/
def toCollapse (model : ColoredIncidenceMinor G H) (f : Fin G.edges → Fin H.edges)
    (fixed : ∀ e, model.branch (Sum.inr e) = {Sum.inr (f e)}) : Collapse G H where
  edge :=
    { toFun := f
      inj' := by
        intro e e' same
        by_contra different
        have h : Disjoint (model.branch (Sum.inr e)) (model.branch (Sum.inr e')) :=
          model.disjoint (Sum.inr_injective.ne different)
        rw [fixed, fixed, same] at h
        exact Finset.disjoint_left.mp h (Finset.mem_singleton_self _) (Finset.mem_singleton_self _) }
  cluster v := {w | Sum.inl w ∈ model.branch (Sum.inl v)}
  nonempty v := model.vertexKind v
  disjoint := by
    intro u v huv
    apply Set.disjoint_left.mpr
    intro w hu hv
    exact Finset.disjoint_left.mp (model.disjoint (Sum.inl_injective.ne huv)) hu hv
  connected v x y := restrict_incidence_walk H (model.branch (Sum.inl v)) x y
    (model.connected (Sum.inl v) ⟨Sum.inl x.val, x.property⟩ ⟨Sum.inl y.val, y.property⟩)
  labels e := by
    obtain ⟨g, hg, labels, _⟩ := model.labels e
    rw [fixed, Finset.mem_singleton] at hg
    change G.label e ≤ H.label (f e)
    exact Sum.inr.inj hg ▸ labels
  positions e := by
    obtain ⟨g, hg, _, arity⟩ := model.labels e
    rw [fixed, Finset.mem_singleton] at hg
    obtain rfl : g = f e := Sum.inr.inj hg
    apply List.forall₂_of_length_eq_of_get arity
    intro i hi hj
    let port : Fin rank := ⟨i, hi.trans_le (G.bounded e)⟩
    have sourcePort : G.IncidencePort e port ((G.ends e).get ⟨i, hi⟩) := by
      simp [IncidencePort, port, List.getElem?_eq_getElem hi]
    obtain ⟨g, w, hg, hw, hostPort⟩ := model.preservesPorts e port _ sourcePort
    rw [fixed, Finset.mem_singleton] at hg
    obtain rfl : g = f e := Sum.inr.inj hg
    have hw' : (H.ends (f e)).get ⟨i, hj⟩ = w := by
      simpa [IncidencePort, port, List.getElem?_eq_getElem hj] using hostPort
    exact hw'.symm ▸ hw

end ColoredIncidenceMinor

namespace IncidenceMinorExample

abbrev Label := EqualityTag (Fin 5)

abbrev source : MarkedHypergraph Label 4 where
  vertices := 4
  edges := 4
  label e := ⟨e.castLE (by decide)⟩
  ends e := ![[0, 1, 2], [0, 1, 3], [2], [3]] e
  distinct := by decide
  bounded := by decide

abbrev host : MarkedHypergraph Label 4 where
  vertices := 8
  edges := 6
  label e := ⟨![0, 1, 2, 3, 4, 4] e⟩
  ends e := ![[0, 1, 2], [1, 0, 3], [6], [7], [4, 5, 6, 2], [4, 5, 7, 3]] e
  distinct := by decide
  bounded := by decide

private def shifted (v : Fin 4) : Fin 8 := ⟨v.val + 4, by omega⟩

private def branch : source.IncidencePoint → Finset host.IncidencePoint
  | .inl v => {.inl (shifted v)}
  | .inr e =>
      if e = 0 then {.inl 2, .inr 0, .inr 4}
      else if e = 1 then {.inl 3, .inr 1, .inr 5}
      else {.inr (e.castLE (by decide))}

private def center : source.IncidencePoint → host.IncidencePoint
  | .inl v => .inl (shifted v)
  | .inr e =>
      if e = 0 then .inl 2
      else if e = 1 then .inl 3
      else .inr (e.castLE (by decide))

private theorem center_mem : ∀ p, center p ∈ branch p := by decide

private theorem adjacent_center : ∀ p x, x ∈ branch p →
    x = center p ∨ host.IncidenceAdjacent x (center p) := by decide

private theorem adjacency_symm (x y : host.IncidencePoint) :
    host.IncidenceAdjacent x y → host.IncidenceAdjacent y x := by
  cases x <;> cases y <;> exact id

local instance (a b : Label) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.value = b.value))

private theorem branches_disjoint :
    ∀ a b, a ≠ b → ∀ x, x ∈ branch a → x ∉ branch b := by decide

/-- The two branch sets that contain multiple centers retain their labels
at the original centers and take their incidences from the auxiliary centers. -/
def minor : ColoredIncidenceMinor source host where
  branch := branch
  vertexKind := by decide
  labels := by decide
  disjoint := fun _ _ h => Finset.disjoint_left.mpr fun _ => branches_disjoint _ _ h _
  connected p x y := by
    let c : {x // x ∈ branch p} := ⟨center p, center_mem p⟩
    have toCenter (z : {x // x ∈ branch p}) :
        Relation.ReflTransGen (fun a b : {x // x ∈ branch p} => host.IncidenceAdjacent a.val b.val)
          z c := by
      rcases adjacent_center p z.val z.property with equal | adjacent
      · have same : z = c := Subtype.ext equal
        rw [same]
      · exact Relation.ReflTransGen.single adjacent
    have fromCenter :
        Relation.ReflTransGen (fun a b : {x // x ∈ branch p} => host.IncidenceAdjacent a.val b.val)
          c y := by
      apply Relation.reflTransGen_swap.mp
      exact Relation.ReflTransGen.mono (fun _ _ h => adjacency_symm _ _ h) _ _ (toCenter y)
    exact (toCenter x).trans fromCenter
  preservesPorts := by decide

private theorem label0 : ∀ e : Fin host.edges, source.label 0 ≤ host.label e → e = 0 := by
  decide

private theorem label1 : ∀ e : Fin host.edges, source.label 1 ≤ host.label e → e = 1 := by
  decide

/-- The first two positions of the selected marked edges have opposite
orders in the host. A collapse would put the same host vertex in both
source clusters. -/
theorem noCollapse : ¬ Nonempty (Collapse source host) := by
  rintro ⟨c⟩
  have a : c.edge 0 = 0 := label0 _ (c.labels 0)
  have b : c.edge 1 = 1 := label1 _ (c.labels 1)
  have first := c.positions 0
  have second := c.positions 1
  rw [a] at first
  rw [b] at second
  change List.Forall₂ (fun u v => v ∈ c.cluster u) [0, 1, 2] [0, 1, 2] at first
  change List.Forall₂ (fun u v => v ∈ c.cluster u) [0, 1, 3] [1, 0, 3] at second
  have atZero : (0 : Fin host.vertices) ∈ c.cluster 0 := (List.forall₂_cons.mp first).1
  have atOne : (0 : Fin host.vertices) ∈ c.cluster 1 :=
    (List.forall₂_cons.mp (List.forall₂_cons.mp second).2).1
  exact Set.disjoint_left.mp (c.disjoint (by decide : (0 : Fin source.vertices) ≠ 1)) atZero atOne

end IncidenceMinorExample

/-- Every vertex belongs to precisely two distinct hyperedges, as in the
transpose of a loopless multigraph. -/
def IsLooplessTranspose (H : MarkedHypergraph Q rank) : Prop :=
  ∀ v : Fin H.vertices, ∃ a b : Fin H.edges, a ≠ b ∧ ∀ e, v ∈ H.ends e ↔ e = a ∨ e = b

/-- Even on loopless transposes, a port-colored incidence minor can exist
without a marked collapse. -/
theorem coloredIncidenceMinor_does_not_imply_collapse :
    ∃ G H : MarkedHypergraph IncidenceMinorExample.Label 4,
      G.IsLooplessTranspose ∧ H.IsLooplessTranspose ∧
      Nonempty (ColoredIncidenceMinor G H) ∧ ¬ Nonempty (Collapse G H) :=
  ⟨IncidenceMinorExample.source, IncidenceMinorExample.host,
    by unfold IsLooplessTranspose; decide, by unfold IsLooplessTranspose; decide,
    ⟨IncidenceMinorExample.minor⟩, IncidenceMinorExample.noCollapse⟩

end ImmersionAssembly.MarkedHypergraph
