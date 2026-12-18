import DecoratedGraphs
import WeightedPaths

namespace ImmersionAssembly.Multigraph

variable {I J : Type*} {V E : I → Type*} {W F : J → Type*}

/-- The disjoint union of graphs with indexed vertex and edge sets. -/
def componentUnion (G : ∀ i, Multigraph (V i) (E i)) : Multigraph (Σ i, V i) (Σ i, E i) :=
  ⟨fun ⟨i, e⟩ => (⟨i, (G i).tail e⟩, ⟨i, (G i).head e⟩)⟩

namespace componentUnion

variable {G : ∀ i, Multigraph (V i) (E i)} {H : ∀ j, Multigraph (W j) (F j)}

theorem loopless (h : ∀ i, (G i).Loopless) : (componentUnion G).Loopless :=
  fun ⟨i, e⟩ he => h i e (Sigma.mk.inj_iff.mp he |>.2 |> eq_of_heq)

theorem incident_same {i : I} {e : E i} {x : V i} :
    (componentUnion G).Incident ⟨i, e⟩ ⟨i, x⟩ ↔ (G i).Incident e x := by
  simp only [Incident, componentUnion, tail, head, Sigma.mk.inj_iff, true_and, heq_eq_eq]

theorem incident_index {e : Σ i, E i} {x : Σ i, V i}
    (h : (componentUnion G).Incident e x) : e.1 = x.1 :=
  h.elim (congrArg Sigma.fst) (congrArg Sigma.fst)

/-- Combine comparisons of components sent to distinct host components. -/
def immersion (index : I ↪ J) (part : ∀ i, (G i).Immersion (H (index i))) :
    (componentUnion G).Immersion (componentUnion H) := by
  let vertex := Function.Embedding.sigmaMap index (fun i => (part i).vertex)
  let route (i : I) (e : E i) : (componentUnion H).Route (Set.range vertex)
      (vertex ⟨i, (G i).tail e⟩) (vertex ⟨i, (G i).head e⟩) := by
    let p := (part i).route e
    let edge : F (index i) → Σ j, F j := Sigma.mk (index i)
    refine
      { distinct := vertex.injective.ne (fun h => p.distinct (congrArg (part i).vertex
          (eq_of_heq ((Sigma.mk.inj_iff.mp h).2))))
        edges := edge '' p.edges
        first := edge p.first
        last := edge p.last
        first_mem := Set.mem_image_of_mem _ p.first_mem
        last_mem := Set.mem_image_of_mem _ p.last_mem
        first_inc := incident_same.mpr p.first_inc
        last_inc := incident_same.mpr p.last_inc
        reaches := ?_
        contacts := ?_ }
    · apply p.reaches.substitute (Sigma.mk (index i))
      intro a ha
      exact Reaches.single (Set.mem_image_of_mem edge ha) (Or.inl ⟨rfl, rfl⟩)
    · rintro a _ ⟨b, hb, rfl⟩ ⟨⟨j, x⟩, rfl⟩ hinc
      have ij : i = j := index.injective (incident_index hinc)
      subst j
      have localContact := p.contacts hb ⟨x, rfl⟩ (incident_same.mp hinc)
      rcases localContact with h | h
      · exact Or.inl ⟨congrArg (Sigma.mk (index i)) h.1, congrArg edge h.2⟩
      · exact Or.inr ⟨congrArg (Sigma.mk (index i)) h.1, congrArg edge h.2⟩
  refine ⟨vertex, fun ⟨i, e⟩ => route i e, ?_⟩
  intro ⟨i, e⟩ ⟨j, f⟩ hne
  rw [Set.disjoint_left]
  rintro a ha hb
  obtain ⟨a, ha, rfl⟩ : a ∈ Sigma.mk (index i) '' ((part i).route e).edges := ha
  obtain ⟨b, hb, eq⟩ : (⟨index i, a⟩ : Σ j, F j) ∈
      Sigma.mk (index j) '' ((part j).route f).edges := hb
  have ij : i = j := index.injective (congrArg Sigma.fst eq.symm)
  subst j
  have abe : b = a := eq_of_heq ((Sigma.mk.inj_iff.mp eq).2)
  exact Set.disjoint_left.mp ((part i).disjoint (fun h => hne (congrArg (Sigma.mk i) h))) ha (abe ▸ hb)

variable {Q : Type*}

def decoration (d : ∀ i, (G i).Decoration Q) : (componentUnion G).Decoration Q where
  label := fun ⟨i, v⟩ => (d i).label v
  order := fun ⟨i, v⟩ => ((d i).order v).map (List.map (Sigma.mk i))
  valid := by
    rintro ⟨i, v⟩ es h
    change ((d i).order v).map (List.map (Sigma.mk i)) = some es at h
    cases hLocal : (d i).order v with
    | none => simp [hLocal] at h
    | some localOrder =>
      have he : localOrder.map (Sigma.mk i) = es := by
        simpa only [hLocal, Option.map_some, Option.some.injEq] using h
      subst es
      obtain ⟨distinct, valid⟩ := (d i).valid v localOrder hLocal
      refine ⟨distinct.map (Function.Embedding.sigmaMk i).injective, ?_⟩
      intro e
      constructor
      · intro he
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
        exact incident_same.mpr ((valid a).mp ha)
      · intro he
        obtain ⟨j, a⟩ := e
        have ij : j = i := incident_index he
        subst j
        exact List.mem_map.mpr ⟨a, (valid a).mpr (incident_same.mp he), rfl⟩

theorem immersion_endEdge (index : I ↪ J)
    (part : ∀ i, (G i).Immersion (H (index i))) {i : I} (e : E i) (v : V i) :
    (immersion index part).endEdge ⟨i, e⟩ ⟨i, v⟩ = ⟨index i, (part i).endEdge e v⟩ := by
  classical
  by_cases he : (G i).tail e = v
  · have eq : (componentUnion G).tail ⟨i, e⟩ = ⟨i, v⟩ := congrArg (Sigma.mk i) he
    unfold Immersion.endEdge
    rw [if_pos eq, if_pos he]
    rfl
  · have ne : (componentUnion G).tail ⟨i, e⟩ ≠ ⟨i, v⟩ := fun h =>
      he (eq_of_heq ((Sigma.mk.inj_iff.mp h).2))
    unfold Immersion.endEdge
    rw [if_neg ne, if_neg he]
    rfl

/-- Componentwise ordered comparisons give an ordered comparison of the
disjoint unions. Distinct indices keep all routes and images separate. -/
noncomputable def ordered [Preorder Q] {a : ∀ i, (G i).Decoration Q}
    {b : ∀ j, (H j).Decoration Q} (index : I ↪ J)
    (part : ∀ i, OrderedImmersion (a i) (b (index i))) :
    OrderedImmersion (decoration a) (decoration b) where
  toImmersion := immersion index (fun i => (part i).toImmersion)
  labels := fun ⟨i, v⟩ => (part i).labels v
  orders := by
    rintro ⟨i, v⟩
    change (((a i).order v).map (List.map (Sigma.mk i))).map _ =
      ((b (index i)).order ((part i).vertex v)).map (List.map (Sigma.mk (index i)))
    rw [← (part i).orders v, Option.map_map, Option.map_map]
    cases (a i).order v with
    | none => rfl
    | some es =>
      simp only [Option.map_some, Function.comp_apply, List.map_map, Option.some.injEq]
      exact List.map_congr_left (fun e _ => immersion_endEdge index (fun i => (part i).toImmersion) e v)

end componentUnion
end ImmersionAssembly.Multigraph

namespace ImmersionAssembly.FiniteGraph

open Multigraph

universe u

variable {Q : Type u} [Preorder Q] {D : ℕ} {C : Set FiniteGraph}

/-- The decorated disjoint union of a list of members of the class. The
dependent sums keep vertex and edge identities local to their component. -/
def componentDecoration (l : List {d : Decorated Q D // d.carrier ∈ C}) :
    (componentUnion (fun i : Fin l.length => (l.get i).val.carrier.graph)).Decoration Q :=
  componentUnion.decoration (fun i => (l.get i).val.decoration)

/-- Higman's lemma gives an order-preserving match of the components in an
earlier list into the components of a later list. The individual comparisons
are retained at their matched indices. -/
theorem match_component_lists {A : Type*} [Preorder A]
    (wqo : WellQuasiOrdered ((· ≤ ·) : A → A → Prop)) (sequence : ℕ → List A) :
    ∃ i j, i < j ∧ ∃ embed : Fin (sequence i).length ↪ Fin (sequence j).length,
      ∀ k, (sequence i).get k ≤ (sequence j).get (embed k) := by
  classical
  by_cases empty : ∃ i, (sequence i).length = 0
  · obtain ⟨i, hi⟩ := empty
    have impossible (j : Fin (sequence i).length) : False := by have := j.isLt; omega
    exact ⟨i, i + 1, Nat.lt_succ_self i, ⟨fun j => (impossible j).elim, fun j => (impossible j).elim⟩,
      fun j => (impossible j).elim⟩
  · have positive (i : ℕ) : 0 < (sequence i).length := Nat.pos_of_ne_zero (fun h => empty ⟨i, h⟩)
    let path (i : ℕ) : WeightedPath ℕ A :=
      ⟨(sequence i).length - 1, fun k => if hk : k < (sequence i).length then (sequence i).get ⟨k, hk⟩
        else (sequence i).get ⟨0, positive i⟩, fun _ => 0⟩
    obtain ⟨i, j, earlier, ⟨embed⟩⟩ :=
      WeightedPath.wqo wellQuasiOrdered_le wqo path
    have limit (a : Fin (sequence i).length) : a.val ≤ (path i).length := by
      have h := a.isLt
      change a.val ≤ (sequence i).length - 1
      omega
    let place (a : Fin (sequence i).length) : Fin (sequence j).length :=
      ⟨embed.position a.val, by
        have h := (embed.within a.val (Nat.zero_le _) (limit a)).2
        have hp := positive j
        change embed.position a.val ≤ (sequence j).length - 1 at h
        omega⟩
    have strict : StrictMono place := fun a b less => embed.ordered
      ⟨Nat.zero_le _, limit a⟩ ⟨Nat.zero_le _, limit b⟩ less
    refine ⟨i, j, earlier, ⟨place, strict.injective⟩, fun a => ?_⟩
    change (sequence i).get a ≤ (sequence j).get (place a)
    have compared := embed.labels a.val (Nat.zero_le _) (limit a)
    have inside : embed.position a.val < (sequence j).length := (place a).isLt
    simpa only [path, dif_pos a.isLt, dif_pos inside, Fin.eta] using compared

theorem match_indexed_components {A : Type*} [Preorder A]
    (wqo : WellQuasiOrdered ((· ≤ ·) : A → A → Prop))
    (size : ℕ → ℕ) (f : ∀ i, Fin (size i) → A) :
    ∃ i j, i < j ∧ ∃ embed : Fin (size i) ↪ Fin (size j), ∀ k, f i k ≤ f j (embed k) := by
  obtain ⟨i, j, hij, embed, fits⟩ := match_component_lists wqo (fun i => List.ofFn (f i))
  let into : Fin (size i) ↪ Fin (List.ofFn (f i)).length :=
    ⟨Fin.cast List.length_ofFn.symm, Fin.cast_injective List.length_ofFn.symm⟩
  let out : Fin (List.ofFn (f j)).length ↪ Fin (size j) :=
    ⟨Fin.cast List.length_ofFn, Fin.cast_injective List.length_ofFn⟩
  refine ⟨i, j, hij, into.trans (embed.trans out), ?_⟩
  intro k
  have h := fits (into k)
  simpa only [Function.comp_apply, List.get_ofFn, into, out, Fin.cast_cast, Fin.cast_eq_self,
    Function.Embedding.coeFn_mk, Function.Embedding.trans_apply] using h

/-- Higman's lemma gives an ordered immersion between two of the
decorated disjoint unions represented by lists of members of the class. -/
theorem ordered_component_lists (hC : OrderedWQO.{u} C)
    (hQ : WellQuasiOrdered ((· ≤ ·) : Q → Q → Prop))
    (sequence : ℕ → List {d : Decorated Q D // d.carrier ∈ C}) :
    ∃ i j, i < j ∧ Nonempty (OrderedImmersion
      (componentDecoration (sequence i)) (componentDecoration (sequence j))) := by
  obtain ⟨i, j, hij, index, fits⟩ := match_component_lists (hC Q hQ D) sequence
  exact ⟨i, j, hij, ⟨componentUnion.ordered index (fun k => (fits k).some)⟩⟩

end ImmersionAssembly.FiniteGraph
